import LinuxUser.KernelState
import LinuxUser.Machine.InitialState
import LinuxUser.Loader.Read
import LinuxUser.Loader.Image

namespace LinuxUser.Loader

def nullData (usesBase : Bool) : X86.Helpers.Segment :=
  { Machine.userStackSegment with
    selector := 0
    is_stack := false
    is_64bit_mode_data_segment := usesBase }

def startThread (p : Machine.Platform) (entry stackPointer : Nat) : Machine.ThreadContext :=
  Machine.ThreadContext.set (Machine.ThreadContext.capture { Machine.initialProcessor p with
      GPR := Vector.replicate 32 0, RIP := BitVec.ofNat 64 entry, RFLAGS := 0x202
      CS := Machine.userCodeSegment, SS := Machine.userStackSegment, DS := nullData false
      ES := nullData false, FS := nullData true, GS := nullData true })
    .rsp (BitVec.ofNat 64 stackPointer)

def closeOnExec (inherited : Inherited) : FileTable × OpenFileTable :=
  let kept := inherited.descriptors.copy.closeOnExec
  let held := fun (id : OpenFileId) =>
    kept.descriptors.toList.any fun (_, entry) => entry.openFileId == id
  let openFiles := inherited.descriptors.descriptors.foldl (fun openFiles _ entry =>
    if entry.closeOnExec ∧ !held entry.openFileId then openFiles.erase entry.openFileId
    else openFiles) inherited.openFiles
  (kept, openFiles)

def execName (path : List UInt8) : List UInt8 :=
  ((path.reverse.takeWhile (· ≠ '/'.toNat.toUInt8)).reverse).take 15

def Launch.toHostFacts (launch : Launch) : KernelData.HostFacts where
  settings := .launch launch.toConfiguration
  kvm := .known launch.host.kvm
  nsmMinor := launch.host.nsmMinor
  bpfJitEnable := .known (launch.host.bpfJitEnable != 0)
  bpfJitHarden := .ofOption (BpfJitHardening.ofSetting? launch.host.bpfJitHarden)
  descriptorCeiling := launch.inherited.descriptorCeiling
  fileIdentitiesMapped := .known launch.inherited.fileIdentitiesMapped
  uidMap := launch.inherited.uidMap
  gidMap := launch.inherited.gidMap
  nestedPidNamespace := launch.inherited.nestedPidNamespace

def build (p : Machine.Platform) (executable : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (interpreter : Option Interpreter) : KernelState :=
  let built := image executable input launch choice interpreter
  let inherited := launch.inherited
  let closed := closeOnExec inherited
  let s : KernelData :=
    { current := some tid, backing := built.backing, fileSystem := inherited.fileSystem
      processor := launch.host.processor
      hostFacts := launch.toHostFacts
      openFiles := closed.2, ttys := inherited.ttys, pipes := inherited.pipes
      overflowIds := inherited.overflowIds, time := { timezone := launch.host.timezone } }
  let s := { s with
    processes := s.processes.insert tid.toProcessId
      { Process.afterExec launch.keptLimits inherited.ignoredSignals with
        externalParent := inherited.parentTgid.map .pid, childSubreaper := inherited.childSubreaper
        unkillableCleared := inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit }
    spaces := s.spaces.insert ⟨0⟩ built.space
    fileTables := s.fileTables.insert ⟨0⟩ closed.1
    fsContexts := s.fsContexts.insert ⟨0⟩ inherited.fsContext }
  let s := s.setTask tid
    { phase := .user, process := tid.toProcessId
      credentials := launch.credentials
      name := execName input.execfn
      blockedSignals := inherited.blockedSignals
      signalStack := { flags := inherited.signalStackFlags }
      signalFault := inherited.signalFault
      schedAttrs := inherited.schedAttrs
      noNewPrivs := inherited.noNewPrivs }
  let context := startThread p (entryPoint executable choice interpreter)
    (layout executable input launch choice).stackPointer
  context.installUser (Machine.initialState p s)

private def globalInitFailure (launch : Launch) (tid : Tid) : Failure → Failure
  | .killed reason =>
    match tid.toProcessId.requireNotGlobalInit launch.toHostFacts.nestedPidNamespace with
    | .error fact => .unsupported s!"{fact.reason}: {reason}"
    | .ok () => .killed reason
  | failure => failure

def load (p : Machine.Platform) (executable : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) : Except Failure KernelState :=
  if tid.val = 0 ∨ tid.val ≥ pidMaxLimit then
    .error (.unsupported "a TID of 0 or at or above Linux's PID_MAX_LIMIT (2^22)")
  else
    let l := layout executable input launch choice
    match l.launchFailure executable input launch with
    | some reason => .error (globalInitFailure launch tid reason)
    | none =>
      match openLaunchInterpreter executable launch with
      | .error reason => .error (globalInitFailure launch tid reason)
      | .ok interpreter =>
        match l.imageFailure executable launch choice interpreter with
        | some reason => .error (globalInitFailure launch tid reason)
        | none =>
          match mainTailFailure executable input launch with
          | some reason => .error reason
          | none => .ok (build p executable input launch choice tid interpreter)

def initEnvironment (bootOptions : List (List UInt8 × List UInt8)) : List (List UInt8) :=
  let defaults := [("HOME".toUTF8.toList, "/".toUTF8.toList), ("TERM".toUTF8.toList, "linux".toUTF8.toList)]
  let entries := bootOptions.foldl (init := defaults) fun entries (name, value) =>
    if entries.any (·.1 == name) then entries.map fun (n, v) => (n, if n == name then value else v)
    else entries ++ [(name, value)]
  entries.map fun (name, value) => name ++ '='.toNat.toUInt8 :: value

def initArgumentLimit : Nat := 32

def loadInit (p : Machine.Platform) (executable : Executable) (arguments : List (List UInt8))
    (environmentOptions : List (List UInt8 × List UInt8)) (configuration : Configuration)
    (boot : Inherited) (choice : Choice) : Except Failure KernelState :=
  let c := Credentials.initCred
  let inherited : Inherited := {
    descriptors := boot.descriptors, openFiles := boot.openFiles, ttys := boot.ttys
    fileSystem := boot.fileSystem, backing := boot.backing, fsContext := boot.fsContext
    limits := boot.limits, descriptorCeiling := boot.descriptorCeiling
    overflowIds := boot.overflowIds
    parentTgid := some 0, childSubreaper := .known false
    nestedPidNamespace := .known false, uidMap := .known IdMap.initial, gidMap := .known IdMap.initial
    supplementaryGroups := c.supplementaryGroups, capabilities := c.capabilities
    permittedCapabilities := some c.permittedCapabilities, ambientCapabilities := c.ambientCapabilities
    inheritableCapabilities := c.inheritableCapabilities, boundingCapabilities := c.boundingCapabilities
    noSetuidFixup := c.noSetuidFixup }
  let launch : Launch := {
    toConfiguration := configuration, uid := c.uid, euid := c.euid
    gid := c.gid, egid := c.egid, secure := false, rawio := c.capabilities.sysRawio, inherited }
  let path := "/init".toUTF8.toList
  if environmentOptions.any (fun (name, _) => name.isEmpty || name.contains '='.toNat.toUInt8 ||
      name.contains '.'.toNat.toUInt8) then
    .error (.unsupported "a boot option that the kernel does not put in init's environment")
  else if initArgumentLimit < arguments.length || initArgumentLimit < environmentOptions.length + 1 then
    .error (.unsupported "more arguments or environment options than the kernel passes to init")
  else
    load p executable { argv := path :: arguments, envp := initEnvironment environmentOptions, execfn := path }
      launch choice ProcessId.namespaceInit.leaderTid

end LinuxUser.Loader
