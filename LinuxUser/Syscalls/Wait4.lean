import LinuxUser.ProcessExit
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Wait4

def number : BitVec 64 := 61

private def WNOHANG : BitVec 32 := 1
private def WCOREFLAG : Nat := 0x80

private def allowedOptions : BitVec 32 := 0xe000000b

inductive DumpChoice where
  | dumped
  | notDumped
  deriving DecidableEq

def DumpChoice.toAnswers : DumpChoice → List Answer
  | .dumped => [.flag true]
  | .notDumped => [.flag false]

def DumpChoice.read : SysM DumpChoice := do
  let .flag wrote ← readAnswer | throw (.input .invalid)
  return if wrote then .dumped else .notDumped

private def statusWord (coreDumped : Option Bool) : ExitStatus → SysM (BitVec 32)
  | .exited code => return BitVec.ofNat 32 (code <<< 8)
  | .killed sig false => return BitVec.ofNat 32 sig
  | .killed sig true => do
    let dumped ← match coreDumped with
      | some value => pure value
      | none => do pure ((← DumpChoice.read) == .dumped)
    return BitVec.ofNat 32 (if dumped then sig ||| WCOREFLAG else sig)

private def timeval (ns : BitVec 64) : List (BitVec 64) :=
  [BitVec.ofInt 64 (ns.toInt / nanosecondsPerSecond),
   BitVec.ofInt 64 (ns.toInt % nanosecondsPerSecond / nanosecondsPerMicrosecond)]

private def encodeUsage (u : ResourceUsage) : List UInt8 :=
  let rssKiB := u.maxRssPages * BitVec.ofNat 64 (BackingStore.pageSize / 1024)
  (timeval u.userNanoseconds ++ timeval u.systemNanoseconds ++ [rssKiB, 0, 0, 0, u.minorFaults, u.majorFaults,
      0, u.inBlocks, u.outBlocks, 0, 0, 0, u.voluntarySwitches, u.involuntarySwitches]).flatMap
    fun word => littleEndianBytes word.toNat 8

abbrev UsageChoice := ResourceUsage

def UsageChoice.toAnswers (usage : UsageChoice) : List Answer :=
  [usage.userNanoseconds, usage.systemNanoseconds, usage.maxRssPages, usage.minorFaults,
    usage.majorFaults, usage.inBlocks, usage.outBlocks, usage.voluntarySwitches,
    usage.involuntarySwitches].map fun counter => .value counter.toNat

def UsageChoice.read : SysM UsageChoice := do
  let counter : SysM (BitVec 64) := do
    let .value n ← readAnswer | throw (.input .invalid)
    if n ≥ 2^64 then throw (.input .invalid)
    return BitVec.ofNat 64 n
  return ⟨← counter, ← counter, ← counter, ← counter, ← counter, ← counter,
    ← counter, ← counter, ← counter⟩

private def doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    SysM Outcome := do
  let caller ← getCurrentTask
  let kernel := (← get).kernel
  let candidates := match target with
    | .any => kernel.processes.toList
    | .pid wanted => ((kernel.process? wanted.toProcessId).map fun p => (wanted.toProcessId, p)).toList
    | .stalePid => []
  let children := candidates.filter fun (_, child) => kernel.parentProcess? child == some caller.process
  match children.filterMap (fun (pid, child) => child.exitStatus.map fun status => (pid, child, status)) with
  | [] =>
    if children.isEmpty then return .returns Errno.ECHILD.result
    if nohang then return .returns 0
    block (.child target address usage)
  | first :: others =>
    let (pid, child, status) ← selectChild Prod.fst first others
    let own ← UsageChoice.read
    let observed := (kernel.time.observations.get? (.processCpu pid)).map TimeSpec.cpuNanoseconds
    let minimum := max child.cpuFloor (observed.getD 0)
    if own.userNanoseconds.toNat + own.systemNanoseconds.toNat < minimum then throw (.input .invalid)
    let total := child.reapedUsage.add own
    setKernel ((kernel.reapProcess pid).modifyProcess caller.process fun parent =>
      { parent with reapedUsage := parent.reapedUsage.add total })
    if address != 0 then
      let value ← statusWord child.coreDumped status
      if !(← writeUser32 address value) then return .returns Errno.EFAULT.result
    if usage != 0 then
      unless ← writeUserBytes usage (encodeUsage total) (checkFullRange := true) do
        return .returns Errno.EFAULT.result
    return .returns (BitVec.ofNat 64 pid.val)

def resume (target : WaitTarget) (address usage : BitVec 64) : SysM Outcome :=
  doWait target address usage false

def execute (raw : RawArguments) : SysM Outcome := do
  let pid := raw.arg1.setWidth 32
  let options := raw.arg3.setWidth 32
  if options &&& ~~~allowedOptions != 0 then return .returns Errno.EINVAL.result
  if pid == BitVec.intMin 32 then return .returns Errno.ESRCH.result
  if options &&& ~~~WNOHANG != 0 then throw (.gap "wait4 job-control or Linux-specific options")
  let target ← if pid.toInt == -1 then pure WaitTarget.any
    else if pid.toInt > 0 then pure (.pid ⟨pid.toNat⟩)
    else throw (.gap "wait4 process-group selection")
  doWait target raw.arg2 raw.arg4 (options == WNOHANG)

end LinuxUser.Syscalls.Wait4
