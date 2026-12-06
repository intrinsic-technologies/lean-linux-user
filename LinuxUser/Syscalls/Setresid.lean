import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Setresid

def uidNumber : BitVec 64 := 117
def gidNumber : BitVec 64 := 119

inductive Kind where
  | user | group
  deriving DecidableEq

private def requested (arg : BitVec 64) : Option UInt32 :=
  let id := arg.toNat.toUInt32
  if id == UInt32.ofNat (UInt32.size - 1) then none else some id

structure Arguments where
  real : Option UInt32
  effective : Option UInt32
  saved : Option UInt32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨requested raw.arg1, requested raw.arg2, requested raw.arg3⟩

def Arguments.sameRealEffective (a : Arguments) (real effective fs : UInt32) : Bool :=
  a.real.all (· == real) && a.effective.all (fun id => id == effective && id == fs)

def Arguments.unchanged (a : Arguments) (real effective fs : UInt32) (saved : Option UInt32) : Bool :=
  a.sameRealEffective real effective fs && a.saved.all (fun id => some id == saved)

def Arguments.install (a : Arguments) (kind : Kind) (c : Credentials)
    (limitFlag : ProcessLimitFlag := .possible) : Credentials :=
  match kind with
  | .user =>
    if a.unchanged c.uid c.euid c.fsuid (some c.suid) then c else
      let effective := a.effective.getD c.euid
      c.fixSetuid { c with uid := a.real.getD c.uid, euid := effective, fsuid := effective
                           suid := a.saved.getD c.suid
                           processLimitFlag :=
                             if a.real.any (· != c.uid) then limitFlag else c.processLimitFlag }
  | .group =>
    if a.unchanged c.gid c.egid c.fsgid c.sgid then c else
      let effective := a.effective.getD c.egid
      { c with gid := a.real.getD c.gid, egid := effective, fsgid := effective
               sgid := a.saved.orElse fun _ => c.sgid }

def limitFlag (kernel : KernelData) (uid : UserId) : ProcessLimitFlag :=
  if kernel.hostFacts.uidMap.toOption == some IdMap.initial && uid == 0 then .clear else .possible

def userAllocationFailure : String := "setresuid whose change of the real user ID fails with EAGAIN"

def execute (kind : Kind) (raw : RawArguments) : SysM (BitVec 64) := do
  let a := Arguments.decode raw
  let ids := [a.real, a.effective, a.saved].filterMap id
  if ids.isEmpty then return 0
  let old := (← getCurrentTask).credentials
  let kernel := (← get).kernel
  let facts := kernel.hostFacts
  let (real, effective, saved, fs, capable, mapping) := match kind with
    | .user => (old.uid, old.euid, some old.suid, old.fsuid, old.capabilities.setuid, facts.uidMap)
    | .group => (old.gid, old.egid, old.sgid, old.fsgid, old.capabilities.setgid, facts.gidMap)
  let ranges ← mapping.require .setresidMap
  if !ids.all ranges.containsId then return Errno.EINVAL.result
  if ranges != IdMap.initial then
    let overflow := kernel.overflowIds.toOption.map (fun pair => if kind == .user then pair.1 else pair.2)
    if overflow.all (fun id => id == real || id == effective || id == fs || some id == saved) then
      throw (.gap "setresuid or setresgid with a potentially unmapped current ID")
  if a.unchanged real effective fs saved then return 0
  if saved.isNone && a.sameRealEffective real effective fs then
    throw (.gap "setresgid with unknown saved GID")
  if ids.any (fun id => id != real && id != effective && some id != saved) && capable != some true then
    if saved.isNone || capable.isNone then throw (.gap "setresuid or setresgid with unknown saved ID or capability")
    return Errno.EPERM.result
  let process ← getProcess
  let caller ← getCurrent
  if !kernel.onlyThread caller (← getCurrentTask).process || process.exitedLeader.isSome then
    throw (.gap "setresuid or setresgid in a process with another thread")
  let user := a.real.getD old.uid
  let flag := limitFlag kernel user
  if kind == .user && user != old.uid then
    let queued := (← getCurrentTask).pendingSignals ++ process.sharedPending
    if queued.any fun info => info != Signal.Info.unqueued info.number then
      throw (.gap "setresuid that changes the real user ID with a queued signal")
    if flag != .clear && kernel.othersMayExceedProcessLimit caller process user then
      throw (.gap "setresuid to a user whose tasks in the state may exceed RLIMIT_NPROC")
    if (← peekError?) == some .EAGAIN then throw (.environment userAllocationFailure)
  if let some error ← readErrorAnswer? [.ENOMEM] then return error.result
  modifyCurrentTask fun task => { task with credentials := a.install kind old flag }
  return 0

end LinuxUser.Syscalls.Setresid
