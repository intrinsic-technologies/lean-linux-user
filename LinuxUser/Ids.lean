import LinuxUser.Recorded
namespace LinuxUser

abbrev OpenFileId := Nat

def pidMaxLimit : Nat := 2 ^ 22

structure Tid where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT Tid := ltOfOrd

structure ProcessId where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT ProcessId := ltOfOrd

def Tid.toProcessId (t : Tid) : ProcessId := ⟨t.val⟩

def ProcessId.leaderTid (pid : ProcessId) : Tid := ⟨pid.val⟩

def ProcessId.namespaceInit : ProcessId := ⟨1⟩

def ProcessId.requireNotGlobalInit (pid : ProcessId) (nested : Recorded Bool) :
    Except MissingFact Unit :=
  if pid == .namespaceInit then nested.requireHoldsExcept .exitInitNamespace else .ok ()

structure AddressSpaceId where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT AddressSpaceId := ltOfOrd

structure FileTableId where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT FileTableId := ltOfOrd

structure FsContextId where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT FsContextId := ltOfOrd

structure KvmVmId where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT KvmVmId := ltOfOrd

structure KvmVcpuId where
  val : Nat
  deriving DecidableEq, Ord, Hashable, Inhabited

instance : LT KvmVcpuId := ltOfOrd

end LinuxUser
