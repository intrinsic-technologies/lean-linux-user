namespace LinuxUser

structure Recorded (α : Type) where
  private ofOption' ::
  private value : Option α
  deriving DecidableEq, BEq

namespace Recorded

variable {α : Type}

def known (value : α) : Recorded α := ⟨some value⟩

def unknown : Recorded α := ⟨none⟩

def ofOption (value : Option α) : Recorded α := ⟨value⟩

instance : Inhabited (Recorded α) := ⟨unknown⟩

end Recorded

inductive MissingFact where
  | kvmRequestHostConfig
  | openKvmDevice
  | cpuidVendor
  | fileIdentities (call : String)
  | madviseRemoveIdentities
  | exitInitNamespace
  | killInitNamespace
  | memfdNoexec
  | mmapShmemOvercommit
  | execveConfiguration
  | prlimit64NofileCeiling
  | execveStackLimit
  | execveFileCapabilities
  | resourceLimit (call : String) (resource : Nat)
  | setresidMap
  | fcntlNofile
  | openNofile
  | getrlimitLimitPair
  | mlockLimit
  | lseekMaxBytes
  | fcntlSeals
  | tcgetsModes
  | tcgetsNode
  | tcsetsModes
  | fstatTtyNode
  | fstatPipeNode
  deriving DecidableEq

def MissingFact.reason : MissingFact → String
  | .kvmRequestHostConfig => "a KVM request that needs the unknown host KVM configuration"
  | .openKvmDevice =>
    "open of the KVM device on a host whose KVM configuration the state does not record"
  | .cpuidVendor => "KVM_GET_SUPPORTED_CPUID's leaf 0 with the processor's vendor unknown"
  | .fileIdentities call => s!"{call} filesystem identity mappings are unknown"
  | .madviseRemoveIdentities =>
    "MADV_REMOVE filesystem or identity mappings are unsupported or unknown"
  | .exitInitNamespace => "exiting PID 1 without a known nested PID namespace"
  | .killInitNamespace => "SIGKILL to a namespace init that a forced signal made killable"
  | .memfdNoexec => "memfd_create needs the unknown vm.memfd_noexec setting"
  | .mmapShmemOvercommit =>
    "mmap of a file that may be shmem needs vm.overcommit_memory, which the state does not record"
  | .execveConfiguration => "execve loader configuration is unknown"
  | .prlimit64NofileCeiling => "an unknown `nr_open` ceiling when changing `RLIMIT_NOFILE`"
  | .execveStackLimit => "execve RLIMIT_STACK is unknown"
  | .execveFileCapabilities => "execve with file capabilities"
  | .resourceLimit call resource => s!"{call} requires resource limit {resource}"
  | .setresidMap => "setresuid or setresgid without the caller's ID map"
  | .fcntlNofile => "fcntl requires the NOFILE limit"
  | .openNofile => "an unknown `RLIMIT_NOFILE`"
  | .getrlimitLimitPair => "an unknown limit pair"
  | .mlockLimit => "mlock with an unknown RLIMIT_MEMLOCK"
  | .lseekMaxBytes => "the file's maximum offset is unknown"
  | .fcntlSeals => "fcntl seal command on a file whose seals are not recorded"
  | .tcgetsModes => "TCGETS on a tty whose modes the state does not record"
  | .tcgetsNode => "TCGETS on a pty master or a tty whose node is not recorded"
  | .tcsetsModes => "TCSETS on a tty whose modes the state does not record"
  | .fstatTtyNode => "stat of a tty whose node the state does not record"
  | .fstatPipeNode => "stat of a pipe whose node the state does not record"

inductive ScopeAssumption where
  | unrecordedSeals
  | unrecordedTtyModes
  | unrecordedPtyMasters
  deriving DecidableEq

namespace Recorded

variable {α : Type}

def requireExcept (recorded : Recorded α) (fact : MissingFact) : Except MissingFact α :=
  match recorded.value with
  | some value => .ok value
  | none => .error fact

def requireThatExcept (recorded : Recorded α) (covered : α → Bool) (fact : MissingFact) :
    Except MissingFact α :=
  match recorded.requireExcept fact with
  | .ok value => if covered value then .ok value else .error fact
  | .error fact => .error fact

def requireHoldsExcept (recorded : Recorded Bool) (fact : MissingFact) : Except MissingFact Unit :=
  (recorded.requireThatExcept id fact).map fun _ => ()

def toOption (recorded : Recorded α) : Option α := recorded.value

def map {β : Type} (f : α → β) (recorded : Recorded α) : Recorded β := ⟨recorded.value.map f⟩

def assume (recorded : Recorded α) (_assumption : ScopeAssumption) (default : α) : α :=
  recorded.value.getD default

end Recorded

end LinuxUser
