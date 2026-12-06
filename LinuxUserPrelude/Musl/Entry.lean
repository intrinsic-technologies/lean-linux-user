import LinuxUserPrelude.Entry.Descriptors

namespace LinuxUserPrelude.Musl

open LinuxUser

def securityCheckRuns (launch : Loader.Launch) : Bool :=
  launch.uid != launch.euid || launch.gid != launch.egid || launch.secure

structure SkipsSecurityCheck (launch : Loader.Launch) : Prop where
  notSecure : launch.secure = false
  sameUser : launch.uid = launch.euid
  sameGroup : launch.gid = launch.egid

def NoPathDescriptors (launch : Loader.Launch) : Prop :=
  ∀ descriptor ∈ standardDescriptors, ∀ file, keptFile? launch descriptor = some file →
    file.status &&& Syscalls.Files.OpenFlags.O_PATH = 0

def StandardDescriptorsOpen (launch : Loader.Launch) : Prop :=
  ∀ descriptor ∈ standardDescriptors,
    (keptTty? launch descriptor).isSome ∨ KeptOn launch descriptor .external

structure ReadyForSecurityCheck (launch : Loader.Launch) : Prop where
  descriptorsOpen : StandardDescriptorsOpen launch
  noPathDescriptors : NoPathDescriptors launch
  fileLimitKnown : (launch.limit? LinuxUser.RLIMIT_NOFILE).isSome

def ReadyForStartup (launch : Loader.Launch) : Prop :=
  securityCheckRuns launch → ReadyForSecurityCheck launch

end LinuxUserPrelude.Musl
