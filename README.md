# LinuxUser

`LinuxUser` is an executable Lean 4 model of a Linux process as a ring-3 x86-64-v1 program observes
it, for proving properties of user programs. It runs the generated Intel instruction semantics of
`X86` over logical memory, and gives executable specifications of the system calls it supports.
[`LinuxUserPrelude`](#linuxuserprelude) defines what a statement about a whole program is written
with.

[SCOPE.md](SCOPE.md) says when a theorem about the model is a statement about a real Linux run: the
assumptions about the run, among them
[the kernels it covers](SCOPE.md#kernel-version-and-omitted-outcomes), and the gaps the model
detects. Read it before relying on a theorem.

## Layout

```text
LinuxUser.lean        Umbrella import.
LinuxUser/
├── KernelState       The state: one CPU and `KernelData`, with `KernelData.valid`.
├── Step, Engine      Decisions, events and results; `Engine.step` and `Engine.trace`.
├── Attempt           One instruction attempt of the current task.
├── Returns           `Returns`, the run predicate for straight-line code.
├── Machine/          The x86 level: thread contexts, the platform, an x86-64-v1 profile.
├── Memory/           Address spaces, file mappings, kernel copies and stack growth.
├── Task, Process     Tasks and thread groups, with their credentials, scheduling and exit.
├── Recorded          Facts the state may not know, and the three it assumes (SCOPE §1.1).
├── Signal/           Actions, pending signals, frames and trap signals.
├── FileSystem/       Paths, metadata, permissions and filesystem types.
├── FileTable         Descriptor tables and open-file descriptions.
├── Tty, Pipe, Eventfd, Timerfd, Epoll, Poll, Socket/, Futex, Wait
│                     The objects calls act on, and what a blocked call waits for.
├── Driver/, Kvm/, NullDevice, Nsm
│                     Device drivers and their files.
├── Seccomp/, Rseq    Seccomp filters and restartable sequences.
├── Loader/           `Loader.load`.
├── Syscalls.lean     The catalog and dispatcher.
└── Syscalls/         One module per call, with the shared monad, answers and copies.
LinuxUserPrelude.lean Umbrella import.
LinuxUserPrelude/     Entry, Execution, Observable, Musl.
```

`LinuxUser` imports only `X86`, Lean's standard library and, in its loader, `Elf`. Its core holds
executable definitions and no program statements or proofs. `X86`, `Prelude` and `Elf` are the
libraries of [lean-x86](https://github.com/intrinsic-technologies/lean-x86).

## The model

- **State.** `KernelState` is one x86 CPU together with `KernelData`: the tasks, and tables of
  processes, address spaces, descriptor tables, open-file descriptions, files, ttys, pipes,
  sockets and driver state. Tasks name these by ID, and equal IDs mean sharing. Memory is logical:
  an address space maps virtual pages to backing pages with permissions, and holds no page tables
  or residency. A fact the state does not record is explicitly unknown (`Recorded`): a call that
  needs it is a gap or lets the reply choose its value, except for three facts SCOPE §1.1 assumes
  (unrecorded tty modes, pty masters and seals).
- **Decisions.** `Engine.step platform state decision` is a function. A `Decision` supplies only
  what the program cannot predict: which task runs (`schedule`), an instruction attempt's
  unspecified bits, timestamp, page-fault presence and failing stack growths (`run`), the answers a
  system call consumes (`reply`), the completion of a blocked call (`resume`), and what acts from
  outside the program (`trigger`, `network`, `externalPipeEnd`, `reapExternal`). `Engine.trace`
  follows a list of decisions.
- **Results.** A step gives `.next state events`, or one of three other results: `.reject` for a
  decision Linux could not make, `.gap` for a situation the model does not cover, and
  `.brokenInvariant` for a failed check of the model itself. A theorem quantifies over decisions
  and proves that no gap or broken invariant is reached.
- **Instructions.** An attempt (`Attempt.run`) runs the generated `X86.Machine.step` on the current
  task's memory: one instruction, or one iteration of a `REP` string. It ends as a completed
  instruction, a system call, a trap or a gap. The `Machine.Platform` supplies the processor;
  `Machine.Profile.platform` is a concrete x86-64-v1 one.
- **System calls.** `SYSCALL` records the entry, and a `reply` runs the task's seccomp filters,
  then the handler that `Syscalls.catalog` registers for the number. A handler computes every result
  the state decides and reads the rest from the reply, such as an address the kernel picks or an
  allocation failure. It rejects a reply Linux could not give. A call that waits leaves its task
  blocked for other tasks to run, until a `resume`.
- **Signals.** A trap or a sent signal follows the process's actions: the default action, or a
  handler entered on a Linux x86-64 signal frame and left by `rt_sigreturn`. A deliverable signal
  can end a blocked call.
- **Loader.** `Loader.load` gives the state `execve` gives an x86-64 ELF and its interpreter, for
  the launch's strings, limits, inherited descriptors and Linux's random choices.

## System calls

| Area | Calls |
|---|---|
| Files and descriptors | `read`, `write`, `readv`, `writev`, `pread64`, `pwrite64`, `lseek`, `open`, `openat`, `access`, `close`, `dup`, `dup2`, `dup3`, `fcntl`, `stat`, `fstat`, `lstat`, `newfstatat`, `readlink`, `getcwd`, `umask`, `fsync`, `fdatasync`, `fadvise64`, `ftruncate`, `fallocate`, `fchmod`, `fchown`, `utimensat`, `memfd_create`, `ioctl` |
| Memory | `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`, `msync`, `mincore`, `mlock`, `munlock`, `brk` |
| Processes and threads | `fork`, `clone`, `execve`, `exit`, `exit_group`, `wait4`, `getpid`, `gettid`, `getppid`, `set_tid_address`, `set_robust_list`, `rseq`, `futex`, `arch_prctl`, `prctl`, `seccomp`, `sched_setscheduler`, `sched_yield`, `sched_getaffinity` |
| Credentials and limits | `getuid`, `geteuid`, `getgid`, `getegid`, `setresuid`, `setresgid`, `prlimit64`, `getrlimit` |
| Signals | `rt_sigaction`, `rt_sigprocmask`, `rt_sigreturn`, `sigaltstack`, `kill`, `tkill`, `tgkill`, `pause`, `restart_syscall` |
| Time and system | `clock_gettime`, `gettimeofday`, `nanosleep`, `clock_nanosleep`, `getrandom`, `sysinfo` |
| Events | `eventfd`, `eventfd2`, `timerfd_create`, `timerfd_settime`, `pipe`, `pipe2`, `poll`, `epoll_create`, `epoll_create1`, `epoll_ctl`, `epoll_wait`, `epoll_pwait` |
| Sockets | `socket`, `connect`, `sendto`, `recvfrom`, `shutdown`, for AF_VSOCK stream clients |

Descriptors refer to regular files, directories and symbolic links on ext4 and tmpfs, ttys, pipes,
eventfds, timerfds, epoll instances, VSOCK sockets, and three devices: the null device, KVM and the
Nitro Secure Module. Most calls support only some forms. Each call's module under
[`Syscalls/`](LinuxUser/Syscalls) defines its rules, the replies it accepts and the forms it refuses.
Every other call is a gap, unless a seccomp filter of the task returns, traps or kills it first.

## LinuxUserPrelude

`LinuxUserPrelude` holds the definitions a statement about a whole program on `LinuxUser` is written
with. It imports `X86`, `Prelude`, `Elf` and `LinuxUser`; none of them imports it.

- [`Entry/`](LinuxUserPrelude/Entry), the process a program starts as: reading its ELF file, the
  states `execve` gives it (`Loaded` for every launch, `LoadedWith` for a fixed one), a usable start
  (`ValidEntry`), and what the inherited descriptors are open on.
- [`Execution/`](LinuxUserPrelude/Execution), the runs a statement covers: which decisions count
  as progress, following a sequence of decisions (`LinuxUserPrelude.run`), and conditions on runs:
  `NoGaps`, `TerminatesWithin` and `CorrectWithin` over every allowed finite list of decisions,
  `NoDeadend`, and fair scheduling (`FairRun`, `TerminatesOnFairRuns`).
- [`Observable/`](LinuxUserPrelude/Observable), what the outside world sees: the visible state
  through a descriptor table (`ObservableView`) and how it changed (`Printed`, `ExitedWith`,
  `FileSystemUnchanged`).
- [`Musl/Entry`](LinuxUserPrelude/Musl/Entry.lean), what a static program linked with musl
  1.2.6 needs from its launch (`ReadyForStartup`).

`import LinuxUserPrelude` gives these. Three roots are imported separately:
[`LinuxUserPrelude.Observable.Copy`](LinuxUserPrelude/Observable/Copy.lean) (copying standard
input to standard output),
[`LinuxUserPrelude.Observable.KvmGuestMemory`](LinuxUserPrelude/Observable/KvmGuestMemory.lean)
(the memory of KVM virtual machines) and [`LinuxUserPrelude.Musl`](LinuxUserPrelude/Musl.lean)
(musl's startup crash). Definitions are in the `LinuxUserPrelude` namespace; musl's
(`ReadyForStartup` among them) are in `LinuxUserPrelude.Musl`, and KVM guest memory's in
`LinuxUserPrelude.KvmGuestMemory`.

A statement about straight-line code inside a process needs none of this: `LinuxUser.Returns` says
that the current task, run alone, reaches an address in a state that meets a postcondition.

## Build and check

```sh
lake build LinuxUser LinuxUserPrelude
```

CI builds with `--iofail`, which fails on any warning or info message, and audits what the
libraries trust with `check_trust.lean`.
