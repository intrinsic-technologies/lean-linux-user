# LinuxUser scope

`LinuxUser` is an executable model of a Linux process, used to prove properties of x86-64-v1 user
programs. This page says when a theorem about the model is also a statement about a real Linux run.
The [README](README.md) describes the model.

## Overview

A theorem quantifies over the model's **admitted runs**: every schedule, every instruction input
and every system-call reply the model accepts. It covers a real run through two parts:

1. **[Model assumptions](#model-assumptions)** (§1) are conditions on the real run: what the
   program does and what its environment does to it. They relate Linux to the model, so they
   cannot be stated in Lean. Under them, the real run follows one of the admitted runs.
2. **[Model gaps](#model-gaps)** (§2) are the situations the model detects and refuses, where
   `Engine.step` returns `.gap`. They are Lean conditions. A theorem that proves no gap is reached
   needs no assumption about them.

### What the model holds

| | In the model |
|---|---|
| Processor | The generated Intel SDM semantics of x86-64-v1 in 64-bit user mode. A `Machine.Platform` describes the processor and answers `CPUID`. The bits the architecture leaves unspecified and timestamps are inputs of a run: every value is admitted, except `FXSAVE`'s reserved bytes (§1.2). |
| Memory | Logical memory: each address space maps pages to backing pages, with their permissions, kinds, aliases and backing files, and holds the break and the stacks that grow down. It has no page tables or residency. |
| Threads | Tasks, each with its registers and signal state, interleaved on one logical processor. A switch happens between instruction attempts outside an interrupt shadow, once a call completes or blocks, and between exit, exec and clone-start stages; each attempt and each call transition is atomic. |
| Kernel | The rules of Linux 6.18 through 7.3 ([§1.6](#kernel-version-and-omitted-outcomes)) for the calls in `Syscalls.catalog`, over the state a program can observe through calls and memory: descriptor tables, open-file descriptions, the known files, ttys, pipes, sockets, signals, limits and credentials. Where a result depends on kernel internals, the reply chooses it. |
| Environment | Only the facts the state records about it: the read ends of a pipe that are held outside (`Pipe.externalReaders`) and a parent outside (`Process.externalParent`). Otherwise free memory, other processes, security modules, clocks, devices and peers act only through a run's decisions: a call's reply or resume, a timer's expiry, a network event, an outside process's action on a pipe or reap. |

**The environment** is everything outside the process that the program cannot see except through
the results of its calls. The word means nothing else here. An *environmental failure* is an errno
the environment causes, which the model admits as an ordinary result. An
[*environment gap*](#environment-gaps) is an outcome the environment causes that the model does not
cover. State the model does not know is marked unknown, never filled in silently: a call that
needs it is a gap or lets the reply choose its value, except for the three facts §1.1 assumes.

### The assumptions in brief

| § | The real run satisfies | Outside it, for example |
|---|---|---|
| [1.1](#starting-point) | The initial state describes the process, which was launched as the loader describes. | A state that omits a handler libc installed. |
| [1.2](#processor-and-platform) | The processor runs the generated semantics and is the one the platform describes. | A program that acts on `CPUID` answers the default platform gives as zeros; a signal handler on a host where Linux uses XSAVE. |
| [1.3](#one-processor) | The process runs on one logical processor, and no thread sees or disturbs another's partial instruction or call. | A multithreaded process on two processors. |
| [1.4](#nothing-else-acts-on-the-process) | Nothing outside the modeled processes acts on them, except as a decision admits. | A tracer, another process writing a mapped file, a signal from outside. |
| [1.5](#faults-where-linux-continues) | Linux continues after a fault only as the model does. | The host runs an instruction the platform does not report. |
| [1.6](#kernel-version-and-omitted-outcomes) | The kernel is a Linux from 6.18 through 7.3 with the options the calls need, nothing changes a call's result except as its reply or an environment gap admits, and the outcomes the model omits do not occur. | A security module denies a `read`; an ext4 journal failure in the middle of a truncation. |
| [1.7](#termination) | For claims that code finishes: the run keeps making progress. | `SIGKILL`; a blocking call that never completes. |

### The host in brief

These are the assumptions of §1 about the machine, its kernel and its settings, which can be
checked before a run. Each matters only to a run that does what the second column says. The rest of
§1 is about the program, its launch and what the environment does during the run.

| The host | Matters to | § |
|---|---|---|
| The processor runs the generated semantics, and the platform's `CPUID` answers are its own. | A run that executes `CPUID`, or an instruction whose meaning depends on a feature the platform does not report. | [1.2](#processor-and-platform), [1.5](#faults-where-linux-continues) |
| `FXSAVE` writes zeros in its reserved bytes and reports `MXCSR_MASK` as `0xffff`. | A run that executes `FXSAVE` or takes a signal handler. | [1.2](#processor-and-platform) |
| Linux does not use XSAVE: the processor lacks it, or the boot has `noxsave`. | A run that takes a signal handler. | [1.2](#processor-and-platform) |
| The processor has no protection keys. | A run that creates an execute-only mapping or uses protection keys. | [1.2](#processor-and-platform) |
| Paging has four levels. | A run that asks for a range ending above `2^47 - 4096`. | [1.2](#processor-and-platform) |
| The process is confined to one logical processor. | A process with more than one thread, or with an rseq area. | [1.3](#one-processor) |
| The kernel is a release of Linux 6.18 through 7.3. | Every call. | [1.6](#kernel-version-and-omitted-outcomes) |
| The kernel is built with the options that can remove a call of the run. | Each such call. | [1.6](#kernel-version-and-omitted-outcomes) |
| Linux 6.18, with `CONFIG_RSEQ=y` and `CONFIG_DEBUG_RSEQ=n`. | A run that registers an rseq area. | [1.4](#nothing-else-acts-on-the-process), [1.6](#kernel-version-and-omitted-outcomes) |
| `CONFIG_COMPAT_BRK` is off, or the task has `brk_randomized` set. | A run that requests a break between `end_data` and `start_brk`. | [1.6](#kernel-version-and-omitted-outcomes) |
| No XSAVE, `CPUID` faulting, user shadow stacks, x32 ABI or linear address masking. | `arch_prctl` with an option other than the FS and GS bases. | [1.6](#kernel-version-and-omitted-outcomes) |
| No security module but commoncap, BPF program, error injection, device-cgroup rule or fanotify permission listener changes a call's result, except as its reply or an environment gap admits. | Every call, and the launch. | [1.1](#starting-point), [1.6](#kernel-version-and-omitted-outcomes) |
| `stack_guard_gap` and `vm.mmap_min_addr` are the values the state records. | Stack growth. | [1.5](#faults-where-linux-continues) |
| Nothing changes `nr_open`, `vm.memfd_noexec`, `vm.overcommit_memory`, `vm.mmap_min_addr` or the timezone during the run. | The calls that read them. | [1.4](#nothing-else-acts-on-the-process) |
| `fs.pipe-max-size` and `fs.pipe-user-pages-soft` leave a new pipe its 16 buffers. | A run that creates a pipe. | [1.6](#kernel-version-and-omitted-outcomes) |
| The files the state knows are on a local filesystem: not a network or FUSE one, not `/proc` or `/sys`. One other than ext4, tmpfs or devtmpfs is a gap for most file calls. | The file calls and file mappings. | [1.4](#nothing-else-acts-on-the-process), [2](#model-gaps) |
| KVM runs on Intel VMX with EPT and unrestricted guest mode. | A run that opens the KVM device. | [1.6](#kernel-version-and-omitted-outcomes) |
| AF_VSOCK uses a guest's virtio device or the loopback transport. | A run that opens an AF_VSOCK socket. | [1.6](#kernel-version-and-omitted-outcomes) |
| The Nitro Secure Module device stays present and follows the virtio specification. | A run that opens it. | [1.6](#kernel-version-and-omitted-outcomes) |

The second column is for a run from a state however it was built. A launch through the loader asks
more, whatever the program then does: `Loader.hostFailure` refuses a host the loader does not
cover, such as a kernel built without `CONFIG_RSEQ` or with `CONFIG_COMPAT_BRK`, or one that maps
the vDSO.

## How a theorem transfers

```text
   Linux runs ∩ runs meeting the       ⊆   admitted model runs,
   model assumptions (§1)                  up to their first gap (§2)

   every admitted model run reaches no gap and satisfies P             (a Lean theorem)
   ⟹  every Linux run meeting the model assumptions satisfies P

   every admitted model run reaches no gap other than an environment
   gap, and satisfies P up to its first one                            (a Lean theorem)
   ⟹  every Linux run meeting the model assumptions satisfies P
       up to Linux's first such outcome
```

The inclusion is the **applicability claim**. It relates real runs to model runs, so it is not a
Lean statement or axiom, and a claim about Linux stays conditional on it.

- **Whole states must agree, not single results.** A Linux run agrees with an admitted run step by
  step over whole states at the model's level of detail: each thread's registers, the bytes the
  program can read, mappings with their permissions, kinds, aliases and whether they grow down,
  the break, descriptor tables and open-file descriptions, the known files, resource limits and
  credentials. Equal return values are not enough; a later step can depend on any of these.
- **A subset is enough.** The model may admit more than Linux does, such as an environmental
  failure Linux would not return in a given run. An extra run never makes a proved claim wrong,
  but it can make a true claim unprovable: a call that fails with an errno Linux never returns
  there can lead the program where no Linux run goes. This is why the model lists the errnos each
  call form admits (§1.6). [§3](#admitted-beyond-linux) lists where the model admits more.
- **Up to the first gap.** A gap is not a Linux behavior, and the model says nothing about what
  follows it. A theorem that rules out gaps covers the whole Linux run.
- **Environment gaps.** The second form above is for a program with a call that has an
  [environment gap](#environment-gaps), which no theorem proves unreachable. It is an
  assume-guarantee statement (Abadi and Lamport's `E −▷ M`, *Conjoining Specifications*, 1995):
  the conclusion holds for as long as Linux has produced no environment-gap outcome.
- **A theorem can restrict its runs further,** for example to schedules in which no other thread
  runs during a function. Those restrictions are part of its statement, not of the model's scope.

<a id="model-assumptions"></a>

## 1. Model assumptions

Each assumption is a condition a real run on Linux can meet, not an idealization.

<a id="starting-point"></a>

### 1.1 The starting point

- **The initial state describes the process.** A theorem starts from a `KernelState` (one CPU and
  its `KernelData`) at some point in a running process, after loading, libc startup and address
  randomization. That state agrees with the process at that point, at the level of detail above.
  Components the state marks unknown need not agree; a call that needs one is a gap or takes its
  value from the reply. Three unknown facts are assumed instead (`ScopeAssumption`):
  - **Seals the state does not record.** A file not known to be on ext4 whose seals are unknown
    (`FileSeals.unknown`) holds none: no `F_SEAL_WRITE`, `F_SEAL_FUTURE_WRITE`, `F_SEAL_GROW`,
    `F_SEAL_SHRINK` or `F_SEAL_EXEC`. Only a memfd created with sealing allowed can hold one. An
    ext4 file takes no seals.
  - **Tty modes the state does not record.** A tty whose modes are unknown (`Tty.termios`) reads
    with canonical modes in which only a newline ends a line (`Tty.Termios.assumed`), as Linux's
    default modes do (`tty_std_termios`). `TCGETS` and `TCSETS` on it are gaps.
  - **Pty masters the state does not record.** A tty whose node is unknown (`Tty.node`) is a pty
    master only when the state marks it as one (`Tty.ptyMaster`). `TCGETS`, `TCSETS` and `fstat` on
    it are gaps.
- **No `mlockall(MCL_FUTURE)` is in effect.** A mapping is locked only where the state says so
  (`AddressSpace.Region.locked`). Every run that starts at a launch meets this: `execve` and `fork`
  start with it clear, and `mlockall` is a gap.
- **Signal state agrees.** Actions, per-thread masks, pending signals and alternate stacks match
  Linux.
  - A signal missing from `Process.signalActions` has the default action; it is not unknown. The
    state lists every other action, including handlers that libc or a language runtime installed.
  - A thread the state shows in user execution or inside a system call has no pending signal work
    (`Task.signalPending`): the state is not taken where a signal reached a thread after it
    entered the kernel. A parked, starting or blocked thread may have deliverable signals.
  - Thread-directed signals are in `Task.pendingSignals` and process-directed ones in
    `Process.sharedPending`, with the thread Linux notified (`Task.sharedSignalWake`) and where it
    last selected a fallback recipient (`Process.signalTarget`).
- **The process was loaded as the loader describes.** A statement over `Loader.load` assumes what
  the loader does not check:
  - `execve` opened the file at the path it received (no `EACCES`, `noexec` mount or `ETXTBSY`;
    not `execveat` with an empty path), and the caller's user is not over `RLIMIT_NPROC`.
  - No security module refuses the launch or a mapping, or changes its limits.
  - The interpreter's file can be opened, read and mapped without an allocation or I/O failure,
    and no mapping outside the new process holds it open for writing.
  - Nothing outside the model changes the bytes the startup mappings show. A main executable whose
    file the launch's filesystem does not hold shows the bytes `Loader.Executable.mappedByte`
    gives past its end in its last page.
  - `Loader.Inherited` agrees with the caller, including its ignored signals, the alternate-stack
    flags of its last request, whether a forced signal cleared namespace init's `SIGNAL_UNKILLABLE`
    (`unkillableCleared`), and whether the process runs in a nested PID namespace
    (`nestedPidNamespace`).
  - A `killed` launch is only that; whether it also writes a core file is outside the loader.
  - `Loader.loadInit` is the kernel's exec of a static `/init` as PID 1 in the initial namespaces
    with Linux's `init_cred` and the environment `HOME=/`, `TERM=linux`. Its arguments and boot
    options record what the boot passed; the model does not derive them from a command line.
- **The bytes past a file's end in its last page.** The state's backing page holds them as the
  process's mappings would show them: zero unless a shared mapping wrote there. The pages past the
  end of a tmpfs file within the huge page that holds its last page hold no byte the process wrote
  before the run.

<a id="processor-and-platform"></a>

### 1.2 The processor and platform

- **The processor runs the generated semantics.** Each instruction the program executes behaves on
  the host as the generated Intel SDM semantics describe. The model admits any value for unspecified
  bits and for timestamps, so these need no assumption; `FXSAVE`'s reserved bytes, below, are the
  exception.
- **The program sees the processor the platform describes.** `Machine.Platform` answers `CPUID`;
  the default `Machine.Profile` reports x86-64-v1 and nothing newer. Either the platform's answers
  are the host's, or the program does not execute `CPUID` and runs no instruction whose meaning
  depends on a feature the platform does not report (`F3 0F BD` is `LZCNT` or `BSR`). The kernel
  runs on the same processor.
- **The default processor is no real processor.** `Machine.Profile.cpuidConfig` answers every leaf,
  with zeros for those it does not implement (caches, topology, power management, the brand
  string), and reports family 0 and no SSE3. No host answers as it does. A statement about a
  program that executes `CPUID` describes its run on the profile's processor, and transfers to a
  host only where the program's behavior does not depend on the answers that differ.
- **`FXSAVE` writes zeros in its reserved bytes.** The default platform fixes the bytes the
  architecture leaves to the processor (`Machine.Profile.fxsaveBindings`): zeros in the six reserved
  bytes after each x87 register and in the reserved bits beside the header's fields. Either the
  host's `FXSAVE` writes the same, or the program executes no `FXSAVE` and takes no signal handler,
  whose frame Linux writes with it. The image also holds `MXCSR_MASK`, which the default processor
  reports as `0xffff`. AMD Zen 4's `FXSAVE64` writes the zeros (the forms without `REX.W` were not
  compared byte for byte) but reports `0x2ffff`, and QEMU's TCG keeps the six bytes, so on both a
  run that executes `FXSAVE` or takes a handler is outside the scope. Intel processors have not been
  measured.
- **Signal frames use the legacy FXSR layout.** Linux writes it only when it does not use XSAVE:
  on a processor without it, as the platform reports, or when booted with `noxsave`. Elsewhere a
  run that takes a handler is outside the scope.
- **No protection keys.** The model has `CR4.PKE = 0`. The program creates no execute-only mapping
  and uses no protection keys, or the host does not support them.
- **Four-level address limit.** The user address limit is `TASK_SIZE = 2^47 - 4096`. Either the
  host uses four-level paging, or no range the program asks for ends above that limit.
- **`READ_IMPLIES_EXEC` is clear.** Neither the program nor its launcher sets it.

<a id="one-processor"></a>

### 1.3 One processor

The model interleaves threads on one logical processor. A switch happens between instruction
attempts (an instruction, or one iteration of a `REP` string) outside an interrupt shadow, once a
call completes or blocks, and between exit, exec and clone-start stages; each attempt and each call
transition is atomic. A blocked call lets other tasks run until its resume.

- **The process runs on one logical processor.** All its threads run on the same processor, for
  example under a one-processor CPU affinity. A process with one thread and no registered rseq
  area meets this anywhere. Multiprocessor runs of a multithreaded process are outside the scope.
  A process that registers an rseq area stays pinned to `Loader.Host.processor` from launch on.
- **No thread sees another's partial step.** On one processor Linux also switches threads while
  the kernel works for a thread. No other thread then reads or changes what that work touches:
  - memory an interrupted instruction that stores more than once is writing (`ENTER`, `FXSAVE`);
  - a buffer or file bytes another thread's call is reading or writing, and a file mapping while
    another thread's `ftruncate` or hole punch changes the file;
  - the range, and the address space's mappings, of a call that works through its range in parts:
    `madvise` (`DONTNEED`, `REMOVE`, `POPULATE_*`), `mincore`, `msync`, `munmap`, a shrinking
    `mremap` or `brk`, a moving `mremap` (`move_page_tables`) and its destination, and
    `MAP_POPULATE`'s population.
- **`mremap` yields at one point.** A reply can deschedule the caller before the call has checked
  anything (`Wait.mremap`); the whole call then runs at its resume, on the state then. Linux can
  also switch later, between its `RLIMIT_AS` check and the move's signal check. So at a resume the
  model accepts a signal's interruption of a move whatever the limit is now
  (`Mremap.Bounds.withUnknownLimits`), which admits more than Linux where the limit refused the
  growth all along.
- **Fork and exit are single observations.** A fork copies descriptors, address space and settings
  from one parent state. A thread's pending child-TID store, robust-list walk and clear-child-TID
  store and wake form one exit step. The child-side `CLONE_CHILD_SETTID` store is a separate
  startup step, before which the parent may run.
- **A thread takes its signals before another thread acts on them.** While a thread has a
  deliverable signal it has yet to take on its way back to user mode, no other thread sends it a
  signal, changes the action of a signal pending for it, or changes the memory its frame is written
  to. The model handles such signals in the transition that made them deliverable
  (`Engine.deliverSignals`); Linux can reschedule first.
- **Futex waits.** A wait checks and enqueues atomically. An internal retry removes, rechecks and
  re-enqueues its waiter in one transition; no other thread sends a signal or changes the word
  inside it.
- **Readiness scans and epoll.** During `poll`'s descriptor lookup, scan, delivery and timeout
  completion, an `epoll_ctl`, and entry to `epoll_wait` through its first ready-list check (with its
  timeout observation and descriptor lookup), other threads do not change the descriptor bindings,
  readiness or the instance's notification order consulted, or their changes have the effect of some
  order of whole model transitions. Epoll delivery samples readiness and copies the event in
  separate transitions, as Linux does.
- **No overlapping descriptor reservations.** While a creating call (`open`, `openat`, `eventfd`,
  `eventfd2`, epoll creation) holds a reserved descriptor it has yet to install, no other thread
  allocates a descriptor in the same table, by `dup` or `fcntl(F_DUPFD)` included.

<a id="nothing-else-acts-on-the-process"></a>

### 1.4 Nothing else acts on the process

At most one modeled task runs at a time. Processes the program creates may observe each other
through inherited mappings and open-file descriptions. Everything else reaches the process only as
a decision admits: a reply's answers, a resume's wake or a KVM guest's stores, a timer's expiry, a
network event, an outside parent's reap, and an outside pipe reader's action, which is an
environment gap.

- **Memory and registers.** No tracer or unmodeled process writes them (`ptrace`,
  `process_vm_writev`, `/proc/pid/mem`), shares a mapping that may become writable, or writes or
  resizes a file the process maps.
- **Files.** Nothing else changes the files, directories or metadata the state knows, or creates a
  name the state records absent (`DirectoryEntry.absent`) or missing from a complete directory.
  Known files are on a local filesystem, not a network or FUSE one, and are not kernel-generated
  (`/proc`, `/sys`). No file the run writes, truncates, punches or maps shared and writable is an
  active swap file.
- **Ttys.** Nothing else reads a tty the program reads. The tty is not hung up, uses the `N_TTY`
  line discipline and has no locked mode bits; a pty's master stays open. The program uses its
  controlling terminal from the foreground process group (`job_control`, `tty_check_change`), and
  does not observe a pty master's input, output, readiness, modes or packet-mode status. A tty stays
  connected while an epoll instance monitors it. Input arrives outside a run
  (`KernelData.receiveTtyInput`).
- **Children.** The launched program has no preexisting children and no tracer, and every child it
  can wait for comes from a modeled fork. An observed external parent PID stays accurate until a
  modeled reparenting. A zombie adopted outside the model keeps its PID until
  `Decision.reapExternal`. Stop and continue notifications (job control) are outside the model. A
  mapping the state marks `.other` that a child inherits is private image memory that no third
  party writes, and no mapping given in the state has unrecorded `VM_DONTCOPY` or `VM_WIPEONFORK`.
- **Credentials and namespaces.** All tasks are in one user namespace, whose `uid_map`, `gid_map`
  and overflow IDs no other process changes. Commoncap is the only security module that acts on
  `setresuid` and `setresgid`.
- **Limits and system settings.** No other process changes the process's resource limits, the
  `nr_open` ceiling, `vm.memfd_noexec`, `vm.overcommit_memory`, `vm.mmap_min_addr` or the system
  timezone.
- **Signals.** Signals arise only from modeled traps, `tkill`, `tgkill`, `kill`, child exits, writes
  to closed pipes, sends on broken VSOCK streams, a file-size limit (`SIGXFSZ`) and a seccomp filter
  (`SIGSYS`). A sender outside the modeled tasks (another process, a POSIX timer, the kernel) is
  outside the scope, except a `SIGURG` or `SIGWINCH` that arrives while its target thread does not
  block it and its action ignores it, so that it leaves no observable pending signal or
  interruption. So is `SIGXCPU`, in a starting state whose `RLIMIT_CPU` soft limit is finite or
  unknown; a launch with a finite one and `prlimit64` setting one are gaps. Delivery copies to
  mapped pages complete without a hidden allocation failure.
- **Seccomp.** The initial launch starts with no filter. `fork` and `execve` keep the filters the
  program installs.
- **Restartable sequences.** Linux 6.18 with `CONFIG_RSEQ=y` and `CONFIG_DEBUG_RSEQ=n`: a run that
  registers an area on a later release is outside the scope (§1.6). A registered area stays mapped
  and writable, no thread writes its kernel-owned ID fields or sets a nonzero `rseq_cs`, and its
  return-to-user refreshes meet no allocation failure. A kernel change to a registered area
  (`Rseq.areasKept`), a nonzero `rseq_cs` at a refresh and a refresh that cannot reach the area are
  gaps.
- **Kernel-updated data pages.** The program does not read the vDSO data pages.

Paging, swapping, page migration, huge-page collapse and page merging are below the model's memory
abstraction and need no assumption. A copy that faults on Linux for these reasons has a model
outcome: a system call's copy can return `EFAULT` even for mapped buffers, and the instruction
input selects the present bit of a denied write's page-fault error code where logical memory does
not determine it.

<a id="faults-where-linux-continues"></a>

### 1.5 Faults where Linux continues

**Stack growth.** A page fault below a stack grows it, and the instruction runs again within the
same attempt from the state the fault reported (`Memory/StackGrowth`). The model makes Linux 6.18's
checks (`mmap_min_addr`, `stack_guard_gap`, `RLIMIT_AS`, `RLIMIT_STACK`) on the state, and any
growth may still fail, as an allocation or overcommit refusal, or a check on what the state does not
show, does on Linux: an instruction's through `StepInputs.failingStackGrowth`, a copy's through its
reply's answer, a frame's through `StepInputs.failingFrameGrowths`. The kernel's own accesses grow a
stack the same way: a system call's copy (`Syscalls.checkUserAccessFor`) and a signal frame's writes
(`Signal.Frame.deliver`). A frame Linux cannot write is not a gap; it forces `SIGSEGV`. The model
admits more than Linux in one place: a reply that grows the stack and then fails the call before its
copy, or stops the copy short of the new pages, keeps the growth.

This relies on:

- **Each stack region lies within one Linux VMA.** `RLIMIT_STACK` limits that VMA's size. The
  loader installs one stack region, and calls that may split it keep the possible boundaries. A
  state built otherwise respects these boundaries, as it respects permissions.
- **`KernelData.mmapMinAddr` and `KernelData.stackGuardGap`, when known, are the running
  kernel's.**
- **No stack is locked.** `execve` removes memory locks, and locking a stack page is a gap.

**Unreported instructions.** The model delivers an unrepaired trap to its handler or fatal
default. Linux instead runs an instruction the host supports but the platform does not report,
which is `#UD` in the model. The run executes none. A theorem that rules out these traps
discharges this assumption; a program that catches one still depends on it.

<a id="kernel-version-and-omitted-outcomes"></a>

### 1.6 Kernel version and omitted outcomes

- **Kernel version.** The kernel is a release of Linux 6.18 through 7.3. The system-call rules were
  read at 6.18.57. Where releases in that range are known to answer differently, the model admits
  each answer or raises a gap, except for `rseq`, where it follows 6.18 alone:

  | Call | Releases differ | The model |
  |---|---|---|
  | `mremap` | From 7.1, any valid request fails with `ENOMEM` while fewer than 4 mappings are left under `vm.max_map_count`. 6.18 to 7.0 check that only for a request that names a new address. | Admits `ENOMEM` for every valid request (`Mremap.mapCountErrnos`). |
  | `clone` | From 7.1, more requests fail with `EINVAL`: a child other than the first in a PID namespace that has no init, a thread's exit signal above 64, and `CLONE_PARENT` in a process created with `CLONE_AUTOREAP`. | Admits `EINVAL` (`Clone.failureErrnos`). |
  | `execve` | 7.0 and later check `RLIMIT_NPROC` before they read the pathname. 6.18 and 6.19 read the pathname first. | Follows 6.18. The refusal is an environment gap in either order (`Execve.refusedForProcessLimit`). |
  | AF_VSOCK `connect` | From 7.0, `ENETUNREACH` for the vsock mode of the caller's network namespace. Before 7.3, a signal after the peer closed ends the call with `EINTR` and drops the connection; 7.3 returns 0. | An environment gap (`Vsock.unsentRequest`), and a gap for a `connect` with a signal pending. |
  | AF_VSOCK send space | 6.18 releases before 6.18.8 let the peer grant more than the socket's own buffer, 256 KiB. | An environment gap (`Network.unmodeledEvent`). |
  | `rseq` | From 7.0, registering an area longer than 32 bytes needs it aligned to 64 bytes, not 32. Registration also accepts a flag, and writes the area's `flags` and `slice_ctrl` fields. | Follows 6.18. A run that registers an area on a later release is outside the scope (§1.4). |
  | Launch | `AT_RSEQ_FEATURE_SIZE` and `AT_RSEQ_ALIGN` are both 32 in 6.18, and are 33 and 64 in 7.0. | Parameters of the launch (`Loader.Configuration`). |

  The range is what the rules are written for, not a claim that every release in it was read. The
  host's release answers the calls of the run as 6.18.57 does, except as this table says. A kernel
  before 6.18 or after 7.3 is outside the scope.
- **Kernel build.** The kernel is built with every call of the run that seccomp lets it dispatch,
  and the options those calls' arguments and files select, except where the model admits the reply
  and the state of a kernel without the option. `CONFIG_ADVISE_SYSCALLS`, `CONFIG_FUTEX`,
  `CONFIG_EPOLL`, `CONFIG_EVENTFD`, `CONFIG_TIMERFD`, `CONFIG_POSIX_TIMERS`, `CONFIG_SECCOMP`,
  `CONFIG_SECCOMP_FILTER` and `CONFIG_MEMFD_CREATE` can each remove a modeled call, and a memfd
  needs `CONFIG_SHMEM` and `CONFIG_TMPFS`.
- **Nothing intercepts a call.** No security module other than commoncap, no BPF program (LSM or
  scheduler), no error injection (`fail_function`, `bpf_override_return`, `CONFIG_FAIL_FUTEX`), no
  device-cgroup rule and no fanotify permission listener refuses a call of the run or changes its
  result, except where the call's reply admits that result with the same state effects, as
  `sched_getaffinity`'s admits a denial, or an environment gap covers the outcome (§2). This
  includes the file calls, signal sends (`security_task_kill`, including signal zero), `prctl` and
  the memory calls. No file capability on its target makes `fchown` do extended-attribute work. A
  seccomp filter the program installs is not this case: the model runs it.
- **A failed call returns only the errnos its form admits.** Where the reply decides a failure,
  the model accepts only errnos that Linux's own code returns for the call's form, and rejects a
  reply with another. A program may otherwise act on an errno as no Linux run lets it. The form
  depends only on the call's decoded arguments and the kind of object it names, except where the
  model's state decides a path: the model then computes the result or leaves the errno off. A call
  that validation or an earlier check settles ignores the reply's errno. Kernel state the
  model does not hold never takes an errno off a list; an assumption above can (no
  `mlockall(MCL_FUTURE)` removes `EAGAIN` from `mmap` and `mremap`). Each list is defined in the call's module:

  | Form | Admitted errnos |
  |---|---|
  | `mprotect` | `ENOMEM`, `EACCES`, `EINVAL`, `EPERM` (`Mprotect.failureErrnos`) |
  | `munmap` | `ENOMEM`, `EINVAL`, `EPERM`; none for a valid range with no mapped page (`Munmap.failureErrnos`, `Munmap.mayFailWith`) |
  | `prlimit64` | none for the caller's own limits; `EPERM` for another thread's; with a non-null `new`, `EFAULT` stays the input copy's fault (`Prlimit64.failureErrnos`) |
  | `sched_setscheduler` | `EPERM` for another thread when the caller lacks `CAP_SYS_NICE`; unless the request changes nothing, also `EPERM` for `SCHED_FIFO` and `SCHED_RR`, and `EBUSY` (`SchedSetscheduler.failureErrnos`) |
  | `mmap` of anonymous private memory | `ENOMEM`, `EINVAL`, `EPERM`, `EACCES`; only `ENOMEM` once a fixed replacement removed the old range (`Mmap.Form.failureErrnos?`, `Mmap.Form.failureErrnosAfterUnmap?`) |
  | `clone`, `fork` | `ENOMEM`, `EAGAIN`, `EINVAL`, and `EMFILE` without `CLONE_FILES` (`Clone.failureErrnos`); another ordinary errno is an environment gap (`Clone.unmodeledFailure`), not a rejection |
  | `mremap` | `ENOMEM` for every valid request; by form `EPERM`, `EINVAL`, `EFAULT`; never `EAGAIN` (`Mremap.failureErrnos`) |
  | other `mmap` forms, `madvise`, `mlock`, `munlock` | every errno: not listed yet (`Errno.notListedYet`); a regular tmpfs or devtmpfs file admits no restart code unless its fixed address encodes it (`Mmap.Source.waits`, `Mmap.Form.admitsRestart`) |

  The lists leave out `ENOSYS`, since every x86-64 kernel implements these calls, and the `EINTR`
  of a fatal signal, which the caller never sees. No list holds a restart code; a call that
  returns one in one step is a gap (§2).

For the supported forms below, Linux can produce an outcome the model does not list and cannot
detect. The run meets none of them.

- **Memory and stacks.**
  - The first write to a private file page succeeds in making it the process's copy, and a first
    touch through a file mapping meets no refusal (a tmpfs size limit or quota, a full disk under a
    shared mapping's hole (`page_mkwrite`), a refused overcommit charge on a mapping the initial
    state holds). Linux gives `SIGBUS` there.
  - A signal frame written when a call returns or a thread is scheduled, outside a trap's step,
    grows a stack wherever the state shows no refusal: those decisions carry no input to fail the
    growth. The run meets no allocation or overcommit failure there, and no refusal by a check the
    state cannot settle.
  - After a stack's growth failed under a call's copy, later copies of the same call to that stack
    in the same decision fault too, where Linux tries the growth again and may succeed. A call that
    blocks between two copies tries again at its resume, as Linux does.
  - `brk` refuses requests below the recorded `start_brk`. The run requests no break between
    `end_data` and `start_brk`, or the kernel uses that minimum (`CONFIG_COMPAT_BRK` off, or
    `brk_randomized` set).
  - `mremap`: a successful move unmaps the whole source, with no best-effort cleanup failure and no
    error that leaves a partial change. A mapping that starts below `vm.mmap_min_addr` grows in
    place only while the caller holds `CAP_SYS_RAWIO` (`security_mmap_addr` in `vma_expandable`).
  - `arch_prctl`: options other than the FS and GS bases answer as on a host without `XSAVE`
    enabled, `CPUID` faulting, user shadow stacks, the x32 ABI or linear address masking.
- **Files.**
  - Writeback of cached file data always succeeds, in the background or for a synchronous write
    (`mapping_set_error`, `ext4_finish_bio`, `generic_write_sync`). The model's file contents are
    the page cache.
  - An ext4 operation does not fail part way in a state the model cannot express: a `write` leaves
    nothing past the count it returns, or at all where it returns an errno (`ext4_da_do_write_end`);
    `ftruncate` does not fail between the size change and the page cache's; a hole punch
    (`fallocate`, `MADV_REMOVE`) does not fail after it truncated the page cache.
  - Bytes a shared mapping writes past the file's size in its last page stay, as on tmpfs. The file
    is on tmpfs, or the run writes none: a disk filesystem zeroes them at writeback
    (`ext4_bio_write_folio`).
  - No NFS server delegation (`nfs4_set_delegation`) fails an `open` with `EAGAIN`, or the
    `try_break_deleg` of `ftruncate`, `fchmod`, `fchown` or `utimensat`.
  - `fcntl(F_ADD_SEALS)` with `F_SEAL_WRITE` fails with `EBUSY` only for a shared mapping that may
    become writable: the run pins no page of the file (`memfd_wait_for_pins`: direct I/O,
    `vmsplice`, a driver).
  - No tty the run writes to has `TTY_NO_WRITE_SPLIT` (a `cdc-acm` device, the `n_hdlc`
    discipline).
- **Waits and events.**
  - `futex`: each waiter on a page of a disk file keeps that file mapped or open while it waits,
    so that the inode that keys it is not evicted. tmpfs files need nothing.
  - Eventfd counters change only by modeled reads and writes and the modeled KVM IRQFD and
    ioeventfd, not by other kernel producers. Sleep slack changes only by `clone` and
    scheduling-policy changes, not by `prctl` or procfs.
  - A timeout, a sleep's expiry and a timerfd's (`Decision.trigger`) bound only their own clock
    and may come arbitrarily late, so completion of a wait needs a fairness assumption (§1.7).
- **Pipes.**
  - A pipe the process creates gets the default 16 buffers: neither `fs.pipe-max-size` nor
    `fs.pipe-user-pages-soft` reduces it (`alloc_pipe_info`). Nothing splices into a pipe or resizes
    it.
  - A pipe in a starting state is an ordinary anonymous pipe: 16 buffers, no watch queue, no
    packet buffer, each buffer mergeable with a page nothing else holds. Every modeled description
    of it names it (`OpenTarget.pipe`), it has fewer than `2^32` open descriptions
    (`Pipe.openDescriptionLimit`), and its count of writer opens has not wrapped.
  - A process outside the model holds a description of a pipe in two ways only: read ends the
    state declares (`Pipe.externalReaders`), and a copy of a description the model keeps across
    `execve`, which it only closes, and closes before the model releases that description, unless
    that release is at the exit of the last modeled task. It holds no other description of a pipe,
    so no write end of its own, and gains none later. No modeled descriptor names and no modeled
    epoll watches its read ends, no epoll outside the model watches a tracked pipe, and it is
    passive until `Decision.externalPipeEnd`, an environment gap.
- **AF_VSOCK.** The run is the client of stream connections over a guest's virtio device or the
  loopback transport; VMCI, Hyper-V and vhost are outside the model. The network acts through
  `Decision.network`, with no bound on when. The model admits received bytes while they fit in 256
  KiB, more than Linux's per-packet accounting does. Outputs record what the calls ask of the
  transport, not what reached the peer, and are unordered across the sockets of one step.
- **Process lifecycle.** A failure of `execve` past its point of no return kills the process with
  `SIGSEGV` while it keeps its old address space and descriptors until its exit. No other task
  observes that Linux may already have replaced them.
- **Devices.**
  - KVM: the host runs KVM on Intel VMX with EPT and unrestricted guest mode.
  - Nitro Secure Module: the device stays present, follows the virtio specification and supplies
    the response bytes, of which nothing is claimed. A request is one step: no other thread writes
    its buffers or observes its response being written while it sleeps, or passes an unreadable
    control structure during another's exchange.

This list records the omissions known so far. A supported call with no entry has not been audited
to cover every Linux outcome.

<a id="termination"></a>

### 1.7 Termination

Everything above concerns what a run does, not whether it finishes. A real run that is killed
(`SIGKILL`, the out-of-memory killer) or never scheduled agrees with the model up to that point, so
claims about the states it reaches still hold. A claim that the code returns also needs the run to
keep making progress: no external kill, and each blocking call eventually completing. The model
admits runs in which a timer never expires or a blocked reader is never resumed, so progress proofs
state a fairness assumption over the run.

<a id="model-gaps"></a>

## 2. Model gaps

A model gap is a situation the model detects and refuses to continue: `Engine.step` returns
`.gap reason`.

| Reason | Raised when |
|---|---|
| `Gap.syscall n` | Syscall `n` is not in `Syscalls.catalog`, or its handler refuses the call's form at its reply (`Stop.unsupported`); outside a reply that refusal is `Gap.unsupportedForm`, a `Gap.feature`. |
| `Gap.feature what` | A processor or kernel feature the model does not cover: a refused instruction form, a trap with no modeled signal, or a handler that lacks state it needs (`Stop.gap what`). |
| `Gap.step what` | The generated instruction step fails, including a platform binding or address translation that refuses (`externalFailure`), does not finish, or gives a result an attempt does not classify. |
| `Gap.environment what` | The reply reports an outcome Linux can produce that the model does not cover (`Stop.environment what`). |

Gaps are Lean conditions, so a theorem can prove that none is reachable; one that does not is
conditional on the run avoiding them. Three other outcomes are not gaps:

- A **rejected decision** (`.reject`) cannot happen, such as answers that are not Linux's. No run
  includes it.
- A **Linux errno** is an ordinary result.
- A **[broken invariant](#broken-invariants)** (`.brokenInvariant`) says the model itself is wrong.

Each call's own gaps are the forms and states its handler refuses (`Stop.unsupported`,
`Stop.gap`), in its module under [`Syscalls/`](LinuxUser/Syscalls). The rest of this section lists the gaps
that are not one call's, and groups some calls' gaps by subject.

<a id="environment-gaps"></a>

### Environment gaps

Gaps other than these depend on what the program does or on the state it runs in, so a proof about
the program can rule them out. The environment alone selects an environment gap: at a call, network
event or pipe event that has one, some reply or event reaches it whatever the program did. A theorem
can prove that no other gap is reachable (`Gap.isEnvironment` tells them apart); its claim then
covers a Linux run until Linux first produces one of these outcomes.

| Gap | Outcome |
|---|---|
| `Syscalls.Memory.Mremap.unsignalledInterruption` | `mremap`'s move returns `ERESTARTSYS` while no signal is pending for the caller, as the freezer or `TIF_NOTIFY_SIGNAL` task work makes it. |
| `Syscalls.Setresid.userAllocationFailure` | `setresuid` changing the real user ID fails with `EAGAIN`. |
| `Syscalls.Execve.refusedForProcessLimit` | `execve` is refused with `EAGAIN` after a change of the real user ID. |
| `Syscalls.Clone.unmodeledFailure` | `clone` or `fork` fails with an errno outside `Clone.failureErrnos`, as an inherited perf event, a security module or a `sched_ext` scheduler can make it. |
| `Syscalls.Clone.unmodeledRestart` | `clone` or `fork` returns a restart code while no other task exists and no unblocked signal is queued. |
| `Syscalls.Socket.Create.unmodeledFileFailure` | `socket` fails to allocate its file (`ENOMEM`, `ENFILE`) after it reserved a descriptor. |
| `Syscalls.Socket.Vsock.unsentRequest` | `connect` fails with `ENETUNREACH` or `EADDRNOTAVAIL`, or with `ENODEV` while another socket has a connection or waits for one. |
| `Syscalls.Socket.Vsock.environmentFaultedReceive` | A receive's copy faults after its first byte on a writable buffer. |
| `Syscalls.Socket.Network.unmodeledEvent` | The device resets or goes away, a connection request gets no answer within two seconds, the peer breaks the protocol, Linux runs out of memory for the receive queue, or the peer grants more than 256 KiB of send space. |
| `Syscalls.Pipe.unmodeledExternalEvent` | A process outside the model acts on a pipe read end it holds (`Decision.externalPipeEnd`). |
| `Kvm.CreateVm.unsignalledInterruption` | `KVM_CREATE_VM` returns `EINTR` while the caller has no deliverable signal. |
| `Kvm.Run.unsignalledInterruption` | `KVM_RUN` returns `EINTR` with `KVM_EXIT_INTR` while the caller has no deliverable signal. |
| `Kvm.Run.unmodeledFailure` | `KVM_RUN` on a runnable vCPU fails with an errno other than `EFAULT`, `ENOMEM`, `ENOSPC` or `EINTR`, such as `EIO` for a VM that a KVM bug marked dead. |
| `Kvm.Run.unmodeledRecoveryTaskFailure` | A VM's first `KVM_RUN` fails to create the NX huge-page recovery task with an errno other than `ENOMEM`, `EAGAIN` or `EINVAL`. |

### Gaps not specific to a syscall

- **Instructions** (`Attempt.run`): the refused forms (`Machine.refusal`), which are `SGDT`, `LSL`,
  `RDTSCP` and `RDPID`, whose values Linux ties to the running processor or randomizes, and the
  non-temporal and direct stores; compatibility mode; a pending debug trap; an access outside
  `[0, 2^47)`; the processor's own supervisor accesses, such as a segment load or far transfer
  that reads a descriptor table, and shadow-stack accesses; `INT n` other than `INT3`, and `INT1`;
  and a generated step that does not finish.
- **Platform bindings:** an instruction that needs a binding the platform does not supply. The
  default `Machine.Profile` supplies none for the approximate reciprocals (`RCPPS`, `RSQRTPS`), the
  x87 transcendental instructions and incomplete partial-remainder steps, `CMPS`, and an `FXSAVE`
  whose operand is misaligned or noncanonical. A platform whose `CPUID` query fails is a gap too.
- **Unregistered syscalls:** every number outside `Syscalls.catalog`.
- **Unknown state:** any call that needs state the initial state leaves unknown, such as directory
  entries, file contents or metadata, a resource limit, the `nr_open` ceiling,
  `vm.overcommit_memory` for a file mapping, or the host's KVM configuration.
- **A call that returns a restart code in one step** (`Engine.restartCodeGap`): `ERESTARTSYS`,
  `ERESTARTNOINTR`, `ERESTARTNOHAND` or `ERESTART_RESTARTBLOCK` (`Errno.restartCode?`), from a
  reply's errno for a form with no errno list, from an `mmap` at a fixed address that encodes one,
  or from a seccomp filter. `clone` or `fork` with no other task and no unblocked signal gives
  `Syscalls.Clone.unmodeledRestart` instead. Linux's exit to user mode reads such a value as an
  interrupted call when a signal became pending during the call, which one step of the model cannot
  show. A blocked call that a signal ends is not this gap: its resume gives the code to signal
  delivery, as does the resume of an `mremap` its reply descheduled.
- **Pages past the end that Linux may have mapped** (`KernelData.pastEndMayBeMapped`): with huge
  pages enabled for tmpfs, the pages past the end of a tmpfs file within the 2 MiB huge page that
  holds its last page can be mapped, and an access there can complete. The model takes every file
  not known to be on ext4 as tmpfs. An instruction's access, a system call's copy, a signal frame's
  write or a populate advice that would stop at such a page is a gap. An ext4 file, an empty file
  and a page beyond that huge page keep their `SIGBUS` and `EFAULT`.
- **Signals:** a stop signal's default action; a vector with no signal in `Signal.trapSignal`;
  debug-trap metadata the model does not supply to an installed handler; an
  invalid `rt_sigreturn` frame, nonstandard segment restoration, XSAVE and CET state; a platform
  without `FXSAVE` bindings at a handler's entry; a finite `RLIMIT_CPU` soft limit (`cpuLimitGap`);
  and `SIGKILL` to a namespace init that a forced signal made killable.
- **Process exit:** KVM destruction at exit, a PI robust-futex entry, and shutdown of a PID
  namespace with a live process or a zombie owned by another reaper.
- **Locked memory** (`AddressSpace.Region.locked`): `mlock` reaching a file mapping, a stack or
  another backend, or by a caller without `CAP_IPC_LOCK` whose `RLIMIT_MEMLOCK` is unknown;
  `mlock2`, `mlockall`, `munlockall` and `MAP_LOCKED`; and `madvise` (`DONTNEED`, `FREE`, `REMOVE`)
  or a growing `mremap` over a locked page.
- **Stacks** (`Memory/StackGrowth`): `mremap` on a stack's pages, except a growth Linux refuses;
  `MAP_GROWSDOWN` on a file; a stack growth under a copy that the call's own effects moved; and a
  copy outside `Syscalls.growingStacks` that would grow a stack, which no catalog handler makes.
- **Files and mounts:** name lookup and the stat calls on a filesystem other than ext4, tmpfs or
  devtmpfs, or one the state does not record; the calls its own code decides (`fsync`, `fdatasync`,
  seals, `ftruncate`, `fallocate`, `MADV_REMOVE`) on one other than ext4 or tmpfs; an inode whose
  encryption, verity or DAX facts are unknown or set; and, where it may be hugetlbfs
  (`FileSystem.mayBeOnHugetlbfs`), an `mmap` of a regular file that replaces a fixed range or whose
  reply selects an address; a path that crosses a mount point, except down into a recorded devtmpfs
  mount (`FileMetadata.entersMount`); `PROT_EXEC` of a file on a `noexec` mount; a regular-file
  transfer through `O_DIRECT` except on tmpfs (`Files.gapOnDirectTransfer`); and a write to an
  immutable file on a filesystem that is neither ext4 nor tmpfs.
- **Devices** (`Driver.registered?`): a device node other than the null device (1:3), KVM (10:232)
  and the Nitro Secure Module at its recorded minor; a driver operation the model does not specify;
  a KVM request outside the profile [`Kvm/Ioctl.lean`](LinuxUser/Kvm/Ioctl.lean) handles; and an inherited
  file of a driver that keeps state, such as a KVM file (`Loader.supportsInheritedTarget`).
- **Sockets:** families other than AF_VSOCK, datagram and seqpacket sockets, every socket call but
  `socket`, `connect`, `sendto`, `recvfrom` and `shutdown`, and an inherited socket.
- **Pipes with an outside read end:** a launch whose such pipe is invalid or at the open-description
  limit (`Pipe.openDescriptionLimit`), or whose inherited files hold a read end or packet-mode end
  of it (`Loader.externalPipeFailure`), and a packet-mode write that would queue a new buffer. The
  state cannot declare a write end held outside. The loader also refuses a pipe end, not
  `O_PATH`, in `Inherited.openFiles` that no inherited descriptor holds. The loader refuses such
  launches, and inherited sockets and KVM files, as a load failure; at `execve` its refusal is a
  gap.
- **Epoll:** nested epoll, polling an epoll descriptor, targets outside the model, `EPOLLOUT` or
  `EPOLLWRNORM` on a tty, `EPOLLEXCLUSIVE` on an add that Linux accepts, `EPOLLWAKEUP`, a nonnull
  `epoll_pwait` mask, and a call on an instance while another task's delivery scan is in progress.

<a id="broken-invariants"></a>

### Broken invariants

A broken invariant is a failed check of something the model maintains itself: a clause of
`KernelData.valid`, the phase in which the engine runs a call's body, what the step of a resumed
call may return, or the bound of one computation. A body stops with `Stop.invariant what`, and
`Engine.step` returns `.brokenInvariant what`.

It is not a Linux situation at all, but a sign that the model is wrong. It is therefore not a gap,
and not a rejection either: a rejection would drop the run from every theorem, so a model bug would
make the theorem hold without saying anything about that run.

A theorem that requires every step to give `.next`, as `Returns` does, or that uses `NoGaps`,
`TerminatesWithin` or `CorrectWithin`, shows that none occurs on its runs. It shows that no allowed
decision reaches a failing check, not that every state on the run is valid. No proof yet shows it
for all programs at once, which would need the steps to keep `KernelData.valid`, together with
what they maintain beyond it such as a body's phase, and never give `.brokenInvariant` from a state
that satisfies it.

<a id="admitted-beyond-linux"></a>

## 3. Where the model admits more than Linux

An admitted run that no real run follows never makes a proved claim wrong. It can leave a true
claim without a proof. A theorem that needs such a run excluded states that as an assumption on
the replies, which is part of its statement.

Three kinds are by design. Each admitted step is one some kernel and host in the scope could
take, though not the host at hand:

- **Across releases.** A reply may be what any kernel from 6.18 through 7.3 returns (§1.6).
- **Across environments.** Where a result depends on what the state does not hold, such as free
  memory or a device, the model admits every result some environment gives. Kernel state the model
  lacks never takes an errno off a call's list (§1.6).
- **Across processors.** The bits the architecture leaves unspecified, and timestamps, take every
  value (§1.2).

Each reply chooses on its own, so an admitted run can combine choices that no one host makes: two
`access` calls for writing on the same read-only file can fail with `EROFS` and then `EACCES`,
where a host gives the same errno both times.

Elsewhere the model admits a run that no kernel in the scope produces. The places known so far:

- **Errnos not listed yet.** `mmap` of anything but anonymous private memory, `madvise`, `mlock` and
  `munlock` admit every errno as a failure (`Errno.notListedYet`, §1.6).
- **A resumed `mremap`.** After its reply descheduled it, the call accepts a signal's interruption
  of a move whatever `RLIMIT_AS` is then, also where the limit refused the growth all along
  (`Mremap.Bounds.withUnknownLimits`, §1.3).
- **A kept stack growth.** A reply that grows the stack and then fails the call before its copy, or
  stops the copy short of the new pages, keeps a growth Linux would not have made
  (`Syscalls.growingStacks`, §1.5).
- **Futex wake order.** A wake or requeue takes any of the eligible waiters, in any order
  (`Futex.WaiterChoice`). Linux takes them in queue order.
- **AF_VSOCK receive space.** Received bytes are admitted while they fit in 256 KiB, more than
  Linux's per-packet accounting allows (§1.6).
- **The KVM APIC-access page.** A `KVM_RUN` may complete by removing it
  (`Kvm.Run.ApicAccessChoice`), which is more than the VMX host that §1.6 assumes does.
