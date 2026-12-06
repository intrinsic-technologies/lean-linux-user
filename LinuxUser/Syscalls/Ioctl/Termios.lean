import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Ioctl.Termios

open Tty.Termios in
def encode (termios : Tty.Termios) : List UInt8 :=
  [termios.inputFlags, termios.outputFlags, termios.controlFlags, termios.localFlags].flatMap
    (fun flags => littleEndianBytes flags.toNat flagBytes) ++
  termios.line :: termios.controlCharacters

open Tty.Termios in
def decode (bytes : List UInt8) : Tty.Termios :=
  let flags (index : Nat) := BitVec.ofNat 32 (littleEndianAt bytes (flagBytes * index) flagBytes)
  { inputFlags := flags 0, outputFlags := flags 1, controlFlags := flags 2, localFlags := flags 3
    line := bytes.getD (flagWords * flagBytes) 0
    controlCharacters := (bytes.drop (flagWords * flagBytes + 1)).take NCCS }

def tcgets (id : TtyId) (argument : BitVec 64) : SysM (BitVec 64) := do
  let some tty := (← get).kernel.tty? id | throw (.gap "ioctl tty target is absent")
  let termios ← tty.termios.require .tcgetsModes
  match tty.role with
  | .ordinary => discard <| tty.node.require .tcgetsNode
  | .master => throw MissingFact.tcgetsNode.stop
  return if ← writeUserBytes argument (encode termios) (checkFullRange := true) then 0
    else Errno.EFAULT.result

def tcsets (id : TtyId) (argument : BitVec 64) : SysM (BitVec 64) := do
  let some tty := (← get).kernel.tty? id | throw (.gap "ioctl tty target is absent")
  let old ← tty.termios.require .tcsetsModes
  let other : Stop :=
    .gap "TCSETS on a tty other than a pty slave, whose driver's set_termios is not modeled"
  match tty.role with
  | .ordinary => unless tty.ptySlave do throw other
  | .master => throw other
  let some bytes ← readUserBytes argument Tty.Termios.size | return Errno.EFAULT.result
  let changed := tty.setTermios old (old.ptySetTermios (decode bytes))
  modifyKernel fun kernel =>
    (kernel.modifyTty id fun _ => changed).notifyTty id (BitVec.allOnes 32)
  return 0

end LinuxUser.Syscalls.Ioctl.Termios
