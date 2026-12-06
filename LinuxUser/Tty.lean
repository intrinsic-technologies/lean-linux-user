import LinuxUser.FileSystem.FileMetadata
import LinuxUser.Poll

namespace LinuxUser

abbrev TtyId := Nat

inductive Tty.Input where
  | byte (value : UInt8)
  | lineEnd (value : UInt8)
  | endOfFile
  deriving BEq

structure Tty.Node where
  device : Nat
  inode : Nat
  linkCount : Nat := 1
  mode : BitVec 32
  owner : UserId
  group : GroupId
  deviceNumber : DeviceNumber
  deriving DecidableEq

structure Tty.Termios where
  inputFlags : BitVec 32
  outputFlags : BitVec 32
  controlFlags : BitVec 32
  localFlags : BitVec 32
  line : UInt8
  controlCharacters : List UInt8
  deriving DecidableEq, BEq

def Tty.newline : UInt8 := 0x0a

def Tty.DISABLED_CHAR : UInt8 := 0

namespace Tty.Termios

def NCCS : Nat := 19
def flagBytes : Nat := 4
def flagWords : Nat := 4
def size : Nat := flagWords * flagBytes + 1 + NCCS

def PARMRK : BitVec 32 := 0x8
def ISTRIP : BitVec 32 := 0x20
def INLCR : BitVec 32 := 0x40
def IGNCR : BitVec 32 := 0x80
def ICRNL : BitVec 32 := 0x100
def IUCLC : BitVec 32 := 0x200
def IXON : BitVec 32 := 0x400
def IXOFF : BitVec 32 := 0x1000
def ISIG : BitVec 32 := 0x1
def ICANON : BitVec 32 := 0x2
def IEXTEN : BitVec 32 := 0x8000
def EXTPROC : BitVec 32 := 0x10000
def CSIZE : BitVec 32 := 0x30
def CS8 : BitVec 32 := 0x30
def CREAD : BitVec 32 := 0x80
def PARENB : BitVec 32 := 0x100
def ADDRB : BitVec 32 := 0x20000000
def VTIME : Nat := 5
def VMIN : Nat := 6
def VEOL : Nat := 11
def VEOL2 : Nat := 16

def valid (termios : Termios) : Bool :=
  termios.controlCharacters.length == NCCS

def assumed : Termios where
  inputFlags := 0
  outputFlags := 0
  controlFlags := 0
  localFlags := ICANON
  line := 0
  controlCharacters := List.replicate NCCS DISABLED_CHAR

def controlCharacter (termios : Termios) (index : Nat) : Nat :=
  (termios.controlCharacters.getD index 0).toNat

def canonical (termios : Termios) : Bool :=
  termios.localFlags &&& ICANON != 0 && termios.localFlags &&& EXTPROC == 0

def isRawPassthrough (termios : Termios) : Bool :=
  let inputProcessing := PARMRK ||| ISTRIP ||| INLCR ||| IGNCR ||| ICRNL ||| IUCLC ||| IXON ||| IXOFF
  let localProcessing := ISIG ||| ICANON ||| IEXTEN ||| EXTPROC
  termios.line == 0 &&
    termios.controlFlags &&& CREAD != 0 &&
    termios.inputFlags &&& inputProcessing == 0 &&
    termios.localFlags &&& localProcessing == 0

def isLineTerminator (termios : Termios) (byte : UInt8) : Bool :=
  byte == newline ||
    (byte != DISABLED_CHAR &&
      (byte.toNat == termios.controlCharacter VEOL ||
        (termios.localFlags &&& IEXTEN != 0 &&
          byte.toNat == termios.controlCharacter VEOL2)))

end Tty.Termios

structure Tty where
  input : List Tty.Input := []
  inputCursor : Nat := 0
  output : List UInt8 := []
  outputCursor : Nat := 0
  node : Recorded Tty.Node := .unknown
  termios : Recorded Tty.Termios := .unknown
  ptyMaster : Bool := false

namespace Tty

def inputBufferSize : Nat := 4096
def maxLineBytes : Nat := inputBufferSize - 1

def Input.toByte : Input → UInt8
  | .byte value => value
  | .lineEnd value => value
  | .endOfFile => DISABLED_CHAR

def Input.isLineBoundary : Input → Bool
  | .byte _ => false
  | .lineEnd _ | .endOfFile => true

def remainingInput (tty : Tty) : List Input :=
  tty.input.drop tty.inputCursor

def remainingOutput (tty : Tty) : List UInt8 :=
  tty.output.drop tty.outputCursor

private def inputValidFrom : List Input → Nat → Bool
  | [], count => count ≤ maxLineBytes
  | .endOfFile :: rest, count => count ≤ maxLineBytes && inputValidFrom rest 0
  | .lineEnd _ :: rest, count => count ≤ maxLineBytes && inputValidFrom rest 0
  | .byte _ :: rest, count => count < maxLineBytes && inputValidFrom rest (count + 1)

def termiosOrAssumed (tty : Tty) : Termios :=
  tty.termios.assume .unrecordedTtyModes Termios.assumed

def canonical (tty : Tty) : Bool :=
  tty.termiosOrAssumed.canonical

def isLineTerminator (tty : Tty) (byte : UInt8) : Bool :=
  tty.termiosOrAssumed.isLineTerminator byte

def valid (tty : Tty) : Bool :=
  tty.inputCursor ≤ tty.input.length && tty.outputCursor ≤ tty.output.length &&
    tty.termios.toOption.all (·.valid) &&
    tty.remainingInput.length ≤ inputBufferSize &&
    if tty.canonical then inputValidFrom tty.remainingInput 0 else true

private def line? : List Input → Option (List UInt8)
  | [] => none
  | .endOfFile :: _ => some []
  | .lineEnd byte :: _ => some [byte]
  | .byte byte :: rest => (line? rest).map (byte :: ·)

def availableInput? (tty : Tty) : Option (List UInt8) :=
  if tty.canonical then line? tty.remainingInput
  else if tty.remainingInput.isEmpty then none
  else some (tty.remainingInput.map Input.toByte)

def inputAvailable (tty : Tty) : Bool :=
  let termios := tty.termiosOrAssumed
  if termios.canonical then tty.availableInput?.isSome
  else
    let minimum := termios.controlCharacter Termios.VMIN
    let amount := if termios.controlCharacter Termios.VTIME == 0 && minimum != 0 then minimum else 1
    amount ≤ tty.remainingInput.length

def readiness (tty : Tty) : BitVec 16 :=
  if tty.inputAvailable then Poll.readableMask else 0

def readInput (tty : Tty) (request count : Nat) : Option (List UInt8 × Tty) := do
  if request = 0 then return ([], tty)
  let line ← tty.availableInput?
  let bytes := line.take count
  if !tty.canonical then
    return (bytes, { tty with inputCursor := tty.inputCursor + bytes.length })
  let afterLine := tty.remainingInput.drop line.length
  let endedByLineEnd := match (tty.remainingInput.take line.length).getLast? with
    | some (.lineEnd _) => true
    | _ => false
  let markerReached := !endedByLineEnd && bytes.length = line.length &&
    afterLine.head? == some .endOfFile
  let consumed := bytes.length + if markerReached then 1 else 0
  return (bytes, { tty with inputCursor := tty.inputCursor + consumed })

def writeOutput (tty : Tty) (bytes : List UInt8) : Tty :=
  { tty with output := tty.output ++ bytes }

def receiveInput (tty : Tty) (items : List Input) : Tty :=
  let entries :=
    if tty.canonical then items
    else items.map fun item => .byte item.toByte
  { tty with input := tty.input ++ entries }

def receiveEndOfFile (tty : Tty) : Tty :=
  { tty with input := tty.input ++ [.endOfFile] }

private def canonicalInput (input : List Input) : List Input :=
  let bytes := input.map Input.toByte
  match bytes.getLast? with
  | none => []
  | some last =>
    let lastItem := if last == DISABLED_CHAR then .endOfFile else .lineEnd last
    bytes.dropLast.map .byte ++ [lastItem]

def setTermios (tty : Tty) (old termios : Termios) : Tty :=
  let unchanged :=
    (old.localFlags ^^^ termios.localFlags) &&& (Termios.ICANON ||| Termios.EXTPROC) == 0
  let remaining := if unchanged then tty.remainingInput
    else if termios.localFlags &&& Termios.ICANON != 0 then canonicalInput tty.remainingInput
    else tty.remainingInput.map fun item => .byte item.toByte
  { tty with
    input := tty.input.take tty.inputCursor ++ remaining
    termios := .known termios }

def UNIX98_PTY_SLAVE_MAJOR : Nat := 136
def UNIX98_PTY_MAJOR_COUNT : Nat := 8

def PTY_MASTER_MAJOR : Nat := 2
def TTYAUX_MAJOR : Nat := 5
def PTMX_MINOR : Nat := 2
def UNIX98_PTY_MASTER_MAJOR : Nat := 128

def isPtyMasterDevice (deviceNumber : DeviceNumber) : Bool :=
  deviceNumber.major == PTY_MASTER_MAJOR ||
    (List.range' UNIX98_PTY_MASTER_MAJOR UNIX98_PTY_MAJOR_COUNT).contains deviceNumber.major ||
    (deviceNumber.major == TTYAUX_MAJOR && deviceNumber.minor == PTMX_MINOR)

def isPtyMaster (tty : Tty) : Bool :=
  let masterNode := tty.node.map fun node => isPtyMasterDevice node.deviceNumber
  tty.ptyMaster || masterNode.assume .unrecordedPtyMasters false

inductive Role where
  | ordinary
  | master

def role (tty : Tty) : Role :=
  if tty.isPtyMaster then .master else .ordinary

def ptySlave (tty : Tty) : Bool :=
  !tty.ptyMaster && tty.node.toOption.any fun node =>
    (List.range' UNIX98_PTY_SLAVE_MAJOR UNIX98_PTY_MAJOR_COUNT).contains node.deviceNumber.major

def Termios.ptySetTermios (old requested : Termios) : Termios :=
  let control := (requested.controlFlags &&& ~~~Termios.ADDRB) ||| (old.controlFlags &&& Termios.ADDRB)
  { requested with controlFlags := (control &&& ~~~(Termios.CSIZE ||| Termios.PARENB)) |||
      Termios.CS8 ||| Termios.CREAD }

def takeOutput (tty : Tty) (count : Nat) : List UInt8 × Tty :=
  let bytes := tty.remainingOutput.take count
  (bytes, { tty with outputCursor := tty.outputCursor + bytes.length })

end Tty

end LinuxUser
