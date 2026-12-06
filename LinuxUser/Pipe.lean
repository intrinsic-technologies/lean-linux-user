import LinuxUser.BackingStore
import LinuxUser.FileSystem.FileMetadata
import LinuxUser.Poll

namespace LinuxUser

abbrev PipeId := Nat

structure Pipe.Buffer where
  offset : Nat
  bytes : List UInt8
  deriving DecidableEq, BEq

structure Pipe.Node where
  device : Nat
  inode : Nat
  linkCount : Nat := 1
  mode : BitVec 32
  owner : UserId
  group : GroupId
  deriving DecidableEq, BEq

structure Pipe where
  buffers : List Pipe.Buffer := []
  cachedPages : Nat := 0
  node : Recorded Pipe.Node := .unknown
  externalReaders : Nat := 0
  deriving DecidableEq, BEq

namespace Pipe

def pageSize : Nat := BackingStore.pageSize

def slots : Nat := 16

def maxCachedPages : Nat := 2

def openDescriptionLimit : Nat := 2 ^ 32

def valid (pipe : Pipe) : Bool :=
  pipe.cachedPages ≤ maxCachedPages && pipe.buffers.length ≤ slots &&
    pipe.externalReaders < openDescriptionLimit &&
    pipe.buffers.all fun buffer =>
      !buffer.bytes.isEmpty && buffer.offset + buffer.bytes.length ≤ pageSize

def isEmpty (pipe : Pipe) : Bool := pipe.buffers.isEmpty

def freeSlots (pipe : Pipe) : Nat := slots - pipe.buffers.length

def isFull (pipe : Pipe) : Bool := pipe.freeSlots == 0

def peek (pipe : Pipe) (count : Nat) : List UInt8 :=
  (pipe.buffers.flatMap (·.bytes)).take count

def consumedLength (pipe : Pipe) (count copied : Nat) : Nat :=
  go pipe.buffers count copied
where
  go : List Buffer → Nat → Nat → Nat
    | [], _, _ => 0
    | buffer :: rest, count, copied =>
      let share := min buffer.bytes.length count
      if share = 0 ∨ copied < share then 0 else share + go rest (count - share) (copied - share)

def recyclePages (pipe : Pipe) (count : Nat) : Pipe :=
  { pipe with cachedPages := min maxCachedPages (pipe.cachedPages + count) }

def consume (pipe : Pipe) (count : Nat) : Pipe :=
  let buffers := go pipe.buffers count
  { pipe.recyclePages (pipe.buffers.length - buffers.length) with buffers }
where
  go : List Buffer → Nat → List Buffer
    | [], _ => []
    | buffer :: rest, count =>
      if buffer.bytes.length ≤ count then go rest (count - buffer.bytes.length)
      else { offset := buffer.offset + count, bytes := buffer.bytes.drop count } :: rest

def mergeLength (pipe : Pipe) (count : Nat) : Nat :=
  match pipe.buffers.getLast? with
  | some last =>
    if last.offset + last.bytes.length + count % pageSize ≤ pageSize then count % pageSize else 0
  | none => 0

def writeChunks (pipe : Pipe) (count : Nat) (merges : Bool) : List Nat :=
  let merge := if merges then pipe.mergeLength count else 0
  let rest := count - merge
  (if merge = 0 then [] else [merge]) ++
    (List.range (min pipe.freeSlots ((rest + pageSize - 1) / pageSize))).map fun page =>
      min pageSize (rest - page * pageSize)

def merge (pipe : Pipe) (bytes : List UInt8) : Pipe :=
  match pipe.buffers.getLast? with
  | some last => { pipe with buffers := pipe.buffers.dropLast ++ [{ last with bytes := last.bytes ++ bytes }] }
  | none => pipe

def push (pipe : Pipe) (bytes : List UInt8) : Pipe :=
  { pipe with buffers := pipe.buffers ++ [{ offset := 0, bytes }] }

def readiness (pipe : Pipe) (readable writable hasReader hasWriter : Bool) : BitVec 16 :=
  (if readable && !pipe.isEmpty then Poll.readableMask else 0) |||
  (if readable && !hasWriter then Poll.POLLHUP else 0) |||
  (if writable && !pipe.isFull then Poll.writableMask else 0) |||
  (if writable && !hasReader then Poll.POLLERR else 0)

end Pipe

end LinuxUser
