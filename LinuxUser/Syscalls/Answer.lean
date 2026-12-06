import LinuxUser.Syscalls.Errno

namespace LinuxUser.Syscalls

inductive Answer where
  | yield
  | interrupt
  | value (value : Nat)
  | error (error : Errno)
  | ok
  | flag (value : Bool)
  | bytes (value : List UInt8)
  deriving DecidableEq

def Answer.succeedsOr? (answer : Answer) (error : Errno) : Option Bool :=
  match answer with
  | .ok => some true
  | .error actual => if actual == error then some false else none
  | _ => none

inductive ReplyError where
  | missing
  | invalid
  | extra
  | grewStack (space start count remaining : Nat)
  deriving DecidableEq

inductive Stop where
  | unsupported
  | gap (reason : String)
  | environment (reason : String)
  | invariant (reason : String)
  | input (error : ReplyError)
  deriving DecidableEq

def Stop.currentSpaceMissing : Stop :=
  .invariant "the current task's address space is missing"

end LinuxUser.Syscalls
