import LinuxUserPrelude.Entry.Executable
import LinuxUser.Machine.Profile

namespace LinuxUserPrelude

open LinuxUser

variable {α : Type} [Elf.ByteSource α]

inductive LoadError where
  | elf (error : Elf.Error)
  | loader (failure : Loader.Failure)

def load (p : Machine.Platform) (file : α) (input : Loader.Input) (launch : Loader.Launch)
    (choice : Loader.Choice) (t : Tid) : Except LoadError KernelState := do
  let program ← (readExecutable file).mapError .elf
  (Loader.load p program input launch choice t).mapError .loader

def LoadedWith (p : Machine.Platform) (file : α) (input : Loader.Input) (launch : Loader.Launch)
    (s : KernelState) (t : Tid) : Prop :=
  ∃ (program : Loader.Executable) (choice : Loader.Choice), readExecutable file = .ok program ∧
    choice.Possible program ∧
    Loader.load p program input launch choice t = .ok s

def Loaded (p : Machine.Platform) (file : α) (s : KernelState) (t : Tid) : Prop :=
  ∃ input launch, LoadedWith p file input launch s t

def firstArgument (input : Loader.Input) : List UInt8 :=
  input.argv[1]?.getD []

end LinuxUserPrelude
