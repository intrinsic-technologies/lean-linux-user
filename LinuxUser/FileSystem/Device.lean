namespace LinuxUser

inductive DeviceKind where
  | character
  | block
  deriving DecidableEq, BEq

structure DeviceNumber where
  major : Nat
  minor : Nat
  deriving DecidableEq, BEq

namespace DeviceNumber

def kdevBits : Nat := 32
def MINORBITS : Nat := 20

def valid (device : DeviceNumber) : Bool :=
  device.major < 2 ^ (kdevBits - MINORBITS) && device.minor < 2 ^ MINORBITS

def minorLowMask : Nat := 0xff
def majorShift : Nat := 8
def minorHighShift : Nat := 12

def encode (device : DeviceNumber) : Nat :=
  let low := device.minor &&& minorLowMask
  low ||| (device.major <<< majorShift) ||| ((device.minor - low) <<< minorHighShift)

end DeviceNumber

inductive SpecialDevice where
  | known (kind : DeviceKind) (number : DeviceNumber)
  | unknown
  deriving DecidableEq, BEq

end LinuxUser
