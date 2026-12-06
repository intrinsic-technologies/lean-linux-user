namespace LinuxUser.Syscalls.Socket.Message

def MSG_DONTWAIT : BitVec 32 := 0x40
def MSG_NOSIGNAL : BitVec 32 := 0x4000

private def MSG_SENDPAGE_NOPOLICY : BitVec 32 := 0x10000
private def MSG_SENDPAGE_DECRYPTED : BitVec 32 := 0x100000
private def MSG_SPLICE_PAGES : BitVec 32 := 0x8000000
def MSG_INTERNAL_SENDMSG_FLAGS : BitVec 32 :=
  MSG_SPLICE_PAGES ||| MSG_SENDPAGE_NOPOLICY ||| MSG_SENDPAGE_DECRYPTED

end LinuxUser.Syscalls.Socket.Message
