import LinuxUser.Syscalls.Files.StatResult

namespace LinuxUser.Syscalls.Files.Access

def number : BitVec 64 := 21

def X_OK : BitVec 32 := 1
def W_OK : BitVec 32 := 2
def R_OK : BitVec 32 := 4

structure Arguments where
  path : BitVec 64
  mode : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2.setWidth 32⟩

def Arguments.toRequest (arguments : Arguments) : AccessRequest :=
  { read := arguments.mode &&& R_OK != 0
    write := arguments.mode &&& W_OK != 0
    execute := arguments.mode &&& X_OK != 0 }

def overrideCredentials (credentials : Credentials) : Credentials :=
  { credentials with
    fsuid := credentials.uid
    fsgid := credentials.gid
    capabilities :=
      if credentials.noSetuidFixup then credentials.capabilities
      else if credentials.uid == 0 then credentials.permittedCapabilities
      else .empty }

inductive Permission where
  | allowed
  | denied (error : Errno)
  | gap (reason : String)

def inodePermission (metadata : FileMetadata) (credentials : Credentials)
    (request : AccessRequest) : Permission :=
  if request.write && metadata.immutable then .denied Errno.EPERM
  else
    match checkPermission metadata credentials request with
    | .permitted => .allowed
    | .denied => .denied Errno.EACCES
    | .unmodeledAcl => .gap "access permission depends on an ACL"

def checkFile (kernel : KernelData) (found : StatResult.FoundFile) (credentials : Credentials)
    (request : AccessRequest) : SysM (BitVec 64) := do
  let metadata := found.metadata
  if request.execute && metadata.kind == .regular && metadata.noExecMount then
    return Errno.EACCES.result
  if (implementationOf metadata).isNone then
    throw (.gap "access inode permission on an unmodeled filesystem")
  let permission := inodePermission metadata credentials request
  let readOnly := request.write && metadata.readOnlyMount &&
    !kernel.fileSystem.isDeviceNode found.file
  if readOnly then
    if let .allowed := permission then return Errno.EROFS.result
    if ← readIfNext (.error Errno.EROFS) then return Errno.EROFS.result
  match permission with
  | .allowed => return 0
  | .denied error => return error.result
  | .gap reason => throw (.gap reason)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.mode &&& ~~~(R_OK ||| W_OK ||| X_OK) != 0 then return Errno.EINVAL.result
  let kernel := (← get).kernel
  let space ← getAddressSpace
  let context ← getFsContext
  let credentials := overrideCredentials (← getCurrentTask).credentials
  let allocation ← CopyPathAllocation.read
  if let .available := allocation then checkUserString arguments.path.toNat pathMax
  let copied := copyPath space kernel.backing arguments.path.toNat allocation
  if let .available := allocation then
    if !(copied matches .error .badAddress) then
      if ← readPathCopyFault then return Errno.EFAULT.result
  match copied with
  | .error error => return error.toErrno.result
  | .copied path =>
    match ← (StatResult.lookup kernel context credentials path .follow).reply with
    | .error error => return error.result
    | .ok found => checkFile kernel found credentials arguments.toRequest

end LinuxUser.Syscalls.Files.Access
