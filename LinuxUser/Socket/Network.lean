import LinuxUser.Socket

namespace LinuxUser.Socket

private def shutByPeer (q : VsockStream) (read write : Bool) : VsockStream :=
  let closing := read && write && q.received.isEmpty
  { q with peerReadShut := read, peerWriteShut := write, closing, done := closing }

private def vsockStreamTransition (event : NetworkEvent) (q : VsockStream) : Option VsockStream :=
  match event with
  | .received bytes => do
    guard (!q.peerWriteShut && !bytes.isEmpty &&
      q.received.length + bytes.length ≤ vsockReceiveCapacity)
    return { q with received := q.received ++ bytes }
  | .sendSpace space threshold => do
    guard (threshold == 1 && space ≤ vsockSendCapacity && !q.peerReadShut)
    return { q with sendSpace := space }
  | .peerShutdownWrite => do
    guard !q.peerWriteShut
    return shutByPeer q q.peerReadShut true
  | .peerShutdownRead => do
    guard !q.peerReadShut
    return shutByPeer q true q.peerWriteShut
  | .closed => do
    guard (!q.done && !q.closing)
    return shutByPeer q true true
  | .reset => do
    guard !q.done
    return { shutByPeer q true true with done := true }
  | .connected _ | .vsockTransportReset | .error _ => none

private def vsockTransition (event : NetworkEvent) (state : VsockState) : Option VsockState := do
  match state, event with
  | .connecting peer, .connected space =>
    guard (space ≤ vsockSendCapacity)
    return .connected peer { sendSpace := space }
  | .connecting peer, .reset => return .failed peer .ECONNRESET
  | .connected peer q, event => return .connected peer (← vsockStreamTransition event q)
  | _, _ => none

def NetworkEvent.enabled (event : NetworkEvent) (socket : Socket) : Bool :=
  match socket.protocolState with
  | .vsock state => (vsockTransition event state).isSome

def NetworkEvent.effect (event : NetworkEvent) (socket : Socket) : Socket :=
  match socket.protocolState with
  | .vsock state =>
    match vsockTransition event state with
    | none => socket
    | some next => { socket with protocolState := .vsock next }

end LinuxUser.Socket
