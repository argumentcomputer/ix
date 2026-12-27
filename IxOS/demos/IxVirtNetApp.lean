import IxOS.NetVirtActor

/-!
# 100% Pure-Ix Zero-`IoCap` Virtual Switch Network SIP (`IxVirtNetApp.lean`)

Thin pure-Ix export module compiled **100% from Ix to native x86-64 `.ixsip`** via
`ix compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`
(**ZERO C, ZERO `IoCap`, ZERO `NatLib`**):

- `IxVirtNetMod.ixVirtNetStep` (`EntryKind.actor`, `ch0 = chanRecv NetReq`,
  `ch1 = chanSend NetResp`):
  Multi-client dual-stack IPv4/IPv6 loopback virtual TCP + UDP network switch replacing
  `demos/virt_net_sip.c`. Multiplexes attenuated `NetCap` clients via `recvAnyChan` (`tag 28`),
  mints non-amplifying child channels via `openChanPeer` (`tag 29`), automatically reclaims
  killed clients' sockets on EOF (`FsAbi.recvAnyEofBit`), and logs `actor-log tag=770 v0=totalOps v1=0`
  on clean root `NetReq.quit`.
-/

set_option autoImplicit false

namespace IxVirtNetMod

open IxOS.NetVirtActor

/-- 100% pure-Ix zero-`IoCap` virtual network switch SIP actor entrypoint. -/
def ixVirtNetStep (st : VirtNetActorState) (ev : VirtNetEvent) :
    VirtNetStep VirtNetActorState :=
  runPureVirtNetActor st ev

end IxVirtNetMod
