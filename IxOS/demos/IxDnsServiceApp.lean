import IxOS.NetDnsActor

/-!
# 100% Pure-Ix Isolated DNS Resolver SIP Entrypoint (`IxDnsServiceApp.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix-compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C and ZERO `NatLib`!**).

Exports `IxDnsServiceMod.ixDnsResolverStep` (`EntryKind.actor`), replacing the C
`dns_resolver_sip.c` with a 100% pure-Ix capability-confined DNS resolver SIP:
- `ch0 = chanRecv DnsResolveReq` (`38ba00a1...`)
- `ch1 = chanSend DnsResolveResp` (`4aff945a...`)
- `ch2 = chanSend NetReq` (`dc9234b9...`, attenuated UDP-only loopback `NetCap`)
- `ch3 = chanRecv NetResp` (`224b5dd6...`)
- optional startup `StreamConfig.file "<upstreamPort>"` (defaults to `127.0.0.1:15353`)
-/

set_option autoImplicit false

namespace IxDnsServiceMod

open IxOS.NetDnsActor

/-- 100% pure-Ix isolated RFC 1035 DNS Resolver SIP actor entrypoint. -/
def ixDnsResolverStep (st : DnsResolverState) (ev : DnsResolverEvent) :
    DnsResolverStep DnsResolverState :=
  runPureDnsResolverActor st ev

end IxDnsServiceMod
