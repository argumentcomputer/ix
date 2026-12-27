import IxOS.NetCryptoActor

/-!
# 100% Pure-Ix Isolated AEAD + BLAKE3 Crypto Proxy SIP Entrypoint (`IxCryptoServiceApp.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix-compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C and ZERO `NatLib`!**).

Exports `IxCryptoServiceMod.ixCryptoProxyStep` (`EntryKind.actor`), replacing the C
`noise_proxy_sip.c` with a 100% pure-Ix capability-confined ChaCha20-Poly1305 AEAD &
BLAKE3 remote `.ixsip` admission proxy SIP:
- `ch0 = chanRecv TlsProxyReq` (`ef3cd0cc...`)
- `ch1 = chanSend TlsProxyResp` (`9b49f946...`)
- `ch2 = chanSend NetReq` (`dc9234b9...`, attenuated TCP-connect-only `NetCap`)
- `ch3 = chanRecv NetResp` (`224b5dd6...`)
- `stageCodeChunk` (`tag 24`) for Monitor `.ixsip` admission after pure-Ix BLAKE3 verification.
-/

set_option autoImplicit false

namespace IxCryptoServiceMod

open IxOS.NetCryptoActor

/-- 100% pure-Ix isolated RFC 8439 ChaCha20-Poly1305 + BLAKE3 Crypto Proxy SIP actor entrypoint. -/
def ixCryptoProxyStep (st : CryptoProxyState) (ev : CryptoProxyEvent) :
    CryptoServiceStep CryptoProxyState :=
  runPureCryptoProxyActor st ev

end IxCryptoServiceMod
