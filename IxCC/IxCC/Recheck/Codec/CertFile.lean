import IxCC.Recheck.Codec.CertRoundTrip
import IxCC.Recheck.Codec.Frame

/-! # The plain certificate file

`Cert.toBytes` is the file of a `plain`-route certificate (`frame .plain (putCert c)`) and
`Cert.ofBytes` its reader, the one `ixcc check-cert`, `compile --cert` and the executable's
trailer use for that route. -/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Recheck.Codec

/-- The certificate's file. -/
def Cert.toBytes (c : Cert) : ByteArray := frame .plain (putCert c)

/-- Read a `plain`-route certificate file; anything else is a `cert.parse` error. -/
def Cert.ofBytes (bs : ByteArray) : Except Err Cert := ofFrame .plain putCert getCert bs

/-- **Canonical**: the file a certificate is read from is its encoding. -/
theorem Cert.ofBytes_eq {bs : ByteArray} {c : Cert} (h : Cert.ofBytes bs = .ok c) :
    c.toBytes = bs :=
  ofFrame_eq h

/-- **Round trip**: a certificate the decoder reads back (`Cert.fits`) is read from its file. -/
theorem Cert.ofBytes_toBytes {c : Cert} (h : c.fits = true) : Cert.ofBytes c.toBytes = .ok c := by
  have hc := getCert_fits h []
  rw [List.append_nil] at hc
  exact ofFrame_frame hc

/-- A certificate as the verifier reads it: a file and what `Cert.ofBytes` reads it as. -/
structure Cert.Read where
  bytes : ByteArray
  cert : Cert
  read : Cert.ofBytes bytes = .ok cert

/-- **The producer's read-back.** The certificate `c` a producer built, read back from its file
through `Cert.ofBytes`, with every limit the verifier applies; a certificate past one is refused
here (`cert: cert.parse: …`). The verifier then runs on the decoded certificate, and the file is
what is written. -/
def Cert.readBack (c : Cert) : Except Err Cert.Read :=
  let bytes := c.toBytes
  match h : Cert.ofBytes bytes with
  | .ok d => .ok ⟨bytes, d, h⟩
  | .error e => .error e

#guard (Cert.ofBytes (Cert.toBytes {})).isOk
#guard (Cert.ofBytes (Cert.toBytes { allowRbp := true })).toOption.map (·.allowRbp) == some true
#guard (Cert.ofBytes (frame .rc (putCert {}))).isOk == false
#guard (Cert.ofBytes ByteArray.empty).isOk == false

end IxCC.Recheck
