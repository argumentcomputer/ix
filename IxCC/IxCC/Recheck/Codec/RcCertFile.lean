import IxCC.Recheck.Codec.CertFile
import IxCC.Recheck.Codec.Own
import IxCC.Recheck.Rc.Replay

/-! # The plain-RC certificate file

A plain-RC certificate is the base certificate then the ownership proposal (`putRcCert`);
`RcReplay.Cert.toBytes` frames it for the `rc` route and `RcReplay.Cert.ofBytes` reads it back.
The proposal is read with nesting at most `Own.Plain.Certificate.maxDepth`. -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

def putRcCert (c : RcReplay.Cert) : List UInt8 := putCert c.base ++ Own.putProposal c.own

def getRcCert : Dec RcReplay.Cert := fun bs => do
  let (base, bs) ← getCert bs
  let (own, bs) ← Own.getProposal IxCC.Own.Plain.Certificate.maxDepth bs
  pure ({ base, own }, bs)

theorem getRcCert_putRcCert {c : RcReplay.Cert} (hb : c.base.fits = true) (ho : c.own.fits = true)
    (r : List UInt8) : getRcCert (putRcCert c ++ r) = some (c, r) := by
  simp [getRcCert, putRcCert, List.append_assoc, getCert_fits hb,
    Own.getProposal_putProposal c.own ho r, bind, Option.bind, pure]

end IxCC.Recheck.Codec

namespace IxCC.Recheck.RcReplay

open IxCC.Recheck.Codec

/-- The certificate's file. -/
def Cert.toBytes (c : Cert) : ByteArray := frame .rc (putRcCert c)

/-- Read an `rc`-route certificate file; anything else is a `cert.parse` error. -/
def Cert.ofBytes (bs : ByteArray) : Except Err Cert := ofFrame .rc putRcCert getRcCert bs

/-- **Canonical**: the file a certificate is read from is its encoding. -/
theorem Cert.ofBytes_eq {bs : ByteArray} {c : Cert} (h : Cert.ofBytes bs = .ok c) :
    c.toBytes = bs :=
  ofFrame_eq h

/-- **Round trip**: a certificate whose parts the decoders read back is read from its file. -/
theorem Cert.ofBytes_toBytes {c : Cert} (hb : c.base.fits = true) (ho : c.own.fits = true) :
    Cert.ofBytes c.toBytes = .ok c := by
  have hc := getRcCert_putRcCert hb ho []
  rw [List.append_nil] at hc
  exact ofFrame_frame hc

/-- A plain-RC certificate as the verifier reads it: a file and what `Cert.ofBytes` reads it
as. -/
structure Cert.Read where
  bytes : ByteArray
  cert : Cert
  read : Cert.ofBytes bytes = .ok cert

/-- **The producer's read-back** (`Recheck.Cert.readBack` for the plain-RC route): the
certificate's file read back through `Cert.ofBytes`, with every limit the verifier applies. -/
def Cert.readBack (c : Cert) : Except Err Cert.Read :=
  let bytes := c.toBytes
  match h : Cert.ofBytes bytes with
  | .ok d => .ok ⟨bytes, d, h⟩
  | .error e => .error e

private def ownSample : IxCC.Own.Plain.Certificate.Proposal :=
  { format := .v3, bodies := .node (some (.seq [.bind] .ret)) .leaf .leaf
    borrows := .node (some [true]) .leaf .leaf }

#guard (Cert.ofBytes (Cert.toBytes { base := {}, own := ownSample })).isOk
#guard (Cert.ofBytes (Recheck.Cert.toBytes {})).isOk == false
#guard (Cert.ofBytes (frame .rc (putCert {}))).isOk == false

end IxCC.Recheck.RcReplay
