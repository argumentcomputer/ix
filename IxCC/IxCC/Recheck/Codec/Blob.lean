import IxCC.Recheck.Codec.Cert
import IxCC.Recheck.Route

/-! # The certificate container

`CertBlob` is the on-disk replay certificate of every route: a format byte, the route byte the
trailer records (`Route.toUInt8`), then the route's fields. The base certificate of every route
is the typed `Recheck.Cert` (`Codec/Cert.lean`). Two parts have no typed codec here and travel
as opaque, length-prefixed slots, each behind its own slot byte so a typed codec can take the
slot over without changing the container:

* `Slot.optTrace`: the `--opt` replay data (`optLir`, `optPlan`) of `opt` and `rcOpt`;
* `Slot.own`: the ownership certificate of `rc` and `rcOpt`.

Only a `plain` blob reads as a `RouteCert` (`toRouteCert?`); the other routes are refused until
their slots have typed codecs. -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

open IxCC.X86.Exe.Cert (Route)

/-- The container format this module reads and writes. -/
def blobFormat : UInt8 := 1

/-- What an opaque slot holds. -/
inductive Slot where
  | optTrace
  | own
  deriving BEq, DecidableEq, Repr, Inhabited

def Slot.toUInt8 : Slot → UInt8
  | .optTrace => 0
  | .own => 1

/-- Bytes of a part without a typed codec, tagged with the part they stand for. -/
structure Opaque where
  slot : Slot
  bytes : ByteArray
  deriving Inhabited

/-- The replay certificate of one route. -/
inductive CertBlob where
  | plain (cert : Cert)
  | opt (base : Cert) (trace : Opaque)
  | rc (base : Cert) (own : Opaque)
  | rcOpt (base : Cert) (own : Opaque) (trace : Opaque)
  deriving Inhabited

namespace CertBlob

def route : CertBlob → Route
  | .plain _ => .plain
  | .opt .. => .opt
  | .rc .. => .rc
  | .rcOpt .. => .rcOpt

/-- The base certificate every route carries. -/
def base : CertBlob → Cert
  | .plain c | .opt c _ | .rc c _ | .rcOpt c _ _ => c

/-- The typed replay certificate, for the routes whose every part has a typed codec. -/
def toRouteCert? : CertBlob → Option RouteCert
  | .plain c => some (.plain c)
  | _ => none

end CertBlob

/-- A length, then that many bytes. -/
def putBytes (b : ByteArray) : List UInt8 := putNat b.size ++ b.data.toList

def getBytes : Dec ByteArray := fun bs => do
  let (n, bs) ← getNat bs
  if bs.length < n then none
  pure (⟨(bs.take n).toArray⟩, bs.drop n)

def putOpaque (o : Opaque) : List UInt8 := o.slot.toUInt8 :: putBytes o.bytes

/-- An opaque slot, refused unless it is tagged as `slot`. -/
def getOpaque (slot : Slot) : Dec Opaque
  | t :: r => if t = slot.toUInt8 then (getBytes r).map fun (b, r) => ({ slot, bytes := b }, r)
    else none
  | [] => none

def putBlob : CertBlob → List UInt8
  | .plain c => putCert c
  | .opt c t => putCert c ++ putOpaque t
  | .rc c o => putCert c ++ putOpaque o
  | .rcOpt c o t => putCert c ++ putOpaque o ++ putOpaque t

def getBlob : Route → Dec CertBlob
  | .plain => fun bs => (getCert bs).map fun (c, bs) => (.plain c, bs)
  | .opt => fun bs => do
    let (c, bs) ← getCert bs
    let (t, bs) ← getOpaque .optTrace bs
    pure (.opt c t, bs)
  | .rc => fun bs => do
    let (c, bs) ← getCert bs
    let (o, bs) ← getOpaque .own bs
    pure (.rc c o, bs)
  | .rcOpt => fun bs => do
    let (c, bs) ← getCert bs
    let (o, bs) ← getOpaque .own bs
    let (t, bs) ← getOpaque .optTrace bs
    pure (.rcOpt c o t, bs)

/-- The container's bytes: format byte, route byte, the route's fields. -/
def CertBlob.encode (b : CertBlob) : ByteArray :=
  ⟨(blobFormat :: b.route.toUInt8 :: putBlob b).toArray⟩

/-- Read a container, refusing an unknown format or route byte and trailing bytes. -/
def CertBlob.decode (bs : ByteArray) : Option CertBlob :=
  match bs.data.toList with
  | f :: r :: rest =>
    if f = blobFormat then
      match Route.ofUInt8? r with
      | some route =>
        match getBlob route rest with
        | some (b, []) => some b
        | _ => none
      | none => none
    else none
  | _ => none

private def sameBytes (a b : Option CertBlob) : Bool :=
  (a.map fun x => x.encode.data.toList) == (b.map fun x => x.encode.data.toList)

private def opq (slot : Slot) (xs : List UInt8) : Opaque := { slot, bytes := ⟨xs.toArray⟩ }

#guard sameBytes (CertBlob.decode (CertBlob.encode (.plain {}))) (some (.plain {}))
#guard sameBytes (CertBlob.decode (CertBlob.encode (.opt {} (opq .optTrace [1, 2, 3]))))
  (some (.opt {} (opq .optTrace [1, 2, 3])))
#guard sameBytes (CertBlob.decode (CertBlob.encode (.rc { allowRbp := true } (opq .own []))))
  (some (.rc { allowRbp := true } (opq .own [])))
#guard sameBytes (CertBlob.decode (CertBlob.encode (.rcOpt {} (opq .own [9]) (opq .optTrace [8]))))
  (some (.rcOpt {} (opq .own [9]) (opq .optTrace [8])))
#guard (CertBlob.decode (CertBlob.encode (.rc {} (opq .own [1])))).map (·.route) == some .rc
#guard ((CertBlob.decode (CertBlob.encode (.rc {} (opq .own [1])))).bind (·.toRouteCert?)).isNone
#guard ((CertBlob.decode (CertBlob.encode (.plain {}))).bind (·.toRouteCert?)).isSome
#guard (CertBlob.decode ⟨#[2, 0] ++ (Cert.encode {}).data⟩).isNone
#guard (CertBlob.decode ⟨#[1, 4] ++ (Cert.encode {}).data⟩).isNone
#guard (CertBlob.decode ⟨(CertBlob.encode (.plain {})).data.push 0⟩).isNone
#guard (CertBlob.decode ⟨#[1, 1] ++ (Cert.encode {}).data ++ #[1, 0]⟩).isNone
#guard (CertBlob.decode ⟨#[1, 1] ++ (Cert.encode {}).data ++ #[0, 5, 1]⟩).isNone
#guard (CertBlob.decode ⟨#[1, 0]⟩).isNone

end IxCC.Recheck.Codec
