import IxCC.Recheck.Codec.CertRoundTrip
import IxCC.Recheck.Codec.Own
import IxCC.Recheck.Route

/-! # The certificate file

The bytes of a `RouteCert`, the replay certificate of every route: the magic `IXCC`, the format
version, the route byte (`Route.toUInt8`), then the route's sections in a fixed order:

| Route | Sections |
| --- | --- |
| `plain` | the base certificate (`putCert`) |
| `opt` | the base certificate, the optimisation trace |
| `rc` | the base certificate, the ownership proposal (`putProposal`) |
| `rcOpt` | the base certificate, the ownership proposal, the optimisation trace |

The trace is `Lir.Opt.TraceCodec`'s bytes behind their length. Sections carry no tags: the route
fixes them, and a change of fields is a new `certVersion`.

`RouteCert.decode` reads the sections, refuses trailing bytes, then accepts only bytes that are
the encoding of what it read (`RouteCert.encode_decode`): no two byte strings decode to the same
certificate. `RouteCert.decode_encode` is the converse for every certificate whose parts the part
decoders read back (`RouteCert.Fits`). Soundness never depends on this codec: what decodes is what
is replayed. -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

open IxCC.X86.Exe.Cert (Route)

/-- The four bytes `IXCC` that open a certificate file. -/
def certMagic : List UInt8 := [0x49, 0x58, 0x43, 0x43]

/-- The format version this module reads and writes. -/
def certVersion : UInt8 := 1

/-- A length, then that many bytes. -/
def putBytes (b : ByteArray) : List UInt8 := putNat b.size ++ b.data.toList

def getBytes : Dec ByteArray := fun bs => do
  let (n, bs) ← getNat bs
  if bs.length < n then none
  pure (⟨(bs.take n).toArray⟩, bs.drop n)

def putTrace (t : Lir.Opt.Trace) : List UInt8 := putBytes (Lir.Opt.TraceCodec.encode t)

def getTrace : Dec Lir.Opt.Trace := fun bs => do
  let (b, bs) ← getBytes bs
  let t ← Lir.Opt.TraceCodec.decode b
  pure (t, bs)

def putRcCert (c : RcReplay.Cert) : List UInt8 := putCert c.base ++ Own.putProposal c.own

def getRcCert : Dec RcReplay.Cert := fun bs => do
  let (base, bs) ← getCert bs
  let (own, bs) ← Own.getProposal IxCC.Own.Plain.Certificate.maxDepth bs
  pure ({ base, own }, bs)

def putSections : RouteCert → List UInt8
  | .plain c => putCert c
  | .opt c => putCert c.base ++ putTrace c.trace
  | .rc c => putRcCert c
  | .rcOpt c => putRcCert c.rc ++ putTrace c.trace

def getSections : Route → Dec RouteCert
  | .plain => fun bs => (getCert bs).map fun (c, bs) => (.plain c, bs)
  | .opt => fun bs => do
    let (base, bs) ← getCert bs
    let (trace, bs) ← getTrace bs
    pure (.opt { base, trace }, bs)
  | .rc => fun bs => (getRcCert bs).map fun (c, bs) => (.rc c, bs)
  | .rcOpt => fun bs => do
    let (rc, bs) ← getRcCert bs
    let (trace, bs) ← getTrace bs
    pure (.rcOpt { rc, trace }, bs)

/-- The certificate file's bytes. -/
def _root_.IxCC.Recheck.RouteCert.encode (rc : RouteCert) : ByteArray :=
  ⟨(certMagic ++ certVersion :: rc.route.toUInt8 :: putSections rc).toArray⟩

/-- The sections of a certificate file along the route its route byte names, refusing an unknown
magic, version or route and trailing bytes. -/
def readFile (bs : List UInt8) : Option RouteCert :=
  match bs with
  | m0 :: m1 :: m2 :: m3 :: v :: r :: rest =>
    if [m0, m1, m2, m3] = certMagic ∧ v = certVersion then
      match Route.ofUInt8? r with
      | some route =>
        match getSections route rest with
        | some (rc, []) => some rc
        | _ => none
      | none => none
    else none
  | _ => none

/-- Read a certificate file: `readFile`, accepted only when its encoding is exactly `bs`. -/
def _root_.IxCC.Recheck.RouteCert.decode (bs : ByteArray) : Option RouteCert :=
  match readFile bs.data.toList with
  | some rc => if rc.encode.data = bs.data then some rc else none
  | none => none

/-- `RouteCert.decode` with its refusal as the verifier reports it (`cert: cert.parse: …`). -/
def _root_.IxCC.Recheck.RouteCert.ofBytes (bs : ByteArray) : Except Err RouteCert :=
  match RouteCert.decode bs with
  | some rc => .ok rc
  | none => .error { stage := .cert, code := "cert.parse",
                     message := "not a well-formed certificate file" }

/-- `RouteCert.ofBytes` along `route`: a certificate file for another route is refused. -/
def _root_.IxCC.Recheck.RouteCert.ofBytesAt (route : Route) (bs : ByteArray) :
    Except Err RouteCert := do
  let rc ← RouteCert.ofBytes bs
  if rc.route = route then pure rc
  else throw { stage := .cert, code := "cert.route",
               message := "the certificate file is for another route" }

/-! ## Canonical bytes -/

theorem bytes_eq {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

/-- **Canonical encoding**: the bytes a certificate is read from are its encoding, so no two byte
strings decode to the same certificate. -/
theorem _root_.IxCC.Recheck.RouteCert.encode_decode {bs : ByteArray} {rc : RouteCert}
    (h : RouteCert.decode bs = some rc) : rc.encode = bs := by
  unfold RouteCert.decode at h
  split at h
  · split at h
    · cases h
      exact bytes_eq ‹_›
    · cases h
  · cases h

theorem _root_.IxCC.Recheck.RouteCert.ofBytes_ok {bs : ByteArray} {rc : RouteCert}
    (h : RouteCert.ofBytes bs = .ok rc) : RouteCert.decode bs = some rc := by
  unfold RouteCert.ofBytes at h
  split at h <;> simp_all

/-- `ofBytes` reads a certificate only from its own encoding. -/
theorem _root_.IxCC.Recheck.RouteCert.ofBytes_encode {bs : ByteArray} {rc : RouteCert}
    (h : RouteCert.ofBytes bs = .ok rc) : rc.encode = bs :=
  RouteCert.encode_decode (RouteCert.ofBytes_ok h)

/-- A successful `ofBytesAt route` is a certificate for `route` that `ofBytes` reads. -/
theorem _root_.IxCC.Recheck.RouteCert.ofBytesAt_ok {route : Route} {bs : ByteArray}
    {rc : RouteCert} (h : RouteCert.ofBytesAt route bs = .ok rc) :
    rc.route = route ∧ RouteCert.ofBytes bs = .ok rc := by
  unfold RouteCert.ofBytesAt at h
  cases hb : RouteCert.ofBytes bs with
  | error e => simp [hb] at h; cases h
  | ok rc' =>
    simp only [hb, bind, Except.bind] at h
    split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · cases h

/-! ## Round trip -/

/-- The parts of a certificate the part decoders read back: the base certificate (`Cert.fits`),
the ownership proposal (`Proposal.fits`), and the trace, which `TraceCodec` must decode from its
encoding (`TraceCodec` has no round-trip theorem; the producer's read-back establishes it for each
certificate it writes) in at most `natBound` bytes. -/
def TraceFits (t : Lir.Opt.Trace) : Prop :=
  Lir.Opt.TraceCodec.decode (Lir.Opt.TraceCodec.encode t) = some t ∧
    (Lir.Opt.TraceCodec.encode t).size < natBound

def _root_.IxCC.Recheck.RouteCert.Fits : RouteCert → Prop
  | .plain c => c.fits = true
  | .opt c => c.base.fits = true ∧ TraceFits c.trace
  | .rc c => c.base.fits = true ∧ c.own.fits = true
  | .rcOpt c => c.rc.base.fits = true ∧ c.rc.own.fits = true ∧ TraceFits c.trace

theorem getBytes_putBytes (b : ByteArray) (h : b.size < natBound) (r : List UInt8) :
    getBytes (putBytes b ++ r) = some (b, r) := by
  have hn := getNat_putNat b.size (b.data.toList ++ r) h
  have hsz : b.data.toList.length = b.size := Array.length_toList
  have hlen : (b.data.toList ++ r).length = b.size + r.length := by
    rw [List.length_append, hsz]
  simp only [getBytes, putBytes, List.append_assoc, hn, hlen, bind, Option.bind,
    show ¬ (b.size + r.length < b.size) by omega, ite_false, List.take_left' hsz,
    List.drop_left' hsz, pure, Array.toArray_toList]

theorem getTrace_putTrace {t : Lir.Opt.Trace} (h : TraceFits t) (r : List UInt8) :
    getTrace (putTrace t ++ r) = some (t, r) := by
  simp [getTrace, putTrace, getBytes_putBytes _ h.2 r, h.1, bind, Option.bind, pure]

theorem getRcCert_putRcCert {c : RcReplay.Cert} (hb : c.base.fits = true) (ho : c.own.fits = true)
    (r : List UInt8) : getRcCert (putRcCert c ++ r) = some (c, r) := by
  simp [getRcCert, putRcCert, List.append_assoc, getCert_fits hb,
    Own.getProposal_putProposal c.own ho r, bind, Option.bind, pure]

theorem getSections_putSections {rc : RouteCert} (h : rc.Fits) (r : List UInt8) :
    getSections rc.route (putSections rc ++ r) = some (rc, r) := by
  cases rc with
  | plain c =>
    simp [getSections, putSections, RouteCert.route, getCert_fits (show c.fits = true from h)]
  | opt c =>
    obtain ⟨hb, ht⟩ := h
    simp [getSections, putSections, RouteCert.route, List.append_assoc, getCert_fits hb,
      getTrace_putTrace ht, bind, Option.bind, pure]
  | rc c =>
    obtain ⟨hb, ho⟩ := h
    simp [getSections, putSections, RouteCert.route, getRcCert_putRcCert hb ho]
  | rcOpt c =>
    obtain ⟨hb, ho, ht⟩ := h
    simp [getSections, putSections, RouteCert.route, List.append_assoc,
      getRcCert_putRcCert hb ho, getTrace_putTrace ht, bind, Option.bind, pure]

/-- **Round trip**: a certificate whose parts the part decoders read back decodes from its
encoding. -/
theorem _root_.IxCC.Recheck.RouteCert.decode_encode {rc : RouteCert} (h : rc.Fits) :
    RouteCert.decode rc.encode = some rc := by
  have hs := getSections_putSections h []
  rw [List.append_nil] at hs
  have hread : readFile rc.encode.data.toList = some rc := by
    simp [RouteCert.encode, readFile, certMagic, hs]
  simp [RouteCert.decode, hread]

/-! ## Hostile inputs -/

private def sameBytes (a : Option RouteCert) (b : RouteCert) : Bool :=
  (a.map fun x => x.encode.data.toList) == some b.encode.data.toList

private def ownSample : IxCC.Own.Plain.Certificate.Proposal :=
  { format := .v3, bodies := .node (some (.seq [.bind] .ret)) .leaf .leaf
    borrows := .node (some [true]) .leaf .leaf }

#guard sameBytes (RouteCert.decode (RouteCert.encode (.plain {}))) (.plain {})
#guard sameBytes (RouteCert.decode (RouteCert.encode (.opt { base := {}, trace := [] })))
  (.opt { base := {}, trace := [] })
#guard sameBytes (RouteCert.decode (RouteCert.encode (.rc { base := { allowRbp := true }, own := ownSample })))
  (.rc { base := { allowRbp := true }, own := ownSample })
#guard sameBytes (RouteCert.decode (RouteCert.encode (.rcOpt { rc := { base := {}, own := ownSample }, trace := [] })))
  (.rcOpt { rc := { base := {}, own := ownSample }, trace := [] })
#guard (RouteCert.decode (RouteCert.encode (.rc { base := {}, own := ownSample }))).map (·.route) == some .rc
-- the route byte selects the sections: an `rc` file relabelled `plain` has trailing bytes
#guard (RouteCert.decode ⟨(certMagic ++ [certVersion, 0] ++ putRcCert { base := {}, own := ownSample }).toArray⟩).isNone
-- magic, version, route byte, truncation and trailing bytes
#guard (RouteCert.decode ⟨(([0x49, 0x58, 0x43, 0x44] : List UInt8) ++ [certVersion, 0] ++ putCert {}).toArray⟩).isNone
#guard (RouteCert.decode ⟨(certMagic ++ [certVersion + 1, 0] ++ putCert {}).toArray⟩).isNone
#guard (RouteCert.decode ⟨(certMagic ++ [certVersion, 4] ++ putCert {}).toArray⟩).isNone
#guard (RouteCert.decode ⟨(certMagic ++ [certVersion, 0] ++ putCert {} ++ [0]).toArray⟩).isNone
#guard (RouteCert.decode ⟨(RouteCert.encode (.plain {})).data.pop⟩).isNone
#guard (RouteCert.decode ByteArray.empty).isNone
-- non-canonical bytes that read as a certificate: relevance entries out of the map's order
#guard
  let ann : Src.Relevance.Ann :=
    { consts := Src.NatMap.ofList [(1, { result := .rel, params := [] }), (2, { result := .type, params := [] })] }
  let canonical := (RouteCert.encode (.plain { relevance := ann })).data.toList
  let swapped := certMagic ++ [certVersion, 0] ++ putTable {} ++
    putList putConstRel ann.consts.toList.reverse ++ putList putCtorRel [] ++
    putList (putPair putTermKey (putList putAnnTag)) [] ++ putMid {} ++ putList putOutput [] ++
    putList putFrame [] ++ putList putNats [] ++ putBool false
  swapped != canonical && (readFile swapped).isSome &&
    (RouteCert.decode ⟨swapped.toArray⟩).isNone && (RouteCert.decode ⟨canonical.toArray⟩).isSome
-- a route other than the one asked for
#guard (RouteCert.ofBytesAt .rc (RouteCert.encode (.plain {}))).toOption.isNone
#guard (RouteCert.ofBytesAt .plain (RouteCert.encode (.plain {}))).toOption.isSome

end IxCC.Recheck.Codec
