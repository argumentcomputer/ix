import IxCC.Recheck.Codec.RcCertFile
import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.Rc.CellsReplay

/-! # Binary certificate files for the counted-cells routes (`CellsCertFile`)

Deterministic, canonical binary framing and codecs for `CellsCert` (unoptimized counted-cells
replay) and `CellsOptCert` (LIR-optimized + compacted counted-cells replay):

* Header: the 4-byte magic `"IXCC"`, format version `1`, and a cells route byte (`4` for `cells`,
  `5` for `cellsOpt`, disjoint from `X86.Exe.Cert.Route` bytes `0..3`).
* Body of `cells`: `putCert c.base ++ Own.putProposal c.own`.
* Body of `cellsOpt`: `putCellsCert c.cells ++ OptReplay.putTrace c.trace`.
* Canonical decoding (`readCellsFrame` / `ofCellsFrame`): rejects truncation, trailing bytes,
  wrong magic/version/route, and any non-canonical byte stream (`ofBytes_eq`). -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

/-- Route tag for counted-cells certificate files, occupying bytes `4` and `5` outside
`X86.Exe.Cert.Route` (`0..3`). -/
inductive CellsRoute where
  | cells
  | cellsOpt
  deriving BEq, DecidableEq, Repr, Inhabited

namespace CellsRoute

def toUInt8 : CellsRoute → UInt8
  | .cells => 4
  | .cellsOpt => 5

def ofUInt8? : UInt8 → Option CellsRoute
  | 4 => some .cells
  | 5 => some .cellsOpt
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (r : CellsRoute) : ofUInt8? r.toUInt8 = some r := by
  cases r <;> rfl

def render : CellsRoute → String
  | .cells => "cells"
  | .cellsOpt => "cells-opt"

end CellsRoute

/-- Frame a counted-cells certificate body with the `IXCC` magic, format version, and route byte. -/
def frameCells (route : CellsRoute) (body : List UInt8) : ByteArray :=
  ⟨(certMagic ++ certVersion :: route.toUInt8 :: body).toArray⟩

/-- Inspect the counted-cells route named by a certificate file header. -/
def cellsRouteOf? (bs : ByteArray) : Option CellsRoute :=
  match bs.data.toList with
  | m0 :: m1 :: m2 :: m3 :: v :: r :: _ =>
    if [m0, m1, m2, m3] = certMagic ∧ v = certVersion then CellsRoute.ofUInt8? r else none
  | _ => none

/-- Strip the header of a counted-cells certificate file whose header names `route`. -/
def cellsBody? (route : CellsRoute) (bs : ByteArray) : Option (List UInt8) :=
  match bs.data.toList with
  | m0 :: m1 :: m2 :: m3 :: v :: r :: rest =>
    if [m0, m1, m2, m3] = certMagic ∧ v = certVersion ∧ r = route.toUInt8 then some rest
    else none
  | _ => none

/-- Canonical decoder for a counted-cells route frame: requires `get` to consume every body byte
and the input bytes to equal `frameCells route (put a)` verbatim. -/
def readCellsFrame {α : Type} (route : CellsRoute) (put : α → List UInt8) (get : Dec α)
    (bs : ByteArray) : Option α :=
  match cellsBody? route bs with
  | some b =>
    match get b with
    | some (a, []) => if (frameCells route (put a)).data = bs.data then some a else none
    | _ => none
  | none => none

/-- `readCellsFrame` with structured `cert.parse` error reporting. -/
def ofCellsFrame {α : Type} (route : CellsRoute) (put : α → List UInt8) (get : Dec α)
    (bs : ByteArray) : Except Err α :=
  match readCellsFrame route put get bs with
  | some a => .ok a
  | none => .error { stage := .cert, code := "cert.parse",
                     message := s!"not a well-formed {route.render} certificate file" }

theorem readCellsFrame_eq {α : Type} {route : CellsRoute} {put : α → List UInt8} {get : Dec α}
    {bs : ByteArray} {a : α} (h : readCellsFrame route put get bs = some a) :
    frameCells route (put a) = bs := by
  unfold readCellsFrame at h
  split at h
  · split at h
    · split at h
      · cases h; exact bytes_eq ‹_›
      · cases h
    · cases h
  · cases h

theorem ofCellsFrame_some {α : Type} {route : CellsRoute} {put : α → List UInt8} {get : Dec α}
    {bs : ByteArray} {a : α} (h : ofCellsFrame route put get bs = .ok a) :
    readCellsFrame route put get bs = some a := by
  unfold ofCellsFrame at h
  split at h <;> simp_all

theorem ofCellsFrame_eq {α : Type} {route : CellsRoute} {put : α → List UInt8} {get : Dec α}
    {bs : ByteArray} {a : α} (h : ofCellsFrame route put get bs = .ok a) :
    frameCells route (put a) = bs :=
  readCellsFrame_eq (ofCellsFrame_some h)

theorem cellsBody?_frameCells (route : CellsRoute) (b : List UInt8) :
    cellsBody? route (frameCells route b) = some b := by
  simp [cellsBody?, frameCells, certMagic]

theorem cellsRouteOf?_frameCells (route : CellsRoute) (b : List UInt8) :
    cellsRouteOf? (frameCells route b) = some route := by
  simp [cellsRouteOf?, frameCells, certMagic]

theorem readCellsFrame_frameCells {α : Type} {route : CellsRoute} {put : α → List UInt8}
    {get : Dec α} {a : α} (h : get (put a) = some (a, [])) :
    readCellsFrame route put get (frameCells route (put a)) = some a := by
  simp [readCellsFrame, cellsBody?_frameCells, h]

theorem ofCellsFrame_frameCells {α : Type} {route : CellsRoute} {put : α → List UInt8}
    {get : Dec α} {a : α} (h : get (put a) = some (a, [])) :
    ofCellsFrame route put get (frameCells route (put a)) = .ok a := by
  simp [ofCellsFrame, readCellsFrame_frameCells h]

/-! ## Body codecs for `CellsCert` and `CellsOptCert` -/

def putCellsCert (c : RcReplay.CellsCert) : List UInt8 :=
  putCert c.base ++ Own.putProposal c.own

def getCellsCert : Dec RcReplay.CellsCert := fun bs => do
  let (base, bs) ← getCert bs
  let (own, bs) ← Own.getProposal IxCC.Own.Plain.Certificate.maxDepth bs
  pure ({ base, own }, bs)

theorem getCellsCert_putCellsCert {c : RcReplay.CellsCert} (hb : c.base.fits = true)
    (ho : c.own.fits = true) (r : List UInt8) :
    getCellsCert (putCellsCert c ++ r) = some (c, r) := by
  simp [getCellsCert, putCellsCert, List.append_assoc, getCert_fits hb,
    Own.getProposal_putProposal c.own ho r, bind, Option.bind, pure]

def putCellsOptCert (c : RcReplay.CellsOptCert) : List UInt8 :=
  putCellsCert c.cells ++ OptReplay.putTrace c.trace

def getCellsOptCert : Dec RcReplay.CellsOptCert := fun bs => do
  let (cells, bs) ← getCellsCert bs
  let (trace, bs) ← OptReplay.getTrace bs
  pure ({ cells, trace }, bs)

end IxCC.Recheck.Codec

namespace IxCC.Recheck.RcReplay

open IxCC.Recheck.Codec

/-- Binary encoding of an unoptimized counted-cells certificate (`cells` route frame). -/
def CellsCert.toBytes (c : CellsCert) : ByteArray :=
  frameCells .cells (putCellsCert c)

/-- Canonical decoder for a `cells`-route certificate file. -/
def CellsCert.ofBytes (bs : ByteArray) : Except Err CellsCert :=
  ofCellsFrame .cells putCellsCert getCellsCert bs

/-- Alias for `CellsCert.toBytes`. -/
abbrev encodeCells : CellsCert → ByteArray := CellsCert.toBytes

/-- Alias for `CellsCert.ofBytes`. -/
abbrev decodeCells : ByteArray → Except Err CellsCert := CellsCert.ofBytes

/-- **Canonical**: any bytes accepted by `CellsCert.ofBytes` equal the decoded certificate's
encoding. -/
theorem CellsCert.ofBytes_eq {bs : ByteArray} {c : CellsCert} (h : CellsCert.ofBytes bs = .ok c) :
    c.toBytes = bs :=
  ofCellsFrame_eq h

/-- **Round trip** for `CellsCert` when its base certificate and ownership proposal fit decoder
bounds. -/
theorem CellsCert.ofBytes_toBytes {c : CellsCert} (hb : c.base.fits = true)
    (ho : c.own.fits = true) :
    CellsCert.ofBytes c.toBytes = .ok c := by
  have hc := getCellsCert_putCellsCert hb ho []
  rw [List.append_nil] at hc
  exact ofCellsFrame_frameCells hc

/-- A `CellsCert` paired with the bytes it decoded from. -/
structure CellsCert.Read where
  bytes : ByteArray
  cert : CellsCert
  read : CellsCert.ofBytes bytes = .ok cert

/-- Producer read-back for `CellsCert`, enforcing every verifier codec bound. -/
def CellsCert.readBack (c : CellsCert) : Except Err CellsCert.Read :=
  let bytes := c.toBytes
  match h : CellsCert.ofBytes bytes with
  | .ok d => .ok ⟨bytes, d, h⟩
  | .error e => .error e

/-- Binary encoding of an optimized counted-cells certificate (`cells-opt` route frame). -/
def CellsOptCert.toBytes (c : CellsOptCert) : ByteArray :=
  frameCells .cellsOpt (putCellsOptCert c)

/-- Canonical decoder for a `cells-opt`-route certificate file. -/
def CellsOptCert.ofBytes (bs : ByteArray) : Except Err CellsOptCert :=
  ofCellsFrame .cellsOpt putCellsOptCert getCellsOptCert bs

/-- Alias for `CellsOptCert.toBytes`. -/
abbrev encodeCellsOpt : CellsOptCert → ByteArray := CellsOptCert.toBytes

/-- Alias for `CellsOptCert.ofBytes`. -/
abbrev decodeCellsOpt : ByteArray → Except Err CellsOptCert := CellsOptCert.ofBytes

/-- **Canonical**: any bytes accepted by `CellsOptCert.ofBytes` equal the decoded certificate's
encoding. -/
theorem CellsOptCert.ofBytes_eq {bs : ByteArray} {c : CellsOptCert}
    (h : CellsOptCert.ofBytes bs = .ok c) :
    c.toBytes = bs :=
  ofCellsFrame_eq h

/-- A `CellsOptCert` paired with the bytes it decoded from. -/
structure CellsOptCert.Read where
  bytes : ByteArray
  cert : CellsOptCert
  read : CellsOptCert.ofBytes bytes = .ok cert

/-- Producer read-back for `CellsOptCert`, enforcing every verifier codec bound. -/
def CellsOptCert.readBack (c : CellsOptCert) : Except Err CellsOptCert.Read :=
  let bytes := c.toBytes
  match h : CellsOptCert.ofBytes bytes with
  | .ok d => .ok ⟨bytes, d, h⟩
  | .error e => .error e

private def ownCellsSample : IxCC.Own.Plain.Certificate.Proposal :=
  { format := .natCells, bodies := .node (some (.seq [.bind] .ret)) .leaf .leaf
    borrows := .node (some [true]) .leaf .leaf }

#guard (decodeCells (encodeCells { base := {}, own := ownCellsSample })).isOk
#guard (decodeCellsOpt (encodeCellsOpt
  { cells := { base := {}, own := ownCellsSample }, trace := [] })).isOk
#guard (decodeCells (encodeCellsOpt
  { cells := { base := {}, own := ownCellsSample }, trace := [] })).isOk == false
#guard (decodeCellsOpt (encodeCells { base := {}, own := ownCellsSample })).isOk == false
#guard (decodeCells (RcReplay.Cert.toBytes { base := {}, own := ownCellsSample })).isOk == false
#guard (decodeCells ByteArray.empty).isOk == false
#guard (decodeCellsOpt ByteArray.empty).isOk == false

end IxCC.Recheck.RcReplay
