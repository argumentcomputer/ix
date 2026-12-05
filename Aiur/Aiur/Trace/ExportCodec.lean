import Aiur.Trace.Export
import Aiur.Tiling.IxaTraceCodec

/-!
# Pure Lean Binary Codec & Round-Trip Proofs for `Aiur.Trace.Export` (`S7-07`)

Provides a standalone pure `Reader` monad (`ByteArray × Nat → Except String (α × Nat)`)
matching `Aiur.Trace.Export`'s Ixon wire primitives (`getU8`, `getU32`, `getU64`, `getString`,
`getList`, `getField`), pure decoders mirroring every trace-section serializer (`decodeArithExpr`,
`decodeWire`, `decodeSend`, `decodeMemLookup`, `decodeChip`, `decodeDepthPlan`, `decodeDepth`,
`decodeGroupLayout`, `decodeGroup`, `decodeVecEntry`, `decodeTraceHeader`, `decodeTraceSection`
for both v3 and vectorized v4 trace sections), and machine-checked round-trip theorems with
zero `sorry` and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Aiur.Trace.ExportCodec

open Aiur Aiur.Ixon Aiur.Circuit Aiur.Optimized Aiur.Execution Aiur.Execution.Codec
open Aiur.Tiling.Ixa Aiur.Trace

/-! ## 1. Pure `Reader` Monad & Bridge to `Ixon.GetM` -/

/-- Pure binary reader over `(bytes, offset)` returning `(value, nextOffset)` or an error. -/
def Reader (α : Type) : Type := ByteArray × Nat → Except String (α × Nat)

namespace Reader

/-- Pure value without advancing the offset. -/
protected def pure {α : Type} (a : α) : Reader α := fun (_, pos) => .ok (a, pos)

/-- Sequential reader composition threading the cursor offset. -/
protected def bind {α β : Type} (r : Reader α) (f : α → Reader β) : Reader β := fun (bs, pos) =>
  match r (bs, pos) with
  | .ok (a, pos') => f a (bs, pos')
  | .error e => .error e

/-- Fail with an error message. -/
protected def throw {α : Type} (msg : String) : Reader α := fun _ => .error msg

instance : Monad Reader where
  pure := Reader.pure
  bind := Reader.bind

instance : MonadExcept String Reader where
  throw := Reader.throw
  tryCatch r h := fun s =>
    match r s with
    | .ok v => .ok v
    | .error e => h e s

/-- Run a `Reader` starting at `pos` (default `0`). -/
def run {α : Type} (r : Reader α) (bs : ByteArray) (pos : Nat := 0) : Except String (α × Nat) :=
  r (bs, pos)

/-- Run a `Reader` from offset `0`, failing closed if any trailing bytes remain. -/
def runExact {α : Type} (r : Reader α) (bs : ByteArray) : Except String α :=
  match r (bs, 0) with
  | .ok (a, pos) =>
      if pos == bs.size then .ok a
      else .error s!"export-codec: {bs.size - pos} trailing bytes at offset {pos}"
  | .error e => .error e

/-- Lift an `Ixon.GetM` reader into `Reader`. -/
def ofGetM {α : Type} (g : Ixon.GetM α) : Reader α := fun (bs, pos) =>
  match g.run ⟨bs, pos⟩ with
  | .ok a c => .ok (a, c.pos)
  | .error e _ => .error e

/-- Lower a `Reader` into `Ixon.GetM`. -/
def toGetM {α : Type} (r : Reader α) : Ixon.GetM α := fun c =>
  match r (c.bytes, c.pos) with
  | .ok (a, pos') => .ok a { c with pos := pos' }
  | .error e => .error e c

/-- Specification predicate: `r`, started at bytes `enc`, returns `x` and advances by `enc.length`. -/
def ReadsSpec {α : Type} (r : Reader α) (enc : List UInt8) (x : α) : Prop :=
  ∀ bs pos, At bs pos enc → r (bs, pos) = .ok (x, pos + enc.length)

theorem ofGetM_reads {α : Type} {g : Ixon.GetM α} {enc : List UInt8} {x : α}
    (h : Reads g enc x) : ReadsSpec (ofGetM g) enc x := by
  intro bs pos hat
  simp only [ofGetM, h bs pos hat]

theorem toGetM_reads {α : Type} {r : Reader α} {enc : List UInt8} {x : α}
    (h : ReadsSpec r enc x) : Reads (toGetM r) enc x := by
  intro bs pos hat
  simp only [EStateM.run, toGetM, h bs pos hat]

theorem reads_of_toGetM_ofGetM {α : Type} {g : Ixon.GetM α} {enc : List UInt8} {x : α}
    (h : Reads g enc x) : Reads (toGetM (ofGetM g)) enc x :=
  toGetM_reads (ofGetM_reads h)

theorem runExact_of_readsSpec {α : Type} {r : Reader α} {bs : ByteArray} {x : α}
    (h : ReadsSpec r bs.data.toList x) : runExact r bs = .ok x := by
  have hat : At bs 0 bs.data.toList := ⟨Nat.zero_le _, [], by simp⟩
  have hr := h bs 0 hat
  have hlen : 0 + bs.data.toList.length = bs.size := by
    rw [Nat.zero_add, Array.length_toList]; rfl
  simp only [runExact, hr, hlen, beq_self_eq_true, ↓reduceIte]

theorem runExact_of_reads {α : Type} {g : Ixon.GetM α} {bs : ByteArray} {x : α}
    (h : Reads g bs.data.toList x) : runExact (ofGetM g) bs = .ok x :=
  runExact_of_readsSpec (ofGetM_reads h)

private theorem emptyCap_data_toList :
    (ByteArray.emptyWithCapacity 65536).data.toList = [] := rfl

private theorem emptyCapShift_data_toList :
    (ByteArray.emptyWithCapacity (1 <<< 16)).data.toList = [] := rfl

theorem runExact_of_rt {α : Type} {p : PutM Unit} {g : Ixon.GetM α} {x : α}
    (hrt : RT p g x) {bs : ByteArray} (hrun : Ixon.run p = .ok bs) :
    runExact (ofGetM g) bs = .ok x := by
  unfold Ixon.run at hrun
  split at hrun
  case h_2 => cases hrun
  rename_i u b hput
  cases hrun
  obtain ⟨e, he, hr⟩ := hrt (ByteArray.emptyWithCapacity 65536) bs hput
  have hbytes : bs.data.toList = e := by
    rw [he, ByteArray.data_append, Array.toList_append, emptyCap_data_toList, List.nil_append,
      List.toList_toArray]
  exact runExact_of_reads (hbytes ▸ hr)

end Reader

/-! ## 2. Binary Primitives Matching `Aiur.Trace.Export` -/

/-- Write one raw byte. -/
def putU8 (b : UInt8) : PutM Unit := Ixon.u8 b

/-- Write an unsigned 32-bit integer in Ixon TagN format (as used by `Export.lean`). -/
def putU32 (x : UInt32) : PutM Unit := Ixon.nat x.toNat

/-- Write an unsigned 64-bit integer in Ixon TagN format (as used by `Export.lean`). -/
def putU64 (x : UInt64) : PutM Unit := Ixon.nat x.toNat

/-- Write a length-prefixed UTF-8 string. -/
def putString (s : String) : PutM Unit := Ixon.str s

/-- Write a length-prefixed list. -/
def putList {α : Type} (xs : List α) (item : α → PutM Unit) : PutM Unit := Ixon.list xs item

/-- Write a field scalar under `encoding` and `modulus`. -/
def putField (encoding : FieldEncoding) (modulus v : Nat) : PutM Unit :=
  encoding.putScalar modulus v

/-- Read one raw byte. -/
def getU8 : Reader UInt8 := Reader.ofGetM Ixon.getU8

/-- Read an Ixon TagN natural number (`< 2^64`). -/
def getNat : Reader Nat := Reader.ofGetM Ixon.getNat

private def getU32M : Ixon.GetM UInt32 := do
  let n ← Ixon.getNat
  unless n < 2 ^ 32 do Ixon.fail s!"u32 value {n} out of range"
  return n.toUInt32

/-- Read an unsigned 32-bit integer in Ixon TagN format, rejecting values `≥ 2^32`. -/
def getU32 : Reader UInt32 := Reader.ofGetM getU32M

private def getU64M : Ixon.GetM UInt64 := do
  let n ← Ixon.getNat
  unless n < 2 ^ 64 do Ixon.fail s!"u64 value {n} out of range"
  return n.toUInt64

/-- Read an unsigned 64-bit integer in Ixon TagN format. -/
def getU64 : Reader UInt64 := Reader.ofGetM getU64M

/-- Read a length-prefixed UTF-8 string. -/
def getString : Reader String := Reader.ofGetM Ixon.getString

/-- Read a length-prefixed list of elements using `item`. -/
def getList {α : Type} (item : Reader α) : Reader (List α) :=
  Reader.ofGetM (Aiur.Tiling.Ixa.getList (Reader.toGetM item))

private def getFieldM (encoding : FieldEncoding) (modulus : Nat) : Ixon.GetM Nat := do
  let v ← Aiur.Tiling.Ixa.getScalar (encoding == .wide)
  unless v < modulus do Ixon.fail s!"field scalar {v} is not below modulus {modulus}"
  return v

/-- Read a canonical field scalar below `modulus` under `encoding`. -/
def getField (encoding : FieldEncoding) (modulus : Nat) : Reader Nat :=
  Reader.ofGetM (getFieldM encoding modulus)

/-- Read `n` raw bytes verbatim. -/
def getRawBytes (n : Nat) : Reader ByteArray := Reader.ofGetM (Ixon.getRaw n)

/-! ## 3. Primitive Round-Trip Theorems -/

theorem rt1_u8 (b : UInt8) : RT1 (putU8 b) Ixon.getU8 b := by
  intro buf buf' h
  exact ⟨[b], u8_writes b buf buf' h, by simp, getU8_reads b⟩

theorem getU8_putU8 (b : UInt8) :
    (Ixon.run (putU8 b) >>= Reader.runExact getU8) = .ok b := by
  have hrun : Ixon.run (putU8 b) = .ok ((ByteArray.emptyWithCapacity 65536).push b) := rfl
  rw [hrun]
  exact Reader.runExact_of_rt (rt1_u8 b).rt hrun

theorem rt1_u32 (x : UInt32) : RT1 (putU32 x) getU32M x := by
  unfold putU32 getU32M
  have hlt : x.toNat < 2 ^ 32 := x.toFin.isLt
  refine rt1_map (rt1_nat x.toNat) ?_
  have hto : x.toNat.toUInt32 = x := UInt32.ofNat_toNat
  simp only [hlt, ↓reduceIte, pure_bind, hto]

theorem getU32_putU32 (x : UInt32) :
    (Ixon.run (putU32 x) >>= Reader.runExact getU32) = .ok x := by
  have hlt : x.toNat < 18446744073709551616 := Nat.lt_trans x.toFin.isLt (by decide)
  have hrun : Ixon.run (putU32 x) =
      .ok (tagN0 (ByteArray.emptyWithCapacity (1 <<< 16)) x.toNat.toUInt64) := by
    unfold Ixon.run putU32 Ixon.nat
    simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, hlt, ↓reduceIte]
  rw [hrun]
  exact Reader.runExact_of_rt (rt1_u32 x).rt hrun

theorem rt1_u64 (x : UInt64) : RT1 (putU64 x) getU64M x := by
  unfold putU64 getU64M
  have hlt : x.toNat < 2 ^ 64 := x.toFin.isLt
  refine rt1_map (rt1_nat x.toNat) ?_
  have hto : x.toNat.toUInt64 = x := UInt64.ofNat_toNat
  simp only [hlt, ↓reduceIte, pure_bind, hto]

theorem getU64_putU64 (x : UInt64) :
    (Ixon.run (putU64 x) >>= Reader.runExact getU64) = .ok x := by
  have hlt : x.toNat < 18446744073709551616 := x.toFin.isLt
  have hrun : Ixon.run (putU64 x) =
      .ok (tagN0 (ByteArray.emptyWithCapacity (1 <<< 16)) x.toNat.toUInt64) := by
    unfold Ixon.run putU64 Ixon.nat
    simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, hlt, ↓reduceIte]
  rw [hrun]
  exact Reader.runExact_of_rt (rt1_u64 x).rt hrun

theorem getString_putString (s : String) {bs : ByteArray}
    (h : Ixon.run (putString s) = .ok bs) :
    Reader.runExact getString bs = .ok s :=
  Reader.runExact_of_rt (rt1_str s).rt h

theorem getList_putList {α β : Type} {xs : List α} {item : α → PutM Unit}
    {dec : Reader β} {f : α → β}
    (hitem : ∀ x ∈ xs, RT1 (item x) (Reader.toGetM dec) (f x))
    {bs : ByteArray} (h : Ixon.run (putList xs item) = .ok bs) :
    Reader.runExact (getList dec) bs = .ok (xs.map f) :=
  Reader.runExact_of_rt (rt1_list hitem).rt h

theorem getField_putField (encoding : FieldEncoding) (modulus v : Nat) (hv : v < modulus)
    {bs : ByteArray} (h : Ixon.run (putField encoding modulus v) = .ok bs) :
    Reader.runExact (getField encoding modulus) bs = .ok v := by
  have hrt : RT1 (putField encoding modulus v) (getFieldM encoding modulus) v := by
    unfold putField getFieldM
    have hsc : RT1 (encoding.putScalar modulus v)
        (Aiur.Tiling.Ixa.getScalar (encoding == .wide)) v := by
      cases encoding with
      | narrow => exact rt1_narrow modulus v
      | wide => exact rt1_wide modulus v
    refine rt1_map hsc ?_
    simp only [hv, ↓reduceIte, pure_bind]
  exact Reader.runExact_of_rt hrt.rt h

/-! ## 4. Decoders Mirroring `Aiur.Trace.Export`'s Serializers -/

section Decoders

variable {F : Type} [NatCast F]

/-- Decode a polynomial node pool (`Trace.withNodesWithEncoding` prefix). -/
def decodeNodePool (encoding : FieldEncoding) (modulus : Nat) : Reader (Array (ArithExpr F)) :=
  Reader.ofGetM (Aiur.Tiling.Ixa.getNodes (F := F) (encoding == .wide) modulus)

/-- Decode a single polynomial root index against an already-decoded node pool (`Trace.putPolynomial`). -/
def decodeArithExpr (pool : Array (ArithExpr F)) : Reader (ArithExpr F) :=
  Reader.ofGetM (Aiur.Tiling.Ixa.getPoly pool)

/-- Decode wire column indices (`nats (chip.inputs.flatMap WireValue.words)` / `send.result.words`). -/
def decodeWire : Reader (List Nat) :=
  Reader.ofGetM Aiur.Tiling.Ixa.getNats

/-- Decode wire expression words (`listP chip.output.words poly` / `send.args`). -/
def decodeWireExprs (pool : Array (ArithExpr F)) : Reader (List (ArithExpr F)) :=
  Reader.ofGetM (Aiur.Tiling.Ixa.getPolys pool)

private def getSendM (pool : Array (ArithExpr F)) : Ixon.GetM (ISend F) := do
  let channel ← Ixon.getString
  let args ← Aiur.Tiling.Ixa.getPolys pool
  let result ← Aiur.Tiling.Ixa.getNats
  let enable ← Aiur.Tiling.Ixa.getPoly pool
  return ⟨channel, args, result, enable⟩

/-- Decode one circuit send record (`Trace.putChip` send item). -/
def decodeSend (pool : Array (ArithExpr F)) : Reader (ISend F) :=
  Reader.ofGetM (getSendM pool)

private def getMemLookupM (pool : Array (ArithExpr F)) : Ixon.GetM (IMemory F) := do
  let type ← Execution.getTy
  let address ← Aiur.Tiling.Ixa.getPoly pool
  let values ← Aiur.Tiling.Ixa.getPolys pool
  let enable ← Aiur.Tiling.Ixa.getPoly pool
  return ⟨type, address, values, enable⟩

/-- Decode one circuit memory-lookup record (`Trace.putChip` memory item). -/
def decodeMemLookup (pool : Array (ArithExpr F)) : Reader (IMemory F) :=
  Reader.ofGetM (getMemLookupM pool)

/-- Decode one activated circuit record against a shared node pool (`Trace.putChip`). -/
def decodeChip (pool : Array (ArithExpr F)) : Reader (IChip F) :=
  Reader.ofGetM (Aiur.Tiling.Ixa.getChipRecord pool)

private def getStandaloneChipM (encoding : FieldEncoding) (modulus : Nat) : Ixon.GetM (IChip F) := do
  let pool ← Aiur.Tiling.Ixa.getNodes (F := F) (encoding == .wide) modulus
  Aiur.Tiling.Ixa.getChipRecord pool

/-- Decode a self-contained node-pooled chip record (`withNodesWithEncoding ... (putChip ...)`). -/
def decodeStandaloneChip (encoding : FieldEncoding) (modulus : Nat) : Reader (IChip F) :=
  Reader.ofGetM (getStandaloneChipM encoding modulus)

/-- Decode a chip's depth-plan metadata (`Trace.putDepth`). -/
def decodeDepthPlan : Reader IDepth := Reader.ofGetM Aiur.Tiling.Ixa.getIDepth

/-- Alias for `decodeDepthPlan` matching `Trace.putDepth`. -/
abbrev decodeDepth : Reader IDepth := decodeDepthPlan

/-- Decode one checked function group layout against a shared node pool (`Trace.putGroup`). -/
def decodeGroupLayout (pool : Array (ArithExpr F)) : Reader (IGroup F) :=
  Reader.ofGetM (Aiur.Tiling.Ixa.getIGroup pool)

private def getStandaloneGroupM (encoding : FieldEncoding) (modulus : Nat) : Ixon.GetM (IGroup F) := do
  let pool ← Aiur.Tiling.Ixa.getNodes (F := F) (encoding == .wide) modulus
  Aiur.Tiling.Ixa.getIGroup pool

/-- Decode a self-contained node-pooled group record (`withNodesWithEncoding ... (putGroup ...)`). -/
def decodeGroup (encoding : FieldEncoding) (modulus : Nat) : Reader (IGroup F) :=
  Reader.ofGetM (getStandaloneGroupM encoding modulus)

private def getVecEntryM : Ixon.GetM (String × Nat) := do
  let name ← Ixon.getString
  let lanes ← Ixon.getNat
  return (name, lanes)

/-- Decode one horizontal vectorization entry `(chip_name, lanes)` (`Trace.putVectorizedEntry`). -/
def decodeVecEntry : Reader (String × Nat) := Reader.ofGetM getVecEntryM

/-- Decoded trace section header (`version`, scalar encoding width, `modulus`, and depth `limbs`). -/
structure TraceHeader where
  version : Nat
  wide : Bool
  modulus : Nat
  limbs : List Nat
  deriving Repr, BEq, DecidableEq

/-- Encode a trace section header `(version, modulus, limbs)` exactly as `serializeTraceSection`
and `serializeVectorizedTraceSection` do. -/
def putTraceHeader (encoding : FieldEncoding) (version modulus : Nat) (limbs : List Nat) :
    PutM Unit := do
  Ixon.nat version
  encoding.putModulus modulus
  Ixon.nats limbs

private def getTraceHeaderM (encoding : FieldEncoding) : Ixon.GetM TraceHeader := do
  let version ← Ixon.getNat
  unless version == planVersion || version == planVersionVectorized do
    Ixon.fail s!"unsupported trace plan version {version}"
  let wide := encoding == .wide
  let modulus ← Aiur.Tiling.Ixa.getScalar wide
  let limbs ← Aiur.Tiling.Ixa.getNats
  return { version, wide, modulus, limbs }

/-- Decode a v3 or v4 trace section header `(version, modulus, limbs)`. -/
def decodeTraceHeader (encoding : FieldEncoding) : Reader TraceHeader :=
  Reader.ofGetM (getTraceHeaderM encoding)

/-- Complete decoded trace section supporting both `planVersion = 3` (empty `vectorized`)
and `planVersionVectorized = 4` (trailing `vectorized` entries). -/
structure DecodedTraceSection (F : Type) where
  header : TraceHeader
  plans : List (IPlan F)
  chips : List (IChip F × IDepth)
  groups : List (IGroup F)
  vectorized : List (String × Nat)

private def getTraceSectionM (encoding : FieldEncoding) (expectedModulus : Nat) :
    Ixon.GetM (DecodedTraceSection F) := do
  let header ← getTraceHeaderM encoding
  unless header.modulus == expectedModulus do
    Ixon.fail s!"trace modulus {header.modulus} is not {expectedModulus}"
  let pool ← Aiur.Tiling.Ixa.getNodes (F := F) header.wide expectedModulus
  let plans ← Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getIPlan pool)
  let chips ← Aiur.Tiling.Ixa.getList do
    return (← Aiur.Tiling.Ixa.getChipRecord pool, ← Aiur.Tiling.Ixa.getIDepth)
  let groups ← Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getIGroup pool)
  let vectorized ←
    if header.version == planVersionVectorized then
      Aiur.Tiling.Ixa.getList getVecEntryM
    else
      pure []
  return { header, plans, chips, groups, vectorized }

/-- Pure Lean decoder for complete v3 and v4 trace sections emitted by `Aiur.Trace.Export`. -/
def decodeTraceSection (encoding : FieldEncoding) (expectedModulus : Nat) :
    Reader (DecodedTraceSection F) :=
  Reader.ofGetM (getTraceSectionM (F := F) encoding expectedModulus)

end Decoders

/-! ## 5. Exact Record & Section Round-Trip Theorems -/

/-- Exact `RT1` round-trip for a single vectorization entry `(name, lanes)`. -/
theorem rt1_vecEntry (name : String) (lanes : Nat) :
    RT1 (putVectorizedEntry name lanes) getVecEntryM (name, lanes) := by
  unfold putVectorizedEntry getVecEntryM
  exact rt1_bind_l (rt1_str name) (rt_map (rt1_nat lanes).rt rfl)

/-- **Round-Trip Theorem (`decodeVecEntry_putVecEntry`):**
decoding a serialized `Trace.putVectorizedEntry name lanes` recovers `(name, lanes)` exactly. -/
theorem decodeVecEntry_putVecEntry (name : String) (lanes : Nat) {bs : ByteArray}
    (h : Ixon.run (putVectorizedEntry name lanes) = .ok bs) :
    Reader.runExact decodeVecEntry bs = .ok (name, lanes) :=
  Reader.runExact_of_rt (rt1_vecEntry name lanes).rt h

/-- **Round-Trip Theorem (`decodeVectorization_encodeVectorizationEntries`):**
any standalone `IXAIURV\0` overlay produced by `encodeVectorizationEntries` decodes back
through `decodeVectorization` to the exact input list `entries`. -/
theorem decodeVectorization_encodeVectorizationEntries (entries : List (String × Nat))
    {bs : ByteArray} (h : encodeVectorizationEntries entries = .ok bs) :
    decodeVectorization bs = .ok entries := by
  have hmagic : Artifact.vectorizationMagic.size = 8 := rfl
  unfold encodeVectorizationEntries at h
  unfold decodeVectorization Ixon.decode
  generalize hget : (do
    let magic ← Ixon.getRaw Artifact.vectorizationMagic.size
    unless magic.data == Artifact.vectorizationMagic.data do
      Ixon.fail "expected IXAIURV vectorization overlay header"
    let version ← Ixon.getNat
    unless version == Artifact.formatVersion do
      Ixon.fail s!"unsupported vectorization overlay version {version} (expected {Artifact.formatVersion})"
    let entries ← Ixon.getArray do
      let name ← Ixon.getString
      let lanes ← Ixon.getNat
      return (name, lanes)
    return entries.toList : Ixon.GetM (List (String × Nat))) = getOverlay
  have hrt : RT (do
      Ixon.raw Artifact.vectorizationMagic
      Ixon.nat Artifact.formatVersion
      Ixon.list entries fun (name, lanes) => putVectorizedEntry name lanes) getOverlay entries := by
    rw [← hget]
    refine rt_bind (rt1_raw8 Artifact.vectorizationMagic hmagic).rt ?_
    simp only [beq_self_eq_true, ↓reduceIte]
    refine rt_skip (reads_pure ()) (rt_bind (rt1_nat Artifact.formatVersion).rt ?_)
    simp only [beq_self_eq_true, ↓reduceIte]
    refine rt_skip (reads_pure ()) ?_
    have hlist : RT1 (Ixon.list entries fun (name, lanes) => putVectorizedEntry name lanes)
        (Ixon.getArray getVecEntryM) entries.toArray := by
      have h1 := rt1_list (xs := entries) (f := id)
        (item := fun p => putVectorizedEntry p.1 p.2)
        (g := getVecEntryM) (fun p _ => rt1_vecEntry p.1 p.2)
      intro b b' hp
      obtain ⟨e, he, hne, hr⟩ := h1 b b' hp
      refine ⟨e, he, hne, ?_⟩
      intro buf pos hat
      have hr' := hr buf pos hat
      simp only [Aiur.Tiling.Ixa.getList, EStateM.run, bind, EStateM.bind, pure, EStateM.pure] at hr' ⊢
      cases hga : Ixon.getArray getVecEntryM ⟨buf, pos⟩ with
      | error err c => simp [hga] at hr'
      | ok arr c =>
          simp only [hga, EStateM.Result.ok.injEq] at hr'
          obtain ⟨harr, hc⟩ := hr'
          subst hc
          have hEq : arr = entries.toArray := by
            have hto := congrArg List.toArray harr
            simpa using hto
          simp [hEq]
    exact rt_map hlist.rt (by simp)
  have hrun := Reader.runExact_of_rt hrt h
  simp only [Reader.runExact, Reader.ofGetM] at hrun
  cases hdec : getOverlay.run { bytes := bs } with
  | error e c => simp [hdec] at hrun
  | ok a c =>
      simp only [hdec] at hrun
      split at hrun
      · rename_i hpos
        simp only [Except.ok.injEq] at hrun
        subst hrun
        simp [hpos]
      · cases hrun

private theorem list_map_eq_any {α β : Type} (xs : List α) (h : α → β) (f : β → PutM Unit)
    (g : α → PutM Unit) (pt : ∀ a, f (h a) = g a) :
    Ixon.list (xs.map h) f = Ixon.list xs g := by
  have heq : (fun a => f (h a)) = g := funext pt
  subst heq
  simp [Ixon.list, List.foldlM_map]

private theorem putDepth_eq_any {F : Type} (cfg : Depth.Config) (source : Chip F) :
    putDepth cfg source = putIDepth (IDepth.of cfg source) := by
  simp only [putDepth, putIDepth, IDepth.of]
  congr 1
  funext _
  congr 1
  funext _
  refine (list_map_eq_any _ _ _ _ ?_).symm
  intro ⟨kind, column⟩
  cases kind <;> simp [slotCode]

/-- **Round-Trip Theorem (`decodeDepth_putDepth`):**
decoding a serialized `Trace.putDepth cfg source` recovers `IDepth.of cfg source` exactly. -/
theorem decodeDepth_putDepth {F : Type} (cfg : Depth.Config) (source : Chip F)
    {bs : ByteArray} (h : Ixon.run (putDepth cfg source) = .ok bs) :
    Reader.runExact decodeDepth bs = .ok (IDepth.of cfg source) := by
  rw [putDepth_eq_any] at h
  exact Reader.runExact_of_rt (rt1_depth (IDepth.of cfg source) (depth_valid cfg source)).rt h

/-- Helper: running `withNodesWithEncoding` on any `RTP` pool writer produces bytes read back
by `getNodes` followed by the pool record reader `G`. -/
theorem runExact_withNodes_rtp {F α : Type} [NatCast F]
    {encoding : FieldEncoding} {modulus : Nat}
    {p : PoolM Unit} {G : Array (ArithExpr F) → Ixon.GetM α} {x : α}
    (hp : RTP true encoding modulus p G x)
    {bs : ByteArray}
    (h : Ixon.run (withNodesWithEncoding encoding p (some modulus)) = .ok bs) :
    Reader.runExact (Reader.ofGetM (do
      let pool ← Aiur.Tiling.Ixa.getNodes (F := F) (encoding == .wide) modulus
      G pool)) bs = .ok x := by
  unfold Ixon.run at h
  split at h
  case h_2 => cases h
  rename_i u b hw
  cases h
  obtain ⟨pool, inner, hb, hcount, hbeq⟩ := withNodes_ok hw
  obtain ⟨E, e, _, good, hinner, _, hr⟩ :=
    hp #[] { fieldEncoding := encoding, modulus := some modulus }
      (ByteArray.emptyWithCapacity 65536) pool inner
      (nodesGood_empty encoding modulus) hb
  have hinnerBytes : inner.data.toList = e := by
    rw [hinner, ByteArray.data_append, Array.toList_append, Reader.emptyCap_data_toList,
      List.nil_append, List.toList_toArray]
  have hbBytes : bs.data.toList = (tagBytes E.size ++ pool.bytes.data.toList) ++ e := by
    rw [hbeq, ByteArray.data_append, Array.toList_append, Reader.emptyCapShift_data_toList,
      List.nil_append, List.toList_toArray, ← good.count, hinnerBytes]
  have hsize : E.size < 2 ^ 64 := good.count ▸ hcount
  have hreads : Reads (do
      let pool ← Aiur.Tiling.Ixa.getNodes (F := F) (encoding == .wide) modulus
      G pool) bs.data.toList x := by
    rw [hbBytes]
    exact reads_bind (getNodes_reads good hsize) (hr E (ext_refl E))
  exact Reader.runExact_of_reads hreads

/-- **Round-Trip Theorem (`decodeChip_putChip`):**
decoding a node-pooled `Trace.putChip encode chip` recovers `IChip.ofChip chip` exactly. -/
theorem decodeChip_putChip {F : Type} [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    (hcast : ∀ x, ((encode x : Nat) : F) = x) (hlt : ∀ x, encode x < modulus)
    (chip : Chip F) {bs : ByteArray}
    (h : Ixon.run (withNodesWithEncoding encoding (putChip encode chip) (some modulus)) = .ok bs) :
    Reader.runExact (decodeStandaloneChip (F := F) encoding modulus) bs = .ok (IChip.ofChip chip) :=
  runExact_withNodes_rtp (rtp_putChip hcast hlt chip) h

/-- Exact `RTP` round-trip for `putIGroup` / `getIGroup` recovering the exact `IGroup F`. -/
theorem rtp_group {F : Type} [NatCast F] {enc : FieldEncoding} {m : Nat} {encode : F → Nat}
    (hcast : ∀ x, ((encode x : Nat) : F) = x) (hlt : ∀ x, encode x < m)
    (g : IGroup F) :
    RTP true enc m (putIGroup encode g) (Aiur.Tiling.Ixa.getIGroup (F := F)) g := by
  have poly := rtp_poly (enc := enc) hcast hlt
  have polys : ∀ ps : List (ArithExpr F),
      RTP true enc m (listP ps (putPolynomial encode)) Aiur.Tiling.Ixa.getPolys ps := fun ps => by
    change RTP true enc m (listP ps (putPolynomial encode))
      (fun E => Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getPoly E)) ps
    simpa only [List.map_id] using (rtp_listP (xs := ps) (f := id) fun p _ => poly p)
  unfold putIGroup Aiur.Tiling.Ixa.getIGroup
  refine rtp_cons (rtp_lift (rt1_str _))
    (rtp_then (rtp_lift (rt1_nat _))
    (rtp_then (poly _)
    (rtp_then (polys _)
    (rtp_then (polys _) ?_))))
  refine rtp_then (rtp_listP (f := id) fun se _ => ?_) ?_
  · obtain ⟨en, args⟩ := se
    exact rtp_cons (poly en)
      (rtp_map (K := fun _ a => pure (en, a)) (polys args) fun _ => rfl).weaken
  refine (rtp_map (rtp_listP (f := id) fun mb _ => ?_) fun _ => by simp).weaken
  refine rtp_cons (rtp_lift (rt1_str _))
    (rtp_then (rtp_lift (rt1_array (f := id) fun c _ => rt1_nat c))
    (rtp_then (rtp_lift (rt1_nat _)) ?_))
  refine (rtp_map (rtp_listP (f := id) fun w _ => ?_) fun _ => by simp).weaken
  obtain ⟨c, v⟩ := w
  exact rtp_cons (rtp_lift (rt1_nat c))
    (rtp_map (K := fun _ a => pure (c, a)) (poly v) fun _ => rfl).weaken

/-- **Round-Trip Theorem (`decodeGroup_putGroup`):**
decoding a node-pooled `Trace.putGroup encode layout` recovers `IGroup.ofLayout layout` exactly. -/
theorem decodeGroup_putGroup {F : Type} [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    (hcast : ∀ x, ((encode x : Nat) : F) = x) (hlt : ∀ x, encode x < modulus)
    (layout : Grouping.Layout F) {bs : ByteArray}
    (h : Ixon.run (withNodesWithEncoding encoding (putGroup encode layout) (some modulus)) = .ok bs) :
    Reader.runExact (decodeGroup (F := F) encoding modulus) bs = .ok (IGroup.ofLayout layout) := by
  rw [putGroup_eq] at h
  exact runExact_withNodes_rtp (rtp_group hcast hlt (IGroup.ofLayout layout)) h

/-- Exact `RT1` round-trip for a v3 or v4 trace section header `(version, modulus, limbs)`. -/
theorem rt1_traceHeader (encoding : FieldEncoding) (version modulus : Nat) (limbs : List Nat)
    (hver : version = planVersion ∨ version = planVersionVectorized) :
    RT1 (putTraceHeader encoding version modulus limbs) (getTraceHeaderM encoding)
      { version, wide := encoding == .wide, modulus, limbs } := by
  have hvBool : (version == planVersion || version == planVersionVectorized) = true := by
    rcases hver with rfl | rfl <;> decide
  unfold putTraceHeader getTraceHeaderM
  refine rt1_bind_l (rt1_nat version) ?_
  simp only [hvBool, ↓reduceIte, pure_bind]
  refine rt_bind (rt1_modulus encoding modulus).rt ?_
  exact rt_map (rt1_nats limbs).rt rfl

/-- **Round-Trip Theorem (`decodeTraceHeader_putTraceHeader`):**
decoding a serialized v3 or v4 trace header recovers `{ version, wide, modulus, limbs }` exactly. -/
theorem decodeTraceHeader_putTraceHeader (encoding : FieldEncoding) (version modulus : Nat)
    (limbs : List Nat) (hver : version = planVersion ∨ version = planVersionVectorized)
    {bs : ByteArray} (h : Ixon.run (putTraceHeader encoding version modulus limbs) = .ok bs) :
    Reader.runExact (decodeTraceHeader encoding) bs =
      .ok { version, wide := encoding == .wide, modulus, limbs } :=
  Reader.runExact_of_rt (rt1_traceHeader encoding version modulus limbs hver).rt h

/-- Helper: full v3 trace section round-trip over an arbitrary pooled `(P, C, G)` body. -/
theorem decodeTraceSection_v3_roundTrip {F : Type} [NatCast F]
    {encoding : FieldEncoding} {modulus : Nat} {limbs : List Nat}
    {P C G : PoolM Unit} {chips : List (IChip F × IDepth)}
    (hP : RTE true encoding modulus P
      (fun E : Array (ArithExpr F) => Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getIPlan E)))
    (hC : RTP true encoding modulus C
      (fun E => Aiur.Tiling.Ixa.getList
        (do return (← Aiur.Tiling.Ixa.getChipRecord E, ← Aiur.Tiling.Ixa.getIDepth))) chips)
    (hG : RTE true encoding modulus G
      (fun E : Array (ArithExpr F) => Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getIGroup E)))
    {tr : ByteArray}
    (h : Ixon.run (do
      Ixon.nat planVersion
      encoding.putModulus modulus
      Ixon.nats limbs
      withNodesWithEncoding encoding (modulus := some modulus) do P; C; G) = .ok tr) :
    ∃ sec : DecodedTraceSection F,
      Reader.runExact (decodeTraceSection (F := F) encoding modulus) tr = .ok sec ∧
      sec.header = { version := planVersion, wide := encoding == .wide, modulus, limbs } ∧
      sec.chips = chips ∧
      sec.vectorized = [] := by
  unfold Ixon.run at h
  split at h
  case h_2 => cases h
  rename_i u b hput
  cases h
  obtain ⟨b₁, h₁, hrest⟩ := bind_unit_ok hput
  obtain ⟨b₂, h₂, hrest⟩ := bind_unit_ok hrest
  obtain ⟨b₃, h₃, h₄⟩ := bind_unit_ok hrest
  obtain ⟨pool, inner, hb, hcount, hb₄⟩ := withNodes_ok h₄
  obtain ⟨E, f₁, f₂, f₃, ps, gs, good, hinner, r₁, r₂, r₃⟩ :=
    body_reads hP hC hG (nodesGood_empty encoding modulus) hb
  obtain ⟨v, hb₁, _, rv⟩ := rt1_nat planVersion _ _ h₁
  obtain ⟨em, hb₂, _, rm⟩ := rt1_modulus encoding modulus _ _ h₂
  obtain ⟨el, hb₃, _, rl⟩ := rt1_nats limbs _ _ h₃
  have hsize : E.size < 2 ^ 64 := good.count ▸ hcount
  have rn := getNodes_reads good hsize
  have hbytes : tr.data.toList =
      (v ++ em ++ el) ++ ((tagBytes E.size ++ pool.bytes.data.toList) ++ (f₁ ++ (f₂ ++ f₃))) := by
    rw [hb₄, hb₃, hb₂, hb₁, hinner, ← good.count]
    simp [ByteArray.data_append, Array.toList_append, Reader.emptyCap_data_toList, List.append_assoc]
  have rh : Reads (getTraceHeaderM encoding) (v ++ em ++ el)
      { version := planVersion, wide := encoding == .wide, modulus, limbs } := by
    unfold getTraceHeaderM
    have hvOr : (planVersion == planVersion || planVersion == planVersionVectorized) = true := by decide
    refine reads_congr (e := v ++ ([] ++ (em ++ (el ++ [])))) ?_ (by simp [List.append_assoc])
    refine reads_bind rv ?_
    simp only [hvOr, ↓reduceIte]
    exact reads_bind (reads_pure ()) (reads_bind rm (reads_bind rl (reads_pure _)))
  let sec : DecodedTraceSection F :=
    { header := { version := planVersion, wide := encoding == .wide, modulus, limbs }
      plans := ps, chips, groups := gs, vectorized := [] }
  refine ⟨sec, ?_, rfl, rfl, rfl⟩
  have hreads : Reads (getTraceSectionM (F := F) encoding modulus) tr.data.toList sec := by
    rw [hbytes]
    unfold getTraceSectionM
    have hvNe4 : (planVersion == planVersionVectorized) = false := by decide
    refine reads_congr (e := (v ++ em ++ el) ++ ([] ++ ((tagBytes E.size ++ pool.bytes.data.toList) ++
      (f₁ ++ (f₂ ++ (f₃ ++ ([] ++ []))))))) ?_ (by simp [List.append_assoc])
    refine reads_bind rh ?_
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    refine reads_bind (reads_pure ()) (reads_bind rn
      (reads_bind r₁ (reads_bind r₂ (reads_bind r₃ ?_))))
    simp only [hvNe4, Bool.false_eq_true, ↓reduceIte]
    exact reads_bind (reads_pure []) (reads_pure sec)
  exact Reader.runExact_of_reads hreads

/-- **Full Trace Section Round-Trip (v3, `exportTraceSection`):**
any trace section emitted by `exportTraceSection` decodes via `decodeTraceSection` with
exact header (`version = 3`, `modulus`, `limbs = cfg.limbs`), exact chips and depth metadata
`IChip.ofChip` / `IDepth.of`, and empty `vectorized` list. -/
theorem decodeTraceSection_v3_exportTraceSection {F : Type} [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    (hcast : ∀ x, ((encode x : Nat) : F) = x) (hlt : ∀ x, encode x < modulus)
    {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {original : Execution.Bytecode F} {cfg : Depth.Config} {measures : Depth.Structural.Plan}
    {bytecode : Execution.Bytecode F}
    {groups : List (String × List String)}
    {replays : Option (List (Except String (Replay F)))}
    {trace : ByteArray}
    (h : exportTraceSection encoding modulus encode program artifact physical original cfg measures
      bytecode groups replays = .ok trace) :
    ∃ sec : DecodedTraceSection F,
      Reader.runExact (decodeTraceSection (F := F) encoding modulus) trace = .ok sec ∧
      sec.header = { version := planVersion, wide := encoding == .wide, modulus, limbs := cfg.limbs } ∧
      sec.chips = ((Depth.system cfg physical.system).chips.zip physical.system.chips).map
        (fun (c, src) => (IChip.ofChip c, IDepth.of cfg src)) ∧
      sec.vectorized = [] := by
  unfold exportTraceSection at h
  obtain ⟨_, _, h⟩ := except_bind_ok' h
  dsimp only at h
  obtain ⟨_, _, h⟩ := except_bind_ok' h
  obtain ⟨plan, _, h⟩ := except_bind_ok' h
  split at h
  case isFalse =>
    obtain ⟨_, h, _⟩ := except_bind_ok' h
    cases h
  obtain ⟨_, _, h⟩ := except_bind_ok' h
  split at h
  case isFalse =>
    obtain ⟨_, h, _⟩ := except_bind_ok' h
    cases h
  obtain ⟨_, _, h⟩ := except_bind_ok' h
  obtain ⟨tr, ht, h⟩ := except_bind_ok' h
  cases h
  refine decodeTraceSection_v3_roundTrip ?_ (rtp_chips hcast hlt cfg _) ?_ ht
  · refine rte_listP fun x _ => ?_
    split
    · refine rte_pure_seq ?_
      cases replays
      · exact rte_pure_bind (ofExcept_pool _) fun _ => rte_plan hcast hlt _ _ _ _ _ _
      · exact rte_pure_bind (ofExcept_pool _) fun _ => rte_plan hcast hlt _ _ _ _ _ _
    · exact rte_throw_seq
  · refine rte_listP fun p _ => ?_
    rw [putGroup_eq]
    exact rte_group hcast hlt _

/-- **Full Vectorized Trace Section Round-Trip (v4):**
any format-v4 trace section written with `putTraceHeader encoding planVersionVectorized`,
a pooled `(plans, chips+depths, groups)` body, and a trailing `list entries putVectorizedEntry`
decodes via `decodeTraceSection` with exact header (`version = 4`), exact chips/depths, and
exact trailing `vectorized = entries`. -/
theorem decodeTraceSection_v4_roundTrip {F : Type} [NatCast F]
    {encoding : FieldEncoding} {modulus : Nat} {limbs : List Nat}
    {P C G : PoolM Unit} {chips : List (IChip F × IDepth)}
    {entries : List (String × Nat)}
    (hP : RTE true encoding modulus P
      (fun E : Array (ArithExpr F) => Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getIPlan E)))
    (hC : RTP true encoding modulus C
      (fun E => Aiur.Tiling.Ixa.getList
        (do return (← Aiur.Tiling.Ixa.getChipRecord E, ← Aiur.Tiling.Ixa.getIDepth))) chips)
    (hG : RTE true encoding modulus G
      (fun E : Array (ArithExpr F) => Aiur.Tiling.Ixa.getList (Aiur.Tiling.Ixa.getIGroup E)))
    {tr : ByteArray}
    (h : Ixon.run (do
      putTraceHeader encoding planVersionVectorized modulus limbs
      withNodesWithEncoding encoding (modulus := some modulus) do P; C; G
      Ixon.list entries fun (name, lanes) => putVectorizedEntry name lanes) = .ok tr) :
    ∃ sec : DecodedTraceSection F,
      Reader.runExact (decodeTraceSection (F := F) encoding modulus) tr = .ok sec ∧
      sec.header = { version := planVersionVectorized, wide := encoding == .wide, modulus, limbs } ∧
      sec.chips = chips ∧
      sec.vectorized = entries := by
  unfold Ixon.run at h
  split at h
  case h_2 => cases h
  rename_i u b hput
  cases h
  obtain ⟨b₁, h₁, hrest⟩ := bind_unit_ok hput
  obtain ⟨b₂, h₂, h₃⟩ := bind_unit_ok hrest
  obtain ⟨eh, hb₁, _, rh⟩ :=
    rt1_traceHeader encoding planVersionVectorized modulus limbs (Or.inr rfl) _ _ h₁
  obtain ⟨pool, inner, hb, hcount, hb₂⟩ := withNodes_ok h₂
  obtain ⟨E, f₁, f₂, f₃, ps, gs, good, hinner, r₁, r₂, r₃⟩ :=
    body_reads hP hC hG (nodesGood_empty encoding modulus) hb
  obtain ⟨ev, hb₃, _, rv⟩ :=
    rt1_list (xs := entries) (f := id)
      (item := fun p => putVectorizedEntry p.1 p.2)
      (g := getVecEntryM) (fun p _ => rt1_vecEntry p.1 p.2) _ _ h₃
  have hsize : E.size < 2 ^ 64 := good.count ▸ hcount
  have rn := getNodes_reads good hsize
  have hbytes : tr.data.toList =
      eh ++ (((tagBytes E.size ++ pool.bytes.data.toList) ++ (f₁ ++ (f₂ ++ (f₃ ++ ev))))) := by
    rw [hb₃, hb₂, hb₁, hinner, ← good.count]
    simp [ByteArray.data_append, Array.toList_append, Reader.emptyCap_data_toList, List.append_assoc]
  let sec : DecodedTraceSection F :=
    { header := { version := planVersionVectorized, wide := encoding == .wide, modulus, limbs }
      plans := ps, chips, groups := gs, vectorized := entries }
  refine ⟨sec, ?_, rfl, rfl, rfl⟩
  have hreads : Reads (getTraceSectionM (F := F) encoding modulus) tr.data.toList sec := by
    rw [hbytes]
    unfold getTraceSectionM
    refine reads_congr (e := eh ++ ([] ++ ((tagBytes E.size ++ pool.bytes.data.toList) ++
      (f₁ ++ (f₂ ++ (f₃ ++ (ev ++ []))))))) ?_ (by simp [List.append_assoc])
    refine reads_bind rh ?_
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    refine reads_bind (reads_pure ()) (reads_bind rn
      (reads_bind r₁ (reads_bind r₂ (reads_bind r₃ ?_))))
    exact reads_bind (by simpa using rv) (reads_pure sec)
  exact Reader.runExact_of_reads hreads

/-! ## 6. Concrete Compile-Time Round-Trip `#guard` Checks & Axiom Pins -/

section SelfTests

private abbrev TestF := Library.U32.Goldilocks.F
private abbrev testMod : Nat := Library.U32.Goldilocks.modulus

private def sampleChip : Chip TestF where
  name := "demo_chip"
  inputs := [⟨.field, [0]⟩, ⟨.field, [1]⟩]
  output := ⟨.field, [.add (.var 0) (.var 1)]⟩
  numVars := 3
  constraints := [.sub (.var 2) (.mul (.var 0) (.var 1))]
  sends := [⟨"callee", [⟨.field, [.var 0]⟩], ⟨.field, [2]⟩, .const 1⟩]
  memory := [⟨.var 0, ⟨.tuple [.field, .field], [.var 1, .var 2]⟩, .const 1⟩]

private def sampleDepthCfg : Depth.Config where
  limbs := [16, 8]
  ranks := [("demo_chip", 2)]
  plans := [("demo_chip", { recursive := true, slots := [.plain, .exact, .gap, .external] })]

private def sampleGroupLayout : Grouping.Layout TestF where
  name := "demo_group"
  width := 5
  members := [⟨"demo_chip", #[0, 1, 2, 3], 4, [(1, .add (.var 0) (.const 7))], sampleChip, [], #[]⟩]
  receive := [.const 1, .var 0]
  sends := [⟨.var 4, [.const 2, .var 1]⟩]

-- Primitive U8 / U32 / U64 / String / List / Field round-trips
#guard (Ixon.run (putU8 0) >>= Reader.runExact getU8) == .ok 0
#guard (Ixon.run (putU8 255) >>= Reader.runExact getU8) == .ok 255
#guard (Ixon.run (putU32 0) >>= Reader.runExact getU32) == .ok 0
#guard (Ixon.run (putU32 127) >>= Reader.runExact getU32) == .ok 127
#guard (Ixon.run (putU32 128) >>= Reader.runExact getU32) == .ok 128
#guard (Ixon.run (putU32 16512) >>= Reader.runExact getU32) == .ok 16512
#guard (Ixon.run (putU32 82048) >>= Reader.runExact getU32) == .ok 82048
#guard (Ixon.run (putU32 16859264) >>= Reader.runExact getU32) == .ok 16859264
#guard (Ixon.run (putU32 0xFFFFFFFF) >>= Reader.runExact getU32) == .ok 0xFFFFFFFF
#guard (Ixon.run (putU64 0) >>= Reader.runExact getU64) == .ok 0
#guard (Ixon.run (putU64 4311826560) >>= Reader.runExact getU64) == .ok 4311826560
#guard (Ixon.run (putU64 0xFFFFFFFF00000001) >>= Reader.runExact getU64) == .ok 0xFFFFFFFF00000001
#guard (Ixon.run (putU64 0xFFFFFFFFFFFFFFFF) >>= Reader.runExact getU64) == .ok 0xFFFFFFFFFFFFFFFF
#guard (Ixon.run (putString "") >>= Reader.runExact getString) == .ok ""
#guard (Ixon.run (putString "ixvm_step") >>= Reader.runExact getString) == .ok "ixvm_step"
#guard (Ixon.run (putList [1, 128, 65536] Ixon.nat) >>= Reader.runExact (getList getNat)) ==
  .ok [1, 128, 65536]
#guard (Ixon.run (putField .narrow testMod 42) >>= Reader.runExact (getField .narrow testMod)) == .ok 42
#guard (Ixon.run (putField .wide testMod 42) >>= Reader.runExact (getField .wide testMod)) == .ok 42

-- Vectorized entry & header round-trips
#guard (Ixon.run (putVectorizedEntry "narrow8" 4) >>= Reader.runExact decodeVecEntry) ==
  .ok ("narrow8", 4)
#guard (Ixon.run (putVectorizedEntry "chip16" 16) >>= Reader.runExact decodeVecEntry) ==
  .ok ("chip16", 16)
#guard (Ixon.run (putTraceHeader .narrow planVersion testMod [16, 8]) >>=
    Reader.runExact (decodeTraceHeader .narrow)) ==
  .ok { version := 3, wide := false, modulus := testMod, limbs := [16, 8] }
#guard (Ixon.run (putTraceHeader .wide planVersionVectorized testMod [16, 8]) >>=
    Reader.runExact (decodeTraceHeader .wide)) ==
  .ok { version := 4, wide := true, modulus := testMod, limbs := [16, 8] }

-- Depth metadata round-trip check
#guard (match Ixon.run (putDepth sampleDepthCfg sampleChip) >>= Reader.runExact decodeDepth with
  | .ok d =>
      let exp := IDepth.of sampleDepthCfg sampleChip
      d.column == exp.column && d.rank == exp.rank && d.slots == exp.slots
  | .error _ => false) == true

-- Concrete chip round-trip check (narrow & wide node-pooled)
#guard (match Ixon.run (withNodesWithEncoding .narrow (putChip ZMod.val sampleChip) (some testMod)) >>=
    Reader.runExact (decodeStandaloneChip (F := TestF) .narrow testMod) with
  | .ok c =>
      let exp := IChip.ofChip sampleChip
      c.name == exp.name && c.width == exp.width && c.activation == exp.activation &&
      c.inputs == exp.inputs && c.output == exp.output && c.constraints == exp.constraints &&
      c.sends.length == exp.sends.length && c.memory.length == exp.memory.length
  | .error _ => false) == true

#guard (match Ixon.run (withNodesWithEncoding .wide (putChip ZMod.val sampleChip) (some testMod)) >>=
    Reader.runExact (decodeStandaloneChip (F := TestF) .wide testMod) with
  | .ok c =>
      let exp := IChip.ofChip sampleChip
      c.name == exp.name && c.width == exp.width && c.activation == exp.activation &&
      c.inputs == exp.inputs && c.output == exp.output && c.constraints == exp.constraints
  | .error _ => false) == true

-- Concrete group layout round-trip check
#guard (match Ixon.run (withNodesWithEncoding .narrow (putGroup ZMod.val sampleGroupLayout) (some testMod)) >>=
    Reader.runExact (decodeGroup (F := TestF) .narrow testMod) with
  | .ok g =>
      let exp := IGroup.ofLayout sampleGroupLayout
      g.name == exp.name && g.width == exp.width && g.activation == exp.activation &&
      g.constraints == exp.constraints && g.receive == exp.receive &&
      g.sends.length == exp.sends.length && g.members.length == exp.members.length
  | .error _ => false) == true

-- Negative controls: trailing byte & bad plan version rejected fail-closed
#guard (match Ixon.run (putU32 42) with
  | .ok bs => (Reader.runExact getU32 (bs.push 0)).isOk == false
  | .error _ => false) == true
#guard (match Ixon.run (putTraceHeader .narrow 99 testMod []) with
  | .ok bs => (Reader.runExact (decodeTraceHeader .narrow) bs).isOk == false
  | .error _ => false) == true

/-- info: 'Aiur.Trace.ExportCodec.getU32_putU32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms getU32_putU32

/-- info: 'Aiur.Trace.ExportCodec.getU64_putU64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms getU64_putU64

/-- info: 'Aiur.Trace.ExportCodec.getString_putString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms getString_putString

/-- info: 'Aiur.Trace.ExportCodec.getList_putList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms getList_putList

/-- info: 'Aiur.Trace.ExportCodec.decodeVecEntry_putVecEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeVecEntry_putVecEntry

/-- info: 'Aiur.Trace.ExportCodec.decodeVectorization_encodeVectorizationEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeVectorization_encodeVectorizationEntries

/-- info: 'Aiur.Trace.ExportCodec.decodeDepth_putDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeDepth_putDepth

/-- info: 'Aiur.Trace.ExportCodec.decodeChip_putChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeChip_putChip

/-- info: 'Aiur.Trace.ExportCodec.decodeGroup_putGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeGroup_putGroup

/-- info: 'Aiur.Trace.ExportCodec.decodeTraceHeader_putTraceHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeTraceHeader_putTraceHeader

/-- info: 'Aiur.Trace.ExportCodec.decodeTraceSection_v3_exportTraceSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeTraceSection_v3_exportTraceSection

/-- info: 'Aiur.Trace.ExportCodec.decodeTraceSection_v4_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeTraceSection_v4_roundTrip

end SelfTests

end Aiur.Trace.ExportCodec
