import Aiur.Generic.ObserveG
import Aiur.Generic.Refinement.ObsG
import Aiur.Generic.ConstScopeFacts
import Aiur.Generic.SymbolFacts
import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Refine.Transcript.Sample
import IxCCAiur.Compression.Refine.Mmcs.Hash

/-! # Protocol `v6` Oracle Bridge for `ObsFnG` (`Oracle.ObsFnGBridge`)

Instantiates `Aiur.Generic.SourceSemantics.ObsFnG` on the three Protocol `v6` verifier keyed
BLAKE3 entry points (`Transcript::ch_sample8`, `Pcs::leaf_hash_at`, `Mmcs::mmcs_compress`) while
leaving `VkDigest::assert_digest` (`v6VkCv`) and plain `Blake3::hash` / `Blake3::bytes_to_addr`
concrete:

1. **Oracle domain & specification (`v6IsOracle`, `V6Entry`, `V6OracleRel`, `ObsFnV6`):**
   Every oracle step extends the heap, emits a `G`-consistent `OracleTrace` of length at most `1`
   lying strictly in `DomainSep.v6Batch`'s three domains, and matches the `CompressWrapPureG`
   primitive result and `CallsLogBase` query trace on every represented input.
2. **Structural lemmas, primitive refinements, drop-down, and specialization:**
   - `obsFnG_v6_heap_extends`, `obsFnG_v6_traceConsistent`, `obsFnG_v6_allV6Batch`,
     `obsFnG_v6_oracleConsistent`, and `obsFnG_v6_log_length_le`.
   - Drop-in `ObsFnG` twins `ch_sample8_refinesG`, `leaf_hash_at_refinesG`, and
     `mmcs_compress_refinesG` returning `calls = []` and the exact primitive log.
   - `obsFnG_v6_toObsFn_of_no_oracle` and `evalFn_of_obsFnG_v6_no_oracle`.
   - Concrete specialization `v6OracleRel_of_evalFn_keyedDigest` and
     `obsFn_to_obsFnG_v6_keyedDigest` at `G = Cryptix.CertiFRI.P3.Encoding.keyedDigest`.
3. **Static call-graph `v6IsOracle`-freeness (`fnFreeOfV6`, `ClosedSafe`):**
   A decidable reachability check over `Program.functions` (independent of polymorphic type
   arguments, because `Consts.Closed` bodies and `constantExpr` map responses contain no calls
   and plain `instanceName`s preserve the callee template name) dropping any `ObsFnV6` derivation
   of an oracle-free function to `ObsFn` with `log = []` (`obsFnG_toObsFn_of_staticFree`).
4. **Hint-based oracle-gate program transformer (`toOracleGateProgram`, `toOracleGateSource`,
   `toOracleGateWorld`) and non-vacuity:**
   Replaces the bodies of the three oracle entry points with genuine `Aiur.Generic.Expr F`
   hint-and-store gates on channels `"oracle:*"`, lifts any hint-consistent execution
   (`ObsFnWithHints` under `OracleHintRel G`) to `ObsFnV6 s.world G` with a sublist of calls
   (`obsFnWithHints_oracleGateWorld_to_obsFnG_v6`, `obsFnWithHints_oracleGateSource_to_obsFnG_v6`),
   and proves unconditional realizability and non-vacuity (`v6OracleRel_nonvacuous`,
   `oracleGate_mmcs_realizable`, `oracleGate_leaf_realizable`, `oracleGate_ch_sample8_realizable`)
   for every oracle `G : ByteOracleFn`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace Oracle.ObsFnGBridge

open Aiur (Value SourceValue Constant Heap loadValue projectValue evalNeg evalBinOp
  Environment BinOp Assertion EvalError lookupMap)
open Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CallsLogBase
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine (Canon natV natCast_inj u64V u64OfBytes u64Ok_ofBytes U64Ok digestV DigestOk
  RepBytes RepU64 RepNat RepU64List RepNatList RepU64ListList
  u64NodeEnum fieldNodeEnum u64ListNodeEnum)
open Refine.Transcript (ChRep RepWordState)
open Refine.Mmcs (RepDigestP LeafNative)
open Cryptix.CertiFRI.P3 (Digest DomainSep)

/-! ## Section 1: Representation Injectivity and `V6OracleRel` -/

/-- Bytes below `256` cast injectively into Goldilocks `F`. -/
theorem byteCast_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : (a : F) = (b : F)) : a = b :=
  natCast_inj
    (show a < Aiur.Library.U32.Goldilocks.modulus by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    (show b < Aiur.Library.U32.Goldilocks.modulus by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    h

/-- A heap byte stream determines its represented `ByteList` uniquely. -/
theorem repBytes_inj {h : Heap F} {bs₁ bs₂ : ByteList} {ptr : SourceValue F}
    (h₁ : RepBytes h bs₁ ptr) (h₂ : RepBytes h bs₂ ptr) : bs₁ = bs₂ := by
  obtain ⟨l₁, rfl, s₁⟩ := h₁
  obtain ⟨l₂, rfl, s₂⟩ := h₂
  exact congrArg WireBridge.ofBytes
    (Aiur.Library.Bytes.repByteStream_inj Aiur.Library.U32.Goldilocks.compatible s₁ s₂)

/-- A pair of heap byte streams determines its represented `ChallengerState` uniquely. -/
theorem chRep_inj {h : Heap F} {st₁ st₂ : ChallengerState} {ip op : SourceValue F}
    (h₁ : ChRep h st₁ ip op) (h₂ : ChRep h st₂ ip op) : st₁ = st₂ := by
  cases st₁
  cases st₂
  simp only [ChallengerState.mk.injEq]
  exact ⟨repBytes_inj h₁.1 h₂.1, repBytes_inj h₁.2.1 h₂.2.1⟩

/-- Valid `U64Bytes` encode injectively via `u64V`. -/
theorem u64V_inj {x y : U64Bytes} (hx : U64Ok x) (hy : U64Ok y) (h : u64V x = u64V y) :
    x = y := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩
  simp only [u64V, natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [U64Bytes.mk.injEq]
  exact ⟨byteCast_inj hx0 hy0 h0, byteCast_inj hx1 hy1 h1, byteCast_inj hx2 hy2 h2,
    byteCast_inj hx3 hy3 h3, byteCast_inj hx4 hy4 h4, byteCast_inj hx5 hy5 h5,
    byteCast_inj hx6 hy6 h6, byteCast_inj hx7 hy7 h7⟩

/-- Valid `DigestBytes` encode injectively via `digestV`. -/
theorem digestV_inj {a b : DigestBytes} (ha : DigestOk a) (hb : DigestOk b)
    (h : digestV a = digestV b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases ha with ⟨ha0, ha1, ha2, ha3⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3⟩
  simp only [digestV, Value.tuple.injEq, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  simp only [DigestBytes.mk.injEq]
  exact ⟨u64V_inj ha0 hb0 h0, u64V_inj ha1 hb1 h1, u64V_inj ha2 hb2 h2, u64V_inj ha3 hb3 h3⟩

/-- A digest pointer determines its represented `DigestBytes` uniquely. -/
theorem repDigestP_inj {h : Heap F} {a b : DigestBytes} {p : SourceValue F}
    (ha : RepDigestP h a p) (hb : RepDigestP h b p) : a = b := by
  have heq : digestV a = digestV b := Except.ok.inj (ha.1.symm.trans hb.1)
  exact digestV_inj ha.2 hb.2 heq

private theorem u64List_toL_inj : ∀ {a b : U64List}, a.toL = b.toL → a = b
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    simp only [U64List.toL, List.cons.injEq] at h
    rw [h.1, u64List_toL_inj h.2]

private theorem u64ListList_toL_inj : ∀ {a b : U64ListList}, a.toL = b.toL → a = b
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    simp only [U64ListList.toL, List.cons.injEq] at h
    rw [h.1, u64ListList_toL_inj h.2]

private theorem natList_toL_inj : ∀ {a b : NatList}, a.toL = b.toL → a = b
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    simp only [NatList.toL, List.cons.injEq] at h
    rw [h.1, natList_toL_inj h.2]

/-- A represented word list determines its `U64List` uniquely. -/
theorem repU64List_inj {h : Heap F} {a b : U64List} {p : SourceValue F}
    (ha : RepU64List h a p) (hb : RepU64List h b p) : a = b :=
  u64List_toL_inj (Aiur.Library.List.repList_inj
    (fun h₁ h₂ => u64V_inj h₁.2 h₂.2 (h₁.1.symm.trans h₂.1)) ha hb)

/-- Represented row lists determine their `U64ListList` uniquely. -/
theorem repU64ListList_inj {h : Heap F} {a b : U64ListList} {p : SourceValue F}
    (ha : RepU64ListList h a p) (hb : RepU64ListList h b p) : a = b :=
  u64ListList_toL_inj (Aiur.Library.List.repList_inj repU64List_inj ha hb)

/-- A represented list of canonical naturals determines its `NatList` uniquely. -/
theorem repNatList_inj {h : Heap F} {a b : NatList} {p : SourceValue F}
    (ha : RepNatList h a p) (hb : RepNatList h b p) : a = b :=
  natList_toL_inj (Aiur.Library.List.repList_inj
    (fun h₁ h₂ => natCast_inj h₁.2 h₂.2 (Value.field.inj (h₁.1.symm.trans h₂.1))) ha hb)

/-- The three Protocol `v6` verifier entry points replaced by an oracle under `ObsFnG`.
`VkDigest::assert_digest` and plain `Blake3::hash` / `Blake3::bytes_to_addr` remain concrete. -/
abbrev v6IsOracle (name : String) : Bool :=
  name == "Transcript::ch_sample8" ||
  name == "Pcs::leaf_hash_at" ||
  name == "Mmcs::mmcs_compress"

/-- One logged oracle query-response pair (`List V6Entry` is defeq to `OracleTrace`). -/
abbrev V6Entry : Type := DomainSep.KeyedInput × Digest

/-- Oracle relation for the three Protocol `v6` keyed BLAKE3 entry points relative to `G`.
Outside those three names the relation is `False`. -/
def V6OracleRel (G : ByteOracleFn) : OracleSpec F V6Entry :=
  fun name args before result after log =>
    match name with
    | "Transcript::ch_sample8" =>
      Heap.Extends before after ∧
        TraceConsistent G log ∧
        AllV6BatchQueries log ∧
        log.length ≤ 1 ∧
        ∀ (st : ChallengerState) (ip op : SourceValue F),
          args = [ip, op] →
          ChRep before st ip op →
          RepWordState after (chSample8G G st).word (chSample8G G st).state result ∧
            log = (chSample8GWithLog G st).2
    | "Pcs::leaf_hash_at" =>
      Heap.Extends before after ∧
        TraceConsistent G log ∧
        AllV6BatchQueries log ∧
        log.length ≤ 1 ∧
        ∀ (q : U64ListList) (lhs : NatList) (t : Nat) (rp lp : SourceValue F),
          args = [rp, lp, natV t] →
          RepU64ListList before q rp →
          RepNatList before lhs lp →
          Canon t →
          LeafNative q →
          (leafHashAtG G q lhs t).ok = 1 ∧
            RepDigestP after (leafHashAtG G q lhs t).digest result ∧
            log = (leafHashAtGWithLog G q lhs t).2
    | "Mmcs::mmcs_compress" =>
      Heap.Extends before after ∧
        TraceConsistent G log ∧
        AllV6BatchQueries log ∧
        log.length ≤ 1 ∧
        ∀ (a b : DigestBytes) (ap bp : SourceValue F),
          args = [ap, bp] →
          RepDigestP before a ap →
          RepDigestP before b bp →
          RepDigestP after (v6MerkleCompressG G a b) result ∧
            log = (v6MerkleCompressGWithLog G a b).2
    | _ => False

/-- Observed source evaluation parameterized by the Protocol `v6` oracle `G`. -/
abbrev ObsFnV6 (world : World F) (G : ByteOracleFn) :
    String → List (SourceValue F) → Heap F → SourceValue F → Heap F →
      List (Call F) → List V6Entry → Prop :=
  ObsFnG world v6IsOracle (V6OracleRel G)

theorem v6IsOracle_ch_sample8 : v6IsOracle "Transcript::ch_sample8" = true := rfl
theorem v6IsOracle_leaf_hash_at : v6IsOracle "Pcs::leaf_hash_at" = true := rfl
theorem v6IsOracle_mmcs_compress : v6IsOracle "Mmcs::mmcs_compress" = true := rfl

theorem v6OracleRel_isOracle {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {log : List V6Entry}
    (h : V6OracleRel G name args before result after log) : v6IsOracle name = true := by
  unfold V6OracleRel at h
  split at h
  · rfl
  · rfl
  · rfl
  · exact h.elim

theorem v6OracleRel_heap_extends {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {log : List V6Entry}
    (h : V6OracleRel G name args before result after log) : Heap.Extends before after := by
  unfold V6OracleRel at h
  split at h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.elim

theorem v6OracleRel_traceConsistent {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V6Entry}
    (h : V6OracleRel G name args before result after log) : TraceConsistent G log := by
  unfold V6OracleRel at h
  split at h
  · exact h.2.1
  · exact h.2.1
  · exact h.2.1
  · exact h.elim

theorem v6OracleRel_allV6Batch {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V6Entry}
    (h : V6OracleRel G name args before result after log) : AllV6BatchQueries log := by
  unfold V6OracleRel at h
  split at h
  · exact h.2.2.1
  · exact h.2.2.1
  · exact h.2.2.1
  · exact h.elim

theorem v6OracleRel_log_length_le_one {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V6Entry}
    (h : V6OracleRel G name args before result after log) : log.length ≤ 1 := by
  unfold V6OracleRel at h
  split at h
  · exact h.2.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.1
  · exact h.elim

/-! ## Section 2: Structural Lemmas, Primitive Refinements, and Specialization -/

private def ListAllP {α : Type} (P : α → Prop) (l : List α) : Prop := ∀ e ∈ l, P e

/-- Any entry predicate satisfied by every oracle step holds for every entry in an `ObsFnG` log. -/
theorem obsFnG_log_all {α : Type} {world : World F} {isOracle : String → Bool}
    {O : OracleSpec F α} {P : α → Prop}
    (hO : ∀ n a b r a' l, isOracle n = true → O n a b r a' l → ∀ e ∈ l, P e)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (h : ObsFnG world isOracle O name args before result after calls log) :
    ∀ e ∈ log, P e := by
  change ListAllP P log
  induction h using ObsFnG.rec
    (motive_1 := fun _ _ _ _ _ _ _ lg _ => ListAllP P lg)
    (motive_2 := fun _ _ _ _ _ _ _ lg _ => ListAllP P lg)
    (motive_4 := fun _ _ _ _ _ _ _ _ lg _ => ListAllP P lg)
    (motive_5 := fun _ _ _ _ _ _ _ _ lg _ => ListAllP P lg) with
  | literal | var | nil => intro _ he; cases he
  | oracle ho spec => exact hO _ _ _ _ _ _ ho spec
  | letValue _ _ _ ih₁ ih₂ | binary _ _ _ ih₁ ih₂ | call _ _ ih₁ ih₂ | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂ | letBody _ _ _ ih₁ ih₂ | binaryRight _ _ ih₁ ih₂ | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih₁ e he
    · exact ih₂ e he
  | block _ ih | blockExit _ ih | global _ _ _ ih | tuple _ ih | array _ ih | «repeat» _ ih
  | index _ _ ih | slice _ _ ih | builtin _ _ ih | update _ _ ih | record _ ih | member _ _ ih
  | construct _ ih | constructAs _ ih | project _ _ ih | store _ ih | load _ _ ih | hint _ _ ih
  | neg _ _ ih | intro _ _ _ ih | returned _ _ _ ih | exit _ ih | exitPayload _ ih
  | fromBlock _ _ ih | fromGlobal _ _ _ ih | fromTuple _ ih | fromArray _ ih | fromRepeat _ ih
  | fromIndex _ ih | fromSlice _ ih | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih
  | fromMember _ ih | fromConstruct _ ih | fromConstructAs _ ih | fromProject _ ih
  | fromLetValue _ ih | fromStore _ ih | fromLoad _ ih | fromHint _ ih | fromNeg _ ih
  | binaryLeft _ ih | fromCall _ ih | fromMatchValue _ ih | head _ ih => exact ih

/-- If every oracle step emits at most one entry, `log.length` is bounded by the oracle call count. -/
theorem obsFnG_log_length_le {α : Type} {world : World F} {isOracle : String → Bool}
    {O : OracleSpec F α}
    (hO : ∀ n a b r a' l, isOracle n = true → O n a b r a' l → l.length ≤ 1)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (h : ObsFnG world isOracle O name args before result after calls log) :
    log.length ≤ (if isOracle name then 1 else 0) + (calls.filter (fun c => isOracle c.name)).length := by
  induction h using ObsFnG.rec
    (motive_1 := fun _ _ _ _ _ _ (cs : List (Call F)) (lg : List α) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => isOracle c.name)).length)
    (motive_2 := fun _ _ _ _ _ _ (cs : List (Call F)) (lg : List α) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => isOracle c.name)).length)
    (motive_4 := fun _ _ _ _ _ _ _ (cs : List (Call F)) (lg : List α) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => isOracle c.name)).length)
    (motive_5 := fun _ _ _ _ _ _ _ (cs : List (Call F)) (lg : List α) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => isOracle c.name)).length) with
  | literal | var | nil => simp
  | oracle ho spec =>
    simp only [ho, ↓reduceIte, List.filter_nil, List.length_nil, Nat.add_zero]
    exact hO _ _ _ _ _ _ ho spec
  | intro hno _ _ ih | returned hno _ _ ih =>
    simpa only [hno, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using ih
  | @call ts _ callee targs _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [List.length_append, List.filter_append, List.filter_cons]
    cases ho : isOracle (instanceName ts callee targs) <;>
      simp only [ho, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ih₂ ⊢ <;> omega
  | letValue _ _ _ ih₁ ih₂ | binary _ _ _ ih₁ ih₂ | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂ | letBody _ _ _ ih₁ ih₂ | binaryRight _ _ ih₁ ih₂
  | matchBody _ _ _ ih₁ ih₂ | tail _ _ ih₁ ih₂ =>
    simp only [List.length_append, List.filter_append]
    omega
  | block _ ih | blockExit _ ih | global _ _ _ ih | tuple _ ih | array _ ih | «repeat» _ ih
  | index _ _ ih | slice _ _ ih | builtin _ _ ih | update _ _ ih | record _ ih | member _ _ ih
  | construct _ ih | constructAs _ ih | project _ _ ih | store _ ih | load _ _ ih | hint _ _ ih
  | neg _ _ ih | exit _ ih | exitPayload _ ih | fromBlock _ _ ih | fromGlobal _ _ _ ih
  | fromTuple _ ih | fromArray _ ih | fromRepeat _ ih | fromIndex _ ih | fromSlice _ ih
  | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih | fromMember _ ih | fromConstruct _ ih
  | fromConstructAs _ ih | fromProject _ ih | fromLetValue _ ih | fromStore _ ih | fromLoad _ ih
  | fromHint _ ih | fromNeg _ ih | binaryLeft _ ih | fromCall _ ih | fromMatchValue _ ih
  | head _ ih => exact ih

theorem obsFnG_v6_heap_extends {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log) :
    Heap.Extends before after :=
  h.heap_extends fun _ _ _ _ _ _ _ hs => v6OracleRel_heap_extends hs

theorem obsFnG_v6_traceConsistent {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log) :
    TraceConsistent G log :=
  obsFnG_log_all (fun _ _ _ _ _ _ _ hs => v6OracleRel_traceConsistent hs) h

theorem obsFnG_v6_allV6Batch {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log) :
    AllV6BatchQueries log :=
  obsFnG_log_all (fun _ _ _ _ _ _ _ hs => v6OracleRel_allV6Batch hs) h

theorem obsFnG_v6_oracleConsistent {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log) :
    Ix.Cert.Aggr.RelativizedRom.OracleConsistent (oracleTraceToLog log) G :=
  oracleConsistent_of_traceConsistent (obsFnG_v6_traceConsistent h)

theorem obsFnG_v6_log_length_le {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log) :
    log.length ≤
      (if v6IsOracle name then 1 else 0) + (calls.filter (fun c => v6IsOracle c.name)).length :=
  obsFnG_log_length_le (fun _ _ _ _ _ _ _ hs => v6OracleRel_log_length_le_one hs) h

/-- Every `ObsFnV6` derivation's log contains a `dlookup` hit for every entry of any subset trace. -/
theorem obsFnG_v6_callsLogged_of_subset {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry} {tr : OracleTrace}
    (h : ObsFnV6 world G name args before result after calls log)
    (hsub : ∀ e ∈ tr, e ∈ log) :
    Ix.Cert.Aggr.Recursion.CallsLogged (oracleTraceToLog tr) (oracleTraceToLog log) :=
  callsLogged_oracleTraceToLog_of_mem fun e he =>
    (dlookup_oracleTraceToLog_eq_some_iff_of_consistent (obsFnG_v6_traceConsistent h) e.1 e.2).mpr
      ⟨⟨e.2, hsub e he⟩, (obsFnG_v6_traceConsistent h e (hsub e he)).symm⟩

/-- **`Transcript::ch_sample8`** under `ObsFnV6`: returns the word and state of `chSample8G G`,
with `calls = []` and exact trace `(chSample8GWithLog G st).2`. -/
theorem ch_sample8_refinesG {world : World F} {G : ByteOracleFn}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op)
    (ev : ObsFnV6 world G "Transcript::ch_sample8" [ip, op] h r h' calls log) :
    Heap.Extends h h' ∧
      RepWordState h' (chSample8G G st).word (chSample8G G st).state r ∧
      calls = [] ∧
      log = (chSample8GWithLog G st).2 := by
  obtain ⟨hcs, hspec⟩ := ev.oracle_inv v6IsOracle_ch_sample8
  obtain ⟨ext, -, -, -, hpost⟩ := hspec
  obtain ⟨hws, hlog⟩ := hpost st ip op rfl hs
  exact ⟨ext, hws, hcs, hlog⟩

/-- **`Pcs::leaf_hash_at`** under `ObsFnV6`: `leafHashAtG G` accepts, the result points to its
digest, `calls = []`, and `log = (leafHashAtGWithLog G q lhs t).2`. -/
theorem leaf_hash_at_refinesG {world : World F} {G : ByteOracleFn}
    {q : U64ListList} {lhs : NatList} {t : Nat}
    {rp lp r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {log : List V6Entry}
    (hq : RepU64ListList h q rp) (hl : RepNatList h lhs lp) (ht : Canon t)
    (native : LeafNative q)
    (ev : ObsFnV6 world G "Pcs::leaf_hash_at" [rp, lp, natV t] h r h' calls log) :
    Heap.Extends h h' ∧
      (leafHashAtG G q lhs t).ok = 1 ∧
      RepDigestP h' (leafHashAtG G q lhs t).digest r ∧
      calls = [] ∧
      log = (leafHashAtGWithLog G q lhs t).2 := by
  obtain ⟨hcs, hspec⟩ := ev.oracle_inv v6IsOracle_leaf_hash_at
  obtain ⟨ext, -, -, -, hpost⟩ := hspec
  obtain ⟨hok, hdig, hlog⟩ := hpost q lhs t rp lp rfl hq hl ht native
  exact ⟨ext, hok, hdig, hcs, hlog⟩

/-- **`Mmcs::mmcs_compress`** under `ObsFnV6`: returns a pointer to `v6MerkleCompressG G a b`,
with `calls = []` and exact trace `(v6MerkleCompressGWithLog G a b).2`. -/
theorem mmcs_compress_refinesG {world : World F} {G : ByteOracleFn}
    {a b : DigestBytes} {ap bp r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {log : List V6Entry}
    (ha : RepDigestP h a ap) (hb : RepDigestP h b bp)
    (ev : ObsFnV6 world G "Mmcs::mmcs_compress" [ap, bp] h r h' calls log) :
    Heap.Extends h h' ∧
      RepDigestP h' (v6MerkleCompressG G a b) r ∧
      calls = [] ∧
      log = (v6MerkleCompressGWithLog G a b).2 := by
  obtain ⟨hcs, hspec⟩ := ev.oracle_inv v6IsOracle_mmcs_compress
  obtain ⟨ext, -, -, -, hpost⟩ := hspec
  obtain ⟨hdig, hlog⟩ := hpost a b ap bp rfl ha hb
  exact ⟨ext, hdig, hcs, hlog⟩

/-- Membership corollary of `mmcs_compress_refinesG` for the single `nodeInput` query entry. -/
theorem mmcs_compress_refinesG_mem {world : World F} {G : ByteOracleFn}
    {a b : DigestBytes} {ap bp r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {log : List V6Entry}
    (ha : RepDigestP h a ap) (hb : RepDigestP h b bp)
    (ev : ObsFnV6 world G "Mmcs::mmcs_compress" [ap, bp] h r h' calls log) :
    (DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b),
      G (DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b))) ∈ log := by
  obtain ⟨-, -, -, hlog⟩ := mmcs_compress_refinesG ha hb ev
  rw [hlog]
  exact List.mem_singleton_self _

/-- Drop an `ObsFnV6` derivation with no oracle calls to an ordinary `ObsFn` derivation with `log = []`. -/
theorem obsFnG_v6_toObsFn_of_no_oracle {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log)
    (hroot : v6IsOracle name = false)
    (hcalls : ∀ c ∈ calls, v6IsOracle c.name = false) :
    ObsFn world name args before result after calls ∧ log = [] :=
  h.toObsFn_of_no_oracle hroot hcalls

/-- Drop an `ObsFnV6` derivation with no oracle calls directly to `EvalFn`. -/
theorem evalFn_of_obsFnG_v6_no_oracle {world : World F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 world G name args before result after calls log)
    (hroot : v6IsOracle name = false)
    (hcalls : ∀ c ∈ calls, v6IsOracle c.name = false) :
    EvalFn world name args before result after :=
  (obsFnG_v6_toObsFn_of_no_oracle h hroot hcalls).1.erase

private theorem chSample8GWithLog_snd_length_le (G : ByteOracleFn) (st : ChallengerState) :
    (chSample8GWithLog G st).2.length ≤ 1 := by
  unfold chSample8GWithLog
  cases st.output with
  | nil =>
    simp only [logMap, v6TranscriptBatchHashGWithLog]
    split <;> simp
  | cons _ _ => simp [logPure]

private theorem leafHashAtGWithLog_snd_length_le (G : ByteOracleFn) (q : U64ListList)
    (lhs : NatList) (t : Nat) :
    (leafHashAtGWithLog G q lhs t).2.length ≤ 1 := by
  unfold leafHashAtGWithLog v6MerkleLeafHashCheckedGWithLog
  dsimp only
  split <;> simp

/-- Any concrete `EvalFn W` derivation of a `v6IsOracle` function satisfies `V6OracleRel keyedDigest`. -/
theorem v6OracleRel_of_evalFn_keyedDigest {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    (ho : v6IsOracle name = true)
    (ev : EvalFn W name args before result after) :
    ∃ log, V6OracleRel Cryptix.CertiFRI.P3.Encoding.keyedDigest name args before result after log := by
  classical
  have ext : Heap.Extends before after := by
    obtain ⟨_, ob⟩ := ev.observe
    exact ob.heap_extends
  simp only [v6IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
  rcases ho with (rfl | rfl) | rfl
  · by_cases hex : ∃ st ip op, args = [ip, op] ∧ ChRep before st ip op
    · obtain ⟨st₀, ip₀, op₀, hargs₀, hch₀⟩ := hex
      refine ⟨(chSample8GWithLog Cryptix.CertiFRI.P3.Encoding.keyedDigest st₀).2, ext,
        (chSample8GWithLog_tracksV6 st₀).consistent _,
        chSample8GWithLog_allV6Batch _ st₀,
        chSample8GWithLog_snd_length_le _ st₀, ?_⟩
      intro st ip op hargs hch
      have hpair : ip = ip₀ ∧ op = op₀ := by
        have := hargs.symm.trans hargs₀
        simpa only [List.cons.injEq, and_true] using this
      obtain ⟨rfl, rfl⟩ := hpair
      have hst : st = st₀ := chRep_inj hch hch₀
      subst hst
      rw [chSample8G_keyedDigest]
      exact ⟨(Refine.Transcript.ch_sample8_refines hch (hargs ▸ ev)).2, rfl⟩
    · refine ⟨[], ext, traceConsistent_nil _, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
      intro st ip op hargs hch
      exact absurd ⟨st, ip, op, hargs, hch⟩ hex
  · by_cases hex : ∃ q lhs t rp lp,
        args = [rp, lp, natV t] ∧ RepU64ListList before q rp ∧ RepNatList before lhs lp ∧
          Canon t ∧ LeafNative q
    · obtain ⟨q₀, lhs₀, t₀, rp₀, lp₀, hargs₀, hq₀, hl₀, ht₀, hn₀⟩ := hex
      refine ⟨(leafHashAtGWithLog Cryptix.CertiFRI.P3.Encoding.keyedDigest q₀ lhs₀ t₀).2, ext,
        (leafHashAtGWithLog_tracksV6 q₀ lhs₀ t₀).consistent _,
        leafHashAtGWithLog_allV6Batch _ q₀ lhs₀ t₀,
        leafHashAtGWithLog_snd_length_le _ q₀ lhs₀ t₀, ?_⟩
      intro q lhs t rp lp hargs hq hl ht hn
      have htriple : rp = rp₀ ∧ lp = lp₀ ∧ natV t = natV t₀ := by
        have := hargs.symm.trans hargs₀
        simpa only [List.cons.injEq, and_true] using this
      obtain ⟨rfl, rfl, htv⟩ := htriple
      have htEq : t = t₀ := natCast_inj ht ht₀ (Value.field.inj htv)
      have hqEq : q = q₀ := repU64ListList_inj hq hq₀
      have hlEq : lhs = lhs₀ := repNatList_inj hl hl₀
      subst htEq hqEq hlEq
      rw [leafHashAtG_keyedDigest]
      obtain ⟨-, hok, hdig⟩ := Refine.Mmcs.leaf_hash_at_refines hq hl ht hn (hargs ▸ ev)
      exact ⟨hok, hdig, rfl⟩
    · refine ⟨[], ext, traceConsistent_nil _, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
      intro q lhs t rp lp hargs hq hl ht hn
      exact absurd ⟨q, lhs, t, rp, lp, hargs, hq, hl, ht, hn⟩ hex
  · by_cases hex : ∃ a b ap bp, args = [ap, bp] ∧ RepDigestP before a ap ∧ RepDigestP before b bp
    · obtain ⟨a₀, b₀, ap₀, bp₀, hargs₀, ha₀, hb₀⟩ := hex
      refine ⟨(v6MerkleCompressGWithLog Cryptix.CertiFRI.P3.Encoding.keyedDigest a₀ b₀).2, ext,
        (v6MerkleCompressGWithLog_tracksV6 a₀ b₀).consistent _,
        v6MerkleCompressGWithLog_allV6Batch _ a₀ b₀, Nat.le_refl 1, ?_⟩
      intro a b ap bp hargs ha hb
      have hpair : ap = ap₀ ∧ bp = bp₀ := by
        have := hargs.symm.trans hargs₀
        simpa only [List.cons.injEq, and_true] using this
      obtain ⟨rfl, rfl⟩ := hpair
      have haEq : a = a₀ := repDigestP_inj ha ha₀
      have hbEq : b = b₀ := repDigestP_inj hb hb₀
      subst haEq hbEq
      rw [v6MerkleCompressG_keyedDigest]
      exact ⟨(Refine.Mmcs.mmcs_compress_refines ha hb (hargs ▸ ev)).2, rfl⟩
    · refine ⟨[], ext, traceConsistent_nil _, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
      intro a b ap bp hargs ha hb
      exact absurd ⟨a, b, ap, bp, hargs, ha, hb⟩ hex

/-- Lift any `ObsFn` derivation in `w₁` to an `ObsFnG` derivation in `w₂` when the two worlds
agree on constants, typing, constant depth, and non-oracle preparation, and every oracle call in
`w₁` satisfies `O`. The resulting call list is a sublist of the original (internal sub-calls of
oracle functions are dropped). -/
theorem obsFn_to_obsFnG_of_agree {α : Type} {w₁ w₂ : World F}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (htyped : ∀ t c, w₁.typed t c = w₂.typed t c)
    (hconst : ∀ n t, w₁.constant n t = w₂.constant n t)
    (hdepth : w₁.constDepth = w₂.constDepth)
    (hprep : ∀ n args, isOracle n = false → w₁.prepare n args = w₂.prepare n args)
    (horacle : ∀ n args b r a, isOracle n = true →
      EvalFn w₁ n args b r a → ∃ log, O n args b r a log)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn w₁ name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnG w₂ isOracle O name args before result after calls' log := by
  have hconstFun : w₁.constant = w₂.constant := funext fun n => funext fun t => hconst n t
  have hmatch : ∀ types heap pat v,
      w₁.matchPattern types heap pat v = w₂.matchPattern types heap pat v := by
    intro types heap pat v
    simp only [World.matchPattern, hconstFun, hdepth]
  have hsel : ∀ types heap v arms,
      selectArm w₁ types heap v arms = selectArm w₂ types heap v arms := by
    intro types heap v arms
    induction arms with
    | nil => rfl
    | cons arm rest ih => simp only [SourceSemantics.selectArm, hmatch, ih]
  induction h using ObsFn.rec
    (motive_1 := fun ts ls e b r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsExprG w₂ isOracle O ts ls e b r a cs' lg)
    (motive_2 := fun ts ls es b vs a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsArgsG w₂ isOracle O ts ls es b vs a cs' lg)
    (motive_4 := fun ts ls e b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsExitG w₂ isOracle O ts ls e b tgt r a cs' lg)
    (motive_5 := fun ts ls es b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsArgsExitG w₂ isOracle O ts ls es b tgt r a cs' lg) with
  | block _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .block d⟩
  | blockExit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .blockExit d⟩
  | literal => exact ⟨[], [], .slnil, .literal⟩
  | var lookup => exact ⟨[], [], .slnil, .var lookup⟩
  | global lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .global ((hconst _ _).symm.trans lookup) interp d⟩
  | tuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .tuple d⟩
  | array _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .array d⟩
  | «repeat» _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .«repeat» d⟩
  | index _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .index d p⟩
  | slice _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .slice d p⟩
  | builtin _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .builtin d p⟩
  | update _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .update d p⟩
  | record _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .record d⟩
  | member _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .member d p⟩
  | construct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .construct d⟩
  | constructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .constructAs d⟩
  | project _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .project d p⟩
  | letValue _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letValue d₁ ((hmatch _ _ _ _).symm.trans matched) d₂⟩
  | store _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .store d⟩
  | load _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .load d p⟩
  | hint _ typed ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .hint d ((htyped _ _).symm.trans typed)⟩
  | neg _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .neg d p⟩
  | binary _ _ p ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binary d₁ d₂ p⟩
  | call _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append (s₂.cons_cons _), .call d₁ d₂⟩
  | matchValue _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchValue d₁ ((hsel _ _ _ _).symm.trans selected) d₂⟩
  | nil => exact ⟨[], [], .slnil, .nil⟩
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .cons d₁ d₂⟩
  | @intro n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : isOracle n with
    | false =>
      obtain ⟨c, l, hs, d⟩ := ih
      exact ⟨c, l, hs, .intro ho ((hprep n as ho).symm.trans prepared) d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ ho (ObsFn.intro prepared body).erase
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | @returned n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : isOracle n with
    | false =>
      obtain ⟨c, l, hs, d⟩ := ih
      exact ⟨c, l, hs, .returned ho ((hprep n as ho).symm.trans prepared) d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ ho (ObsFn.returned prepared body).erase
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | exit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exit d⟩
  | exitPayload _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exitPayload d⟩
  | fromBlock diff _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBlock diff d⟩
  | fromGlobal lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .fromGlobal ((hconst _ _).symm.trans lookup) interp d⟩
  | fromTuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromTuple d⟩
  | fromArray _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromArray d⟩
  | fromRepeat _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRepeat d⟩
  | fromIndex _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromIndex d⟩
  | fromSlice _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromSlice d⟩
  | fromBuiltin _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBuiltin d⟩
  | fromUpdate _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromUpdate d⟩
  | fromRecord _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRecord d⟩
  | fromMember _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMember d⟩
  | fromConstruct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstruct d⟩
  | fromConstructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstructAs d⟩
  | fromProject _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromProject d⟩
  | fromLetValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLetValue d⟩
  | letBody _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letBody d₁ ((hmatch _ _ _ _).symm.trans matched) d₂⟩
  | fromStore _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromStore d⟩
  | fromLoad _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLoad d⟩
  | fromHint _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromHint d⟩
  | fromNeg _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromNeg d⟩
  | binaryLeft _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .binaryLeft d⟩
  | binaryRight _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binaryRight d₁ d₂⟩
  | fromCall _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromCall d⟩
  | fromMatchValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMatchValue d⟩
  | matchBody _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchBody d₁ ((hsel _ _ _ _).symm.trans selected) d₂⟩
  | head _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .head d⟩
  | tail _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .tail d₁ d₂⟩

/-- Every concrete `ObsFn W` derivation embeds into `ObsFnV6 W keyedDigest`, preserving a sublist
of the recorded calls. -/
theorem obsFn_to_obsFnG_v6_keyedDigest {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn W name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV6 W Cryptix.CertiFRI.P3.Encoding.keyedDigest name args before result after calls' log :=
  obsFn_to_obsFnG_of_agree (isOracle := v6IsOracle)
    (O := V6OracleRel Cryptix.CertiFRI.P3.Encoding.keyedDigest)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ => rfl)
    (fun _ _ _ _ _ ho ev => v6OracleRel_of_evalFn_keyedDigest ho ev) h

/-- Every concrete `EvalFn W` derivation embeds into `ObsFnV6 W keyedDigest`. -/
theorem evalFn_to_obsFnG_v6_keyedDigest {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    (ev : EvalFn W name args before result after) :
    ∃ calls' log,
      ObsFnV6 W Cryptix.CertiFRI.P3.Encoding.keyedDigest name args before result after calls' log := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨calls', log, -, h⟩ := obsFn_to_obsFnG_v6_keyedDigest ob
  exact ⟨calls', log, h⟩

/-! ## Section 3: Static Call-Graph `v6IsOracle`-Freeness -/

mutual
  /-- All syntactic callee template names appearing in `e`. -/
  def exprDirectCallees : Expr F → List String
    | .literal _ | .var _ | .global _ _ => []
    | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es
    | .record _ es | .update _ es | .builtin _ es => exprListDirectCallees es
    | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _
    | .store e | .load e | .hint _ e _ | .neg e | .control _ e => exprDirectCallees e
    | .letValue _ e b | .binary _ e b => exprDirectCallees e ++ exprDirectCallees b
    | .call name _ es => name :: exprListDirectCallees es
    | .matchValue e arms => exprDirectCallees e ++ exprArmsDirectCallees arms

  /-- `exprDirectCallees` concatenated across an expression list. -/
  def exprListDirectCallees : List (Expr F) → List String
    | [] => []
    | e :: es => exprDirectCallees e ++ exprListDirectCallees es

  /-- `exprDirectCallees` concatenated across match-arm bodies. -/
  def exprArmsDirectCallees : List (Pattern F × Expr F) → List String
    | [] => []
    | (_, b) :: arms => exprDirectCallees b ++ exprArmsDirectCallees arms
end

theorem mem_exprListDirectCallees_of_mem {e : Expr F} {es : List (Expr F)} {c : String}
    (he : e ∈ es) (hc : c ∈ exprDirectCallees e) : c ∈ exprListDirectCallees es := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    simp only [exprListDirectCallees, List.mem_append]
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl hc
    · exact Or.inr (ih he)

theorem mem_exprArmsDirectCallees_of_mem {p : Pattern F} {b : Expr F}
    {arms : List (Pattern F × Expr F)} {c : String}
    (ha : (p, b) ∈ arms) (hc : c ∈ exprDirectCallees b) : c ∈ exprArmsDirectCallees arms := by
  induction arms with
  | nil => cases ha
  | cons arm rest ih =>
    rcases arm with ⟨p', b'⟩
    simp only [exprArmsDirectCallees, List.mem_append]
    rcases List.mem_cons.mp ha with h | ha
    · cases h; exact Or.inl hc
    · exact Or.inr (ih ha)

private theorem exprDirectCallees_eq_nil_of_closed {e : Expr F} (hc : Consts.Closed e) :
    exprDirectCallees e = [] := by
  have goList : ∀ (es : List (Expr F)), (∀ x ∈ es, sizeOf x < sizeOf e) →
      (∀ x ∈ es, Consts.Closed x) → exprListDirectCallees es = [] := by
    intro es hsz hcs
    induction es with
    | nil => rfl
    | cons x xs ih =>
      simp only [exprListDirectCallees, List.append_eq_nil_iff]
      exact ⟨exprDirectCallees_eq_nil_of_closed (hcs x List.mem_cons_self),
        ih (fun y hy => hsz y (List.mem_cons_of_mem _ hy))
           (fun y hy => hcs y (List.mem_cons_of_mem _ hy))⟩
  cases hc with
  | literal | global => rfl
  | «repeat» h => simp only [exprDirectCallees]; exact exprDirectCallees_eq_nil_of_closed h
  | store h => simp only [exprDirectCallees]; exact exprDirectCallees_eq_nil_of_closed h
  | tuple h => exact goList _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Expr.tuple.sizeOf_spec]; omega) h
  | array h => exact goList _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Expr.array.sizeOf_spec]; omega) h
  | construct h => exact goList _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Expr.construct.sizeOf_spec]; omega) h
  | record h => exact goList _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Expr.record.sizeOf_spec]; omega) h
  | constructAs h => exact goList _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Expr.constructAs.sizeOf_spec]; omega) h
termination_by sizeOf e
decreasing_by
  all_goals first | exact hsz x List.mem_cons_self | (simp_wf; try omega)

private theorem exprDirectCallees_constantExpr (v : Constant F) :
    exprDirectCallees (constantExpr v) = [] := by
  have go : ∀ (xs : List (Constant F)), (∀ x ∈ xs, sizeOf x < sizeOf v) →
      exprListDirectCallees (xs.map constantExpr) = [] := by
    intro xs hsz
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, exprListDirectCallees, List.append_eq_nil_iff]
      exact ⟨exprDirectCallees_constantExpr x,
        ih (fun y hy => hsz y (List.mem_cons_of_mem _ hy))⟩
  cases v with
  | field _ => simp only [constantExpr, exprDirectCallees]
  | ptr _ a => exact Empty.elim a
  | tuple vs =>
    simp only [constantExpr, exprDirectCallees]
    exact go vs (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Value.tuple.sizeOf_spec]; omega)
  | construct _ _ vs =>
    simp only [constantExpr, exprDirectCallees]
    exact go vs (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Value.construct.sizeOf_spec]; omega)
termination_by sizeOf v
decreasing_by
  all_goals exact hsz x List.mem_cons_self

/-- A fast UTF-8 check that `s` does not begin with the reserved instance-symbol prefix `'$'`. -/
def isPlainName (s : String) : Bool :=
  s.toByteArray.data.toList.head? != some 36

theorem head_ne_dollar_of_isPlainName {s : String} (h : isPlainName s = true) :
    s.toList.head? ≠ some '$' :=
  head_ne_of_bytes (by simpa [isPlainName] using h)

private theorem v6IsOracle_of_dollar_prefix (cs : List Char) :
    v6IsOracle (String.ofList ('$' :: cs)) = false := by
  have ne : ∀ (t : String), t.toList.head? ≠ some '$' → String.ofList ('$' :: cs) ≠ t := by
    intro t ht heq
    apply ht
    rw [← heq, String.toList_ofList]
    rfl
  simp only [v6IsOracle, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨ne _ (by decide), ne _ (by decide)⟩, ne _ (by decide)⟩

theorem instanceName_v6_safe {callee : String} {types : Types} {typeArgs : Option (List Ty)}
    (hno : v6IsOracle callee = false) (hplain : callee.toList.head? ≠ some '$') :
    v6IsOracle (instanceName types callee typeArgs) = false ∧
      ∀ k, Instance.ofSymbol (instanceName types callee typeArgs) = .ok k → k.name = callee := by
  unfold instanceName
  set ts := (typeArgs.getD []).map (Ty.subst types)
  have hof : Instance.ofSymbol (Instance.mk callee ts).symbol = .ok ⟨callee, ts⟩ :=
    Instance.ofSymbol_symbol ⟨callee, ts⟩ (fun _ => hplain)
  refine ⟨?_, fun k hk => by rw [hof] at hk; cases hk; rfl⟩
  cases ts with
  | nil => simpa [Instance.symbol] using hno
  | cons t rest =>
    simpa [Instance.symbol] using v6IsOracle_of_dollar_prefix (Symbol.key ⟨callee, t :: rest⟩)

/-- A predicate `safe` on template names is closed and oracle-free in `p` if every member is
non-oracle, plain (not `$`-prefixed), and only syntactically calls members of `safe`. -/
def ClosedSafe (p : Program F) (safe : String → Prop) : Prop :=
  ∀ name, safe name →
    v6IsOracle name = false ∧
      name.toList.head? ≠ some '$' ∧
      ∀ f, p.findFunction? name = some f →
        ∀ c ∈ exprDirectCallees f.body, safe c

private def SafeCallees (safe : String → Prop) (names : List String) (cs : List (Call F)) : Prop :=
  (∀ c ∈ names, safe c) → ∀ c ∈ cs, v6IsOracle c.name = false

private def SafeRoot (safe : String → Prop) (name : String) (cs : List (Call F)) : Prop :=
  (∀ k, Instance.ofSymbol name = .ok k → safe k.name) → ∀ c ∈ cs, v6IsOracle c.name = false

/-- Every recorded call of an `ObsFnV6` derivation rooted in a `ClosedSafe` set is non-oracle. -/
theorem obsFnG_v6_calls_no_oracle_of_closedSafe {s : Source F} {safe : String → Prop}
    (hclosed : ClosedSafe s.program safe) {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 s.world G name args before result after calls log) :
    (∀ k, Instance.ofSymbol name = .ok k → safe k.name) →
    ∀ c ∈ calls, v6IsOracle c.name = false := by
  change SafeRoot safe name calls
  induction h using ObsFnG.rec
    (motive_1 := fun _ _ e _ _ _ cs _ _ => SafeCallees safe (exprDirectCallees e) cs)
    (motive_2 := fun _ _ es _ _ _ cs _ _ => SafeCallees safe (exprListDirectCallees es) cs)
    (motive_4 := fun _ _ e _ _ _ _ cs _ _ => SafeCallees safe (exprDirectCallees e) cs)
    (motive_5 := fun _ _ es _ _ _ _ cs _ _ => SafeCallees safe (exprListDirectCallees es) cs) with
  | literal | var | nil | oracle => intro _ _ hc; cases hc
  | global _ interp _ ih | fromGlobal _ interp _ ih =>
    intro _
    exact ih fun c hc => by rw [exprDirectCallees_eq_nil_of_closed (Consts.toExpr_closed _ interp)] at hc; cases hc
  | @call ts _ callee targs _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro he c hc
    have hcallee : safe callee := he callee List.mem_cons_self
    obtain ⟨hno, hplain, -⟩ := hclosed callee hcallee
    obtain ⟨hinstNo, hinstOf⟩ := instanceName_v6_safe (types := ts) (typeArgs := targs) hno hplain
    rcases List.mem_append.mp hc with hc | hc
    · exact ih₁ (fun x hx => he x (List.mem_cons_of_mem _ hx)) c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hinstNo
      · exact ih₂ (fun k hk => hinstOf k hk ▸ hcallee) c hc
  | @intro fnName fnArgs _ _ body _ _ _ _ _ _ prepared _ ih
  | @returned fnName fnArgs _ _ body _ _ _ _ _ _ prepared _ ih =>
    intro hsafe
    have hbody : ∀ c ∈ exprDirectCallees body, safe c := by
      cases hsf : s.program.sourceFunction? fnName with
      | some sf =>
        obtain ⟨-, -, rfl⟩ := Source.world_prepare_of_sourceFunction hsf prepared
        unfold Program.sourceFunction? at hsf
        cases hof : Instance.ofSymbol fnName with
        | error _ => simp [hof, Except.toOption, bind, Option.bind] at hsf
        | ok k =>
          cases hff : s.program.findFunction? k.name with
          | none => simp [hof, hff, Except.toOption, bind, Option.bind] at hsf
          | some f =>
            cases ha : arguments f.typeParams k.types with
            | error _ => simp [hof, hff, ha, Except.toOption, bind, Option.bind] at hsf
            | ok _ =>
              simp only [hof, hff, ha, Except.toOption, bind, Option.bind, pure,
                Option.some.injEq] at hsf
              subst hsf
              exact (hclosed k.name (hsafe k hof)).2.2 f hff
      | none =>
        simp only [Source.world, sourceWorld, hsf] at prepared
        cases hl : lookupMap s.tables fnName fnArgs with
        | error _ => simp [hl, bind, Except.bind] at prepared
        | ok v =>
          simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at prepared
          obtain ⟨-, -, rfl⟩ := prepared
          intro c hc
          rw [exprDirectCallees_constantExpr] at hc
          cases hc
    exact ih hbody
  | matchValue _ selected _ ih₁ ih₂ | matchBody _ selected _ ih₁ ih₂ =>
    intro he c hc
    obtain ⟨pat, hmem⟩ := selected_member selected
    rcases List.mem_append.mp hc with hc | hc
    · exact ih₁ (fun x hx => he x (List.mem_append_left _ hx)) c hc
    · exact ih₂ (fun x hx => he x (List.mem_append_right _ (mem_exprArmsDirectCallees_of_mem hmem hx))) c hc
  | letValue _ _ _ ih₁ ih₂ | binary _ _ _ ih₁ ih₂ | cons _ _ ih₁ ih₂
  | letBody _ _ _ ih₁ ih₂ | binaryRight _ _ ih₁ ih₂ | tail _ _ ih₁ ih₂ =>
    intro he c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih₁ (fun x hx => he x (List.mem_append_left _ hx)) c hc
    · exact ih₂ (fun x hx => he x (List.mem_append_right _ hx)) c hc
  | fromCall _ ih =>
    intro he
    exact ih fun x hx => he x (List.mem_cons_of_mem _ hx)
  | fromLetValue _ ih | binaryLeft _ ih | fromMatchValue _ ih | head _ ih =>
    intro he
    exact ih fun x hx => he x (List.mem_append_left _ hx)
  | block _ ih | blockExit _ ih | tuple _ ih | array _ ih | «repeat» _ ih | index _ _ ih
  | slice _ _ ih | builtin _ _ ih | update _ _ ih | record _ ih | member _ _ ih | construct _ ih
  | constructAs _ ih | project _ _ ih | store _ ih | load _ _ ih | hint _ _ ih | neg _ _ ih
  | exit _ ih | exitPayload _ ih | fromBlock _ _ ih | fromTuple _ ih | fromArray _ ih
  | fromRepeat _ ih | fromIndex _ ih | fromSlice _ ih | fromBuiltin _ ih | fromUpdate _ ih
  | fromRecord _ ih | fromMember _ ih | fromConstruct _ ih | fromConstructAs _ ih
  | fromProject _ ih | fromStore _ ih | fromLoad _ ih | fromHint _ ih | fromNeg _ ih =>
    exact ih

/-- Drop an `ObsFnV6` derivation rooted in a `ClosedSafe` set (including polymorphic instances)
to an ordinary `ObsFn` derivation with `log = []`. -/
theorem obsFnG_v6_toObsFn_of_closedSafe {s : Source F} {safe : String → Prop}
    (hclosed : ClosedSafe s.program safe) {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (hroot : v6IsOracle name = false)
    (hsafe : ∀ k, Instance.ofSymbol name = .ok k → safe k.name)
    (h : ObsFnV6 s.world G name args before result after calls log) :
    ObsFn s.world name args before result after calls ∧ log = [] :=
  h.toObsFn_of_no_oracle hroot (obsFnG_v6_calls_no_oracle_of_closedSafe hclosed h hsafe)

/-- Drop an `ObsFnV6` derivation of a plain member of a `ClosedSafe` set to `ObsFn` with `log = []`. -/
theorem obsFnG_v6_toObsFn_of_closedSafe_plain {s : Source F} {safe : String → Prop}
    (hclosed : ClosedSafe s.program safe) {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (hmem : safe name)
    (h : ObsFnV6 s.world G name args before result after calls log) :
    ObsFn s.world name args before result after calls ∧ log = [] := by
  obtain ⟨hno, hplain, -⟩ := hclosed name hmem
  have hof : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
    simpa [Instance.symbol] using Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => hplain)
  exact obsFnG_v6_toObsFn_of_closedSafe hclosed hno
    (fun k hk => by rw [hof] at hk; cases hk; exact hmem) h

/-- Depth-first traversal collecting all template names transitively reachable from `work`.
Consumes one unit of `fuel` only when expanding a previously unvisited function in `p.functions`,
returning `none` if an oracle name, a `$`-prefixed name, or fuel exhaustion is encountered. -/
def collectReachableV6Free (p : Program F) (fuel : Nat) :
    List String → List String → Option (List String)
  | visited, [] => some visited
  | visited, name :: work =>
    if visited.contains name then
      collectReachableV6Free p fuel visited work
    else if v6IsOracle name || !isPlainName name then
      none
    else
      match p.findFunction? name with
      | none => collectReachableV6Free p fuel (name :: visited) work
      | some f =>
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          collectReachableV6Free p fuel' (name :: visited) (exprDirectCallees f.body ++ work)
termination_by _ work => (fuel, work.length)

private theorem collectReachableV6Free_sound (p : Program F) (fuel : Nat) :
    ∀ (visited work res : List String),
      (∀ v ∈ visited, v6IsOracle v = false ∧ v.toList.head? ≠ some '$' ∧
        ∀ f, p.findFunction? v = some f → ∀ c ∈ exprDirectCallees f.body, c ∈ visited ∨ c ∈ work) →
      collectReachableV6Free p fuel visited work = some res →
      (∀ x ∈ visited, x ∈ res) ∧ (∀ x ∈ work, x ∈ res) ∧ ClosedSafe p (· ∈ res)
  | visited, [], res, hinv, hrun => by
    unfold collectReachableV6Free at hrun
    cases hrun
    refine ⟨fun _ h => h, fun _ h => (by cases h), fun v hv => ?_⟩
    obtain ⟨hno, hplain, hdeps⟩ := hinv v hv
    exact ⟨hno, hplain, fun f hf c hc => (hdeps f hf c hc).resolve_right (by simp)⟩
  | visited, name :: work', res, hinv, hrun => by
    unfold collectReachableV6Free at hrun
    split at hrun
    · rename_i hvis
      have hmem : name ∈ visited := by simpa using hvis
      have hinv' : ∀ v ∈ visited, v6IsOracle v = false ∧ v.toList.head? ≠ some '$' ∧
          ∀ f, p.findFunction? v = some f → ∀ c ∈ exprDirectCallees f.body,
            c ∈ visited ∨ c ∈ work' := by
        intro v hv
        obtain ⟨hno, hplain, hdeps⟩ := hinv v hv
        refine ⟨hno, hplain, fun f hf c hc => ?_⟩
        rcases hdeps f hf c hc with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hmem
          · exact Or.inr h
      obtain ⟨hvR, hwR, hcs⟩ := collectReachableV6Free_sound p fuel visited work' res hinv' hrun
      refine ⟨hvR, fun x hx => ?_, hcs⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hvR _ hmem
      · exact hwR x hx
    · split at hrun
      · cases hrun
      · rename_i hbad
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hbad
        have hno : v6IsOracle name = false := by simp [v6IsOracle, hbad.1]
        have hplain : name.toList.head? ≠ some '$' :=
          head_ne_dollar_of_isPlainName (Bool.eq_true_of_not_eq_false hbad.2)
        cases hff : p.findFunction? name with
        | none =>
          rw [hff] at hrun
          have hinv' : ∀ v ∈ name :: visited, v6IsOracle v = false ∧ v.toList.head? ≠ some '$' ∧
              ∀ f, p.findFunction? v = some f → ∀ c ∈ exprDirectCallees f.body,
                c ∈ name :: visited ∨ c ∈ work' := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact ⟨hno, hplain, fun _ hf => by rw [hff] at hf; cases hf⟩
            · obtain ⟨hno', hplain', hdeps⟩ := hinv v hv
              refine ⟨hno', hplain', fun f hf c hc => ?_⟩
              rcases hdeps f hf c hc with h | h
              · exact Or.inl (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.mp h with rfl | h
                · exact Or.inl List.mem_cons_self
                · exact Or.inr h
          obtain ⟨hvR, hwR, hcs⟩ :=
            collectReachableV6Free_sound p fuel (name :: visited) work' res hinv' hrun
          refine ⟨fun x hx => hvR x (List.mem_cons_of_mem _ hx), fun x hx => ?_, hcs⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hvR _ List.mem_cons_self
          · exact hwR x hx
        | some f0 =>
          rw [hff] at hrun
          cases fuel with
          | zero => cases hrun
          | succ fuel' =>
            dsimp only at hrun
            have hinv' : ∀ v ∈ name :: visited, v6IsOracle v = false ∧ v.toList.head? ≠ some '$' ∧
                ∀ f, p.findFunction? v = some f → ∀ c ∈ exprDirectCallees f.body,
                  c ∈ name :: visited ∨ c ∈ exprDirectCallees f0.body ++ work' := by
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv
              · refine ⟨hno, hplain, fun f hf c hc => ?_⟩
                rw [hff] at hf; cases hf
                exact Or.inr (List.mem_append_left _ hc)
              · obtain ⟨hno', hplain', hdeps⟩ := hinv v hv
                refine ⟨hno', hplain', fun f hf c hc => ?_⟩
                rcases hdeps f hf c hc with h | h
                · exact Or.inl (List.mem_cons_of_mem _ h)
                · rcases List.mem_cons.mp h with rfl | h
                  · exact Or.inl List.mem_cons_self
                  · exact Or.inr (List.mem_append_right _ h)
            obtain ⟨hvR, hwR, hcs⟩ :=
              collectReachableV6Free_sound p fuel' (name :: visited)
                (exprDirectCallees f0.body ++ work') res hinv' hrun
            refine ⟨fun x hx => hvR x (List.mem_cons_of_mem _ hx), fun x hx => ?_, hcs⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hvR _ List.mem_cons_self
            · exact hwR x (List.mem_append_right _ hx)
termination_by _ work _ _ _ => (fuel, work.length)

/-- Computable check with explicit `fuel` that `name` never transitively calls a `v6IsOracle`
function in `p`. -/
def callsNoV6OracleFuel (fuel : Nat) (p : Program F) (name : String) : Bool :=
  (collectReachableV6Free p fuel [] [name]).isSome

/-- Decidable check that `name` is statically free of `v6IsOracle` calls in `s`. -/
def fnFreeOfV6 (s : Source F) (name : String) : Bool :=
  callsNoV6OracleFuel (s.program.functions.length + 1) s.program name

/-- Decidable check that a batch of template names is statically free of `v6IsOracle` calls in `s`. -/
def fnsFreeOfV6 (s : Source F) (names : List String) : Bool :=
  (collectReachableV6Free s.program (s.program.functions.length + 1) [] names).isSome

theorem closedSafe_of_callsNoV6OracleFuel {fuel : Nat} {p : Program F} {name : String}
    (h : callsNoV6OracleFuel fuel p name = true) :
    ∃ safe : List String, name ∈ safe ∧ ClosedSafe p (· ∈ safe) := by
  unfold callsNoV6OracleFuel at h
  cases hrun : collectReachableV6Free p fuel [] [name] with
  | none => simp [hrun] at h
  | some res =>
    obtain ⟨-, hw, hcs⟩ := collectReachableV6Free_sound p fuel [] [name] res (by simp) hrun
    exact ⟨res, hw name List.mem_cons_self, hcs⟩

/-- Drop an `ObsFnV6` derivation of any statically oracle-free function to `ObsFn` with `log = []`. -/
theorem obsFnG_toObsFn_of_staticFree {s : Source F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (hfree : fnFreeOfV6 s name = true)
    (h : ObsFnV6 s.world G name args before result after calls log) :
    ObsFn s.world name args before result after calls ∧ log = [] := by
  obtain ⟨safe, hmem, hcs⟩ := closedSafe_of_callsNoV6OracleFuel hfree
  exact obsFnG_v6_toObsFn_of_closedSafe_plain hcs hmem h

/-- Drop an `ObsFnV6` derivation of any statically oracle-free function directly to `EvalFn`. -/
theorem evalFn_of_obsFnG_v6_staticFree {s : Source F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V6Entry}
    (hfree : fnFreeOfV6 s name = true)
    (h : ObsFnV6 s.world G name args before result after calls log) :
    EvalFn s.world name args before result after :=
  (obsFnG_toObsFn_of_staticFree hfree h).1.erase

/-- Batch version of `obsFnG_toObsFn_of_staticFree` (shares one traversal across many roots). -/
theorem obsFnG_toObsFn_of_staticFree_batch {s : Source F} {names : List String}
    (hfree : fnsFreeOfV6 s names = true) {G : ByteOracleFn}
    {name : String} (hmem : name ∈ names) {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 s.world G name args before result after calls log) :
    ObsFn s.world name args before result after calls ∧ log = [] := by
  unfold fnsFreeOfV6 at hfree
  cases hrun : collectReachableV6Free s.program (s.program.functions.length + 1) [] names with
  | none => simp [hrun] at hfree
  | some res =>
    obtain ⟨-, hw, hcs⟩ := collectReachableV6Free_sound s.program _ [] names res (by simp) hrun
    exact obsFnG_v6_toObsFn_of_closedSafe_plain hcs (hw name hmem) h

/-- Fast `nameKey`-indexed `ClosedSafe` checker: scans `p.functions` once using natural-number
keys (`Aiur.Generic.nameKey`) to avoid repeated linear string scans in the kernel. -/
def checkClosedSafeKeys (p : Program F) (safeNames : List String) : Bool :=
  let keys := safeNames.map nameKey
  safeNames.all (fun n => !v6IsOracle n && isPlainName n) &&
    p.functions.all (fun f =>
      !keys.contains (nameKey f.name) ||
        (exprDirectCallees f.body).all (fun c => keys.contains (nameKey c)))

theorem closedSafe_of_checkClosedSafeKeys {p : Program F} {safeNames : List String}
    (h : checkClosedSafeKeys p safeNames = true) : ClosedSafe p (· ∈ safeNames) := by
  unfold checkClosedSafeKeys at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hhead, hfuncs⟩ := h
  intro name hmem
  have hh := hhead name hmem
  refine ⟨hh.1, head_ne_dollar_of_isPlainName hh.2, fun f hf c hc => ?_⟩
  have hfmem : f ∈ p.functions := List.mem_of_find?_eq_some hf
  have hfname : f.name = name := beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == name) hf)
  rcases hfuncs f hfmem with hmiss | hdeps
  · have hcin : (safeNames.map nameKey).contains (nameKey f.name) = true := by
      rw [hfname, List.contains_iff_exists_mem_beq]
      exact ⟨nameKey name, List.mem_map_of_mem hmem, beq_self_eq_true _⟩
    rw [hcin] at hmiss; cases hmiss
  · have hcin := hdeps c hc
    rw [List.contains_iff_exists_mem_beq] at hcin
    obtain ⟨k, hkmem, hkeq⟩ := hcin
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hkmem
    rw [beq_iff_eq] at hkeq
    rwa [nameKey_injective hkeq]

/-! ## Section 4: Hint-Based Oracle-Gate Transformer (`toOracleGateSource`) -/

/-- Dedicated hint channel name for oracle-gated function `name`. -/
abbrev oracleChannel (name : String) : String := "oracle:" ++ name

/-- Elaborated `ProofDeserialize::Digest = [[Field; 8]; 4]` source type. -/
abbrev digestTy : Ty := .array (.array .field 8) 4

/-- Elaborated `Lists::Node<UInt8::U8>` source type. -/
abbrev byteStreamNodeTy : Ty := .named "Lists::Node" [.field]

/-- Construct a heap-allocated `Bytes::Stream` (`&Lists::Node<Field>`) from byte expressions. -/
def mkByteStreamExpr : List (Expr F) → Expr F
  | [] => .store (.construct "Lists::Node" (some [.field]) "Nil" [])
  | b :: bs => .store (.construct "Lists::Node" (some [.field]) "Cons" [b, mkByteStreamExpr bs])

/-- One `let &Lists::Node::Cons(head, tail) = *src; body` binding. -/
def letPopByte (src head tail : String) (body : Expr F) : Expr F :=
  .letValue (.load (.construct byteStreamNodeTy "Cons" [.bind head, .bind tail])) (.var src) body

/-- Oracle-gate body for `Transcript::ch_sample8(inName, outName)`.
When `*output` is `Nil`, hints the 32 digest bytes on `oracle:Transcript::ch_sample8` and allocates
the forward 32-byte `input` stream and reversed 24-byte `output` tail while returning the first 8
reversed bytes. When `*output` is `Cons`, pops 8 bytes directly without querying the oracle. -/
def chSample8GateBody (inName outName : String) : Expr F :=
  let nilBranch : Expr F :=
    let fwd := mkByteStreamExpr ((List.range 32).map fun i => .index (.var "$d") i)
    let rem := mkByteStreamExpr ((List.range 24).map fun i => .index (.var "$d") (23 - i))
    let word := .array [
      .index (.var "$d") 31, .index (.var "$d") 30, .index (.var "$d") 29, .index (.var "$d") 28,
      .index (.var "$d") 27, .index (.var "$d") 26, .index (.var "$d") 25, .index (.var "$d") 24]
    .letValue (.bind "$d")
      (.hint (.array .field 32) (.tuple [.var inName, .var outName])
        (oracleChannel "Transcript::ch_sample8"))
      (.tuple [word, fwd, rem])
  let consBranch : Expr F :=
    letPopByte "$r1" "$b1" "$r2" <|
    letPopByte "$r2" "$b2" "$r3" <|
    letPopByte "$r3" "$b3" "$r4" <|
    letPopByte "$r4" "$b4" "$r5" <|
    letPopByte "$r5" "$b5" "$r6" <|
    letPopByte "$r6" "$b6" "$r7" <|
    letPopByte "$r7" "$b7" "$r8" <|
      .tuple [
        .array [.var "$b0", .var "$b1", .var "$b2", .var "$b3",
                .var "$b4", .var "$b5", .var "$b6", .var "$b7"],
        .var inName,
        .var "$r8"]
  .matchValue (.load (.var outName))
    [ (.construct byteStreamNodeTy "Nil" [], nilBranch),
      (.construct byteStreamNodeTy "Cons" [.bind "$b0", .bind "$r1"], consBranch) ]

/-- Oracle-gate body for `Pcs::leaf_hash_at(rowsName, lhsName, targetName)`. -/
def leafHashAtGateBody (rowsName lhsName targetName : String) : Expr F :=
  .store (.hint digestTy (.tuple [.var rowsName, .var lhsName, .var targetName])
    (oracleChannel "Pcs::leaf_hash_at"))

/-- Oracle-gate body for `Mmcs::mmcs_compress(apName, bpName)`. -/
def mmcsCompressGateBody (apName bpName : String) : Expr F :=
  .store (.hint digestTy (.tuple [.var apName, .var bpName])
    (oracleChannel "Mmcs::mmcs_compress"))

/-- Concrete oracle-gate body dispatcher for the three Protocol `v6` oracle functions. -/
def v6OracleGateBody (f : Function F) : Option (Expr F) :=
  match f.name, f.params with
  | "Transcript::ch_sample8", [(inp, _), (out, _)] =>
    if inp != out && isPlainName inp && isPlainName out then
      some (chSample8GateBody inp out)
    else none
  | "Pcs::leaf_hash_at", [(rows, _), (lhs, _), (target, _)] =>
    if rows != lhs && rows != target && lhs != target then
      some (leafHashAtGateBody rows lhs target)
    else none
  | "Mmcs::mmcs_compress", [(ap, _), (bp, _)] =>
    if ap != bp then
      some (mmcsCompressGateBody ap bp)
    else none
  | _, _ => none

/-- Default oracle-gate body helper (returns `v6OracleGateBody f`, falling back to `f.body`). -/
def oracleGateBody (f : Function F) : Expr F :=
  if v6IsOracle f.name && f.typeParams.isEmpty then
    (v6OracleGateBody f).getD f.body
  else f.body

/-- Replace the bodies of non-generic `v6IsOracle` functions in `p` using `gateBody`, keeping all
other functions, enums, structs, tables, maps, aliases, and consts identical. -/
def toOracleGateProgramWith (gateBody : Function F → Option (Expr F)) (p : Program F) :
    Program F :=
  { p with
    functions := p.functions.map fun f =>
      if v6IsOracle f.name && f.typeParams.isEmpty then
        match gateBody f with
        | some b => { f with body := b }
        | none => f
      else f }

/-- Replace the three Protocol `v6` oracle functions in `p` with their concrete hint gates. -/
def toOracleGateProgram (p : Program F) : Program F :=
  toOracleGateProgramWith v6OracleGateBody p

/-- Source-level oracle-gate transformer parameterized by `gateBody` (reuses `s.tablesChecked`
because static tables and maps are unchanged). -/
def toOracleGateSourceWith (gateBody : Function F → Option (Expr F)) (s : Source F) : Source F :=
  { program := toOracleGateProgramWith gateBody s.program
    tables := s.tables
    tablesChecked := s.tablesChecked }

/-- Concrete source-level oracle-gate transformer for the three Protocol `v6` entry points. -/
def toOracleGateSource (s : Source F) : Source F :=
  toOracleGateSourceWith v6OracleGateBody s

/-- World-level oracle-gate semantics matching `toOracleGateProgramWith` on `v6IsOracle` calls and
reusing `s.program` identically for `typed`, `constant`, `constDepth`, and all non-oracle calls. -/
def toOracleGateWorldWith (gateBody : Function F → Option (Expr F)) (s : Source F) : World F :=
  sourceWorld s fun name =>
    if v6IsOracle name then
      (toOracleGateProgramWith gateBody s.program).sourceFunction? name
    else
      s.program.sourceFunction? name

/-- Concrete world-level oracle-gate semantics for the three Protocol `v6` entry points. -/
def toOracleGateWorld (s : Source F) : World F :=
  toOracleGateWorldWith v6OracleGateBody s

/-! ### Pointer-free hint constants and `OracleHintRel` -/

/-- Pointer-free `Constant F` of a 64-bit little-endian byte word. -/
def u64Const (x : U64Bytes) : Constant F :=
  .tuple [.field (x.b0 : F), .field (x.b1 : F), .field (x.b2 : F), .field (x.b3 : F),
          .field (x.b4 : F), .field (x.b5 : F), .field (x.b6 : F), .field (x.b7 : F)]

/-- Pointer-free `Constant F` of a 32-byte digest (`[[Field; 8]; 4]`). -/
def digestConst (d : DigestBytes) : Constant F :=
  .tuple [u64Const d.d0, u64Const d.d1, u64Const d.d2, u64Const d.d3]

/-- Pointer-free `Constant F` of a byte list (`[Field; n]`). -/
def bytesConst (bs : List UInt8) : Constant F :=
  .tuple (bs.map fun b => .field (b.toNat : F))

/-- The 32 little-endian bytes of a `Digest32`. -/
def digestBytesList (d : Digest32) : List UInt8 :=
  byteListToUInt8List (digest32Onto d .nil)

theorem u64Const_toValue (x : U64Bytes) : (u64Const x).toValue = u64V x := by
  simp only [u64Const, Constant.toValue, Value.mapAddress, List.map_cons, List.map_nil, u64V, natV]

theorem digestConst_toValue (d : DigestBytes) : (digestConst d).toValue = digestV d := by
  simp only [digestConst, Constant.toValue, Value.mapAddress, List.map_cons, List.map_nil, digestV,
    u64Const, u64V, natV]

theorem bytesConst_toValue (bs : List UInt8) :
    ((bytesConst bs).toValue : SourceValue F) = .tuple (bs.map fun b => .field (b.toNat : F)) := by
  simp only [bytesConst, Constant.toValue, Value.mapAddress, List.map_map, Function.comp_def]

theorem hasType_digestConst (enums : String → Option Aiur.EnumDecl) (d : DigestBytes) :
    hasType enums digestTy.toCore (digestConst d) = true := by
  simp [hasType, digestTy, Ty.toCore, digestConst, u64Const, Value.type, wellFormed]

private theorem list_map_field_type (bs : List UInt8) :
    (bs.map (fun b : UInt8 => (Value.field (b.toNat : F) : Constant F))).map Value.type =
      List.replicate bs.length Aiur.Ty.field := by
  induction bs with
  | nil => rfl
  | cons _ rest ih => simp [Value.type, ih, List.replicate_succ]

private theorem list_map_field_wf (enums : String → Option Aiur.EnumDecl) (bs : List UInt8) :
    ((bs.map (fun b : UInt8 => (Value.field (b.toNat : F) : Constant F))).map
      (wellFormed enums)).all id = true := by
  induction bs with
  | nil => rfl
  | cons _ rest _ => simp [wellFormed]

theorem hasType_bytesConst (enums : String → Option Aiur.EnumDecl) (bs : List UInt8) :
    hasType enums (Ty.array .field bs.length).toCore (bytesConst bs) = true := by
  simp only [hasType, bytesConst, Ty.toCore, Value.type, list_map_field_type,
    decide_true, wellFormed, list_map_field_wf, Bool.and_self]

theorem ofBytes_digestBytesList (d : Digest32) :
    WireBridge.ofBytes (digestBytesList d) = digest32Onto d .nil :=
  Refine.Transcript.ofBytes_toUInt8List _ (validBytes_digest32Onto d trivial)

theorem digestBytesList_length (d : Digest32) : (digestBytesList d).length = 32 := by
  have hlen := congrArg byteListLen (ofBytes_digestBytesList d)
  rw [WireBridge.byteListLen_ofBytes, byteListLen_digest32Onto] at hlen
  exact hlen

/-- Heap-aware validity predicate on `.hint` outcomes. -/
abbrev HintPred (F : Type) : Type :=
  Heap F → String → SourceValue F → Constant F → Prop

/-- Hint constraint enforcing that the three `"oracle:*"` channels answer according to `G` on
every represented input (and reject uncanonical leaf rows), leaving all other channels free. -/
def OracleHintRel (G : ByteOracleFn) : HintPred F :=
  fun heap channel key val =>
    match channel with
    | "oracle:Transcript::ch_sample8" =>
      ∀ (st : ChallengerState) (ip op : SourceValue F),
        key = .tuple [ip, op] →
        ChRep heap st ip op →
        val = bytesConst (digestBytesList (v6TranscriptBatchHashG G st.input))
    | "oracle:Pcs::leaf_hash_at" =>
      ∀ (q : U64ListList) (lhs : NatList) (t : Nat) (rp lp : SourceValue F),
        key = .tuple [rp, lp, natV t] →
        RepU64ListList heap q rp →
        RepNatList heap lhs lp →
        Canon t →
        LeafNative q →
        (leafHashAtG G q lhs t).ok = 1 ∧
          val = digestConst (leafHashAtG G q lhs t).digest
    | "oracle:Mmcs::mmcs_compress" =>
      ∀ (a b : DigestBytes) (ap bp : SourceValue F),
        key = .tuple [ap, bp] →
        RepDigestP heap a ap →
        RepDigestP heap b bp →
        val = digestConst (v6MerkleCompressG G a b)
    | _ => True

/-! ### Hint-constrained observed source evaluation -/

mutual
  /-- `ObsExpr` restricted so every `.hint` satisfies `accept after channel input value`. -/
  inductive ObsExprWithHints (world : World F) (accept : HintPred F) :
      Types → Environment F Nat → Expr F → Heap F → SourceValue F → Heap F →
        List (Call F) → Prop where
    | block {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (body : ObsExprWithHints world accept types locals expr before result after calls) :
        ObsExprWithHints world accept types locals (.control (.block label) expr)
          before result after calls
    | blockExit {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (body : ObsExitWithHints world accept types locals expr before (.block label)
          result after calls) :
        ObsExprWithHints world accept types locals (.control (.block label) expr)
          before result after calls
    | literal {types : Types} {locals : Environment F Nat} {value : F} {heap : Heap F} :
        ObsExprWithHints world accept types locals (.literal value) heap (.field value) heap []
    | var {types : Types} {locals : Environment F Nat} {name : String} {value : SourceValue F}
        {heap : Heap F}
        (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ObsExprWithHints world accept types locals (.var name) heap value heap []
    | global {types : Types} {locals : Environment F Nat} {name : String} {type : Ty}
        {pattern : Pattern F} {body : Expr F} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ObsExprWithHints world accept [] [] body before result after calls) :
        ObsExprWithHints world accept types locals (.global name (some type))
          before result after calls
    | tuple {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls) :
        ObsExprWithHints world accept types locals (.tuple exprs)
          before (.tuple values) after calls
    | array {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls) :
        ObsExprWithHints world accept types locals (.array exprs)
          before (.tuple values) after calls
    | «repeat» {types : Types} {locals : Environment F Nat} {expr : Expr F} {length : Nat}
        {before after : Heap F} {input : SourceValue F} {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input after calls) :
        ObsExprWithHints world accept types locals (.repeat expr length)
          before (.tuple (List.replicate length input)) after calls
    | index {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input after calls)
        (projected : projectValue input index = .ok result) :
        ObsExprWithHints world accept types locals (.index expr index)
          before result after calls
    | slice {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {start : Nat} {stop : Option Nat} {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input after calls)
        (sliced : sliceValue input start stop = .ok result) :
        ObsExprWithHints world accept types locals (.slice expr start stop)
          before result after calls
    | builtin {types : Types} {locals : Environment F Nat} {operation : Builtin}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls)
        (applied : Builtin.rec (motive := fun _ => Prop)
          (fun t => (Builtin.ascribe t).apply values = .ok result)
          (fun l => (Builtin.debug l).apply values = .ok result)
          (fun a => (Builtin.assertEq a).apply values = .ok result)
          (Builtin.ptrEqEval after values result)
          operation) :
        ObsExprWithHints world accept types locals (.builtin operation exprs)
          before result after calls
    | update {types : Types} {locals : Environment F Nat} {paths : List UpdatePath}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls)
        (updated : Update.value types paths values = .ok result) :
        ObsExprWithHints world accept types locals (.update paths exprs)
          before result after calls
    | record {types : Types} {locals : Environment F Nat} {head : RecordHead}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls) :
        ObsExprWithHints world accept types locals (.record head exprs) before
          (.construct (constructorName types head.type) structConstructor
            (head.order values (.tuple []))) after calls
    | member {types : Types} {locals : Environment F Nat} {expr : Expr F} {field : FieldRef}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input after calls)
        (projected : memberValue types field input = .ok result) :
        ObsExprWithHints world accept types locals (.member expr field)
          before result after calls
    | construct {types : Types} {locals : Environment F Nat} {name : String}
        {args : Option (List Ty)} {ctor : String} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls) :
        ObsExprWithHints world accept types locals (.construct name args ctor exprs) before
          (.construct (instanceName types name args) ctor values) after calls
    | constructAs {types : Types} {locals : Environment F Nat} {params : List String}
        {t : Ty} {ctor : String} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)}
        (items : ObsArgsWithHints world accept types locals exprs before values after calls) :
        ObsExprWithHints world accept types locals (.constructAs params t ctor exprs) before
          (.construct (constructorName types t) ctor values) after calls
    | project {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input after calls)
        (projected : projectValue input index = .ok result) :
        ObsExprWithHints world accept types locals (.project expr index)
          before result after calls
    | letValue {types : Types} {locals bindings : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {before middle after : Heap F} {input result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input middle calls₁)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ObsExprWithHints world accept types (bindings ++ locals) rest
          middle result after calls₂) :
        ObsExprWithHints world accept types locals (.letValue pattern expr rest)
          before result after (calls₁ ++ calls₂)
    | store {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before middle : Heap F} {input : SourceValue F} {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input middle calls) :
        ObsExprWithHints world accept types locals (.store expr)
          before (.ptr input.type middle.length) (middle ++ [input]) calls
    | load {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (pointer : ObsExprWithHints world accept types locals expr before input after calls)
        (loaded : loadValue after input = .ok result) :
        ObsExprWithHints world accept types locals (.load expr) before result after calls
    | hint {types : Types} {locals : Environment F Nat} {t : Ty} {expr : Expr F}
        {channel : String} {before after : Heap F} {input : SourceValue F}
        {calls : List (Call F)}
        (key : ObsExprWithHints world accept types locals expr before input after calls)
        {value : Constant F} (typed : world.typed (t.subst types).toCore value = true)
        (ok : accept after channel input value) :
        ObsExprWithHints world accept types locals (.hint t expr channel)
          before value.toValue after calls
    | neg {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input after calls)
        (operation : evalNeg input = .ok result) :
        ObsExprWithHints world accept types locals (.neg expr) before result after calls
    | binary {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {before middle after : Heap F} {x y result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (left : ObsExprWithHints world accept types locals lhs before x middle calls₁)
        (right : ObsExprWithHints world accept types locals rhs middle y after calls₂)
        (operation : evalBinOp op x y = .ok result) :
        ObsExprWithHints world accept types locals (.binary op lhs rhs)
          before result after (calls₁ ++ calls₂)
    | call {types : Types} {locals : Environment F Nat} {name : String}
        {typeArgs : Option (List Ty)} {args : List (Expr F)}
        {before middle after : Heap F} {values : List (SourceValue F)} {result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (arguments : ObsArgsWithHints world accept types locals args before values middle calls₁)
        (callee : ObsFnWithHints world accept (instanceName types name typeArgs)
          values middle result after calls₂) :
        ObsExprWithHints world accept types locals (.call name typeArgs args) before result after
          (calls₁ ++ ⟨instanceName types name typeArgs, values, middle⟩ :: calls₂)
    | matchValue {types : Types} {locals bindings : Environment F Nat} {expr body : Expr F}
        {arms : List (Pattern F × Expr F)} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input middle calls₁)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ObsExprWithHints world accept types (bindings ++ locals) body
          middle result after calls₂) :
        ObsExprWithHints world accept types locals (.matchValue expr arms)
          before result after (calls₁ ++ calls₂)

  /-- `ObsArgs` restricted so every `.hint` satisfies `accept after channel input value`. -/
  inductive ObsArgsWithHints (world : World F) (accept : HintPred F) :
      Types → Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F →
        List (Call F) → Prop where
    | nil {types : Types} {locals : Environment F Nat} {heap : Heap F} :
        ObsArgsWithHints world accept types locals [] heap [] heap []
    | cons {types : Types} {locals : Environment F Nat} {expr : Expr F} {exprs : List (Expr F)}
        {before middle after : Heap F} {value : SourceValue F} {values : List (SourceValue F)}
        {calls₁ calls₂ : List (Call F)}
        (head : ObsExprWithHints world accept types locals expr before value middle calls₁)
        (tail : ObsArgsWithHints world accept types locals exprs middle values after calls₂) :
        ObsArgsWithHints world accept types locals (expr :: exprs)
          before (value :: values) after (calls₁ ++ calls₂)

  /-- `ObsFn` restricted so every `.hint` satisfies `accept after channel input value`. -/
  inductive ObsFnWithHints (world : World F) (accept : HintPred F) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F →
        List (Call F) → Prop where
    | intro {name : String} {args : List (SourceValue F)} {types : Types}
        {locals : Environment F Nat} {expr : Expr F} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ObsExprWithHints world accept types locals expr before result after calls) :
        ObsFnWithHints world accept name args before result after calls
    | returned {name : String} {args : List (SourceValue F)} {types : Types}
        {locals : Environment F Nat} {expr : Expr F} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ObsExitWithHints world accept types locals expr before .function
          result after calls) :
        ObsFnWithHints world accept name args before result after calls

  /-- `ObsExit` restricted so every `.hint` satisfies `accept after channel input value`. -/
  inductive ObsExitWithHints (world : World F) (accept : HintPred F) :
      Types → Environment F Nat → Expr F → Heap F → ExitTarget → SourceValue F → Heap F →
        List (Call F) → Prop where
    | exit {types : Types} {locals : Environment F Nat} {expr : Expr F} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before result after calls) :
        ObsExitWithHints world accept types locals (.control (.exit target) expr)
          before target result after calls
    | exitPayload {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {outer target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.control (.exit outer) expr)
          before target result after calls
    | fromBlock {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (different : target ≠ .block label)
        (body : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.control (.block label) expr)
          before target result after calls
    | fromGlobal {types : Types} {locals : Environment F Nat} {name : String} {type : Ty}
        {pattern : Pattern F} {body : Expr F} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ObsExitWithHints world accept [] [] body before target result after calls) :
        ObsExitWithHints world accept types locals (.global name (some type))
          before target result after calls
    | fromTuple {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.tuple exprs)
          before target result after calls
    | fromArray {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.array exprs)
          before target result after calls
    | fromRepeat {types : Types} {locals : Environment F Nat} {expr : Expr F} {length : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.repeat expr length)
          before target result after calls
    | fromIndex {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.index expr index)
          before target result after calls
    | fromSlice {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {start : Nat} {stop : Option Nat} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.slice expr start stop)
          before target result after calls
    | fromBuiltin {types : Types} {locals : Environment F Nat} {operation : Builtin}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.builtin operation exprs)
          before target result after calls
    | fromUpdate {types : Types} {locals : Environment F Nat} {paths : List UpdatePath}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.update paths exprs)
          before target result after calls
    | fromRecord {types : Types} {locals : Environment F Nat} {head : RecordHead}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.record head exprs)
          before target result after calls
    | fromMember {types : Types} {locals : Environment F Nat} {expr : Expr F} {field : FieldRef}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.member expr field)
          before target result after calls
    | fromConstruct {types : Types} {locals : Environment F Nat} {name : String}
        {args : Option (List Ty)} {ctor : String} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.construct name args ctor exprs)
          before target result after calls
    | fromConstructAs {types : Types} {locals : Environment F Nat} {params : List String}
        {t : Ty} {ctor : String} {exprs : List (Expr F)} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitWithHints world accept types locals exprs before target
          result after calls) :
        ObsExitWithHints world accept types locals (.constructAs params t ctor exprs)
          before target result after calls
    | fromProject {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.project expr index)
          before target result after calls
    | fromLetValue {types : Types} {locals : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.letValue pattern expr rest)
          before target result after calls
    | letBody {types : Types} {locals bindings : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {target : ExitTarget} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input middle calls₁)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ObsExitWithHints world accept types (bindings ++ locals) rest middle target
          result after calls₂) :
        ObsExitWithHints world accept types locals (.letValue pattern expr rest)
          before target result after (calls₁ ++ calls₂)
    | fromStore {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.store expr)
          before target result after calls
    | fromLoad {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.load expr)
          before target result after calls
    | fromHint {types : Types} {locals : Environment F Nat} {t : Ty} {expr : Expr F}
        {channel : String} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.hint t expr channel)
          before target result after calls
    | fromNeg {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.neg expr)
          before target result after calls
    | binaryLeft {types : Types} {locals : Environment F Nat} {op : BinOp} {left right : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals left before target
          result after calls) :
        ObsExitWithHints world accept types locals (.binary op left right)
          before target result after calls
    | binaryRight {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {target : ExitTarget} {before middle after : Heap F} {input result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (left : ObsExprWithHints world accept types locals lhs before input middle calls₁)
        (right : ObsExitWithHints world accept types locals rhs middle target
          result after calls₂) :
        ObsExitWithHints world accept types locals (.binary op lhs rhs)
          before target result after (calls₁ ++ calls₂)
    | fromCall {types : Types} {locals : Environment F Nat} {name : String}
        {typeArgs : Option (List Ty)} {args : List (Expr F)} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (arguments : ObsArgsExitWithHints world accept types locals args before target
          result after calls) :
        ObsExitWithHints world accept types locals (.call name typeArgs args)
          before target result after calls
    | fromMatchValue {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {arms : List (Pattern F × Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsExitWithHints world accept types locals (.matchValue expr arms)
          before target result after calls
    | matchBody {types : Types} {locals bindings : Environment F Nat} {expr body : Expr F}
        {arms : List (Pattern F × Expr F)} {target : ExitTarget} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)}
        (value : ObsExprWithHints world accept types locals expr before input middle calls₁)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ObsExitWithHints world accept types (bindings ++ locals) body middle target
          result after calls₂) :
        ObsExitWithHints world accept types locals (.matchValue expr arms)
          before target result after (calls₁ ++ calls₂)

  /-- `ObsArgsExit` restricted so every `.hint` satisfies `accept after channel input value`. -/
  inductive ObsArgsExitWithHints (world : World F) (accept : HintPred F) :
      Types → Environment F Nat → List (Expr F) → Heap F → ExitTarget → SourceValue F → Heap F →
        List (Call F) → Prop where
    | head {types : Types} {locals : Environment F Nat} {expr : Expr F} {rest : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitWithHints world accept types locals expr before target
          result after calls) :
        ObsArgsExitWithHints world accept types locals (expr :: rest)
          before target result after calls
    | tail {types : Types} {locals : Environment F Nat} {expr : Expr F} {rest : List (Expr F)}
        {target : ExitTarget} {before middle after : Heap F} {value result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (head : ObsExprWithHints world accept types locals expr before value middle calls₁)
        (tail : ObsArgsExitWithHints world accept types locals rest middle target
          result after calls₂) :
        ObsArgsExitWithHints world accept types locals (expr :: rest)
          before target result after (calls₁ ++ calls₂)
end

/-- Forget the hint predicate to obtain a genuine `ObsFn` derivation in `world`. -/
theorem ObsFnWithHints.toObsFn {world : World F} {accept : HintPred F}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnWithHints world accept name args before result after calls) :
    ObsFn world name args before result after calls := by
  induction h using ObsFnWithHints.rec
    (motive_1 := fun ts ls e b r a cs _ => ObsExpr world ts ls e b r a cs)
    (motive_2 := fun ts ls es b vs a cs _ => ObsArgs world ts ls es b vs a cs)
    (motive_4 := fun ts ls e b tgt r a cs _ => ObsExit world ts ls e b tgt r a cs)
    (motive_5 := fun ts ls es b tgt r a cs _ => ObsArgsExit world ts ls es b tgt r a cs) with
  | block _ ih => exact .block ih
  | blockExit _ ih => exact .blockExit ih
  | literal => exact .literal
  | var l => exact .var l
  | global l i _ ih => exact .global l i ih
  | tuple _ ih => exact .tuple ih
  | array _ ih => exact .array ih
  | «repeat» _ ih => exact .«repeat» ih
  | index _ p ih => exact .index ih p
  | slice _ p ih => exact .slice ih p
  | builtin _ p ih => exact .builtin ih p
  | update _ p ih => exact .update ih p
  | record _ ih => exact .record ih
  | member _ p ih => exact .member ih p
  | construct _ ih => exact .construct ih
  | constructAs _ ih => exact .constructAs ih
  | project _ p ih => exact .project ih p
  | letValue _ m _ ih₁ ih₂ => exact .letValue ih₁ m ih₂
  | store _ ih => exact .store ih
  | load _ p ih => exact .load ih p
  | hint _ t _ ih => exact .hint ih t
  | neg _ p ih => exact .neg ih p
  | binary _ _ p ih₁ ih₂ => exact .binary ih₁ ih₂ p
  | call _ _ ih₁ ih₂ => exact .call ih₁ ih₂
  | matchValue _ s _ ih₁ ih₂ => exact .matchValue ih₁ s ih₂
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | intro p _ ih => exact .intro p ih
  | returned p _ ih => exact .returned p ih
  | exit _ ih => exact .exit ih
  | exitPayload _ ih => exact .exitPayload ih
  | fromBlock d _ ih => exact .fromBlock d ih
  | fromGlobal l i _ ih => exact .fromGlobal l i ih
  | fromTuple _ ih => exact .fromTuple ih
  | fromArray _ ih => exact .fromArray ih
  | fromRepeat _ ih => exact .fromRepeat ih
  | fromIndex _ ih => exact .fromIndex ih
  | fromSlice _ ih => exact .fromSlice ih
  | fromBuiltin _ ih => exact .fromBuiltin ih
  | fromUpdate _ ih => exact .fromUpdate ih
  | fromRecord _ ih => exact .fromRecord ih
  | fromMember _ ih => exact .fromMember ih
  | fromConstruct _ ih => exact .fromConstruct ih
  | fromConstructAs _ ih => exact .fromConstructAs ih
  | fromProject _ ih => exact .fromProject ih
  | fromLetValue _ ih => exact .fromLetValue ih
  | letBody _ m _ ih₁ ih₂ => exact .letBody ih₁ m ih₂
  | fromStore _ ih => exact .fromStore ih
  | fromLoad _ ih => exact .fromLoad ih
  | fromHint _ ih => exact .fromHint ih
  | fromNeg _ ih => exact .fromNeg ih
  | binaryLeft _ ih => exact .binaryLeft ih
  | binaryRight _ _ ih₁ ih₂ => exact .binaryRight ih₁ ih₂
  | fromCall _ ih => exact .fromCall ih
  | fromMatchValue _ ih => exact .fromMatchValue ih
  | matchBody _ s _ ih₁ ih₂ => exact .matchBody ih₁ s ih₂
  | head _ ih => exact .head ih
  | tail _ _ ih₁ ih₂ => exact .tail ih₁ ih₂

/-- Forget the hint predicate and call list to obtain `EvalFn`. -/
theorem ObsFnWithHints.toEvalFn {world : World F} {accept : HintPred F}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnWithHints world accept name args before result after calls) :
    EvalFn world name args before result after :=
  h.toObsFn.erase

/-- Heap monotonicity for `ObsExprWithHints`. -/
theorem ObsExprWithHints.heap_extends {world : World F} {accept : HintPred F}
    {types : Types} {locals : Environment F Nat} {expr : Expr F}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (h : ObsExprWithHints world accept types locals expr before result after calls) :
    Heap.Extends before after := by
  induction h using ObsExprWithHints.rec
    (motive_2 := fun _ _ _ b _ a _ _ => Heap.Extends b a)
    (motive_3 := fun _ _ b _ a _ _ => Heap.Extends b a)
    (motive_4 := fun _ _ _ b _ _ a _ _ => Heap.Extends b a)
    (motive_5 := fun _ _ _ b _ _ a _ _ => Heap.Extends b a) with
  | literal | var | nil => exact Heap.Extends.refl _
  | store _ ih => exact ih.trans (Heap.Extends.snoc _ _)
  | letValue _ _ _ ih₁ ih₂ | binary _ _ _ ih₁ ih₂ | call _ _ ih₁ ih₂ | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂ | letBody _ _ _ ih₁ ih₂ | binaryRight _ _ ih₁ ih₂ | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | _ => assumption

/-- A control-free expression cannot exit abruptly under `ObsExitWithHints`. -/
theorem ObsExitWithHints.hasControl {world : World F} {accept : HintPred F}
    {types : Types} {locals : Environment F Nat} {expr : Expr F} {target : ExitTarget}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (ev : ObsExitWithHints world accept types locals expr before target result after calls) :
    ControlLower.hasControl expr = false → False := by
  induction ev using ObsExitWithHints.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ es _ _ _ _ _ _ =>
      (∀ e ∈ es, ControlLower.hasControl e = false) → False) with
  | exit | exitPayload | fromBlock => simp [ControlLower.hasControl]
  | fromGlobal _ interp _ ih => intro _; exact ih (Consts.toExpr_closed _ interp).noControl
  | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih | fromTuple _ ih | fromArray _ ih
  | fromConstruct _ ih | fromConstructAs _ ih | fromCall _ ih =>
    intro h; exact ih (by simpa [ControlLower.hasControl, List.any_eq_false] using h)
  | fromMember _ ih | fromRepeat _ ih | fromIndex _ ih | fromSlice _ ih | fromProject _ ih
  | fromStore _ ih | fromLoad _ ih | fromHint _ ih | fromNeg _ ih =>
    simpa only [ControlLower.hasControl] using ih
  | fromLetValue _ ih | binaryLeft _ ih | fromMatchValue _ ih =>
    intro h; simp only [ControlLower.hasControl, Bool.or_eq_false_iff] at h; exact ih h.1
  | letBody _ _ _ _ ih | binaryRight _ _ _ ih =>
    intro h; simp only [ControlLower.hasControl, Bool.or_eq_false_iff] at h; exact ih h.2
  | matchBody _ selected _ _ ih =>
    intro h
    obtain ⟨pat, member⟩ := selected_member selected
    simp only [ControlLower.hasControl, Bool.or_eq_false_iff,
      List.any_map, List.any_eq_false, Function.comp_def, id_eq] at h
    exact ih (by simpa using h.2 _ member)
  | head _ ih => rename_i h; exact ih (h _ List.mem_cons_self)
  | tail _ _ _ ih => rename_i h; exact ih (fun e he => h e (List.mem_cons_of_mem _ he))
  | _ => trivial

/-- Lift a hint-constrained `ObsFnWithHints` derivation in `w₁` to `ObsFnG` in `w₂` when the two
worlds agree on constants, typing, constant depth, and non-oracle preparation, and every oracle
sub-derivation satisfying `accept` implies `O`. -/
theorem obsFnWithHints_to_obsFnG {α : Type} {w₁ w₂ : World F} {accept : HintPred F}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (htyped : ∀ t c, w₁.typed t c = w₂.typed t c)
    (hconst : ∀ n t, w₁.constant n t = w₂.constant n t)
    (hdepth : w₁.constDepth = w₂.constDepth)
    (hprep : ∀ n args, isOracle n = false → w₁.prepare n args = w₂.prepare n args)
    (horacle : ∀ n args b r a cs, isOracle n = true →
      ObsFnWithHints w₁ accept n args b r a cs → ∃ log, O n args b r a log)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnWithHints w₁ accept name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnG w₂ isOracle O name args before result after calls' log := by
  have hconstFun : w₁.constant = w₂.constant := funext fun n => funext fun t => hconst n t
  have hmatch : ∀ types heap pat v,
      w₁.matchPattern types heap pat v = w₂.matchPattern types heap pat v := by
    intro types heap pat v
    simp only [World.matchPattern, hconstFun, hdepth]
  have hsel : ∀ types heap v arms,
      selectArm w₁ types heap v arms = selectArm w₂ types heap v arms := by
    intro types heap v arms
    induction arms with
    | nil => rfl
    | cons arm rest ih => simp only [SourceSemantics.selectArm, hmatch, ih]
  induction h using ObsFnWithHints.rec
    (motive_1 := fun ts ls e b r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsExprG w₂ isOracle O ts ls e b r a cs' lg)
    (motive_2 := fun ts ls es b vs a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsArgsG w₂ isOracle O ts ls es b vs a cs' lg)
    (motive_4 := fun ts ls e b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsExitG w₂ isOracle O ts ls e b tgt r a cs' lg)
    (motive_5 := fun ts ls es b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsArgsExitG w₂ isOracle O ts ls es b tgt r a cs' lg) with
  | block _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .block d⟩
  | blockExit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .blockExit d⟩
  | literal => exact ⟨[], [], .slnil, .literal⟩
  | var lookup => exact ⟨[], [], .slnil, .var lookup⟩
  | global lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .global ((hconst _ _).symm.trans lookup) interp d⟩
  | tuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .tuple d⟩
  | array _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .array d⟩
  | «repeat» _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .«repeat» d⟩
  | index _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .index d p⟩
  | slice _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .slice d p⟩
  | builtin _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .builtin d p⟩
  | update _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .update d p⟩
  | record _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .record d⟩
  | member _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .member d p⟩
  | construct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .construct d⟩
  | constructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .constructAs d⟩
  | project _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .project d p⟩
  | letValue _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letValue d₁ ((hmatch _ _ _ _).symm.trans matched) d₂⟩
  | store _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .store d⟩
  | load _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .load d p⟩
  | hint _ typed _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .hint d ((htyped _ _).symm.trans typed)⟩
  | neg _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .neg d p⟩
  | binary _ _ p ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binary d₁ d₂ p⟩
  | call _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append (s₂.cons_cons _), .call d₁ d₂⟩
  | matchValue _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchValue d₁ ((hsel _ _ _ _).symm.trans selected) d₂⟩
  | nil => exact ⟨[], [], .slnil, .nil⟩
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .cons d₁ d₂⟩
  | @intro n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : isOracle n with
    | false =>
      obtain ⟨c, l, hs, d⟩ := ih
      exact ⟨c, l, hs, .intro ho ((hprep n as ho).symm.trans prepared) d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ _ ho (.intro prepared body)
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | @returned n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : isOracle n with
    | false =>
      obtain ⟨c, l, hs, d⟩ := ih
      exact ⟨c, l, hs, .returned ho ((hprep n as ho).symm.trans prepared) d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ _ ho (.returned prepared body)
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | exit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exit d⟩
  | exitPayload _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exitPayload d⟩
  | fromBlock diff _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBlock diff d⟩
  | fromGlobal lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .fromGlobal ((hconst _ _).symm.trans lookup) interp d⟩
  | fromTuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromTuple d⟩
  | fromArray _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromArray d⟩
  | fromRepeat _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRepeat d⟩
  | fromIndex _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromIndex d⟩
  | fromSlice _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromSlice d⟩
  | fromBuiltin _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBuiltin d⟩
  | fromUpdate _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromUpdate d⟩
  | fromRecord _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRecord d⟩
  | fromMember _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMember d⟩
  | fromConstruct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstruct d⟩
  | fromConstructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstructAs d⟩
  | fromProject _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromProject d⟩
  | fromLetValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLetValue d⟩
  | letBody _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letBody d₁ ((hmatch _ _ _ _).symm.trans matched) d₂⟩
  | fromStore _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromStore d⟩
  | fromLoad _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLoad d⟩
  | fromHint _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromHint d⟩
  | fromNeg _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromNeg d⟩
  | binaryLeft _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .binaryLeft d⟩
  | binaryRight _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binaryRight d₁ d₂⟩
  | fromCall _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromCall d⟩
  | fromMatchValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMatchValue d⟩
  | matchBody _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchBody d₁ ((hsel _ _ _ _).symm.trans selected) d₂⟩
  | head _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .head d⟩
  | tail _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁
    obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .tail d₁ d₂⟩

/-! ### Soundness and completeness of the three concrete oracle-gate bodies -/

private theorem constructorName_byteStreamNode :
    constructorName [] byteStreamNodeTy = IxVM.Refinement.byteStreamEnum := by
  decide +kernel

private theorem hasControl_mkByteStream (es : List (Expr F))
    (h : ∀ e ∈ es, ControlLower.hasControl e = false) :
    ControlLower.hasControl (mkByteStreamExpr es) = false := by
  induction es with
  | nil => simp [mkByteStreamExpr, ControlLower.hasControl]
  | cons e rest ih =>
    rw [mkByteStreamExpr, ControlLower.hasControl, ControlLower.hasControl]
    simp [h e List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem hasControl_chSample8GateBody (inp out : String) :
    ControlLower.hasControl (chSample8GateBody inp out) = false := by
  unfold chSample8GateBody letPopByte
  have hfwd : ControlLower.hasControl
      (mkByteStreamExpr ((List.range 32).map fun i => Expr.index (.var "$d") i)) = false := by
    apply hasControl_mkByteStream
    intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    simp [ControlLower.hasControl]
  have hrem : ControlLower.hasControl
      (mkByteStreamExpr ((List.range 24).map fun i => Expr.index (.var "$d") (23 - i))) = false := by
    apply hasControl_mkByteStream
    intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    simp [ControlLower.hasControl]
  simp [ControlLower.hasControl, hfwd, hrem]

private theorem mkByteStream_inv {w : World F} {acc : HintPred F} {locals : Environment F Nat}
    {es : List (Expr F)} {bs : List UInt8}
    (hf : List.Forall₂ (fun e b => ∀ {h r h' cs},
      ObsExprWithHints w acc [] locals e h r h' cs →
        r = MultiStarkSource.Aggregate.Leaf.byteV b ∧ h' = h ∧ cs = []) es bs)
    {h r h' : _} {cs : List (Call F)}
    (ev : ObsExprWithHints w acc [] locals (mkByteStreamExpr es) h r h' cs) :
    Heap.Extends h h' ∧ MultiStarkSource.Aggregate.Leaf.Stream h' bs r ∧ cs = [] := by
  induction hf generalizing h r h' cs with
  | nil =>
    cases ev with
    | store evc =>
      cases evc with
      | construct eva =>
        cases eva
        exact ⟨Heap.Extends.snoc _ _,
          by simpa only [MultiStarkSource.Aggregate.Leaf.node_instance, Value.type] using
            MultiStarkSource.Aggregate.Leaf.stream_nil_snoc _, rfl⟩
  | cons hb _ ih =>
    cases ev with
    | store evc =>
      cases evc with
      | construct eva =>
        cases eva with
        | cons evb eva' =>
          cases eva' with
          | cons evt evnil =>
            cases evnil
            obtain ⟨rfl, rfl, rfl⟩ := hb evb
            obtain ⟨ext, hst, rfl⟩ := ih evt
            exact ⟨ext.trans (Heap.Extends.snoc _ _),
              by simpa only [MultiStarkSource.Aggregate.Leaf.node_instance, Value.type] using
                MultiStarkSource.Aggregate.Leaf.stream_cons_snoc hst, rfl⟩

private theorem mkByteStream_complete {w : World F} {acc : HintPred F}
    {locals : Environment F Nat} {es : List (Expr F)} {bs : List UInt8}
    (hf : List.Forall₂ (fun e b => ∀ h,
      ObsExprWithHints w acc [] locals e h (MultiStarkSource.Aggregate.Leaf.byteV b) h []) es bs)
    (h : Heap F) :
    ∃ r h', ObsExprWithHints w acc [] locals (mkByteStreamExpr es) h r h' [] ∧
      Heap.Extends h h' ∧ MultiStarkSource.Aggregate.Leaf.Stream h' bs r := by
  induction hf generalizing h with
  | nil =>
    refine ⟨_, _, .store (.construct .nil), Heap.Extends.snoc _ _, ?_⟩
    simpa only [MultiStarkSource.Aggregate.Leaf.node_instance, Value.type] using
      MultiStarkSource.Aggregate.Leaf.stream_nil_snoc h
  | cons hb _ ih =>
    obtain ⟨rt, ht, evt, ext, hst⟩ := ih h
    refine ⟨_, _, .store (.construct (.cons (hb h) (.cons evt .nil))),
      ext.trans (Heap.Extends.snoc _ _), ?_⟩
    simpa only [MultiStarkSource.Aggregate.Leaf.node_instance, Value.type] using
      MultiStarkSource.Aggregate.Leaf.stream_cons_snoc hst

private theorem var_inv_wh {w : World F} {acc : HintPred F} {ts : Types}
    {locals : Environment F Nat} {n : String} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} (ev : ObsExprWithHints w acc ts locals (.var n) h r h' cs) :
    locals.find? (·.1 == n) = some (n, r) ∧ h = h' ∧ cs = [] := by
  cases ev with | var l => exact ⟨l, rfl, rfl⟩

private theorem matchCons_inv {w : World F} {h : Heap F} {head tail : String}
    {v : SourceValue F} {bs : Environment F Nat}
    (hm : w.matchPattern [] h (.construct byteStreamNodeTy "Cons" [.bind head, .bind tail]) v =
      .ok (some bs)) :
    ∃ hv tv, v = .construct IxVM.Refinement.byteStreamEnum "Cons" [hv, tv] ∧
      bs = [(head, hv), (tail, tv)] := by
  cases v with
  | construct en ct vs =>
    simp only [World.matchPattern, matchPatternWith, constructorName_byteStreamNode,
      List.length_cons, List.length_nil] at hm
    by_cases hc : (en != IxVM.Refinement.byteStreamEnum || ct != "Cons" || 2 != vs.length)
    · simp [hc, pure, Except.pure] at hm
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, hlen⟩
      rcases vs with _ | ⟨hv, _ | ⟨tv, _ | _⟩⟩ <;> simp at hlen
      simp [List.attach, List.attachWith, List.pmap, matchListWith, matchPatternWith,
        bind, Except.bind, pure, Except.pure] at hm
      exact ⟨hv, tv, rfl, hm.symm⟩
  | _ => simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm

private theorem letPopByte_inv {w : World F} {acc : HintPred F} {locals : Environment F Nat}
    {src head tail : String} {body : Expr F} {h h' : Heap F} {r sp : SourceValue F}
    {cs : List (Call F)} (hsrc : locals.find? (·.1 == src) = some (src, sp))
    (ev : ObsExprWithHints w acc [] locals (letPopByte src head tail body) h r h' cs) :
    ∃ hv tv, loadValue h sp = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [hv, tv]) ∧
      ObsExprWithHints w acc [] ((head, hv) :: (tail, tv) :: locals) body h r h' cs := by
  cases ev with
  | letValue evs hm evb =>
    obtain ⟨hl, rfl, rfl⟩ := var_inv_wh evs
    rw [hsrc] at hl; cases hl
    simp only [World.matchPattern, matchPatternWith, bind, Except.bind] at hm
    cases hld : loadValue h sp with
    | error _ => rw [hld] at hm; cases hm
    | ok v =>
      rw [hld] at hm
      obtain ⟨hv, tv, rfl, rfl⟩ := matchCons_inv hm
      exact ⟨hv, tv, rfl, evb⟩

private theorem mmcsCompressGateBody_sound {w : World F} {G : ByteOracleFn}
    {apName bpName : String} (hne : (apName != bpName) = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExprWithHints w (OracleHintRel G) [] ([apName, bpName].zip args)
      (mmcsCompressGateBody apName bpName) h r h' cs) :
    ∃ log, V6OracleRel G "Mmcs::mmcs_compress" args h r h' log := by
  classical
  have hne' : apName ≠ bpName := bne_iff_ne.mp hne
  have hne'' : (apName == bpName) = false := beq_false_of_ne hne'
  cases ev with
  | store evh =>
    cases evh with
    | hint evk _typed hok =>
      rename_i val
      cases evk with
      | tuple eva =>
        cases eva with
        | cons eva1 eva' =>
          cases eva' with
          | cons eva2 evnil =>
            cases evnil
            obtain ⟨hl1, rfl, rfl⟩ := var_inv_wh eva1
            obtain ⟨hl2, rfl, rfl⟩ := var_inv_wh eva2
            have ext : Heap.Extends h (h ++ [val.toValue]) := Heap.Extends.snoc _ _
            rcases args with _ | ⟨ap, _ | ⟨bp, _ | _⟩⟩
            · simp at hl1
            · simp [hne''] at hl2
            · simp only [List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
                beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hl1
              simp only [List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
                hne'', beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hl2
              subst hl1 hl2
              by_cases hex : ∃ a b, RepDigestP h a ap ∧ RepDigestP h b bp
              · obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hex
                refine ⟨(v6MerkleCompressGWithLog G a₀ b₀).2, ext,
                  (v6MerkleCompressGWithLog_tracksV6 a₀ b₀).consistent G,
                  v6MerkleCompressGWithLog_allV6Batch G a₀ b₀, Nat.le_refl 1, ?_⟩
                intro a b ap' bp' hargs ha hb
                simp only [List.cons.injEq, and_true] at hargs
                obtain ⟨rfl, rfl⟩ := hargs
                obtain rfl : a = a₀ := repDigestP_inj ha ha₀
                obtain rfl : b = b₀ := repDigestP_inj hb hb₀
                have hval := hok a b ap bp rfl ha hb
                subst hval
                rw [digestConst_toValue]
                exact ⟨⟨IxVM.Refinement.Ingress.loadValue_snoc _ _,
                  validDigestBytes_digest32ToDigestBytes _⟩, rfl⟩
              · refine ⟨[], ext, traceConsistent_nil G, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
                intro a b ap' bp' hargs ha hb
                simp only [List.cons.injEq, and_true] at hargs
                obtain ⟨rfl, rfl⟩ := hargs
                exact absurd ⟨a, b, ha, hb⟩ hex
            · refine ⟨[], ext, traceConsistent_nil G, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
              intro _ _ _ _ hargs; cases hargs

private theorem leafHashAtGateBody_sound {w : World F} {G : ByteOracleFn}
    {rName lName tName : String}
    (hne : (rName != lName && rName != tName && lName != tName) = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExprWithHints w (OracleHintRel G) [] ([rName, lName, tName].zip args)
      (leafHashAtGateBody rName lName tName) h r h' cs) :
    ∃ log, V6OracleRel G "Pcs::leaf_hash_at" args h r h' log := by
  classical
  simp only [Bool.and_eq_true, bne_iff_ne] at hne
  have hrl : (rName == lName) = false := beq_false_of_ne hne.1.1
  have hrt : (rName == tName) = false := beq_false_of_ne hne.1.2
  have hlt : (lName == tName) = false := beq_false_of_ne hne.2
  cases ev with
  | store evh =>
    cases evh with
    | hint evk _typed hok =>
      rename_i val
      cases evk with
      | tuple eva =>
        cases eva with
        | cons ev1 eva1 =>
          cases eva1 with
          | cons ev2 eva2 =>
            cases eva2 with
            | cons ev3 evnil =>
              cases evnil
              obtain ⟨hl1, rfl, rfl⟩ := var_inv_wh ev1
              obtain ⟨hl2, rfl, rfl⟩ := var_inv_wh ev2
              obtain ⟨hl3, rfl, rfl⟩ := var_inv_wh ev3
              have ext : Heap.Extends h (h ++ [val.toValue]) := Heap.Extends.snoc _ _
              rcases args with _ | ⟨rp, _ | ⟨lp, _ | ⟨tv, _ | _⟩⟩⟩
              · simp at hl1
              · simp [hrl] at hl2
              · simp [hrt, hlt] at hl3
              · simp only [List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
                  beq_self_eq_true, hrl, hrt, hlt, Option.some.injEq, Prod.mk.injEq, true_and]
                  at hl1 hl2 hl3
                subst hl1 hl2 hl3
                by_cases hex : ∃ q lhs t,
                    tv = natV t ∧ RepU64ListList h q rp ∧ RepNatList h lhs lp ∧
                      Canon t ∧ LeafNative q
                · obtain ⟨q₀, lhs₀, t₀, rfl, hq₀, hl₀, ht₀, hn₀⟩ := hex
                  refine ⟨(leafHashAtGWithLog G q₀ lhs₀ t₀).2, ext,
                    (leafHashAtGWithLog_tracksV6 q₀ lhs₀ t₀).consistent G,
                    leafHashAtGWithLog_allV6Batch G q₀ lhs₀ t₀,
                    leafHashAtGWithLog_snd_length_le G q₀ lhs₀ t₀, ?_⟩
                  intro q lhs t rp' lp' hargs hq hl ht hn
                  simp only [List.cons.injEq, and_true] at hargs
                  obtain ⟨rfl, rfl, htv⟩ := hargs
                  obtain rfl : t = t₀ := natCast_inj ht ht₀ (Value.field.inj htv.symm)
                  obtain rfl : q = q₀ := repU64ListList_inj hq hq₀
                  obtain rfl : lhs = lhs₀ := repNatList_inj hl hl₀
                  obtain ⟨hok1, hval⟩ := hok q lhs t rp lp rfl hq hl ht hn
                  subst hval
                  rw [digestConst_toValue]
                  have hdigOk : DigestOk (leafHashAtG G q lhs t).digest := by
                    unfold leafHashAtG v6MerkleLeafHashCheckedG
                    exact validDigestBytes_digest32ToDigestBytes _
                  exact ⟨hok1, ⟨IxVM.Refinement.Ingress.loadValue_snoc _ _, hdigOk⟩, rfl⟩
                · refine ⟨[], ext, traceConsistent_nil G, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
                  intro q lhs t rp' lp' hargs hq hl ht hn
                  simp only [List.cons.injEq, and_true] at hargs
                  obtain ⟨rfl, rfl, rfl⟩ := hargs
                  exact absurd ⟨q, lhs, t, rfl, hq, hl, ht, hn⟩ hex
              · refine ⟨[], ext, traceConsistent_nil G, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
                intro _ _ _ _ _ hargs; cases hargs

private theorem plain_ne_dollar (s t : String) (hs : s.toList.head? ≠ some '$')
    (ht : t.toList.head? = some '$') : s ≠ t := fun h => hs (h ▸ ht)

private theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ i (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)) →
      List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, hget =>
    .cons (hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall₂_of_getElem (Nat.succ.inj hlen) fun i hx hy =>
        hget (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))

private theorem selectArm_byteStream_nil (w : World F) (h : Heap F) (bNil bCons : Expr F) :
    selectArm w [] h (.construct IxVM.Refinement.byteStreamEnum "Nil" [])
      [(.construct byteStreamNodeTy "Nil" [], bNil),
       (.construct byteStreamNodeTy "Cons" [.bind "$b0", .bind "$r1"], bCons)] =
      .ok (some ([], bNil)) := by
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, List.attach,
    List.attachWith, List.pmap, matchListWith, bind, Except.bind, pure, Except.pure]

private theorem selectArm_byteStream_cons (w : World F) (h : Heap F)
    (v0 r1 : SourceValue F) (bNil bCons : Expr F) :
    selectArm w [] h (.construct IxVM.Refinement.byteStreamEnum "Cons" [v0, r1])
      [(.construct byteStreamNodeTy "Nil" [], bNil),
       (.construct byteStreamNodeTy "Cons" [.bind "$b0", .bind "$r1"], bCons)] =
      .ok (some ([("$b0", v0), ("$r1", r1)], bCons)) := by
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, List.attach,
    List.attachWith, List.pmap, matchListWith, bind, Except.bind, pure, Except.pure]

private theorem tuple3_inv_wh {w : World F} {acc : HintPred F} {locals : Environment F Nat}
    {e0 e1 e2 : Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExprWithHints w acc [] locals (.tuple [e0, e1, e2]) h r h' cs) :
    ∃ v0 v1 v2 h1 h2 c0 c1 c2,
      r = .tuple [v0, v1, v2] ∧
      ObsExprWithHints w acc [] locals e0 h v0 h1 c0 ∧
      ObsExprWithHints w acc [] locals e1 h1 v1 h2 c1 ∧
      ObsExprWithHints w acc [] locals e2 h2 v2 h' c2 := by
  cases ev with
  | tuple eva =>
    cases eva with | cons ev0 eva1 =>
    cases eva1 with | cons ev1 eva2 =>
    cases eva2 with | cons ev2 evn =>
    cases evn
    exact ⟨_, _, _, _, _, _, _, _, rfl, ev0, ev1, ev2⟩

private theorem array8_inv_wh {w : World F} {acc : HintPred F} {locals : Environment F Nat}
    {e0 e1 e2 e3 e4 e5 e6 e7 : Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F}
    (ev : ObsExprWithHints w acc [] locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h' cs)
    (h0 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e0 mh mr mh' mcs →
      mr = v0 ∧ mh = mh' ∧ mcs = [])
    (h1 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e1 mh mr mh' mcs →
      mr = v1 ∧ mh = mh' ∧ mcs = [])
    (h2 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e2 mh mr mh' mcs →
      mr = v2 ∧ mh = mh' ∧ mcs = [])
    (h3 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e3 mh mr mh' mcs →
      mr = v3 ∧ mh = mh' ∧ mcs = [])
    (h4 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e4 mh mr mh' mcs →
      mr = v4 ∧ mh = mh' ∧ mcs = [])
    (h5 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e5 mh mr mh' mcs →
      mr = v5 ∧ mh = mh' ∧ mcs = [])
    (h6 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e6 mh mr mh' mcs →
      mr = v6 ∧ mh = mh' ∧ mcs = [])
    (h7 : ∀ {mh mr mh' mcs}, ObsExprWithHints w acc [] locals e7 mh mr mh' mcs →
      mr = v7 ∧ mh = mh' ∧ mcs = []) :
    r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] ∧ h = h' := by
  cases ev with
  | array eva =>
    cases eva with | cons a0 r1 =>
    cases r1 with | cons a1 r2 =>
    cases r2 with | cons a2 r3 =>
    cases r3 with | cons a3 r4 =>
    cases r4 with | cons a4 r5 =>
    cases r5 with | cons a5 r6 =>
    cases r6 with | cons a6 r7 =>
    cases r7 with | cons a7 rn =>
    cases rn
    obtain ⟨rfl, rfl, _⟩ := h0 a0
    obtain ⟨rfl, rfl, _⟩ := h1 a1
    obtain ⟨rfl, rfl, _⟩ := h2 a2
    obtain ⟨rfl, rfl, _⟩ := h3 a3
    obtain ⟨rfl, rfl, _⟩ := h4 a4
    obtain ⟨rfl, rfl, _⟩ := h5 a5
    obtain ⟨rfl, rfl, _⟩ := h6 a6
    obtain ⟨rfl, rfl, _⟩ := h7 a7
    exact ⟨rfl, rfl⟩

private theorem var_inv_wh' {w : World F} {acc : HintPred F} {locals : Environment F Nat}
    {name : String} {v : SourceValue F}
    (hl : locals.find? (fun p => p.1 == name) = some (name, v))
    {mh mr mh' : _} {mcs : List (Call F)}
    (ev : ObsExprWithHints w acc [] locals (.var name) mh mr mh' mcs) :
    mr = v ∧ mh = mh' ∧ mcs = [] := by
  obtain ⟨h1, rfl, rfl⟩ := var_inv_wh ev
  rw [hl] at h1
  cases h1
  exact ⟨rfl, rfl, rfl⟩

private theorem list_reverse_32 (D : List UInt8) (hDl : D.length = 32) :
    D.reverse =
      D[31] :: D[30] :: D[29] :: D[28] :: D[27] :: D[26] :: D[25] :: D[24] ::
        D.reverse.drop 8 := by
  apply List.ext_getElem
  · simp [hDl]
  · intro i hi1 _
    simp only [List.length_reverse] at hi1
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | k
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp [List.getElem_reverse, hDl]
    · simp only [List.getElem_reverse, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega

private theorem chSample8GateBody_nil_tuple_sound {w : World F} {acc : HintPred F}
    {locals : Environment F Nat} (D : List UInt8) (hDl : D.length = 32)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExprWithHints w acc [] (("$d", (bytesConst D).toValue) :: locals)
      (.tuple [
        .array [.index (.var "$d") 31, .index (.var "$d") 30, .index (.var "$d") 29,
                .index (.var "$d") 28, .index (.var "$d") 27, .index (.var "$d") 26,
                .index (.var "$d") 25, .index (.var "$d") 24],
        mkByteStreamExpr ((List.range 32).map fun i => .index (.var "$d") i),
        mkByteStreamExpr ((List.range 24).map fun i => .index (.var "$d") (23 - i))])
      h r h' cs) :
    Heap.Extends h h' ∧
      RepWordState h'
        (u64OfBytes (D[31]'(by omega)) (D[30]'(by omega)) (D[29]'(by omega)) (D[28]'(by omega))
          (D[27]'(by omega)) (D[26]'(by omega)) (D[25]'(by omega)) (D[24]'(by omega)))
        { input := WireBridge.ofBytes D, output := WireBridge.ofBytes (D.reverse.drop 8) } r := by
  have hidx : ∀ (i : Nat) (hi32 : i < 32) {mh mr mh' mcs},
      ObsExprWithHints w acc [] (("$d", (bytesConst D).toValue) :: locals)
        (.index (.var "$d") i) mh mr mh' mcs →
      mr = MultiStarkSource.Aggregate.Leaf.byteV (D[i]'(hDl ▸ hi32)) ∧
        mh = mh' ∧ mcs = [] := by
    intro i hi32 mh mr mh' mcs evi
    cases evi with
    | index evd hproj =>
      obtain ⟨rfl, rfl, rfl⟩ := var_inv_wh' (v := (bytesConst D).toValue) (by simp) evd
      simp only [bytesConst_toValue, projectValue, List.getElem?_map,
        List.getElem?_eq_getElem (hDl ▸ hi32), Option.map_some, pure,
        Except.pure, Except.ok.injEq] at hproj
      exact ⟨hproj.symm, rfl, rfl⟩
  obtain ⟨_, vfwd, vrem, _, _, _, _, _, rfl, evw, evfwd, evrem⟩ := tuple3_inv_wh ev
  obtain ⟨rfl, rfl⟩ := array8_inv_wh evw
    (hidx 31 (by omega)) (hidx 30 (by omega)) (hidx 29 (by omega)) (hidx 28 (by omega))
    (hidx 27 (by omega)) (hidx 26 (by omega)) (hidx 25 (by omega)) (hidx 24 (by omega))
  have hfwdF : List.Forall₂ (fun e b => ∀ {mh mr mh' mcs},
      ObsExprWithHints w acc [] (("$d", (bytesConst D).toValue) :: locals) e mh mr mh' mcs →
      mr = MultiStarkSource.Aggregate.Leaf.byteV b ∧ mh' = mh ∧ mcs = [])
      ((List.range 32).map fun i => Expr.index (.var "$d") i) D := by
    refine forall₂_of_getElem (by simp [hDl]) (fun i hi1 _ => ?_)
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    intro _ _ _ _ evi
    obtain ⟨r1, r2, r3⟩ := hidx i hi1 evi
    exact ⟨r1, r2.symm, r3⟩
  obtain ⟨ext1, hfwd, _⟩ := mkByteStream_inv hfwdF evfwd
  have hremLen : (D.reverse.drop 8).length = 24 := by simp [hDl]
  have hremF : List.Forall₂ (fun e b => ∀ {mh mr mh' mcs},
      ObsExprWithHints w acc [] (("$d", (bytesConst D).toValue) :: locals) e mh mr mh' mcs →
      mr = MultiStarkSource.Aggregate.Leaf.byteV b ∧ mh' = mh ∧ mcs = [])
      ((List.range 24).map fun i => Expr.index (.var "$d") (23 - i)) (D.reverse.drop 8) := by
    refine forall₂_of_getElem (by simp [hremLen]) (fun i hi1 hi2 => ?_)
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    have heqB : (D.reverse.drop 8)[i]'hi2 = D[23 - i]'(by omega) := by
      simp only [List.getElem_drop, List.getElem_reverse]
      congr 1; omega
    rw [heqB]
    intro _ _ _ _ evi
    obtain ⟨r1, r2, r3⟩ := hidx (23 - i) (by omega) evi
    exact ⟨r1, r2.symm, r3⟩
  obtain ⟨ext2, hrem, _⟩ := mkByteStream_inv hremF evrem
  exact ⟨ext1.trans ext2, u64Ok_ofBytes _ _ _ _ _ _ _ _, vfwd, vrem, rfl,
    ⟨D, rfl, Aiur.Library.Bytes.repByteStream_heapMono₂ _ ext2 hfwd⟩,
    ⟨D.reverse.drop 8, rfl, hrem⟩,
    by simp only [WireBridge.byteListLen_ofBytes, hDl]; decide⟩

private theorem chSample8GateBody_cons_tuple_sound {w : World F} {acc : HintPred F}
    {inName outName : String} (hpIn : inName.toList.head? ≠ some '$')
    {ip op v0 v1 v2 v3 v4 v5 v6 v7 r1 r2 r3 r4 r5 r6 r7 r8 : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExprWithHints w acc []
      [("$b7", v7), ("$r8", r8), ("$b6", v6), ("$r7", r7), ("$b5", v5), ("$r6", r6),
       ("$b4", v4), ("$r5", r5), ("$b3", v3), ("$r4", r4), ("$b2", v2), ("$r3", r3),
       ("$b1", v1), ("$r2", r2), ("$b0", v0), ("$r1", r1), (inName, ip), (outName, op)]
      (.tuple [.array [.var "$b0", .var "$b1", .var "$b2", .var "$b3",
                       .var "$b4", .var "$b5", .var "$b6", .var "$b7"],
               .var inName, .var "$r8"]) h r h' cs) :
    r = .tuple [.tuple [v0, v1, v2, v3, v4, v5, v6, v7], ip, r8] ∧ h = h' := by
  have hbNe : ∀ d : String, d.toList.head? = some '$' → (d == inName) = false :=
    fun d hd => beq_false_of_ne (plain_ne_dollar inName d hpIn hd).symm
  have hlin : ([("$b7", v7), ("$r8", r8), ("$b6", v6), ("$r7", r7), ("$b5", v5), ("$r6", r6),
      ("$b4", v4), ("$r5", r5), ("$b3", v3), ("$r4", r4), ("$b2", v2), ("$r3", r3),
      ("$b1", v1), ("$r2", r2), ("$b0", v0), ("$r1", r1), (inName, ip), (outName, op)] :
      Environment F Nat).find? (fun p => p.1 == inName) = some (inName, ip) := by
    simp [hbNe "$b0" (by decide), hbNe "$b1" (by decide), hbNe "$b2" (by decide),
      hbNe "$b3" (by decide), hbNe "$b4" (by decide), hbNe "$b5" (by decide),
      hbNe "$b6" (by decide), hbNe "$b7" (by decide), hbNe "$r1" (by decide),
      hbNe "$r2" (by decide), hbNe "$r3" (by decide), hbNe "$r4" (by decide),
      hbNe "$r5" (by decide), hbNe "$r6" (by decide), hbNe "$r7" (by decide),
      hbNe "$r8" (by decide)]
  obtain ⟨_, _, _, _, _, _, _, _, rfl, evw, evin, evout⟩ := tuple3_inv_wh ev
  obtain ⟨rfl, rfl⟩ := array8_inv_wh evw
    (var_inv_wh' (v := v0) (by simp)) (var_inv_wh' (v := v1) (by simp))
    (var_inv_wh' (v := v2) (by simp)) (var_inv_wh' (v := v3) (by simp))
    (var_inv_wh' (v := v4) (by simp)) (var_inv_wh' (v := v5) (by simp))
    (var_inv_wh' (v := v6) (by simp)) (var_inv_wh' (v := v7) (by simp))
  obtain ⟨rfl, rfl, _⟩ := var_inv_wh' hlin evin
  obtain ⟨rfl, rfl, _⟩ := var_inv_wh' (v := r8) (by simp) evout
  exact ⟨rfl, rfl⟩

private theorem chSample8G_nil_eq (G : ByteOracleFn) (inp : ByteList)
    (D : List UInt8) (hD : digest32Onto (v6TranscriptBatchHashG G inp) .nil = WireBridge.ofBytes D)
    (hDl : D.length = 32) :
    chSample8G G { input := inp, output := .nil } =
      { word := u64OfBytes D[31] D[30] D[29] D[28] D[27] D[26] D[25] D[24]
        state := { input := WireBridge.ofBytes D, output := WireBridge.ofBytes (D.reverse.drop 8) } } := by
  have hrevB : byteListRevOnto (WireBridge.ofBytes D) .nil = WireBridge.ofBytes D.reverse := by
    rw [show (ByteList.nil) = WireBridge.ofBytes [] from rfl,
      Refine.Transcript.revOnto_ofBytes, List.append_nil]
  simp only [chSample8G, hD, hrevB]
  rw [list_reverse_32 D hDl]
  simp only [Refine.Transcript.pop8_ofBytes]
  rfl

private theorem chSample8GateBody_sound {w : World F} {G : ByteOracleFn}
    {inName outName : String}
    (hchk : (inName != outName && isPlainName inName && isPlainName outName) = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExprWithHints w (OracleHintRel G) [] ([inName, outName].zip args)
      (chSample8GateBody inName outName) h r h' cs) :
    ∃ log, V6OracleRel G "Transcript::ch_sample8" args h r h' log := by
  classical
  have ext0 : Heap.Extends h h' := ev.heap_extends
  by_cases hex : ∃ st ip op, args = [ip, op] ∧ ChRep h st ip op
  · obtain ⟨st, ip, op, rfl, hch⟩ := hex
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    have hio : (inName == outName) = false := beq_false_of_ne hchk.1.1
    have hpIn := head_ne_dollar_of_isPlainName hchk.1.2
    have hchCopy := hch
    obtain ⟨⟨li, hli, hi⟩, ⟨lo, hlo, ho⟩, hlen⟩ := hch
    rcases st with ⟨inp, out⟩
    simp only at hli hlo hlen
    subst hli hlo
    rw [WireBridge.byteListLen_ofBytes] at hlen
    unfold chSample8GateBody at ev
    cases ev with
    | matchValue evl hsel evb =>
      cases evl with
      | load evv hld =>
        obtain ⟨hl, rfl, _⟩ := var_inv_wh evv
        simp only [List.zip_cons_cons, List.zip_nil_right, List.find?_cons, hio,
          beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hl
        subst hl
        cases ho with
        | nil hcell =>
          rename_i addr
          have hld' := IxVM.Refinement.Ingress.load_cell hcell
          rw [hld'] at hld; cases hld
          set op : SourceValue F := .ptr (.enum IxVM.Refinement.byteStreamEnum) addr
          rw [selectArm_byteStream_nil] at hsel
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right] at evb
          cases evb with
          | letValue evh hm evt =>
            simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            cases evh with
            | hint evk _typed hok =>
              rename_i val
              cases evk with
              | tuple evka =>
                cases evka with | cons evki evka' =>
                cases evka' with | cons evko evkn =>
                cases evkn
                obtain ⟨hiEq, rfl, _⟩ := var_inv_wh' (v := ip) (by simp) evki
                obtain ⟨hoEq, rfl, _⟩ := var_inv_wh' (v := op) (by simp [hio]) evko
                have hval := hok ⟨WireBridge.ofBytes li, WireBridge.ofBytes []⟩ ip op
                  (by rw [hiEq, hoEq]) hchCopy
                subst hval
                have hDl : (digestBytesList (v6TranscriptBatchHashG G (WireBridge.ofBytes li))).length =
                    32 := digestBytesList_length _
                have hD : digest32Onto (v6TranscriptBatchHashG G (WireBridge.ofBytes li)) .nil =
                    WireBridge.ofBytes
                      (digestBytesList (v6TranscriptBatchHashG G (WireBridge.ofBytes li))) :=
                  (ofBytes_digestBytesList _).symm
                have ⟨extNil, hrepNil⟩ := chSample8GateBody_nil_tuple_sound _ hDl evt
                have hchEq := chSample8G_nil_eq G (WireBridge.ofBytes li) _ hD hDl
                refine ⟨(chSample8GWithLog G ⟨WireBridge.ofBytes li, WireBridge.ofBytes []⟩).2,
                  extNil,
                  (chSample8GWithLog_tracksV6 _).consistent G,
                  chSample8GWithLog_allV6Batch G _,
                  chSample8GWithLog_snd_length_le G _, ?_⟩
                intro st' ip' op' hargs hch'
                simp only [List.cons.injEq, and_true] at hargs
                obtain ⟨rfl, rfl⟩ := hargs
                obtain rfl : st' = ⟨WireBridge.ofBytes li, WireBridge.ofBytes []⟩ :=
                  chRep_inj hch' hchCopy
                rw [show (WireBridge.ofBytes ([] : List UInt8)) = .nil from rfl, hchEq]
                exact ⟨hrepNil, rfl⟩
        | cons hcell hb0 htail0 =>
          rename_i x0 lo1 addr hv0 r1
          have hld' := IxVM.Refinement.Ingress.load_cell hcell
          rw [hld'] at hld; cases hld
          simp only [Aiur.Library.RepU8] at hb0
          subst hb0
          rw [selectArm_byteStream_cons] at hsel
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append] at evb
          obtain ⟨v1, r2, l1, evb⟩ := letPopByte_inv (sp := r1) (by simp) evb
          obtain ⟨v2, r3, l2, evb⟩ := letPopByte_inv (sp := r2) (by simp) evb
          obtain ⟨v3, r4, l3, evb⟩ := letPopByte_inv (sp := r3) (by simp) evb
          obtain ⟨v4, r5, l4, evb⟩ := letPopByte_inv (sp := r4) (by simp) evb
          obtain ⟨v5, r6, l5, evb⟩ := letPopByte_inv (sp := r5) (by simp) evb
          obtain ⟨v6, r7, l6, evb⟩ := letPopByte_inv (sp := r6) (by simp) evb
          obtain ⟨v7, r8, l7, evb⟩ := letPopByte_inv (sp := r7) (by simp) evb
          have ho' : MultiStarkSource.Aggregate.Leaf.Stream h (x0 :: lo1)
              (.ptr (.enum IxVM.Refinement.byteStreamEnum) addr) :=
            .cons hcell rfl htail0
          obtain ⟨h8, hbytes, htail8⟩ :=
            MultiStarkSource.Aggregate.Sample.stream_take8 ho' hld' l1 l2 l3 l4 l5 l6 l7
          obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rest, hloEq⟩ :=
            Refine.Transcript.list_eight h8
          rw [hloEq] at hbytes htail8
          simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.cons.injEq, and_true] at hbytes
          obtain ⟨h0e, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hbytes
          simp only [List.drop_succ_cons, List.drop_zero] at htail8
          obtain ⟨rfl, rfl⟩ := chSample8GateBody_cons_tuple_sound hpIn evb
          rw [h0e]
          refine ⟨[], Heap.Extends.refl _, traceConsistent_nil G,
            allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
          intro st' ip' op' hargs hch'
          simp only [List.cons.injEq, and_true] at hargs
          obtain ⟨rfl, rfl⟩ := hargs
          obtain rfl : st' = ⟨WireBridge.ofBytes li, WireBridge.ofBytes (x0 :: lo1)⟩ :=
            chRep_inj hch' hchCopy
          rw [hloEq]
          have hchEq : chSample8G G ⟨WireBridge.ofBytes li,
                WireBridge.ofBytes (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest)⟩ =
              { word := u64OfBytes y0 y1 y2 y3 y4 y5 y6 y7
                state := { input := WireBridge.ofBytes li
                           output := WireBridge.ofBytes rest } } := by
            change ({ word := (pop8Bytes
                        (WireBridge.ofBytes (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest))).word
                      state := { input := WireBridge.ofBytes li
                                 output := (pop8Bytes
                                   (WireBridge.ofBytes (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest))).state.output } } :
              SampleU64Out) = _
            rw [Refine.Transcript.pop8_ofBytes]
          rw [hchEq]
          exact ⟨⟨u64Ok_ofBytes _ _ _ _ _ _ _ _, ip, r8, rfl,
            ⟨li, rfl, hi⟩, ⟨rest, rfl, htail8⟩,
            by simpa [WireBridge.byteListLen_ofBytes] using hlen⟩, rfl⟩
  · refine ⟨[], ext0, traceConsistent_nil G, allV6BatchQueries_nil, Nat.zero_le 1, ?_⟩
    intro st ip op hargs hch
    exact absurd ⟨st, ip, op, hargs, hch⟩ hex

private theorem findFunction_toOracleGateProgramWith (gateBody : Function F → Option (Expr F))
    (p : Program F) (name : String) :
    (toOracleGateProgramWith gateBody p).findFunction? name =
      (p.findFunction? name).map fun f =>
        if v6IsOracle f.name && f.typeParams.isEmpty then
          match gateBody f with
          | some b => { f with body := b }
          | none => f
        else f := by
  unfold toOracleGateProgramWith Program.findFunction?
  simp only [List.find?_map, Function.comp_def]
  have hname : ∀ f : Function F,
      (if v6IsOracle f.name && f.typeParams.isEmpty then
        match gateBody f with | some b => { f with body := b } | none => f
       else f).name = f.name := by
    intro f; split
    · cases gateBody f <;> rfl
    · rfl
  simp only [hname]

private theorem sourceFunction_toOracleGateProgramWith_nonOracle
    (gateBody : Function F → Option (Expr F)) (p : Program F) {name : String}
    (hcanon : ∀ k, Instance.ofSymbol name = .ok k → v6IsOracle k.name = false) :
    (toOracleGateProgramWith gateBody p).sourceFunction? name = p.sourceFunction? name := by
  unfold Program.sourceFunction?
  cases hof : Instance.ofSymbol name with
  | error _ => rfl
  | ok k =>
    have hno := hcanon k hof
    simp only [Except.toOption, bind, Option.bind, findFunction_toOracleGateProgramWith]
    cases hff : p.findFunction? k.name with
    | none => rfl
    | some f =>
      have hfn : f.name = k.name := beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == k.name) hff)
      simp only [Option.map_some, hfn, hno, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Well-typedness of the three Protocol `v6` oracle declarations in `p` so `toOracleGateProgram`
replaces each of them with its concrete hint gate (and none of the three is generic). -/
def HasV6OracleGates (p : Program F) : Prop :=
  (∃ f, p.findFunction? "Transcript::ch_sample8" = some f ∧ f.typeParams = [] ∧
    (v6OracleGateBody f).isSome) ∧
  (∃ f, p.findFunction? "Pcs::leaf_hash_at" = some f ∧ f.typeParams = [] ∧
    (v6OracleGateBody f).isSome) ∧
  (∃ f, p.findFunction? "Mmcs::mmcs_compress" = some f ∧ f.typeParams = [] ∧
    (v6OracleGateBody f).isSome)

private theorem hasControl_v6OracleGateBody (f : Function F) (b : Expr F)
    (h : v6OracleGateBody f = some b) : ControlLower.hasControl b = false := by
  unfold v6OracleGateBody at h
  split at h
  · split at h
    · cases h; exact hasControl_chSample8GateBody _ _
    · cases h
  · split at h
    · cases h; simp [leafHashAtGateBody, ControlLower.hasControl]
    · cases h
  · split at h
    · cases h; simp [mmcsCompressGateBody, ControlLower.hasControl]
    · cases h
  · cases h

private theorem v6OracleGate_fn_sound {s : Source F} {w : World F} {G : ByteOracleFn}
    (hgates : HasV6OracleGates s.program)
    (hprepO : ∀ n args, v6IsOracle n = true →
      w.prepare n args = (toOracleGateWorld s).prepare n args)
    {n : String} {args : List (SourceValue F)} {b a : Heap F} {r : SourceValue F}
    {cs : List (Call F)} (ho : v6IsOracle n = true)
    (h : ObsFnWithHints w (OracleHintRel G) n args b r a cs) :
    ∃ log, V6OracleRel G n args b r a log := by
  have extractBody : ∀ (ts : Types) (ls : Environment F Nat) (body : Expr F),
      w.prepare n args = .ok (ts, ls, body) →
      ∃ f bExpr, s.program.findFunction? n = some f ∧
        f.typeParams = [] ∧
        v6OracleGateBody f = some bExpr ∧
        ts = [] ∧ ls = (f.params.map Prod.fst).zip args ∧ body = bExpr := by
    intro ts ls body hprep
    rw [hprepO n args ho] at hprep
    simp only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, ho, ↓reduceIte] at hprep
    have hof : Instance.ofSymbol n = .ok ⟨n, []⟩ := by
      have hp : n.toList.head? ≠ some '$' := by
        simp only [v6IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
        rcases ho with (rfl | rfl) | rfl <;> decide
      simpa [Instance.symbol] using Instance.ofSymbol_symbol ⟨n, []⟩ (fun _ => hp)
    have hfind : ∃ f, s.program.findFunction? n = some f ∧ f.typeParams = [] ∧
        (v6OracleGateBody f).isSome := by
      simp only [v6IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
      rcases ho with (rfl | rfl) | rfl
      · exact hgates.1
      · exact hgates.2.1
      · exact hgates.2.2
    obtain ⟨f, hff, htp, hsome⟩ := hfind
    cases hgb : v6OracleGateBody f with
    | none => simp [hgb] at hsome
    | some bExpr =>
      have hfn : f.name = n := beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == n) hff)
      have hsf : (toOracleGateProgramWith v6OracleGateBody s.program).sourceFunction? n =
          some { types := [], params := f.params.map fun (pn, t) => (pn, (t.subst []).toCore),
                 body := bExpr } := by
        rw [Program.sourceFunction?, hof]
        simp only [Except.toOption, bind, Option.bind, Except.bind,
          findFunction_toOracleGateProgramWith, hff, Option.map_some, hfn, ho, htp,
          List.isEmpty_nil, Bool.and_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          hgb, arguments, List.length_nil, pure, Except.pure, List.zip_nil_right]
      rw [hsf] at hprep
      simp only [SourceFunction.prepare] at hprep
      split at hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact ⟨f, bExpr, hff, htp, hgb, rfl,
          by simp only [List.map_map, Function.comp_def], rfl⟩
      · cases hprep
  have runBody : ∀ {ts ls body},
      w.prepare n args = .ok (ts, ls, body) →
      ObsExprWithHints w (OracleHintRel G) ts ls body b r a cs →
      ∃ log, V6OracleRel G n args b r a log := by
    intro ts ls body hprep evb
    obtain ⟨f, bExpr, hff, _, hgb, rfl, rfl, rfl⟩ := extractBody ts ls body hprep
    have hfn : f.name = n := beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == n) hff)
    simp only [v6IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
    rcases ho with (rfl | rfl) | rfl
    · unfold v6OracleGateBody at hgb
      rw [hfn] at hgb
      cases hp : f.params with
      | nil => simp [hp] at hgb
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [hp] at hgb
        | cons p2 r2 =>
          cases r2 with
          | nil =>
            simp only [hp] at hgb evb
            split at hgb
            · rename_i hchk; cases hgb
              simpa only [List.map_cons, List.map_nil] using chSample8GateBody_sound hchk evb
            · cases hgb
          | cons _ _ => simp [hp] at hgb
    · unfold v6OracleGateBody at hgb
      rw [hfn] at hgb
      cases hp : f.params with
      | nil => simp [hp] at hgb
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [hp] at hgb
        | cons p2 r2 =>
          cases r2 with
          | nil => simp [hp] at hgb
          | cons p3 r3 =>
            cases r3 with
            | nil =>
              simp only [hp] at hgb evb
              split at hgb
              · rename_i hchk; cases hgb
                simpa only [List.map_cons, List.map_nil] using leafHashAtGateBody_sound hchk evb
              · cases hgb
            | cons _ _ => simp [hp] at hgb
    · unfold v6OracleGateBody at hgb
      rw [hfn] at hgb
      cases hp : f.params with
      | nil => simp [hp] at hgb
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [hp] at hgb
        | cons p2 r2 =>
          cases r2 with
          | nil =>
            simp only [hp] at hgb evb
            split at hgb
            · rename_i hchk; cases hgb
              simpa only [List.map_cons, List.map_nil] using mmcsCompressGateBody_sound hchk evb
            · cases hgb
          | cons _ _ => simp [hp] at hgb
  cases h with
  | intro hprep evb => exact runBody hprep evb
  | returned hprep evx =>
    obtain ⟨f, bExpr, _, _, hgb, _, _, hbe⟩ := extractBody _ _ _ hprep
    exact (evx.hasControl (hbe ▸ hasControl_v6OracleGateBody f bExpr hgb)).elim

/-- Any hint-consistent execution of `toOracleGateWorld s` (where the three `"oracle:*"` channels
answer according to `G` and all other hint channels are arbitrary) lifts to an `ObsFnV6 s.world G`
derivation with a sublist of the recorded calls. -/
theorem obsFnWithHints_oracleGateWorld_to_obsFnG_v6 {s : Source F} {G : ByteOracleFn}
    (hgates : HasV6OracleGates s.program)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnWithHints (toOracleGateWorld s) (OracleHintRel G) name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV6 s.world G name args before result after calls' log :=
  obsFnWithHints_to_obsFnG (w₁ := toOracleGateWorld s) (w₂ := s.world)
    (accept := OracleHintRel G) (isOracle := v6IsOracle) (O := V6OracleRel G)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl
    (fun n as hno => by
      simp only [toOracleGateWorld, toOracleGateWorldWith, Source.world, sourceWorld, hno,
        Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ _ _ _ ho hd => v6OracleGate_fn_sound hgates (fun _ _ _ => rfl) ho hd)
    h

/-- Source-level counterpart of `obsFnWithHints_oracleGateWorld_to_obsFnG_v6` for the transformed
`Aiur.Generic.Source F` (`toOracleGateSource s`). Requires constant elaboration agreement (noting
that `elaborateConst` inspects only `enums`, `structs`, and `consts`, via `private` `inferPattern`
in `Aiur.Generic.Elaborate`) and that non-oracle symbol names do not alias an oracle template. -/
theorem obsFnWithHints_oracleGateSource_to_obsFnG_v6 {s : Source F} {G : ByteOracleFn}
    (hgates : HasV6OracleGates s.program)
    (hconst : ∀ n t, (toOracleGateSource s).world.constant n t = s.world.constant n t)
    (hcanon : ∀ n k, v6IsOracle n = false → Instance.ofSymbol n = .ok k → v6IsOracle k.name = false)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnWithHints (toOracleGateSource s).world (OracleHintRel G)
      name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV6 s.world G name args before result after calls' log := by
  have hprepO : ∀ n as, v6IsOracle n = true →
      (toOracleGateSource s).world.prepare n as = (toOracleGateWorld s).prepare n as := by
    intro n as ho
    simp only [toOracleGateSource, toOracleGateSourceWith, toOracleGateWorld,
      toOracleGateWorldWith, Source.world, sourceWorld, ho, ↓reduceIte]
    rfl
  exact obsFnWithHints_to_obsFnG (w₁ := (toOracleGateSource s).world) (w₂ := s.world)
    (accept := OracleHintRel G) (isOracle := v6IsOracle) (O := V6OracleRel G)
    (fun _ _ => rfl) hconst rfl
    (fun n as hno => by
      simp only [toOracleGateSource, toOracleGateSourceWith, Source.world, sourceWorld]
      rw [sourceFunction_toOracleGateProgramWith_nonOracle v6OracleGateBody s.program
        (hcanon n · hno)]
      rfl)
    (fun _ _ _ _ _ _ ho hd => v6OracleGate_fn_sound hgates hprepO ho hd)
    h

/-- Parameterized `ObsFn` bridge for any `gateBody` whose `ObsFn` oracle-gate executions satisfy
`V6OracleRel G` on `toOracleGateWorldWith gateBody s`. -/
theorem obsFn_oracleGateWorld_to_obsFnG_v6 (gateBody : Function F → Option (Expr F))
    {s : Source F} {G : ByteOracleFn}
    (horacle : ∀ n args b r a, v6IsOracle n = true →
      EvalFn (toOracleGateWorldWith gateBody s) n args b r a →
      ∃ log, V6OracleRel G n args b r a log)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn (toOracleGateWorldWith gateBody s) name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV6 s.world G name args before result after calls' log :=
  obsFn_to_obsFnG_of_agree (w₁ := toOracleGateWorldWith gateBody s) (w₂ := s.world)
    (isOracle := v6IsOracle) (O := V6OracleRel G)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl
    (fun n as hno => by
      simp only [toOracleGateWorldWith, Source.world, sourceWorld, hno,
        Bool.false_eq_true, ↓reduceIte])
    horacle h

/-- `MultiStarkSource.Aggregate.program` carries the three expected non-generic oracle functions. -/
private theorem findFunction?_of_sourceFunction?_plain {p : Program F} {name : String}
    {sf : SourceFunction F} (hplain : name.toList.head? ≠ some '$')
    (hsf : p.sourceFunction? name = some sf) :
    ∃ g, p.findFunction? name = some g ∧ g.typeParams = [] ∧
      g.params.map Prod.fst = sf.params.map Prod.fst := by
  have hof : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
    simpa [Instance.symbol] using Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => hplain)
  unfold Program.sourceFunction? at hsf
  simp only [hof, Except.toOption, bind, Option.bind] at hsf
  cases hff : p.findFunction? name with
  | none => simp [hff] at hsf
  | some g =>
    rw [hff] at hsf
    dsimp only at hsf
    cases ha : arguments g.typeParams [] with
    | error _ => simp [ha] at hsf
    | ok ts =>
      rw [ha] at hsf
      simp only [pure, Option.some.injEq] at hsf
      have hlen : g.typeParams.length = 0 := by
        unfold arguments at ha
        simp only [List.length_nil] at ha
        split at ha
        · cases ha
        · rename_i hne; simpa using hne
      refine ⟨g, rfl, List.eq_nil_of_length_eq_zero hlen, ?_⟩
      rw [← hsf]
      simp [List.map_map, Function.comp_def]

theorem aggregate_hasV6OracleGates : HasV6OracleGates MultiStarkSource.Aggregate.program := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hff, htp, hps⟩ := findFunction?_of_sourceFunction?_plain (by decide)
      MultiStarkSource.Aggregate.Transcript.ch_sample8.lookup
    have hfn : g.name = "Transcript::ch_sample8" :=
      beq_iff_eq.mp (List.find?_some (p := fun f : Function F => f.name == "Transcript::ch_sample8") hff)
    have hnames : g.params.map Prod.fst = ["input", "output"] := hps
    rcases hp : g.params with _ | ⟨⟨a, _⟩, _ | ⟨⟨b, _⟩, _ | _⟩⟩ <;>
      simp [hp] at hnames
    obtain ⟨rfl, rfl⟩ := hnames
    exact ⟨g, hff, htp, by simp [v6OracleGateBody, hfn, hp, isPlainName]; decide⟩
  · obtain ⟨g, hff, htp, hps⟩ := findFunction?_of_sourceFunction?_plain (by decide)
      MultiStarkSource.Aggregate.Pcs.leaf_hash_at.lookup
    have hfn : g.name = "Pcs::leaf_hash_at" :=
      beq_iff_eq.mp (List.find?_some (p := fun f : Function F => f.name == "Pcs::leaf_hash_at") hff)
    have hnames : g.params.map Prod.fst = ["rows", "lhs", "target"] := hps
    rcases hp : g.params with _ | ⟨⟨a, _⟩, _ | ⟨⟨b, _⟩, _ | ⟨⟨c, _⟩, _ | _⟩⟩⟩ <;>
      simp [hp] at hnames
    obtain ⟨rfl, rfl, rfl⟩ := hnames
    exact ⟨g, hff, htp, by simp [v6OracleGateBody, hfn, hp]⟩
  · obtain ⟨g, hff, htp, hps⟩ := findFunction?_of_sourceFunction?_plain (by decide)
      MultiStarkSource.Aggregate.Mmcs.mmcs_compress.lookup
    have hfn : g.name = "Mmcs::mmcs_compress" :=
      beq_iff_eq.mp (List.find?_some (p := fun f : Function F => f.name == "Mmcs::mmcs_compress") hff)
    have hnames : g.params.map Prod.fst = ["ap", "bp"] := hps
    rcases hp : g.params with _ | ⟨⟨a, _⟩, _ | ⟨⟨b, _⟩, _ | _⟩⟩ <;>
      simp [hp] at hnames
    obtain ⟨rfl, rfl⟩ := hnames
    exact ⟨g, hff, htp, by simp [v6OracleGateBody, hfn, hp]⟩

/-! ## Section 5: Non-Vacuity Witnesses and Gate Realizability -/

/-- Allocate a byte stream on top of `h`. -/
def allocByteStream (h : Heap F) : List UInt8 → Heap F × SourceValue F
  | [] =>
    let v : SourceValue F := .construct IxVM.Refinement.byteStreamEnum "Nil" []
    (h ++ [v], .ptr (.enum IxVM.Refinement.byteStreamEnum) h.length)
  | b :: bs =>
    let (h', tp) := allocByteStream h bs
    let v : SourceValue F :=
      .construct IxVM.Refinement.byteStreamEnum "Cons" [MultiStarkSource.Aggregate.Leaf.byteV b, tp]
    (h' ++ [v], .ptr (.enum IxVM.Refinement.byteStreamEnum) h'.length)

theorem allocByteStream_spec (h : Heap F) (bs : List UInt8) :
    Heap.Extends h (allocByteStream h bs).1 ∧
      MultiStarkSource.Aggregate.Leaf.Stream (allocByteStream h bs).1 bs (allocByteStream h bs).2 := by
  induction bs with
  | nil =>
    exact ⟨Heap.Extends.snoc _ _, MultiStarkSource.Aggregate.Leaf.stream_nil_snoc h⟩
  | cons b rest ih =>
    simp only [allocByteStream]
    exact ⟨ih.1.trans (Heap.Extends.snoc _ _),
      MultiStarkSource.Aggregate.Leaf.stream_cons_snoc ih.2⟩

/-- Realizability of `mmcsCompressGateBody` in any source world for every `G` and every pair of
represented digests `(a, b)`. -/
theorem oracleGate_mmcs_realizable (s : Source F) (G : ByteOracleFn)
    {before : Heap F} {a b : DigestBytes} {ap bp : SourceValue F}
    (ha : RepDigestP before a ap) (hb : RepDigestP before b bp) :
    ∃ result after log,
      ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] [("ap", ap), ("bp", bp)]
        (mmcsCompressGateBody "ap" "bp") before result after [] ∧
      V6OracleRel G "Mmcs::mmcs_compress" [ap, bp] before result after log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b),
              G (DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)))] := by
  set d := v6MerkleCompressG G a b
  have hkey : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
      [("ap", ap), ("bp", bp)] (.tuple [.var "ap", .var "bp"]) before (.tuple [ap, bp]) before [] :=
    .tuple (.cons (.var rfl) (.cons (.var rfl) .nil))
  have hok : OracleHintRel G before (oracleChannel "Mmcs::mmcs_compress")
      (.tuple [ap, bp]) (digestConst d) := by
    intro a' b' ap' bp' hargs ha' hb'
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl⟩ := hargs
    rw [repDigestP_inj ha' ha, repDigestP_inj hb' hb]
  have hev : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
      [("ap", ap), ("bp", bp)] (mmcsCompressGateBody "ap" "bp") before
      (.ptr (digestConst d).toValue.type before.length) (before ++ [(digestConst d).toValue]) [] :=
    .store (.hint hkey (by
      have ht := hasType_digestConst s.program.enum? d
      simpa only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, digestTy, Ty.subst] using ht) hok)
  obtain ⟨log, hrel⟩ := mmcsCompressGateBody_sound (G := G) (apName := "ap") (bpName := "bp")
    (args := [ap, bp]) rfl hev
  have hpost := hrel.2.2.2.2
  obtain ⟨-, hlog⟩ := hpost a b ap bp rfl ha hb
  exact ⟨_, _, log, hev, hrel, v6OracleRel_traceConsistent hrel, hlog⟩

/-- Realizability of `leafHashAtGateBody` in any source world for every `G` and every valid leaf
opening with `(leafHashAtG G q lhs t).ok = 1`. -/
theorem oracleGate_leaf_realizable (s : Source F) (G : ByteOracleFn)
    {before : Heap F} {q : U64ListList} {lhs : NatList} {t : Nat} {rp lp : SourceValue F}
    (hq : RepU64ListList before q rp) (hl : RepNatList before lhs lp) (ht : Canon t)
    (hn : LeafNative q) (hokLeaf : (leafHashAtG G q lhs t).ok = 1) :
    ∃ result after log,
      ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
        [("rows", rp), ("lhs", lp), ("target", natV t)]
        (leafHashAtGateBody "rows" "lhs" "target") before result after [] ∧
      V6OracleRel G "Pcs::leaf_hash_at" [rp, lp, natV t] before result after log ∧
      TraceConsistent G log ∧
      log = (leafHashAtGWithLog G q lhs t).2 := by
  set d := (leafHashAtG G q lhs t).digest
  have hkey : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
      [("rows", rp), ("lhs", lp), ("target", natV t)]
      (.tuple [.var "rows", .var "lhs", .var "target"]) before
      (.tuple [rp, lp, natV t]) before [] :=
    .tuple (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
  have hok : OracleHintRel G before (oracleChannel "Pcs::leaf_hash_at")
      (.tuple [rp, lp, natV t]) (digestConst d) := by
    intro q' lhs' t' rp' lp' hargs hq' hl' ht' _
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl, htv⟩ := hargs
    rw [repU64ListList_inj hq' hq, repNatList_inj hl' hl, natCast_inj ht' ht (Value.field.inj htv.symm)]
    exact ⟨hokLeaf, rfl⟩
  have hev : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
      [("rows", rp), ("lhs", lp), ("target", natV t)]
      (leafHashAtGateBody "rows" "lhs" "target") before
      (.ptr (digestConst d).toValue.type before.length) (before ++ [(digestConst d).toValue]) [] :=
    .store (.hint hkey (by
      have ht := hasType_digestConst s.program.enum? d
      simpa only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, digestTy, Ty.subst] using ht) hok)
  obtain ⟨log, hrel⟩ := leafHashAtGateBody_sound (G := G) (rName := "rows") (lName := "lhs")
    (tName := "target") (args := [rp, lp, natV t]) rfl hev
  have hpost := hrel.2.2.2.2
  obtain ⟨-, -, hlog⟩ := hpost q lhs t rp lp rfl hq hl ht hn
  exact ⟨_, _, log, hev, hrel, v6OracleRel_traceConsistent hrel, hlog⟩

/-- Realizability of `chSample8GateBody` in any source world for every `G` and every challenger
state with empty output buffer (triggering a fresh transcript hash query). -/
theorem oracleGate_ch_sample8_realizable (s : Source F) (G : ByteOracleFn)
    {before : Heap F} {li : List UInt8} {ip op : SourceValue F}
    (hlen : li.length < 2 ^ 64)
    (hi : MultiStarkSource.Aggregate.Leaf.Stream before li ip)
    (ho : MultiStarkSource.Aggregate.Leaf.Stream before [] op) :
    ∃ result after log,
      ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] [("input", ip), ("output", op)]
        (chSample8GateBody "input" "output") before result after [] ∧
      V6OracleRel G "Transcript::ch_sample8" [ip, op] before result after log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.transcriptInput ⟨li.toArray⟩,
              G (DomainSep.v6Batch.transcriptInput ⟨li.toArray⟩))] := by
  let st : ChallengerState := { input := WireBridge.ofBytes li, output := .nil }
  have hch : ChRep before st ip op :=
    ⟨⟨li, rfl, hi⟩, ⟨[], rfl, ho⟩, by simpa [st, WireBridge.byteListLen_ofBytes] using hlen⟩
  have hcellLd : loadValue before op = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) := by
    cases ho with | nil hcell => exact IxVM.Refinement.Ingress.load_cell hcell
  set D := digestBytesList (v6TranscriptBatchHashG G st.input)
  have hDl : D.length = 32 := digestBytesList_length _
  set locals := [("$d", (bytesConst D).toValue), ("input", ip), ("output", op)]
  have hidx : ∀ (i : Nat) (hi32 : i < 32) (mh : Heap F),
      ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] locals
        (.index (.var "$d") i) mh
        (MultiStarkSource.Aggregate.Leaf.byteV (D[i]'(hDl ▸ hi32))) mh [] := by
    intro i hi32 mh
    refine .index (.var rfl) ?_
    simp only [bytesConst_toValue, projectValue, List.getElem?_map,
      List.getElem?_eq_getElem (hDl ▸ hi32), Option.map_some, pure, Except.pure]
  have hfwdF : List.Forall₂ (fun e b => ∀ mh,
      ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] locals e mh
        (MultiStarkSource.Aggregate.Leaf.byteV b) mh [])
      ((List.range 32).map fun i => Expr.index (.var "$d") i) D := by
    refine forall₂_of_getElem (by simp [hDl]) (fun i hi1 hi2 => ?_)
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    exact hidx i hi1
  obtain ⟨rfwd, hfwd, evfwd, -, -⟩ := mkByteStream_complete hfwdF before
  set remList := D.reverse.drop 8
  have hremLen : remList.length = 24 := by simp [remList, hDl]
  have hremF : List.Forall₂ (fun e b => ∀ mh,
      ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] locals e mh
        (MultiStarkSource.Aggregate.Leaf.byteV b) mh [])
      ((List.range 24).map fun i => Expr.index (.var "$d") (23 - i)) remList := by
    refine forall₂_of_getElem (by simp [hremLen]) (fun i hi1 hi2 => ?_)
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    have heqB : remList[i]'hi2 = D[23 - i]'(by omega) := by
      simp only [remList, List.getElem_drop, List.getElem_reverse]
      congr 1; omega
    rw [heqB]
    exact hidx (23 - i) (by omega)
  obtain ⟨rrem, hrem, evrem, -, -⟩ := mkByteStream_complete hremF hfwd
  have evWord : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] locals
      (.array [.index (.var "$d") 31, .index (.var "$d") 30, .index (.var "$d") 29,
        .index (.var "$d") 28, .index (.var "$d") 27, .index (.var "$d") 26,
        .index (.var "$d") 25, .index (.var "$d") 24])
      before (.tuple [
        MultiStarkSource.Aggregate.Leaf.byteV (D[31]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[30]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[29]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[28]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[27]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[26]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[25]'(by omega)),
        MultiStarkSource.Aggregate.Leaf.byteV (D[24]'(by omega))]) before [] :=
    .array (.cons (hidx 31 (by omega) _) (.cons (hidx 30 (by omega) _)
      (.cons (hidx 29 (by omega) _) (.cons (hidx 28 (by omega) _)
      (.cons (hidx 27 (by omega) _) (.cons (hidx 26 (by omega) _)
      (.cons (hidx 25 (by omega) _) (.cons (hidx 24 (by omega) _) .nil))))))))
  have evTuple : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) [] locals
      (.tuple [
        .array [.index (.var "$d") 31, .index (.var "$d") 30, .index (.var "$d") 29,
          .index (.var "$d") 28, .index (.var "$d") 27, .index (.var "$d") 26,
          .index (.var "$d") 25, .index (.var "$d") 24],
        mkByteStreamExpr ((List.range 32).map fun i => .index (.var "$d") i),
        mkByteStreamExpr ((List.range 24).map fun i => .index (.var "$d") (23 - i))])
      before _ hrem [] :=
    .tuple (.cons evWord (.cons evfwd (.cons evrem .nil)))
  have htyped : (toOracleGateWorld s).typed ((Ty.array .field 32).subst []).toCore (bytesConst D) =
      true := by
    have ht := hasType_bytesConst s.program.enum? D
    rw [hDl] at ht
    simpa only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, Ty.subst] using ht
  have hok : OracleHintRel G before (oracleChannel "Transcript::ch_sample8")
      (.tuple [ip, op]) (bytesConst D) := by
    intro st' ip' op' hargs hch'
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl⟩ := hargs
    rw [chRep_inj hch' hch]
  have hkey : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
      [("input", ip), ("output", op)] (.tuple [.var "input", .var "output"])
      before (.tuple [ip, op]) before [] :=
    .tuple (.cons (.var rfl) (.cons (.var rfl) .nil))
  have hev : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G) []
      [("input", ip), ("output", op)] (chSample8GateBody "input" "output")
      before _ hrem [] :=
    .matchValue (.load (.var rfl) hcellLd) (selectArm_byteStream_nil _ _ _ _)
      (.letValue (bindings := [("$d", (bytesConst D).toValue)])
        (.hint hkey htyped hok)
        (by simp only [World.matchPattern, matchPatternWith, pure, Except.pure]) evTuple)
  obtain ⟨log, hrel⟩ := chSample8GateBody_sound (G := G) (inName := "input") (outName := "output")
    (args := [ip, op]) (by decide) hev
  have hpost := hrel.2.2.2.2
  obtain ⟨-, hlog⟩ := hpost st ip op rfl hch
  have hvalid : validBlake3Input (WireBridge.ofBytes li) = true :=
    (validBlake3Input_eq_true_iff _).mpr
      ⟨Refine.Transcript.validBytes_ofBytes li,
       by rw [WireBridge.byteListLen_ofBytes]; omega⟩
  have hba : byteListToByteArray (WireBridge.ofBytes li) = ⟨li.toArray⟩ := by
    simp only [byteListToByteArray, Refine.Transcript.toUInt8List_ofBytes]
  rw [show (chSample8GWithLog G st).2 = (v6TranscriptBatchHashGWithLog G (WireBridge.ofBytes li)).2
    from rfl, v6TranscriptBatchHashGWithLog_snd_of_valid G hvalid, hba] at hlog
  exact ⟨_, _, log, hev, hrel, v6OracleRel_traceConsistent hrel, hlog⟩

/-- Non-vacuity of `V6OracleRel G "Mmcs::mmcs_compress"` for every oracle `G` and every pair of
valid digests `(a, b)`, starting from freshly allocated heap cells. -/
theorem v6OracleRel_mmcs_nonvacuous (G : ByteOracleFn) (a b : DigestBytes)
    (ha : DigestOk a) (hb : DigestOk b) :
    ∃ (before : Heap F) (ap bp result : SourceValue F) (after : Heap F) (log : List V6Entry),
      RepDigestP before a ap ∧
      RepDigestP before b bp ∧
      V6OracleRel G "Mmcs::mmcs_compress" [ap, bp] before result after log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b),
              G (DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)))] := by
  let h0 : Heap F := []
  let h1 : Heap F := h0 ++ [digestV a]
  let ap : SourceValue F := .ptr (digestV a).type h0.length
  let before : Heap F := h1 ++ [digestV b]
  let bp : SourceValue F := .ptr (digestV b).type h1.length
  have hrepA : RepDigestP before a ap :=
    ⟨Heap.Extends.loadValue_eq (Heap.Extends.snoc h1 _)
      (IxVM.Refinement.Ingress.loadValue_snoc h0 (digestV a)), ha⟩
  have hrepB : RepDigestP before b bp :=
    ⟨IxVM.Refinement.Ingress.loadValue_snoc h1 (digestV b), hb⟩
  obtain ⟨result, after, log, -, hrel, hcon, hlog⟩ :=
    oracleGate_mmcs_realizable MultiStarkSource.Aggregate.source G hrepA hrepB
  exact ⟨before, ap, bp, result, after, log, hrepA, hrepB, hrel, hcon, hlog⟩

/-- Non-vacuity of `V6OracleRel G "Pcs::leaf_hash_at"` for every oracle `G` (on empty rows). -/
theorem v6OracleRel_leaf_nonvacuous (G : ByteOracleFn) :
    ∃ (before : Heap F) (rp lp result : SourceValue F) (after : Heap F) (log : List V6Entry),
      RepU64ListList before .nil rp ∧
      RepNatList before .nil lp ∧
      V6OracleRel G "Pcs::leaf_hash_at" [rp, lp, natV 0] before result after log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.leafInput ByteArray.empty,
              G (DomainSep.v6Batch.leafInput ByteArray.empty))] := by
  let h0 : Heap F := []
  let h1 : Heap F := h0 ++ [.construct u64ListNodeEnum "Nil" []]
  let rp : SourceValue F := .ptr (.enum u64ListNodeEnum) h0.length
  let before : Heap F := h1 ++ [.construct fieldNodeEnum "Nil" []]
  let lp : SourceValue F := .ptr (.enum fieldNodeEnum) h1.length
  have hq : RepU64ListList before .nil rp :=
    Refine.repU64ListList_mono (Heap.Extends.snoc h1 _) (Refine.Mmcs.repList_snoc_nil h0)
  have hl : RepNatList before .nil lp := Refine.Mmcs.repList_snoc_nil h1
  have ht : Canon 0 := by unfold Canon Refine.p Aiur.Library.U32.Goldilocks.modulus; decide
  have hn : LeafNative .nil := by unfold LeafNative Refine.Mmcs.rowsU U64ListList.toL; decide
  obtain ⟨result, after, log, -, hrel, hcon, hlog⟩ :=
    oracleGate_leaf_realizable MultiStarkSource.Aggregate.source G hq hl ht hn rfl
  exact ⟨before, rp, lp, result, after, log, hq, hl, hrel, hcon, hlog⟩

/-- Non-vacuity of `V6OracleRel G "Transcript::ch_sample8"` for every oracle `G` and every byte
list `li` with `li.length < 2 ^ 64` (empty output buffer). -/
theorem v6OracleRel_ch_sample8_nonvacuous (G : ByteOracleFn) (li : List UInt8)
    (hlen : li.length < 2 ^ 64) :
    let st : ChallengerState := { input := WireBridge.ofBytes li, output := .nil }
    ∃ (before : Heap F) (ip op result : SourceValue F) (after : Heap F) (log : List V6Entry),
      ChRep before st ip op ∧
      V6OracleRel G "Transcript::ch_sample8" [ip, op] before result after log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.transcriptInput ⟨li.toArray⟩,
              G (DomainSep.v6Batch.transcriptInput ⟨li.toArray⟩))] := by
  intro st
  let h1 := (allocByteStream ([] : Heap F) li).1
  let ip := (allocByteStream ([] : Heap F) li).2
  have hi1 : MultiStarkSource.Aggregate.Leaf.Stream h1 li ip :=
    (allocByteStream_spec ([] : Heap F) li).2
  let before := (allocByteStream h1 []).1
  let op := (allocByteStream h1 []).2
  have ext2 : Heap.Extends h1 before := (allocByteStream_spec h1 []).1
  have ho : MultiStarkSource.Aggregate.Leaf.Stream before [] op :=
    (allocByteStream_spec h1 []).2
  have hi : MultiStarkSource.Aggregate.Leaf.Stream before li ip :=
    Aiur.Library.Bytes.repByteStream_heapMono₂ _ ext2 hi1
  have hch : ChRep before st ip op :=
    ⟨⟨li, rfl, hi⟩, ⟨[], rfl, ho⟩, by simpa [st, WireBridge.byteListLen_ofBytes] using hlen⟩
  obtain ⟨result, after, log, -, hrel, hcon, hlog⟩ :=
    oracleGate_ch_sample8_realizable MultiStarkSource.Aggregate.source G hlen hi ho
  exact ⟨before, ip, op, result, after, log, hch, hrel, hcon, hlog⟩

/-- Combined non-vacuity witness: for **every** byte oracle `G` (not just `keyedDigest`) and every
pair of valid digests `(a, b)`, all three Protocol `v6` oracle entry points are realized by valid
`V6OracleRel G` tuples (and hence `ObsFnV6 W G` derivations) with `TraceConsistent G log` and the
exact singleton query trace. -/
theorem v6OracleRel_nonvacuous (G : ByteOracleFn) (a b : DigestBytes)
    (ha : DigestOk a) (hb : DigestOk b) :
    (∃ (before : Heap F) (ap bp result : SourceValue F) (after : Heap F) (log : List V6Entry),
      RepDigestP before a ap ∧ RepDigestP before b bp ∧
      ObsFnV6 W G "Mmcs::mmcs_compress" [ap, bp] before result after [] log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b),
              G (DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)))]) ∧
    (∃ (before : Heap F) (rp lp result : SourceValue F) (after : Heap F) (log : List V6Entry),
      RepU64ListList before .nil rp ∧ RepNatList before .nil lp ∧
      ObsFnV6 W G "Pcs::leaf_hash_at" [rp, lp, natV 0] before result after [] log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.leafInput ByteArray.empty,
              G (DomainSep.v6Batch.leafInput ByteArray.empty))]) ∧
    (∃ (before : Heap F) (ip op result : SourceValue F) (after : Heap F) (log : List V6Entry),
      ChRep before { input := .nil, output := .nil } ip op ∧
      ObsFnV6 W G "Transcript::ch_sample8" [ip, op] before result after [] log ∧
      TraceConsistent G log ∧
      log = [(DomainSep.v6Batch.transcriptInput ByteArray.empty,
              G (DomainSep.v6Batch.transcriptInput ByteArray.empty))]) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h, ap, bp, r, h', log, hA, hB, hrel, hcon, hlog⟩ :=
      v6OracleRel_mmcs_nonvacuous G a b ha hb
    exact ⟨h, ap, bp, r, h', log, hA, hB, .oracle v6IsOracle_mmcs_compress hrel, hcon, hlog⟩
  · obtain ⟨h, rp, lp, r, h', log, hq, hl, hrel, hcon, hlog⟩ := v6OracleRel_leaf_nonvacuous G
    exact ⟨h, rp, lp, r, h', log, hq, hl, .oracle v6IsOracle_leaf_hash_at hrel, hcon, hlog⟩
  · obtain ⟨h, ip, op, r, h', log, hch, hrel, hcon, hlog⟩ :=
      v6OracleRel_ch_sample8_nonvacuous G [] (by decide)
    exact ⟨h, ip, op, r, h', log, hch, .oracle v6IsOracle_ch_sample8 hrel, hcon, hlog⟩

/-! ## Section 6: Concrete Static-Freeness Smoke Checks and Axiom Guards -/

#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "Goldilocks::gl_lt_p" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "VkDigest::assert_digest" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "Blake3::bytes_to_addr" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "StarkIO::read_byte_stream" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "SystemDeserialize::read_system" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "ProofDeserialize::read_batch" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "StarkVerifier::read_claims" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "StarkVerifier::assert_same_claims" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "StarkVerifier::sys_pinning" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "Pcs::select_rows" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "Ood::ood_eval" == true
#guard fnFreeOfV6 MultiStarkSource.Aggregate.source "Transcript::ch_sample_field" == false

/--
info: 'Oracle.ObsFnGBridge.ch_sample8_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ch_sample8_refinesG

/--
info: 'Oracle.ObsFnGBridge.leaf_hash_at_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leaf_hash_at_refinesG

/--
info: 'Oracle.ObsFnGBridge.obsFn_to_obsFnG_v6_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms obsFn_to_obsFnG_v6_keyedDigest

/--
info: 'Oracle.ObsFnGBridge.obsFnWithHints_oracleGateWorld_to_obsFnG_v6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms obsFnWithHints_oracleGateWorld_to_obsFnG_v6

/--
info: 'Oracle.ObsFnGBridge.v6OracleRel_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms v6OracleRel_nonvacuous

end Oracle.ObsFnGBridge
