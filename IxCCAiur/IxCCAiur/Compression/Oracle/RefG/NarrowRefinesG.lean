import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Oracle.RefG.AggrBatchG
import IxCCAiur.Compression.Oracle.RefG.PcsCalleesG
import IxCCAiur.Compression.Oracle.RefG.PcsFriG
import IxCCAiur.Compression.Oracle.RefG.StarkVerifierG
import Aiur.Generic.Derive.ObsG
import Aiur.Generic.Refinement.ObsG

/-! # Oracle-Parametric Refinement of `MultiStark.StarkShrinkNarrow.recursionProgram` (`RefineG.Narrow`)

Lifts `Refine.Outer.StarkShrinkNarrowRefines` from concrete `ObsFn NarrowRec.W` against keyed
BLAKE3 to `Oracle.ObsFnGBridge.ObsFnV6 NarrowRec.W G` against an arbitrary byte oracle
`G : CompressWrapPureG.ByteOracleFn`, tracking oracle query logs explicitly throughout:

1. **Section 0 — Derived `ObsG` path lemmas** for the 6 oracle-reaching modified functions of
   `Refine.Outer.NarrowRec.source` (`Pcs::verify_commit_multi`, `Pcs::pcs_fri_verify`,
   `StarkVerifier::{verify_shard, verify_shards, verify_batch, verify_batch_at}`), reusing
   `NarrowRec.Obs.W` and `NarrowRec.Obs.Names.*`.
2. **Section 1 — Static `v6IsOracle`-freeness & `ObsFnV6` transfer
   (`NarrowRec.W → MultiStarkSource.Aggregate.W`)**:
   - `narrow_closedSafe` certifying via `decide +kernel` that all functions of
     `NarrowRec.program` outside the oracle-reaching complement never invoke `v6IsOracle`.
   - `narrow_to_aggr_obsG_sub`, `narrowToAggrCallsG`, `narrow_to_aggr_obsG`,
     `narrow_to_aggr_obsG_subset`, and `narrow_to_aggr_obsG_log` (preserving `log` verbatim,
     handling `Blake3::take_block` via oracle-free drop + `narrow_to_aggr_obs_sub` +
     `ObsFnG.of_obsFn`).
3. **Section 2 — `PcsMultiArity` multi-arity PCS refinement (`pcs_fri_verify_narrow_refinesGF`)**.
4. **Section 3 — `StarkVerifierOuterHop` refinement (`verify_shard_narrow_refinesGF`,
   `verify_shards_narrow_refinesGF`, `verify_batch_narrow_refinesGF`,
   `verify_batch_at_narrow_refinesGF`)**.
5. **Section 4 — Arbitrary-heap top-level refinement
   (`verify_multi_stark_proof_narrow_refinesGF_heap`)** and strict fuel-64 / `CallsLogged`
   corollaries.

Strict proof hygiene: ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/
`native_decide`/`bv_decide`, zero warnings. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-! ## Section 0: Derived `ObsG` Path Lemmas for `NarrowRec.source` -/

open Lean Elab Command Aiur.Generic.Derive Refine.Outer Refine.Outer.NarrowRecDerive in
run_cmd do
  let names : List String := [
    "Pcs::verify_commit_multi",
    "Pcs::pcs_fri_verify",
    "StarkVerifier::verify_shard",
    "StarkVerifier::verify_shards",
    "StarkVerifier::verify_batch",
    "StarkVerifier::verify_batch_at"
  ]
  let _ : Target MultiStark.F := { narrowTarget with obsGenerous := names }
  let table ← match ObsG.nameTable MultiStark.F with
    | .ok t => pure t
    | .error e => throwError "narrow obsG: {e}"
  let run := ObsG.run table Refine.Outer.NarrowRec.source (names.contains ·)
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
    throwError
      "narrow obsG: incomplete derivation (derived={run.derived.size}/{names.length}, skipped={run.skipped.toList}, failures={run.failures.toList})"
  elabText "narrow obsG" (ObsG.text MultiStark.F run)

namespace RefineG.Narrow

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library.List
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open Oracle.ObsFnGBridge Refine.LenientG
open MultiStark (F)
open Refine.Outer
open Refine.Outer.NarrowRec (W)

open private Refine.Outer.IsBlake3Override
  Refine.Outer.narrow_to_aggr_prepare
  Refine.Outer.narrow_to_aggr_closed
  Refine.Outer.narrow_to_aggr_typed
  Refine.Outer.findFunction?_of_sourceFunction?_plain
  Refine.Outer.arguments_nil_eq_ok
  Refine.Outer.override_types_nil
  Refine.Outer.narrow_maps_not_rec
  Refine.Outer.narrow_to_aggr_obs_sub_le
  from IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowObsPcsHelpers

open private Refine.StarkVerifier.ofBytes_byteListToUInt8List
  Refine.StarkVerifier.assertSameClaims_lengths
  from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

open Refine.Outer (IsBlake3Override narrow_to_aggr_prepare narrow_to_aggr_closed
  narrow_to_aggr_typed findFunction?_of_sourceFunction?_plain arguments_nil_eq_ok
  override_types_nil narrow_maps_not_rec narrow_to_aggr_obs_sub_le)

/-! ## Section 1: Static `v6IsOracle`-Freeness & World Transfer `NarrowRec.W → Aggregate.W` -/

/-- Functions in `NarrowRec.program` (and `Aggregate.program`) that transitively reach
`v6IsOracle` (`Transcript::ch_sample8`, `Pcs::leaf_hash_at`, `Mmcs::mmcs_compress`). -/
private def narrowUnsafeNames : List String :=
  [ "Pcs::compress_ordered", "Pcs::leaf_hash_at", "Pcs::inject_maybe", "Pcs::sample_ext_n",
    "Pcs::pcs_check_witness", "Pcs::pcs_betas", "Pcs::sample_query_indices",
    "Pcs::verify_commit_multi", "Pcs::pcs_fri_verify",
    "Aggregation::aggr_verify_child", "Aggregation::aggr_child_check_env_digest",
    "Aggregation::aggr_wrap", "Aggregation::aggr_pair", "Aggregation::aggr_pair_structural",
    "Aggregation::aggr_discharge_binding", "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join", "Aggregation::aggr_verify_range",
    "Aggregation::aggr_child_range", "Aggregation::aggr_range_leaf",
    "Aggregation::aggr_range_join", "Aggregation::aggr_range_root",
    "Aggregation::aggr_verify_bridge_cert", "Aggregation::aggr_dynamic_link",
    "Aggregation::aggr_discharge_eval",
    "Mmcs::mmcs_compress", "Mmcs::frontier_leaves", "Mmcs::frontier_level",
    "Mmcs::frontier_fold", "Mmcs::mmcs_verify_multi",
    "StarkVerifier::verify_shard", "StarkVerifier::verify_shards",
    "StarkVerifier::batch_challenges", "StarkVerifier::verify_batch",
    "StarkVerifier::verify_batch_at",
    "Transcript::ch_sample8", "Transcript::ch_sample_field", "Transcript::ch_sample_ext",
    "Transcript::ch_sample_bits", "Transcript::batch_fiat_shamir",
    "Transcript::pinned_fiat_shamir", "Transcript::shard_fiat_shamir",
    "MultiStark::ix_aggr", "MultiStark::verify_multi_stark_proof" ]

private def narrowUnsafeKeys : List Nat := narrowUnsafeNames.map nameKey

private def isNarrowSafeName (s : String) : Bool :=
  !v6IsOracle s && isPlainName s && !narrowUnsafeKeys.contains (nameKey s)

private def checkClosedSafeComplementNarrow (prog : Generic.Program F) : Bool :=
  prog.functions.all fun f =>
    narrowUnsafeKeys.contains (nameKey f.name) ||
      (!v6IsOracle f.name && isPlainName f.name &&
        (exprDirectCallees f.body).all isNarrowSafeName)

private theorem closedSafe_of_complement_narrow {prog : Generic.Program F}
    (h : checkClosedSafeComplementNarrow prog = true) :
    ClosedSafe prog (fun s => isNarrowSafeName s = true) := by
  unfold checkClosedSafeComplementNarrow at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro name hs
  have hs' : v6IsOracle name = false ∧ isPlainName name = true ∧
      narrowUnsafeKeys.contains (nameKey name) = false := by
    simpa [isNarrowSafeName, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using hs
  refine ⟨hs'.1, head_ne_dollar_of_isPlainName hs'.2.1, fun f hf c hc => ?_⟩
  have hfmem : f ∈ prog.functions := List.mem_of_find?_eq_some hf
  have hfname : f.name = name :=
    beq_iff_eq.mp (List.find?_some (p := fun g : Aiur.Generic.Function F => g.name == name) hf)
  rcases h f hfmem with hbad | ⟨⟨-, -⟩, hdeps⟩
  · rw [hfname, hs'.2.2] at hbad
    cases hbad
  · exact hdeps c hc

theorem narrow_closedSafe :
    ClosedSafe NarrowRec.program (fun s => isNarrowSafeName s = true) :=
  closedSafe_of_complement_narrow (by decide +kernel)

private theorem aggregate_closedSafe_narrow :
    ClosedSafe MultiStarkSource.Aggregate.program (fun s => isNarrowSafeName s = true) :=
  closedSafe_of_complement_narrow (by decide +kernel)

def isNarrowSafeSym (name : String) : Bool :=
  !v6IsOracle name &&
    match Instance.ofSymbol name with
    | .ok k => isNarrowSafeName k.name
    | .error _ => false

/-- Drop an `ObsFnV6 NarrowRec.W G` derivation of any statically oracle-free symbol (plain or
polymorphically instantiated) to `ObsFn NarrowRec.W` with `log = []`. -/
theorem ndrop_sym_log {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : isNarrowSafeSym name = true := by decide +kernel) :
    ObsFn W name args h r h' cs ∧ log = [] := by
  simp only [isNarrowSafeSym, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  exact obsFnG_v6_toObsFn_of_closedSafe (s := NarrowRec.source) narrow_closedSafe hsafe.1
    (fun k hk => by simpa [hk] using hsafe.2) ob

theorem ndrop_sym {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : isNarrowSafeSym name = true := by decide +kernel) :
    ObsFn W name args h r h' cs :=
  (ndrop_sym_log ob hsafe).1

theorem ndrop_plain_log {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : isNarrowSafeName name = true := by decide +kernel) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_closedSafe_plain (s := NarrowRec.source) narrow_closedSafe hsafe ob

theorem ndrop_plain {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : isNarrowSafeName name = true := by decide +kernel) :
    ObsFn W name args h r h' cs :=
  (ndrop_plain_log ob hsafe).1

theorem ndrop_inst_log {G : ByteOracleFn} {callee : String} {targs : List Generic.Ty} {sym : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hsym : (Instance.mk callee targs).symbol = sym := by decide +kernel)
    (hsafe : isNarrowSafeName callee = true := by decide +kernel)
    (ob : ObsFnV6 W G sym args h r h' cs log) :
    ObsFn W sym args h r h' cs ∧ log = [] := by
  subst hsym
  obtain ⟨hno, hplain, -⟩ := narrow_closedSafe callee hsafe
  have hof : Instance.ofSymbol (Instance.mk callee targs).symbol = .ok ⟨callee, targs⟩ :=
    Instance.ofSymbol_symbol ⟨callee, targs⟩ (fun _ => hplain)
  have hroot : v6IsOracle (Instance.mk callee targs).symbol = false := by
    cases targs with
    | nil => simpa [Instance.symbol] using hno
    | cons t ts =>
      have hdollar : (Instance.mk callee (t :: ts)).symbol.toList.head? = some '$' := by
        simp [Instance.symbol, String.toList_ofList]
      have ne : ∀ (u : String), u.toList.head? ≠ some '$' →
          (Instance.mk callee (t :: ts)).symbol ≠ u := fun u hu heq => hu (heq ▸ hdollar)
      simp only [v6IsOracle, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨ne _ (by decide), ne _ (by decide)⟩, ne _ (by decide)⟩
  exact obsFnG_v6_toObsFn_of_closedSafe (s := NarrowRec.source) narrow_closedSafe hroot
    (fun k hk => by rw [hof] at hk; cases hk; exact hsafe) ob

private theorem subClosed_head_g {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) :
    SubClosed w₁ w₂ S types e :=
  h e List.mem_cons_self

private theorem subClosed_tail_g {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) :
    ∀ x ∈ es, SubClosed w₁ w₂ S types x :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem subArm_closed_g {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {arms : List (Generic.Pattern F × Generic.Expr F)} {body : Generic.Expr F}
    {w : World F} {heap : Heap F} {v : SourceValue F} {bindings : Environment F Nat}
    (h : ∀ a ∈ arms, SubClosed w₁ w₂ S types a.2)
    (sel : SourceSemantics.selectArm w types heap v arms = .ok (some (bindings, body))) :
    SubClosed w₁ w₂ S types body := by
  obtain ⟨p, hp⟩ := MultiStarkSource.Transfer.selectArm_mem sel
  exact h _ hp

private theorem subset_append_both_g {α : Type} {a a' b b' : List α}
    (ha : a' ⊆ a) (hb : b' ⊆ b) : a' ++ b' ⊆ a ++ b := fun _ hx => by
  simp only [List.mem_append] at hx ⊢
  exact hx.elim (fun h => .inl (ha h)) (fun h => .inr (hb h))

private theorem subset_call_append_g {α : Type} {x : α} {a a' b b' : List α}
    (ha : a' ⊆ a) (hb : b' ⊆ b) : a' ++ x :: b' ⊆ a ++ x :: b := fun _ hx => by
  simp only [List.mem_append, List.mem_cons] at hx ⊢
  rcases hx with h1 | rfl | h2
  · exact .inl (ha h1)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (hb h2))

private theorem obsExprG_transfer_step {G : ByteOracleFn} {n : Nat}
    (ihFn : ∀ {name args h r h' cs log}, cs.length < n → IsNarrowShared name →
      ObsFnV6 W G name args h r h' cs log →
      ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs)
    {types : Types} {locals : Environment F Nat}
    {expr : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : List V6Entry}
    (hlen : calls.length ≤ n)
    (ev : ObsExprG W v6IsOracle (V6OracleRel G) types locals expr before result after calls log)
    (hc : SubClosed W MultiStarkSource.Aggregate.W IsNarrowShared types expr) :
    ∃ calls',
      ObsExprG MultiStarkSource.Aggregate.W v6IsOracle (V6OracleRel G)
        types locals expr before result after calls' log ∧
      calls' ⊆ calls := by
  revert hlen hc
  induction ev using ObsExprG.rec
    (motive_2 := fun types locals exprs before values after calls log _ =>
      calls.length ≤ n →
      (∀ e ∈ exprs, SubClosed W MultiStarkSource.Aggregate.W IsNarrowShared types e) →
      ∃ calls',
        ObsArgsG MultiStarkSource.Aggregate.W v6IsOracle (V6OracleRel G)
          types locals exprs before values after calls' log ∧
        calls' ⊆ calls)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_4 := fun types locals expr before target result after calls log _ =>
      calls.length ≤ n →
      SubClosed W MultiStarkSource.Aggregate.W IsNarrowShared types expr →
      ∃ calls',
        ObsExitG MultiStarkSource.Aggregate.W v6IsOracle (V6OracleRel G)
          types locals expr before target result after calls' log ∧
        calls' ⊆ calls)
    (motive_5 := fun types locals exprs before target result after calls log _ =>
      calls.length ≤ n →
      (∀ e ∈ exprs, SubClosed W MultiStarkSource.Aggregate.W IsNarrowShared types e) →
      ∃ calls',
        ObsArgsExitG MultiStarkSource.Aggregate.W v6IsOracle (V6OracleRel G)
          types locals exprs before target result after calls' log ∧
        calls' ⊆ calls) with
  | block _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .block d', hs⟩
  | blockExit _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .blockExit d', hs⟩
  | literal => intro _ _; exact ⟨[], .literal, List.nil_subset _⟩
  | var lk => intro _ _; exact ⟨[], .var lk, List.nil_subset _⟩
  | global lk interp _ ih => intro hlen hc; cases hc with | global hag hbody =>
    obtain ⟨cs', d', hs⟩ := ih hlen (hbody _ _ lk interp)
    exact ⟨cs', .global (hag _ lk) interp d', hs⟩
  | tuple _ ih => intro hlen hc; cases hc with | tuple h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .tuple d', hs⟩
  | array _ ih => intro hlen hc; cases hc with | array h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .array d', hs⟩
  | «repeat» _ ih => intro hlen hc; cases hc with | «repeat» h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .«repeat» d', hs⟩
  | index _ hp ih => intro hlen hc; cases hc with | index h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .index d' hp, hs⟩
  | slice _ hp ih => intro hlen hc; cases hc with | slice h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .slice d' hp, hs⟩
  | builtin _ hp ih => intro hlen hc; cases hc with | builtin h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .builtin d' hp, hs⟩
  | update _ hp ih => intro hlen hc; cases hc with | update h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .update d' hp, hs⟩
  | record _ ih => intro hlen hc; cases hc with | record h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .record d', hs⟩
  | member _ hp ih => intro hlen hc; cases hc with | member h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .member d' hp, hs⟩
  | construct _ ih => intro hlen hc; cases hc with | construct h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .construct d', hs⟩
  | constructAs _ ih => intro hlen hc; cases hc with | constructAs h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .constructAs d', hs⟩
  | project _ hp ih => intro hlen hc; cases hc with | project h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .project d' hp, hs⟩
  | letValue _ hm _ ih₁ ih₂ => intro hlen hc; cases hc with | letValue hp hv hb =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hv
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) hb
    exact ⟨c₁ ++ c₂, .letValue d₁ (hp _ _ ▸ hm) d₂, subset_append_both_g hs₁ hs₂⟩
  | store _ ih => intro hlen hc; cases hc with | store h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .store d', hs⟩
  | load _ hp ih => intro hlen hc; cases hc with | load h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .load d' hp, hs⟩
  | hint _ ht ih => intro hlen hc; cases hc with | hint h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .hint d' (narrow_to_aggr_typed _ _ ht), hs⟩
  | neg _ hp ih => intro hlen hc; cases hc with | neg h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .neg d' hp, hs⟩
  | binary _ _ hp ih₁ ih₂ => intro hlen hc; cases hc with | binary hl hr =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hl
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) hr
    exact ⟨c₁ ++ c₂, .binary d₁ d₂ hp, subset_append_both_g hs₁ hs₂⟩
  | call _ hfn ih₁ _ => intro hlen hc; cases hc with | call hS hi =>
    simp only [List.length_append, List.length_cons] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hi
    obtain ⟨c₂, d₂, hs₂⟩ := ihFn (by omega) hS hfn
    exact ⟨c₁ ++ _ :: c₂, .call d₁ d₂, subset_call_append_g hs₁ hs₂⟩
  | matchValue _ hsel _ ih₁ ih₂ => intro hlen hc; cases hc with | matchValue hv hp hb =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hv
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) (subArm_closed_g hb hsel)
    exact ⟨c₁ ++ c₂, .matchValue d₁ (MultiStarkSource.Transfer.selectArm_agree hp ▸ hsel) d₂,
      subset_append_both_g hs₁ hs₂⟩
  | nil => rename_i hlen hc; exact ⟨[], .nil, List.nil_subset _⟩
  | cons _ _ ih₁ ih₂ =>
    rename_i hlen hc
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) (subClosed_head_g hc)
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) (subClosed_tail_g hc)
    exact ⟨c₁ ++ c₂, .cons d₁ d₂, subset_append_both_g hs₁ hs₂⟩
  | intro _ _ _ _ => trivial
  | returned _ _ _ _ => trivial
  | oracle _ _ => trivial
  | exit _ ih => rename_i hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .exit d', hs⟩
  | exitPayload _ ih => rename_i hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .exitPayload d', hs⟩
  | fromBlock diff _ ih => rename_i hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBlock diff d', hs⟩
  | fromGlobal lk interp _ ih => rename_i hlen hc; cases hc with | global hag hbody =>
    obtain ⟨cs', d', hs⟩ := ih hlen (hbody _ _ lk interp)
    exact ⟨cs', .fromGlobal (hag _ lk) interp d', hs⟩
  | fromTuple _ ih => rename_i hlen hc; cases hc with | tuple h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromTuple d', hs⟩
  | fromArray _ ih => rename_i hlen hc; cases hc with | array h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromArray d', hs⟩
  | fromRepeat _ ih => rename_i hlen hc; cases hc with | «repeat» h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRepeat d', hs⟩
  | fromIndex _ ih => rename_i hlen hc; cases hc with | index h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromIndex d', hs⟩
  | fromSlice _ ih => rename_i hlen hc; cases hc with | slice h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromSlice d', hs⟩
  | fromBuiltin _ ih => rename_i hlen hc; cases hc with | builtin h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBuiltin d', hs⟩
  | fromUpdate _ ih => rename_i hlen hc; cases hc with | update h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromUpdate d', hs⟩
  | fromRecord _ ih => rename_i hlen hc; cases hc with | record h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRecord d', hs⟩
  | fromMember _ ih => rename_i hlen hc; cases hc with | member h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromMember d', hs⟩
  | fromConstruct _ ih => rename_i hlen hc; cases hc with | construct h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstruct d', hs⟩
  | fromConstructAs _ ih => rename_i hlen hc; cases hc with | constructAs h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstructAs d', hs⟩
  | fromProject _ ih => rename_i hlen hc; cases hc with | project h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromProject d', hs⟩
  | fromLetValue _ ih => rename_i hlen hc; cases hc with | letValue _ hv _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen hv; exact ⟨cs', .fromLetValue d', hs⟩
  | letBody _ hm _ ih₁ ih₂ => rename_i hlen hc; cases hc with | letValue hp hv hb =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hv
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) hb
    exact ⟨c₁ ++ c₂, .letBody d₁ (hp _ _ ▸ hm) d₂, subset_append_both_g hs₁ hs₂⟩
  | fromStore _ ih => rename_i hlen hc; cases hc with | store h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromStore d', hs⟩
  | fromLoad _ ih => rename_i hlen hc; cases hc with | load h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromLoad d', hs⟩
  | fromHint _ ih => rename_i hlen hc; cases hc with | hint h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromHint d', hs⟩
  | fromNeg _ ih => rename_i hlen hc; cases hc with | neg h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromNeg d', hs⟩
  | binaryLeft _ ih => rename_i hlen hc; cases hc with | binary hl _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen hl; exact ⟨cs', .binaryLeft d', hs⟩
  | binaryRight _ _ ih₁ ih₂ => rename_i hlen hc; cases hc with | binary hl hr =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hl
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) hr
    exact ⟨c₁ ++ c₂, .binaryRight d₁ d₂, subset_append_both_g hs₁ hs₂⟩
  | fromCall _ ih => rename_i hlen hc; cases hc with | call _ hi =>
    obtain ⟨cs', d', hs⟩ := ih hlen hi; exact ⟨cs', .fromCall d', hs⟩
  | fromMatchValue _ ih => rename_i hlen hc; cases hc with | matchValue hv _ _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen hv; exact ⟨cs', .fromMatchValue d', hs⟩
  | matchBody _ hsel _ ih₁ ih₂ => rename_i hlen hc; cases hc with | matchValue hv hp hb =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) hv
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) (subArm_closed_g hb hsel)
    exact ⟨c₁ ++ c₂, .matchBody d₁ (MultiStarkSource.Transfer.selectArm_agree hp ▸ hsel) d₂,
      subset_append_both_g hs₁ hs₂⟩
  | head _ ih =>
    rename_i hlen hc
    obtain ⟨cs', d', hs⟩ := ih hlen (subClosed_head_g hc)
    exact ⟨cs', .head d', hs⟩
  | tail _ _ ih₁ ih₂ =>
    rename_i hlen hc
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := ih₁ (by omega) (subClosed_head_g hc)
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) (subClosed_tail_g hc)
    exact ⟨c₁ ++ c₂, .tail d₁ d₂, subset_append_both_g hs₁ hs₂⟩

private theorem obsExitG_transfer_step {G : ByteOracleFn} {n : Nat}
    (ihFn : ∀ {name args h r h' cs log}, cs.length < n → IsNarrowShared name →
      ObsFnV6 W G name args h r h' cs log →
      ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs)
    {types : Types} {locals : Environment F Nat}
    {expr : Generic.Expr F} {before after : Heap F} {target : ExitTarget} {result : SourceValue F}
    {calls : List (Call F)} {log : List V6Entry}
    (hlen : calls.length ≤ n)
    (ev : ObsExitG W v6IsOracle (V6OracleRel G) types locals expr before target result after calls log)
    (hc : SubClosed W MultiStarkSource.Aggregate.W IsNarrowShared types expr) :
    ∃ calls',
      ObsExitG MultiStarkSource.Aggregate.W v6IsOracle (V6OracleRel G)
        types locals expr before target result after calls' log ∧
      calls' ⊆ calls := by
  revert hlen hc
  induction ev using ObsExitG.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_5 := fun types locals exprs before target result after calls log _ =>
      calls.length ≤ n →
      (∀ e ∈ exprs, SubClosed W MultiStarkSource.Aggregate.W IsNarrowShared types e) →
      ∃ calls',
        ObsArgsExitG MultiStarkSource.Aggregate.W v6IsOracle (V6OracleRel G)
          types locals exprs before target result after calls' log ∧
        calls' ⊆ calls) with
  | block _ _ | blockExit _ _ | literal | var _ | global _ _ _ _ | tuple _ _ | array _ _
  | «repeat» _ _ | index _ _ _ | slice _ _ _ | builtin _ _ _ | update _ _ _ | record _ _
  | member _ _ _ | construct _ _ | constructAs _ _ | project _ _ _ | letValue _ _ _ _ _
  | store _ _ | load _ _ _ | hint _ _ _ | neg _ _ _ | binary _ _ _ _ _ | call _ _ _ _
  | matchValue _ _ _ _ _ | nil | cons _ _ _ _ | intro _ _ _ _ | returned _ _ _ _ | oracle _ _ =>
    trivial
  | exit ev _ => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := obsExprG_transfer_step ihFn hlen ev h; exact ⟨cs', .exit d', hs⟩
  | exitPayload _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .exitPayload d', hs⟩
  | fromBlock diff _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBlock diff d', hs⟩
  | fromGlobal lk interp _ ih => intro hlen hc; cases hc with | global hag hbody =>
    obtain ⟨cs', d', hs⟩ := ih hlen (hbody _ _ lk interp)
    exact ⟨cs', .fromGlobal (hag _ lk) interp d', hs⟩
  | fromTuple _ ih => intro hlen hc; cases hc with | tuple h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromTuple d', hs⟩
  | fromArray _ ih => intro hlen hc; cases hc with | array h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromArray d', hs⟩
  | fromRepeat _ ih => intro hlen hc; cases hc with | «repeat» h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRepeat d', hs⟩
  | fromIndex _ ih => intro hlen hc; cases hc with | index h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromIndex d', hs⟩
  | fromSlice _ ih => intro hlen hc; cases hc with | slice h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromSlice d', hs⟩
  | fromBuiltin _ ih => intro hlen hc; cases hc with | builtin h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBuiltin d', hs⟩
  | fromUpdate _ ih => intro hlen hc; cases hc with | update h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromUpdate d', hs⟩
  | fromRecord _ ih => intro hlen hc; cases hc with | record h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRecord d', hs⟩
  | fromMember _ ih => intro hlen hc; cases hc with | member h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromMember d', hs⟩
  | fromConstruct _ ih => intro hlen hc; cases hc with | construct h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstruct d', hs⟩
  | fromConstructAs _ ih => intro hlen hc; cases hc with | constructAs h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstructAs d', hs⟩
  | fromProject _ ih => intro hlen hc; cases hc with | project h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromProject d', hs⟩
  | fromLetValue _ ih => intro hlen hc; cases hc with | letValue _ hv _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen hv; exact ⟨cs', .fromLetValue d', hs⟩
  | letBody ev matched _ _ ih₂ => intro hlen hc; cases hc with | letValue hp hv hb =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := obsExprG_transfer_step ihFn (by omega) ev hv
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) hb
    exact ⟨c₁ ++ c₂, .letBody d₁ (hp _ _ ▸ matched) d₂, subset_append_both_g hs₁ hs₂⟩
  | fromStore _ ih => intro hlen hc; cases hc with | store h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromStore d', hs⟩
  | fromLoad _ ih => intro hlen hc; cases hc with | load h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromLoad d', hs⟩
  | fromHint _ ih => intro hlen hc; cases hc with | hint h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromHint d', hs⟩
  | fromNeg _ ih => intro hlen hc; cases hc with | neg h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromNeg d', hs⟩
  | binaryLeft _ ih => intro hlen hc; cases hc with | binary hl _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen hl; exact ⟨cs', .binaryLeft d', hs⟩
  | binaryRight ev _ _ ih₂ => intro hlen hc; cases hc with | binary hl hr =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := obsExprG_transfer_step ihFn (by omega) ev hl
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) hr
    exact ⟨c₁ ++ c₂, .binaryRight d₁ d₂, subset_append_both_g hs₁ hs₂⟩
  | fromCall _ ih => intro hlen hc; cases hc with | call _ hi =>
    obtain ⟨cs', d', hs⟩ := ih hlen hi; exact ⟨cs', .fromCall d', hs⟩
  | fromMatchValue _ ih => intro hlen hc; cases hc with | matchValue hv _ _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen hv; exact ⟨cs', .fromMatchValue d', hs⟩
  | matchBody ev sel _ _ ih₂ => intro hlen hc; cases hc with | matchValue hv hp hb =>
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := obsExprG_transfer_step ihFn (by omega) ev hv
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) (subArm_closed_g hb sel)
    exact ⟨c₁ ++ c₂, .matchBody d₁ (MultiStarkSource.Transfer.selectArm_agree hp ▸ sel) d₂,
      subset_append_both_g hs₁ hs₂⟩
  | head _ ih =>
    rename_i hlen hc
    obtain ⟨cs', d', hs⟩ := ih hlen (subClosed_head_g hc); exact ⟨cs', .head d', hs⟩
  | tail ev _ _ ih₂ =>
    rename_i hlen hc
    simp only [List.length_append] at hlen
    obtain ⟨c₁, d₁, hs₁⟩ := obsExprG_transfer_step ihFn (by omega) ev (subClosed_head_g hc)
    obtain ⟨c₂, d₂, hs₂⟩ := ih₂ (by omega) (subClosed_tail_g hc)
    exact ⟨c₁ ++ c₂, .tail d₁ d₂, subset_append_both_g hs₁ hs₂⟩

private theorem take_block_safe : isNarrowSafeName "Blake3::take_block" = true := by decide +kernel

private theorem narrow_to_aggr_obsG_sub_le {G : ByteOracleFn} :
    ∀ n : Nat, ∀ {name : String} {args : List (SourceValue F)}
      {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry},
      cs.length ≤ n → IsNarrowShared name →
      ObsFnV6 W G name args h r h' cs log →
      ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ihFn : ∀ {name args h r h' cs log}, cs.length < n → IsNarrowShared name →
        ObsFnV6 W G name args h r h' cs log →
        ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs :=
      fun hlt hS ob => ih _ hlt (le_refl _) hS ob
    intro name args h h' r cs log hlen hS ob
    by_cases hOv : IsBlake3Override name
    · cases hsym : (Instance.ofSymbol name).toOption with
      | none => simp [IsBlake3Override, hsym] at hOv
      | some key =>
        simp only [IsBlake3Override, hsym, NarrowRecElab.blake3Overrides, List.mem_cons,
          List.not_mem_nil, or_false] at hOv
        rcases key with ⟨kname, ktypes⟩
        simp only at hOv
        subst hOv
        have hof : Instance.ofSymbol name = .ok ⟨"Blake3::take_block", ktypes⟩ := by
          cases ho : Instance.ofSymbol name with
          | error _ => simp [ho, Except.toOption] at hsym
          | ok k => simp [ho, Except.toOption] at hsym; rw [hsym]
        have hroot : v6IsOracle name = false := by
          have ne : ∀ u : String,
              (Instance.ofSymbol u).toOption.map (·.name) ≠ some "Blake3::take_block" →
              name ≠ u := fun u hu heq => by
            subst heq
            simp [hof, Except.toOption] at hu
          simp only [v6IsOracle, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨ne _ (by decide +kernel), ne _ (by decide +kernel)⟩, ne _ (by decide +kernel)⟩
        have hnoC := obsFnG_v6_calls_no_oracle_of_closedSafe (s := NarrowRec.source)
          narrow_closedSafe ob (fun k hk => by rw [hof] at hk; cases hk; exact take_block_safe)
        have obN := (ob.toObsFn_of_no_oracle hroot hnoC).1
        have hlog0 := (ob.toObsFn_of_no_oracle hroot hnoC).2
        subst hlog0
        obtain ⟨cs', obA, hsub⟩ := narrow_to_aggr_obs_sub obN hS
        exact ⟨cs', ObsFnG.of_obsFn obA hroot (fun c hc => hnoC c (hsub hc)), hsub⟩
    · cases ob with
      | oracle ho spec => exact ⟨[], .oracle ho spec, List.nil_subset _⟩
      | intro hno prepared body =>
        obtain ⟨cs', d', hsub⟩ := obsExprG_transfer_step ihFn hlen body
          (narrow_to_aggr_closed name hS hOv _ _ _ _ prepared)
        exact ⟨cs', .intro hno (narrow_to_aggr_prepare name hS hOv _ _ prepared) d', hsub⟩
      | returned hno prepared body =>
        obtain ⟨cs', d', hsub⟩ := obsExitG_transfer_step ihFn hlen body
          (narrow_to_aggr_closed name hS hOv _ _ _ _ prepared)
        exact ⟨cs', .returned hno (narrow_to_aggr_prepare name hS hOv _ _ prepared) d', hsub⟩

/-- Transfer any `ObsFnV6` derivation of a shared function (`IsNarrowShared`, including
`Blake3::take_block` and all of `StarkHash`/`Mmcs`/`Transcript`/`Pcs`) from `NarrowRec.W` into
`MultiStarkSource.Aggregate.W` with a subset call trace `cs' ⊆ cs` and identical oracle log. -/
theorem narrow_to_aggr_obsG_sub {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hc : IsNarrowShared name) :
    ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs :=
  narrow_to_aggr_obsG_sub_le cs.length (le_refl _) hc ob

/-- The transferred `MultiStarkSource.Aggregate.W` call trace chosen for `ob`. -/
noncomputable def narrowToAggrCallsG {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hc : IsNarrowShared name) : List (Call F) :=
  (narrow_to_aggr_obsG_sub ob hc).choose

/-- Transfer any `ObsFnV6` derivation of a shared function (`IsNarrowShared`) from `NarrowRec.W`
into `MultiStarkSource.Aggregate.W` preserving the oracle log verbatim. -/
theorem narrow_to_aggr_obsG {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hc : IsNarrowShared name) :
    ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' (narrowToAggrCallsG ob hc) log :=
  (narrow_to_aggr_obsG_sub ob hc).choose_spec.1

/-- Every call in `narrowToAggrCallsG ob hc` was already recorded in `cs`. -/
theorem narrow_to_aggr_obsG_subset {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hc : IsNarrowShared name) :
    narrowToAggrCallsG ob hc ⊆ cs :=
  (narrow_to_aggr_obsG_sub ob hc).choose_spec.2

/-- Log-preservation corollary of `narrow_to_aggr_obsG_sub`. -/
theorem narrow_to_aggr_obsG_log {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hc : IsNarrowShared name) :
    ∃ cs' log', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log' ∧
      cs' ⊆ cs ∧ log' = log :=
  let ⟨cs', ob', hs⟩ := narrow_to_aggr_obsG_sub ob hc
  ⟨cs', log, ob', hs, rfl⟩

private theorem transfer_aggrG {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h'
      (narrowToAggrCallsG ob (isNarrowShared_of_contains name hne hh)) log :=
  narrow_to_aggr_obsG ob (isNarrowShared_of_contains name hne hh)

private theorem narrow_to_aggr_sym {name : String} {targs : List Generic.Ty} {s1 s2 : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (h1 : (Instance.mk name targs).symbol = s1 := by decide +kernel)
    (h2 : (Instance.mk name targs).symbol = s2 := by decide +kernel)
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (o : ObsFn W s1 args h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W s2 args h r h' cs' := by
  subst h1 h2
  exact ⟨_, narrow_to_aggr_obs o (isNarrowShared_generic name targs hne hh)⟩

private theorem transfer_aggrG_ex {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs :=
  ⟨_, narrow_to_aggr_obsG ob (isNarrowShared_of_contains name hne hh),
    narrow_to_aggr_obsG_subset ob (isNarrowShared_of_contains name hne hh)⟩

/-! ## Section 2: `PcsMultiArity` Multi-Arity PCS Refinement (`pcs_fri_verify_narrow_refinesGF`) -/

open private Refine.Outer.sampleQueryIndices_exact
  Refine.Outer.steps_len_le_sumNatList
  Refine.Outer.nName_field
  Refine.Outer.nName_extL
  Refine.Outer.nName_u64LL
  Refine.Outer.nName_bo
  Refine.Outer.nLength_spec
  Refine.Outer.nLt_range_obs
  Refine.Outer.repList_nil_of_load
  Refine.Outer.repList_cons_of_load
  Refine.Outer.commitStepList_cons_of_load
  Refine.Outer.obs_log_arities_narrow_obs
  Refine.Outer.query_loop_narrow_obs
  Refine.Outer.nat_list_eq_narrow_obs
  Refine.Outer.nBytes_nil
  Refine.Outer.nEq_of_sub_isZero
  Refine.Outer.nRoundBounded_mono
  Refine.Outer.nByteListLen_roundOnto_le
  Refine.Outer.nByteListLen_accsOnto
  Refine.Outer.nSysPinningCanon
  Refine.Outer.nNextPins_small
  Refine.Outer.nRestPins_small
  Refine.Outer.nIsZero_eq_zero
  Refine.Outer.nVsk_seg_ud
  Refine.Outer.narrow_preset_gate_ok
  Refine.Outer.assert_row_budget_narrow_refines
  Refine.Outer.nOpenedRoundLen_eq
  Refine.Outer.nDigest8OfWords_of_digestWV_eq
  Refine.Outer.verify_multi_stark_proof_narrow_noControl
  Refine.Outer.listToNatList
  Refine.Outer.natListToL_listToNatList
  Refine.Outer.natListToL_eq_toL
  Refine.Outer.byteListLen_obsLogArities
  Refine.Outer.byteListLen_extRowOnto'
  Refine.Outer.nRepBytes_nil_of_load_nil
  from IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines

open Refine.Outer (sampleQueryIndices_exact steps_len_le_sumNatList
  nName_field nName_extL nName_u64LL nName_bo nLength_spec nLt_range_obs
  repList_nil_of_load repList_cons_of_load commitStepList_cons_of_load
  obs_log_arities_narrow_obs query_loop_narrow_obs nat_list_eq_narrow_obs
  nBytes_nil nEq_of_sub_isZero nRoundBounded_mono nByteListLen_roundOnto_le
  nByteListLen_accsOnto nSysPinningCanon nNextPins_small nRestPins_small
  nIsZero_eq_zero nVsk_seg_ud narrow_preset_gate_ok assert_row_budget_narrow_refines
  nOpenedRoundLen_eq nDigest8OfWords_of_digestWV_eq
  verify_multi_stark_proof_narrow_noControl listToNatList natListToL_listToNatList
  natListToL_eq_toL byteListLen_obsLogArities byteListLen_extRowOnto'
  nRepBytes_nil_of_load_nil fold_schedule_refines fieldArgsBounded_of_retainedRec)
open Ix.Cert.ProgramBridge (retainedNamesRec)

section PcsMultiArityG

open Refine (Canon natV natCast_inj u64V U64Ok extV ExtOk RepBytes RepNatList RepU64List
  RepU64List3 RepMerkleCap RepMerkleCapList RepExtList RepExtListList RepCommitStepList
  RepOptIdxList RepFriProof listTy extTy FieldArgsBounded callBound
  repMerkleCap_mono repMerkleCapList_mono repU64List_mono repU64List3_mono
  repBatchOpeningList_mono repCommitStepList_mono repExtList_mono repExtListList_mono
  repOptIdxList_mono repNatList_mono)
open Refine.Pcs (RepRound RepPrep RepU8List RepBitListList PcsWf PinsFit
  pinStage1 pinPrep pcsObs pcsMaxW pcsMaxOpen prepCnt PrepRows IndicesShape RowsNarrow
  pcsEntryLeaves length_at bytes_nil concat_bytes len_eq sub_eval add_eval isZero_one lt_one
  prep_count_refines collect_heights_desc_obs tensor_num_challenges_refines heights_fit_obs
  heights_all_obs heights_prep_obs heights_max_obs build_init_buckets_obs
  batchOpenings_cons batchOpenings_nil batchOpening_mk u64List3_store_nil prep_shape
  openingsL_eq stepsL_eq capsL_eq natListLen_toL u64ListLen_toL merkleCapListLen_toL
  batchOpeningListLen_toL commitStepListLen_toL countBound_lt_p canon_of_lt32 tncFuel_le
  tnc_canon heightsFit_one heightsFit_le heightsMax_le mem_heightsPrep mem_collectHeightsDesc
  heightsDesc_collectHeightsDesc bucketsDesc_buildInitBuckets batchOpening_lens commitStep_lens
  queryLoop_rows indicesShape_mono dropIndexBits_shape dropIndexBits_len leavesOk_of
  repRound_mono repPrep_mono repU8List_mono repBitListList_mono
  repBucketList_mono repHeightInfoList_mono bitsL bitssL
  peel_round_rows_obs peel_len peel_narrow drop_index_bits_obs cast_len_inj
  extssL_length bitssL_length glPrime_val canon_iff
  sampleQueryIndices_len sampleQueryIndices_shape mmcs_verify_multi_pcs
  extListList_inv extListList_store_nil natList_store_nil rows_lt extGlListLen_toL
  validBits_of byteBitsOnto_bits)
open Refine.Mmcs (RepDigestList)
open Refine.StarkVerifier (SysOk OodKeyOk ClaimsTotalOk readSystem_extra_ok
  pinsInputOk_of_pinsOk repDigestList_of_rep)
open MultiStarkSource.Aggregate.Sample (stream_mono)

private theorem transfer_aggr_symG {G : ByteOracleFn} {name : String}
    {targs : List Generic.Ty} {sym1 sym2 : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs1 : (Instance.mk name targs).symbol = sym1 := by decide +kernel)
    (hs2 : (Instance.mk name targs).symbol = sym2 := by decide +kernel)
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFnV6 W G sym1 args h r h' cs log) :
    ObsFnV6 MultiStarkSource.Aggregate.W G sym2 args h r h'
      (narrowToAggrCallsG (hs1 ▸ ob) (isNarrowShared_generic name targs hne hh)) log := by
  subst hs1 hs2
  exact narrow_to_aggr_obsG ob (isNarrowShared_generic name targs hne hh)

private theorem ndrop_transfer {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hsafe : isNarrowSafeName name = true := by decide +kernel)
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs ∧ log = [] := by
  obtain ⟨obO, rfl⟩ := ndrop_plain_log ob hsafe
  exact ⟨_, narrow_to_aggr_obs obO (isNarrowShared_of_contains name hne hh),
    narrow_to_aggr_obs_subset obO (isNarrowShared_of_contains name hne hh), rfl⟩

private theorem takeBits_len_exactG : ∀ (n : Nat) (bs : BitList),
    n ≤ bitListLen bs → bitListLen (takeBits bs n) = n
  | 0, _, _ => rfl
  | n + 1, .nil, h => by simp [bitListLen] at h
  | n + 1, .cons _ rest, h => by
    simp only [takeBits, bitListLen] at h ⊢
    rw [takeBits_len_exactG n rest (by omega)]
    omega

private theorem takeBits_len_le_local : ∀ (bs : BitList) (k : Nat),
    bitListLen (takeBits bs k) ≤ k
  | _, 0 => by simp [takeBits, bitListLen]
  | .nil, _ + 1 => by simp [takeBits, bitListLen]
  | .cons _ rest, k + 1 => by
    simp only [takeBits, bitListLen]
    have ih := takeBits_len_le_local rest k
    omega

private theorem takeBits_mem_local : ∀ (bs : BitList) (k b : Nat),
    b ∈ bitsL (takeBits bs k) → b ∈ bitsL bs
  | _, 0, _, h => by simp [takeBits, bitsL] at h
  | .nil, _ + 1, _, h => by simp [takeBits, bitsL] at h
  | .cons _ rest, k + 1, b, h => by
    simp only [takeBits, bitsL, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (takeBits_mem_local rest k b h)

private theorem chSampleBitsG_bits_local (G : ByteOracleFn) (st : ChallengerState) (n : Nat) :
    (∀ b ∈ bitsL (chSampleBitsG G st n).bits, b < 2) ∧
      bitListLen (chSampleBitsG G st n).bits ≤ n := by
  refine ⟨fun b hb => ?_, takeBits_len_le_local _ _⟩
  exact byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _
    (byteBitsOnto_bits _ _ (by simp [bitsL])))) b (takeBits_mem_local _ _ b hb)

private theorem sampleQueryIndicesG_len_local (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState) (g : Nat),
      bitListListLen (sampleQueryIndicesG G st n g) = n
  | 0, _, _ => by simp [sampleQueryIndicesG, bitListListLen]
  | n + 1, st, g => by
    simp only [sampleQueryIndicesG, bitListListLen, sampleQueryIndicesG_len_local G n]; omega

private theorem sampleQueryIndicesG_shape_local (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState) (g : Nat),
      IndicesShape g (sampleQueryIndicesG G st n g)
  | 0, _, _ => fun _ hbs => by simp [sampleQueryIndicesG, bitssL] at hbs
  | n + 1, st, g => fun bs hbs => by
    simp only [sampleQueryIndicesG, bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · obtain ⟨h2, hl⟩ := chSampleBitsG_bits_local G st g
      exact ⟨validBits_of _ h2, hl⟩
    · exact sampleQueryIndicesG_shape_local G n _ g bs hbs

private theorem chSampleBitsG_exact (G : ByteOracleFn) (st : ChallengerState) {n : Nat}
    (hn : n ≤ 32) :
    bitListLen (chSampleBitsG G st n).bits = n ∧ ∀ b ∈ bitsL (chSampleBitsG G st n).bits, b < 2 := by
  refine ⟨?_, (chSampleBitsG_bits_local G st n).1⟩
  unfold chSampleBitsG
  apply takeBits_len_exactG
  simp only [Refine.Pcs.byteBitsOnto_len, bitListLen]
  omega

private theorem sampleQueryIndicesG_exact (G : ByteOracleFn) (st : ChallengerState) (n : Nat)
    {g : Nat} (hg : g ≤ 32) :
    ∀ bs ∈ bitssL (sampleQueryIndicesG G st n g),
      bitListLen bs = g ∧ ∀ b ∈ bitsL bs, b < 2 := by
  induction n generalizing st with
  | zero => intro _ h; simp [sampleQueryIndicesG, bitssL] at h
  | succ k ih =>
    intro bs hbs
    simp only [sampleQueryIndicesG, bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · exact chSampleBitsG_exact G st hg
    · exact ih _ bs hbs

private theorem pcsFriVerifyGF_multi_one {G : ByteOracleFn} {fuel : Nat} {pzi : ByteList}
    {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {opening : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lf mla nq cpb qpb pin : Nat}
    {colRes openRes betaRes : SampleExtNOut} {qpwRes : PowCheckOut} {indices : BitListList}
    {boS1 boS2 boQ : BatchMultiOpening} {io3 : BatchMultiOpeningList} {prows : U64List3}
    {qLoop : QueryLoopOut}
    (hcolD : colRes = sampleExtNGF G fuel ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po)))
    (hopenD : openRes = sampleExtNGF G fuel colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin)))
    (hbetaD : betaRes = pcsBetasGF G fuel openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb)
    (hqpwD : qpwRes = pcsCheckWitnessG G (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings) opening.queryPowWitness qpb)
    (hidxD : indices = sampleQueryIndicesG G qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)))
    (h1 : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits)
    (h2 : batchOpeningListLen opening.inputOpenings = 3 + prepCnt po)
    (h3 : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits)
    (h4 : extGlListLen opening.finalPoly = pow2NatExact lf)
    (hk : tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) < 33)
    (hcol : colRes.ok = 1) (hopen : openRes.ok = 1) (hbeta : betaRes.ok = 1) (hqpw : qpwRes.ok = 1)
    (hg : sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf) < 33)
    (hfit : heightsFit lds lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hio : opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)))
    (hm1 : mmcsVerifyMultiG G s1c boS1.openedValues (heightsAll lds lb) indices boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hm2 : mmcsVerifyMultiG G s2c boS2.openedValues (heightsAll lds lb) indices boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hm3 : mmcsVerifyMultiG G qc boQ.openedValues (heightsAll lds lb) indices boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hprep : PrepRows po io3 prows fun boP =>
          mmcsVerifyMultiG G pc boP.openedValues (heightsPrep lds lb pis)
            (dropIndexBits indices
              (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf) -
                heightsMax (heightsPrep lds lb pis)))
            boP.openingProof (heightsMax (heightsPrep lds lb pis)) = 1)
    (hqlD : qLoop = queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc lds lb .nil)
        (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
      (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
      (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) (lb + lf) mla
      betaRes.vals opening.finalPoly pin z0)
    (hql : qLoop.ok = 1)
    (hvc : verifyCommitMultiG G opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
      indices (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) mla = 1) :
    pcsFriVerifyGF G fuel pzi s1 s2 q po opening s1c s2c qc pc pis lds zeta lb lf mla nq cpb qpb
      pin z0 = 1 := by
  subst hcolD hopenD hbetaD hqpwD hidxD hqlD
  have hg' : ¬ (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf) ≥ 33) := by
    omega
  have hk' : ¬ (tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33) := by omega
  unfold pcsFriVerifyGF pcsFriTailG
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hk' hcol hopen hbeta hqpw hm1 hm2 hm3 hprep hql hvc
  cases po with
  | noPreprocessed =>
    obtain ⟨rfl, rfl⟩ : io3 = .nil ∧ prows = .nil := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, prepCnt, hk', hcol, hopen, hbeta, hqpw, hg', hfit, hio,
      hm1, hm2, hm3, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]
  | somePreprocessed rd =>
    simp only [PrepRows] at hprep
    obtain ⟨boP, rfl, rfl, hmp⟩ := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, prepCnt, hk', hcol, hopen, hbeta, hqpw, hg', hfit, hio,
      hm1, hm2, hm3, hmp, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]

private theorem nMmcs_batch_okG {G : ByteOracleFn} {cap : DigestBytesList} {bo : BatchMultiOpening}
    {heights : NatList} {idxs : BitListList} {maxH K : Nat}
    {vcap vrows vh vidx vprf r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hcap : RepMerkleCap h cap vcap) (hrows : RepU64List3 h bo.openedValues vrows)
    (hh : RepNatList h heights vh) (hidx : RepBitListList h idxs vidx)
    (hprf : RepMerkleCap h bo.openingProof vprf)
    (hmC : Canon maxH) (hle : K ≤ 32) (hsh : IndicesShape K idxs)
    (hnat : ∀ q ∈ bo.openedValues.toL, Refine.Mmcs.LeafNative q)
    (hwf : Refine.ProofDes.BatchOpeningWf Refine.ProofDes.countBound bo)
    (hilen : bitListListLen idxs < Refine.p)
    (ev : ObsFnV6 W G "Mmcs::mmcs_verify_multi"
      [vcap, vrows, vh, vidx, vprf, natV maxH] h r h' cs log)
    (hr : r = .field 1) :
    mmcsVerifyMultiG G cap bo.openedValues heights idxs bo.openingProof maxH = 1 ∧
      ∀ e ∈ (mmcsVerifyMultiGWithLog G cap bo.openedValues heights idxs bo.openingProof maxH).2,
        e ∈ log := by
  obtain ⟨ext, hval, hlog⟩ := RefineG.Mmcs.mmcs_verify_multi_refinesG
    (Refine.Pcs.cap_mmcs hcap) (Refine.Pcs.rows3_mmcs hrows) hh (Refine.Pcs.bitss_mmcs hidx)
    (Refine.Pcs.cap_mmcs hprf) hmC
    (leavesOk_of hle hsh hnat)
    ⟨(batchOpening_lens hwf).1, hilen, (batchOpening_lens hwf).2⟩
    (transfer_aggrG (ob := ev))
  exact ⟨RefineG.PcsFri.mmcsVerifyMultiG_eq_one_of_natV hval hr, hlog⟩

private theorem verify_commit_multi_narrow_okG {G : ByteOracleFn} :
    ∀ (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur maxLA : Nat} {v1 v2 v3 v4 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
    RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
    RepBitListList h indices v4 → Canon logCur → 1 ≤ maxLA → maxLA ≤ 3 →
    comms.toL.length = steps.toL.length →
    sumNatList (extractStepArities steps) ≤ logCur →
    (∀ st ∈ steps.toL, extGlListListLen st.siblingValues < Refine.p) →
    bitListListLen indices < Refine.p → IndicesShape 32 indices → RowsNarrow allRows →
    u64List3Len allRows < Refine.p → (∀ st ∈ steps.toL, Canon (digestBytesListLen st.openingProof)) →
    ObsFnV6 W G "Pcs::verify_commit_multi"
      [v1, v2, v3, v4, natV logCur, natV maxLA] h r h' cs log →
    FieldArgsBounded cs callBound →
    r = .field 1 →
    verifyCommitMultiG G steps comms allRows indices logCur maxLA = 1 ∧
      ∀ e ∈ (verifyCommitMultiGWithLog G steps comms allRows indices logCur maxLA).2, e ∈ log
  | .nil, comms, allRows, indices, logCur, maxLA, v1, v2, v3, v4, r, h, h', cs, log,
      hs, _, _, _, _, _, _, hcl, _, _, _, _, _, _, _, ev, _, _ => by
    rcases NarrowRec.Obs.«Pcs::verify_commit_multi».obsG rfl ev with
      ⟨_, _, _, _, _, _, ldS, -, -, -, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, ldS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, -, -⟩
    · cases comms with
      | nil =>
        exact ⟨by simp [verifyCommitMultiG], fun _ he => by simp [verifyCommitMultiGWithLog] at he⟩
      | cons _ _ => simp [CommitPhaseMultiStepList.toL, MerkleCapList.toL] at hcl
    · obtain ⟨_, _, hx, -, -⟩ := repList_cons_of_load hs ldS
      simp [CommitPhaseMultiStepList.toL] at hx
  | .cons st srest, comms, allRows, indices, logCur, maxLA, v1, v2, v3, v4, r, h, h', cs, log,
      hs, hc, hr3, hi, hlc, hmla1, hmla3, hcl, hsumLe, hsibs, hil, hsh, hrn, hrc, hdg, ev, hb, hr1 => by
    rcases NarrowRec.Obs.«Pcs::verify_commit_multi».obsG rfl ev with
      ⟨_, _, _, _, _, _, ldS, -, -, -, -⟩ |
      ⟨xsr, xc, xcr, xla, xsibs, xproof, vla, m1, cs1, _, vlt1, m2, cs2, _, vlt2, m3, cs3, _,
        vmla1, vl1, vl2, m4, cs4, _, m5, cs5, _, vnext, m6, cs6, _, vlh, m7, cs7, _, xrr, xrem,
        vok, m8, cs8, lgm, mly, mml, cs9, lgrec, ldS, ldC, etf, elt1, hlt1, opmla, elt2, hlt2,
        el1, el2, heq, ed, hsub, ep, hly, hml, em, hm1, erec, hcalls, hlog⟩
    · have hx := repList_nil_of_load hs ldS
      simp [CommitPhaseMultiStepList.toL] at hx
    · obtain ⟨st', srest', hstEq, rfl, hlaC, hsib, hprf, hrest⟩ := commitStepList_cons_of_load hs ldS
      cases hstEq
      obtain ⟨_, _, hy, hcap, hcrest⟩ := repList_cons_of_load hc ldC
      cases comms with | nil => simp [MerkleCapList.toL] at hy | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨etfO, rfl⟩ := ndrop_plain_log etf
      obtain ⟨rfl, rfl⟩ := Refine.Pcs.u8_to_field (narrow_to_aggr_obs etfO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))).erase
      subst hlt1 hlt2
      have hmla1Eq : vmla1 = natV (maxLA + 1) := by obtain rfl := add_eval opmla; simp [natV]
      subst hmla1Eq
      obtain ⟨elt1O, rfl⟩ := ndrop_plain_log elt1
      obtain ⟨elt2O, rfl⟩ := ndrop_plain_log elt2
      obtain ⟨hlaPos, hlaMax, rfl⟩ := nLt_range_obs hlaC
        ((canon_iff _).2 (by rw [glPrime_val]; omega)) elt1O elt2O
      obtain ⟨el1O, rfl⟩ := ndrop_sym_log el1
      obtain ⟨el2O, rfl⟩ := ndrop_sym_log el2
      obtain ⟨rfl, rfl⟩ := nLength_spec (listTy extTy) el1O hsib
      obtain ⟨rfl, rfl⟩ := nLength_spec (listTy .field) el2O hi
      have hsibl : extGlListListLen st.siblingValues = bitListListLen indices := by
        rw [← extssL_length, ← bitssL_length]
        apply cast_len_inj _ _ (Value.field.inj heq)
        · rw [extssL_length]; exact hsibs st (by simp [CommitPhaseMultiStepList.toL])
        · rw [bitssL_length]; exact hil
      obtain ⟨edO, rfl⟩ := ndrop_plain_log ed
      obtain ⟨ext6, hnext⟩ := drop_index_bits_obs indices hlaC hi
        (narrow_to_aggr_obs edO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
      have hlcGe : st.logArity ≤ logCur := by
        simp only [extractStepArities, sumNatList] at hsumLe; omega
      have hvlh : vlh = natV (logCur - st.logArity) := by
        obtain rfl := sub_eval hsub; simp [natV, Nat.cast_sub hlcGe]
      subst hvlh
      have hcan : Canon (logCur - st.logArity) :=
        (canon_iff _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((canon_iff _).1 hlc))
      obtain ⟨epO, rfl⟩ := ndrop_plain_log ep
      obtain ⟨okp, ext7, rr, rm, hrr, hround, hremr⟩ :=
        peel_round_rows_obs allRows (repU64List3_mono ext6 hr3)
          (narrow_to_aggr_obs epO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst hml hly
      have hlhs0 := Refine.Pcs.list_cons_snoc
        (e := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
        Refine.repNat_mono (x := logCur - st.logArity) (hv := natV (logCur - st.logArity))
        ⟨rfl, hcan⟩ (Refine.Pcs.list_nil_snoc _ Refine.RepNat m7)
      have e7 := (Heap.Extends.snoc m7 (.construct
        NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" [] : SourceValue F)).trans
        (Heap.Extends.snoc _ (.construct NarrowRec.Obs.Names.«Lists::Node<Field>»
          "Cons" [natV (logCur - st.logArity), .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>»)
            m7.length] : SourceValue F))
      have hshN := dropIndexBits_shape st.logArity 32 indices hsh
      obtain ⟨hpl1, hpl2⟩ := peel_len allRows okp
      obtain ⟨hpn1, hpn2⟩ := peel_narrow allRows hrn
      have hilN : bitListListLen (dropIndexBits indices st.logArity) < Refine.p := by
        rw [dropIndexBits_len]; exact hil
      obtain ⟨ext8, hmv, hlogM⟩ := RefineG.Mmcs.mmcs_verify_multi_refinesG
        (Refine.Pcs.cap_mmcs (repMerkleCap_mono (ext6.trans (ext7.trans e7)) hcap))
        (Refine.Pcs.rows3_mmcs (repU64List3_mono e7 hround))
        (show RepNatList _ (.cons (logCur - st.logArity) .nil) _ by
          unfold RepNatList; rw [Refine.fieldNodeEnum_eq, nName_field]; exact hlhs0)
        (Refine.Pcs.bitss_mmcs (repBitListList_mono (ext7.trans e7) hnext))
        (Refine.Pcs.cap_mmcs (repMerkleCap_mono (ext6.trans (ext7.trans e7)) hprf)) hcan
        (leavesOk_of (le_refl 32) hshN hpn1)
        ⟨by rw [hpl1]; exact hrc, hilN, hdg st (by simp [CommitPhaseMultiStepList.toL])⟩
        (transfer_aggrG (ob := em))
      have hmok := RefineG.PcsFri.mmcsVerifyMultiG_eq_one_of_natV hmv hm1
      obtain ⟨hrec, hlogR⟩ := verify_commit_multi_narrow_okG srest
        (repCommitStepList_mono (ext6.trans (ext7.trans (e7.trans ext8))) hrest)
        (repMerkleCapList_mono (ext6.trans (ext7.trans (e7.trans ext8))) hcrest)
        (repU64List3_mono (e7.trans ext8) hremr)
        (repBitListList_mono (ext7.trans (e7.trans ext8)) hnext) hcan hmla1 hmla3
        (by simpa [CommitPhaseMultiStepList.toL, MerkleCapList.toL] using hcl)
        (by simp only [extractStepArities, sumNatList] at hsumLe; omega)
        (fun s hs => hsibs s (by simp [CommitPhaseMultiStepList.toL, hs]))
        hilN hshN hpn2 (by rw [hpl2]; exact hrc)
        (fun s hs => hdg s (by simp [CommitPhaseMultiStepList.toL, hs]))
        erec (hb.mono fun c hc => by rw [hcalls]; simp [hc]) hr1
      have hne0 : ¬ (st.logArity = 0) := by omega
      have hleM : ¬ (maxLA < st.logArity) := by omega
      have hleC : ¬ (logCur < st.logArity) := by omega
      refine ⟨by simp [verifyCommitMultiG, hne0, hleM, hleC, hsibl, okp, hmok, hrec], fun e he => ?_⟩
      unfold verifyCommitMultiGWithLog at he
      dsimp only at he
      have hc1 : (st.logArity == 0 || decide (st.logArity > maxLA) || decide (st.logArity > logCur)) = false := by
        simp [hne0, hleM, hleC]
      have hc2 : (extGlListListLen st.siblingValues != bitListListLen indices) = false := by
        simp [hsibl]
      rw [hc1, hc2] at he
      simp only [Bool.false_eq_true, ↓reduceIte] at he
      split at he
      · simp [logPure] at he
      · simp only [mem_logBind_snd,
          (mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G, hmok,
          Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at he
        rcases he with he | he
        · rw [hlog]; simp [hlogM e he]
        · rw [hlog]; simp [hlogR e he]

private theorem ite_nat_eq_one {c : Prop} [Decidable c] {b : Nat}
    (h : (if c then 0 else b) = 1) : ¬ c ∧ b = 1 := by
  by_cases hc : c
  · simp [hc] at h
  · exact ⟨hc, by simpa [hc] using h⟩

private theorem ite_ok_ne_zero {α : Type} {f : α → Nat} {c : Prop} [Decidable c] {a b : α}
    (ha : f a = 0) (h : f (if c then a else b) ≠ 0) : ¬ c ∧ f b ≠ 0 := by
  by_cases hc : c
  · simp [hc, ha] at h
  · exact ⟨hc, by simpa [hc] using h⟩

private def pcsProwsOf : PreprocessedOpt → BatchMultiOpeningList → U64List3
  | .somePreprocessed _, .cons _ (.cons _ (.cons _ (.cons b _))) => b.openedValues
  | _, _ => .nil

private theorem mem_ite_log_snd {c : Prop} [Decidable c] {y : Nat × OracleTrace} {e : V6Entry}
    (h : e ∈ (if c then (0, ([] : OracleTrace)) else y).2) : e ∈ y.2 := by
  by_cases hc : c
  · simp [hc] at h
  · simpa [hc] using h

private theorem pcsFriVerifyGWithLog_snd_of_le {G : ByteOracleFn} {fuel : Nat}
    {pzi : ByteList} {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {fp : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lf mla nq cpb qpb pin : Nat}
    (hle : fuel ≤ 64)
    (hok : pcsFriVerifyGF G fuel pzi s1 s2 q po fp s1c s2c qc pc pis lds zeta lb lf mla nq cpb
      qpb pin z0 = 1) :
    pcsFriVerifyG G pzi s1 s2 q po fp s1c s2c qc pc pis lds zeta lb lf mla nq cpb qpb pin z0 = 1 ∧
      ∀ e ∈ (pcsFriVerifyGWithLog G pzi s1 s2 q po fp s1c s2c qc pc pis lds zeta lb lf mla nq cpb
        qpb pin z0).2,
        let inp0 := byteListAppend pzi (pcsObs s1 s2 q po)
        let colRes := sampleExtNGF G fuel ⟨inp0, .nil⟩ (tensorNumChallenges (pcsMaxW s1 s2 q po))
        let openRes := sampleExtNGF G fuel colRes.state
          (tensorNumChallenges (pcsMaxOpen lds lb po pis pin))
        let betaRes := pcsBetasGF G fuel openRes.state.input fp.commitPhaseCommits
          fp.commitPowWitnesses cpb
        let qpwRes := pcsCheckWitnessG G (obsLogArities (byteListAppend betaRes.state.input
          (extRowOnto fp.finalPoly .nil)) fp.commitPhaseOpenings) fp.queryPowWitness qpb
        let logGmax := sumNatList (extractStepArities fp.commitPhaseOpenings) + (lb + lf)
        let indices := sampleQueryIndicesG G qpwRes.state nq logGmax
        let boS1 := match fp.inputOpenings with | .cons b _ => b | .nil => ⟨.nil, .nil⟩
        let boS2 := match fp.inputOpenings with | .cons _ (.cons b _) => b | _ => ⟨.nil, .nil⟩
        let boQ := match fp.inputOpenings with | .cons _ (.cons _ (.cons b _)) => b | _ => ⟨.nil, .nil⟩
        let prows := pcsProwsOf po fp.inputOpenings
        let qLoop := queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
          (extractStepSibs fp.commitPhaseOpenings) (extractStepArities fp.commitPhaseOpenings)
          (buildInitBuckets (collectHeightsDesc lds lb .nil)
            (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
          (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
          (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
          logGmax (lb + lf) mla betaRes.vals fp.finalPoly pin z0
        e ∈ (sampleExtNGWithLog G ⟨inp0, .nil⟩
              (tensorNumChallenges (pcsMaxW s1 s2 q po))).2 ∨
        e ∈ (sampleExtNGWithLog G colRes.state
              (tensorNumChallenges (pcsMaxOpen lds lb po pis pin))).2 ∨
        e ∈ (pcsBetasGWithLog G openRes.state.input fp.commitPhaseCommits
              fp.commitPowWitnesses cpb).2 ∨
        e ∈ (pcsCheckWitnessGWithLog G (obsLogArities (byteListAppend betaRes.state.input
              (extRowOnto fp.finalPoly .nil)) fp.commitPhaseOpenings) fp.queryPowWitness qpb).2 ∨
        e ∈ (sampleQueryIndicesGWithLog G qpwRes.state nq logGmax).2 ∨
        e ∈ (mmcsVerifyMultiGWithLog G s1c boS1.openedValues (heightsAll lds lb) indices
              boS1.openingProof logGmax).2 ∨
        e ∈ (mmcsVerifyMultiGWithLog G s2c boS2.openedValues (heightsAll lds lb) indices
              boS2.openingProof logGmax).2 ∨
        e ∈ (mmcsVerifyMultiGWithLog G qc boQ.openedValues (heightsAll lds lb) indices
              boQ.openingProof logGmax).2 ∨
        (∃ rd bo1 bo2 bo3 boP, po = .somePreprocessed rd ∧
           fp.inputOpenings = .cons bo1 (.cons bo2 (.cons bo3 (.cons boP .nil))) ∧
           e ∈ (mmcsVerifyMultiGWithLog G pc boP.openedValues (heightsPrep lds lb pis)
             (dropIndexBits indices (logGmax - heightsMax (heightsPrep lds lb pis)))
             boP.openingProof (heightsMax (heightsPrep lds lb pis))).2) ∨
        e ∈ (verifyCommitMultiGWithLog G fp.commitPhaseOpenings fp.commitPhaseCommits
              qLoop.allRows indices logGmax mla).2 := by
  have h64 : pcsFriVerifyG G pzi s1 s2 q po fp s1c s2c qc pc pis lds zeta lb lf mla nq cpb qpb
      pin z0 = 1 :=
    (pcsFriVerifyGF_eq_pureG_of_le hle (by rw [hok]; exact Nat.one_ne_zero)).trans hok
  refine ⟨h64, fun e he => ?_⟩
  have hok0 : pcsFriVerifyGF G fuel pzi s1 s2 q po fp s1c s2c qc pc pis lds zeta lb lf mla nq
      cpb qpb pin z0 = 1 := hok
  unfold pcsFriVerifyGF at hok
  dsimp only at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hc, hok⟩ := ite_nat_eq_one hok
  obtain ⟨ho, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hb, _⟩ := ite_nat_eq_one hok
  have hColEq := sampleExtNGF_eq_pureG_of_le hle (fun hz => hc (by rw [hz]; rfl))
  have hOpenEq := sampleExtNGF_eq_pureG_of_le hle (fun hz => ho (by rw [hz]; rfl))
  have hBetaEq := pcsBetasGF_eq_pureG_of_le hle (fun hz => hb (by rw [hz]; rfl))
  unfold pcsFriVerifyG at h64
  unfold pcsFriVerifyGWithLog at he
  simp only [pow2NatSmall_eq_pow2NatExact] at h64 he
  obtain ⟨g1, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right g1] at he
  obtain ⟨g2, h64⟩ := ite_nat_eq_one h64
  change e ∈ (if _ = true then logPure 0 else _).2 at he
  rw [ite_eq_right (by cases po <;> simpa using g2)] at he
  obtain ⟨g3, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right g3] at he
  obtain ⟨g4, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right g4] at he
  obtain ⟨hk, h64⟩ := ite_nat_eq_one h64
  have hk' : ¬ (tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33) := hk
  change e ∈ (if tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33 then logPure 0 else _).2 at he
  rw [ite_eq_right hk'] at he
  cases po
  all_goals
    dsimp only [pcsObs, pcsMaxW, pcsMaxOpen] at h64 he hColEq hOpenEq hBetaEq
    rw [mem_logBind_snd, (sampleExtNGWithLog_tracksV6 _ _).val_eq G, hColEq] at he
    rcases he with he | he
    · exact .inl he
    · rw [hColEq] at h64
      obtain ⟨hc', h64⟩ := ite_nat_eq_one h64
      rw [ite_eq_right hc', mem_logBind_snd, (sampleExtNGWithLog_tracksV6 _ _).val_eq G, hOpenEq] at he
      rcases he with he | he
      · exact .inr (.inl he)
      · rw [hOpenEq] at h64
        obtain ⟨ho', h64⟩ := ite_nat_eq_one h64
        rw [ite_eq_right ho', mem_logBind_snd, (pcsBetasGWithLog_tracksV6 _ _ _ _).val_eq G, hBetaEq] at he
        rcases he with he | he
        · exact .inr (.inr (.inl he))
        · rw [hBetaEq] at h64
          obtain ⟨hb', h64⟩ := ite_nat_eq_one h64
          rw [ite_eq_right hb', mem_logBind_snd, (pcsCheckWitnessGWithLog_tracksV6 _ _ _).val_eq G] at he
          rcases he with he | he
          · exact .inr (.inr (.inr (.inl he)))
          · obtain ⟨hqpw, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right hqpw] at he
            obtain ⟨hg, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right hg] at he
            obtain ⟨hfit, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right hfit, mem_logBind_snd] at he
            rcases he with he | he
            · exact .inr (.inr (.inr (.inr (.inl he))))
            · cases hio : fp.inputOpenings with
              | nil => simp [hio] at h64
              | cons boS1 io1 => cases io1 with
                | nil => simp [hio] at h64
                | cons boS2 io2 => cases io2 with
                  | nil => simp [hio] at h64
                  | cons boQ io3 =>
                    simp only [hio] at h64 he
                    rw [(sampleQueryIndicesGWithLog_tracksV6 _ _ _).val_eq G] at he
                    rw [mem_logBind_snd] at he
                    rcases he with he | he
                    · exact .inr (.inr (.inr (.inr (.inr (.inl he)))))
                    · simp only [(mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G] at he
                      obtain ⟨hs1, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right hs1, mem_logBind_snd] at he
                      rcases he with he | he
                      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl he))))))
                      · simp only [(mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G] at he
                        obtain ⟨hs2, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right hs2, mem_logBind_snd] at he
                        rcases he with he | he
                        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl he)))))))
                        · simp only [(mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G] at he
                          obtain ⟨hq, h64⟩ := ite_nat_eq_one h64; rw [ite_eq_right hq] at he
                          cases io3 with
                          | nil =>
                            dsimp only at h64 he
                            first
                            | exact absurd h64 Nat.zero_ne_one
                            | (rw [mem_logBind_snd] at he
                               rcases he with he | he
                               · simp [logPure] at he
                               · simp only [logPure, show ((1 : Nat) == 0) = false from rfl,
                                   Bool.false_eq_true, ↓reduceIte] at he
                                 exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                                   (mem_ite_log_snd he))))))))))
                          | cons boP io4 => cases io4 with
                            | cons _ _ => exact absurd h64 Nat.zero_ne_one
                            | nil =>
                              dsimp only at h64 he
                              first
                              | exact absurd h64 Nat.zero_ne_one
                              | (rw [mem_logBind_snd] at he
                                 rcases he with he | he
                                 · rw [mem_logMap_snd] at he
                                   exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                                     ⟨_, _, _, _, _, rfl, rfl, he⟩))))))))
                                 · simp only [logMap, (mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G] at he
                                   obtain ⟨hp, h64⟩ := ite_nat_eq_one h64
                                   rw [ite_eq_right hp] at he
                                   obtain ⟨hql, _⟩ := ite_nat_eq_one h64
                                   rw [ite_eq_right hql] at he
                                   exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr he)))))))))

private theorem extract_log_arities_obs : ∀ (steps : CommitPhaseMultiStepList) {maxLA : Nat}
    {sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepCommitStepList h steps sp → 1 ≤ maxLA → maxLA ≤ 3 →
    steps.toL.length < Refine.ProofDes.countBound →
    ObsFn W "Pcs::extract_log_arities" [sp, natV maxLA] h r h' cs →
    Heap.Extends h h' ∧
      (∀ st ∈ steps.toL, 1 ≤ st.logArity ∧ st.logArity ≤ maxLA) ∧
      sumNatList (extractStepArities steps) ≤ maxLA * steps.toL.length ∧
      ∃ va, r = .tuple [va, natV (sumNatList (extractStepArities steps))] ∧
        RepNatList h' (extractStepArities steps) va
  | steps, maxLA, sp, r, h, h', cs, hsp, hmla1, hmla3, hlenB, ev => by
    rcases NarrowRec.Obs.«Pcs::extract_log_arities».obs ev with
      ⟨m1, ld, hr, hm1, hh, -⟩ |
      ⟨xrest, xla, xsib, xprf, vla, m1, cs1, vlt1, m2, cs2, vlt2, m3, cs3, vmla1, m4, cs4,
        xtail, xsum, vsum, m5, ld, etf, elt1, hlt1, opmla, elt2, hlt2, erec, hr, hm5, opsum, hh, -⟩
    · have hx := repList_nil_of_load hsp ld
      cases steps with
      | cons _ _ => simp [CommitPhaseMultiStepList.toL] at hx
      | nil =>
        subst hm1 hh hr
        refine ⟨Heap.Extends.snoc _ _, by simp [CommitPhaseMultiStepList.toL],
          by simp [extractStepArities, sumNatList],
          .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») h.length,
          by simp [extractStepArities, sumNatList, natV], ?_⟩
        unfold RepNatList
        rw [Refine.fieldNodeEnum_eq, nName_field]
        exact Refine.Pcs.list_nil_snoc _ _ h
    · obtain ⟨st, srest, rfl, rfl, hlaC, -, -, hrest⟩ := commitStepList_cons_of_load hsp ld
      obtain ⟨rfl, rfl⟩ := Refine.Pcs.u8_to_field
        (narrow_to_aggr_obs etf (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))).erase
      subst hlt1 hlt2
      have hmla1Eq : vmla1 = natV (maxLA + 1) := by obtain rfl := add_eval opmla; simp [natV]
      subst hmla1Eq
      obtain ⟨hpos, hle, rfl⟩ := nLt_range_obs hlaC
        ((canon_iff _).2 (by rw [glPrime_val]; omega)) elt1 elt2
      have hlenRest : srest.toL.length < Refine.ProofDes.countBound := by
        simp [CommitPhaseMultiStepList.toL] at hlenB
        omega
      obtain ⟨ext4, hall, hsumLe, va, hrecR, hva⟩ :=
        extract_log_arities_obs srest hrest hmla1 hmla3 hlenRest erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrecR
      obtain ⟨rfl, rfl⟩ := hrecR
      have hvsum : vsum = natV (sumNatList (extractStepArities (.cons st srest))) := by
        obtain rfl := add_eval opsum
        simp [extractStepArities, sumNatList, natV]
      subst hm5 hh hr hvsum
      refine ⟨ext4.trans (Heap.Extends.snoc _ _), fun s hs => ?_, ?_, _, rfl, ?_⟩
      · simp only [CommitPhaseMultiStepList.toL, List.mem_cons] at hs
        rcases hs with rfl | hs
        · omega
        · exact hall s hs
      · simp only [extractStepArities, sumNatList, CommitPhaseMultiStepList.toL, List.length_cons,
          Nat.mul_succ]
        omega
      · unfold RepNatList at hva ⊢
        rw [Refine.fieldNodeEnum_eq] at hva ⊢
        rw [nName_field]
        exact Refine.Pcs.list_cons_snoc Refine.repNat_mono ⟨rfl, hlaC⟩ hva

private theorem mem_extractStepArities_n : ∀ (steps : CommitPhaseMultiStepList) {a : Nat},
    a ∈ (extractStepArities steps).toL → ∃ st ∈ steps.toL, st.logArity = a
  | .nil, _, ha => by simp [extractStepArities, NatList.toL] at ha
  | .cons st rest, a, ha => by
    simp only [extractStepArities, NatList.toL, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨st, by simp [CommitPhaseMultiStepList.toL], rfl⟩
    · obtain ⟨s, hs, rfl⟩ := mem_extractStepArities_n rest ha
      exact ⟨s, by simp [CommitPhaseMultiStepList.toL, hs], rfl⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
/-- **Oracle-parametric multi-arity refinement of `Pcs::pcs_fri_verify` in `NarrowRec.W`**:
supports general `logFinalPolyLen ≤ 8` and `1 ≤ maxLogArity ≤ 3`, arbitrary initial heap `h`,
arbitrary oracle `G : ByteOracleFn`, and arbitrary sampler fuel `fuel`, tracking
`pcsFriVerifyGWithLog` oracle trace inclusion when `fuel ≤ 64`. -/
theorem pcs_fri_verify_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hlfp : logFinalPolyLen ≤ 8) (hmlaC : Canon maxLogArity)
    (hnq : Canon numQueries) (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32)
    (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound) (hsamp : RefineG.Transcript.SampleBoundG G fuel cs)
    (ob : ObsFnV6 W G "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV logFinalPolyLen, natV maxLogArity, natV numQueries,
        natV commitPowBits, natV queryPowBits, natV pinning, extV z0, vmp, vfp] h r h' cs log) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        WireBridge.canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity
          (extractStepArities opening.commitPhaseOpenings) = true ∧
        pcsFriVerifyGF G fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning
          z0 = 1 ∧
        (fuel ≤ 64 →
          ∀ e ∈ (pcsFriVerifyGWithLog G postZetaInput (pinStage1 pinning stage1 mainPins) stage2
            qOpened (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
            logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits
            queryPowBits pinning z0).2, e ∈ log)) := by
  have extAll := obsFnG_v6_heap_extends ob
  let L := pcsEntryLeaves
  obtain ⟨x_cpc, x_pw, x_io, x_cpo, x_fp, x_qpw, m1, cs1, _, s1v, pov, vlc, m2,
    cs2, _, vz1, m3, cs3, _, vsub1, vlpw, m4, cs4, _, vlio, v3pc,
    m5, cs5, _, m6, vpc', cs6, _, vz2, m7, cs7, _, vsub2, vlcpo,
    m8, cs8, _, vltm1, m8a, cs8a, _, vltm2, m8b, cs8b, _, vlfp, vpow2,
    m8c, cs8c, _, m8d, cs8d, _, m8e, cs8e, _, xarities, xtotred, vobs, m9,
    cs9, _, vro2, m10, cs10, _, vro1, m11, cs11, _, vpro, m12, cs12,
    _, m13, vin0, m14, cs14, _, vhs, m15, cs15, _, m16, vw0, m17,
    cs17, _, vw1, m18, cs18, _, vw2, m19, cs19, _, vw, m20, cs20,
    _, vmo, m21, cs21, _, vk1, m22, cs22, _, vk2, m23, cs23, _,
    vklt, m23b, cs23b, _, vksum, m24, cs24, lgS1, m25, vcol, vin1, vout1, m26,
    cs26, lgS2, vopen, vin2, vout2, vcw, m27, cs27, _, vow, m28, cs28, _,
    m29, cs29, lgB, vbetas, vin3, vin4, m30, cs30, _, verow, m31, cs31, _,
    m32, vola, m33, cs33, _, m34, cs34, lgPW, vin5, vout5, vlfh, vgmax, vlt,
    m35, cs35, _, vhf, m36, cs36, _, vneq, m36b, cs36b, _, vsched, m36a,
    cs36a, _, vidx, m37, cs37, lgSQ, io1, io2, io3, s1rows, s1proof, s2rows, s2proof,
    qrows, qproof, vhall, m38, cs38, _, vm1, m39, cs39, lgM1, vm2, m40, cs40,
    lgM2, vm3, m41, cs41, lgM3, vprows, m42, cs42, lgMP, vib, m43, cs43, _,
    vhi, m44, cs44, _, vss, m45, cs45, _, vfri, m46, cs46, _, m47,
    lgVC,
    hopeq, seg1, evLenC, evLenPw, opS1, evZ1, hz1, evLenIo, evPC, opA3, hio3, evLenCpo, opS2, evZ2,
    hz2, evLtM1, hltm1, evLtM2, hltm2, evLenFp, evPow2, hfpEq, evELA,
    hm13, evPO, evRO1, evRO2, evRO3, evCat, hm16, evCH, evW0, evW1, evW2, seg2,
    evMO, evK1, evK2, opK, evKLt, hkLt1, hm25, evS1, evS2, evTW1, evTW2, evB, hm32, evER, evCat2,
    evOLA, evPW, opLfh, opG, evLt, hlt1, evHF, hhf1, evFS, evNEQ, hneq1, evSQ, ldio, ldio1, ldio2,
    evHA, evM1, hm1, evM2, hm2, evM3, hm3, seg3, evIB, evHI, evES, evQL, evVC, hcl, hlogAll⟩ :=
    NarrowRec.Obs.«Pcs::pcs_fri_verify».obsG rfl ob
  have bnd : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → FieldArgsBounded l callBound :=
    fun s => hb.mono s
  obtain ⟨a1, a2, a3, a4, a5, hopv, hcpcR, hpwR, hioR, hcpoR, hfpR, hqpwOk⟩ := hop
  rw [hopv] at hopeq
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hopeq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hopeq
  obtain ⟨wfS1, wfS2, wfQ, wfP, wfF, wfL⟩ := wf
  obtain ⟨wfC, wfW, wfIO, wfSt, wfFP, -⟩ := wfF
  -- 1. Pinned rounds (seg1)
  have key : Heap.Extends h m1 ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      RepRound m1 (pinStage1 pinning stage1 mainPins) s1v ∧
      RepPrep m1 (pinPrep pinning prepOpt fixedPins) pov := by
    rcases seg1 with ⟨hp0, hres, rfl, rfl, _⟩ |
      ⟨v, m, cs', _, hp0, hp1, hpov, lfp, hres, evap, rfl, rfl, _⟩ |
      ⟨rd, v1, m1', cs1', _, v2, m2', cs2', _, hp0, hp1, hne, hpov, evap1, hres, evap2, rfl, rfl, _⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 0 := natCast_inj hpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp0)
      subst this
      exact ⟨Heap.Extends.refl _, .inl rfl, by simp, by simpa [pinStage1] using hs1,
        by simpa [pinPrep] using hpo⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 1 := natCast_inj hpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp1)
      subst this
      cases prepOpt with
      | somePreprocessed rd =>
        obtain ⟨q', hq', -⟩ := hpo; rw [hq'] at hpov; simp at hpov
      | noPreprocessed =>
        rw [nName_extL] at lfp
        rcases extListList_inv hfp lfp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        swap; · simp at he
        obtain ⟨evapO, rfl⟩ := ndrop_plain_log evap
        obtain ⟨ext1, hok, hrep⟩ := L.appendPinRows hs1 hmp
          (narrow_to_aggr_obs evapO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
          (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
        refine ⟨ext1, .inr rfl, fun _ => ⟨hok, rfl⟩, by simpa [pinStage1] using hrep, ?_⟩
        simpa [pinPrep, Refine.Pcs.RepPrep, Refine.RepPrepOpt] using hpov
    · have : pinning = 1 := natCast_inj hpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp1)
      subst this
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      cases prepOpt with
      | noPreprocessed => exact absurd hpo (hne [] rfl)
      | somePreprocessed rr =>
        obtain ⟨q', hq', hrr⟩ := hpo
        rw [hq'] at hpov
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpov
        subst hpov
        obtain ⟨evap1O, rfl⟩ := ndrop_plain_log evap1
        obtain ⟨evap2O, rfl⟩ := ndrop_plain_log evap2
        obtain ⟨ext1, hok1, hrep1⟩ := L.appendPinRows hrr hfp
          (narrow_to_aggr_obs evap1O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
          (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
        obtain ⟨ext2, hok2, hrep2⟩ := L.appendPinRows (repRound_mono ext1 hs1)
          (repExtListList_mono ext1 hmp)
          (narrow_to_aggr_obs evap2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
          (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
        refine ⟨ext1.trans ext2, .inr rfl, fun _ => ⟨hok2, hok1⟩,
          by simpa [pinStage1] using hrep2, ?_⟩
        simp only [pinPrep, ↓reduceIte]
        exact ⟨_, rfl, repRound_mono ext2 hrep1⟩
  obtain ⟨ext1, hpin01, hfit, hS1, hPO⟩ := key
  refine ⟨extAll, hpin01, hfit, ?_⟩
  intro hr1
  have hcpLt := wfC.1; rw [capsL_eq] at hcpLt
  have hpwLt := wfW.1
  have hioLt := wfIO.1; rw [openingsL_eq] at hioLt
  have hstLt := wfSt.1; rw [stepsL_eq] at hstLt
  have hfpLt := wfFP.1
  have hldLt := wfL.1
  have hldR : RepU8List h logDegrees vld := hld
  -- 2. Header lengths, max_log_arity ∈ [1, 3], final_poly length, extract_log_arities
  obtain ⟨evLenCO, rfl⟩ := ndrop_sym_log evLenC
  obtain ⟨evLenPwO, rfl⟩ := ndrop_sym_log evLenPw
  obtain ⟨evZ1O, rfl⟩ := ndrop_plain_log evZ1
  obtain ⟨evLenIoO, rfl⟩ := ndrop_sym_log evLenIo
  obtain ⟨evPCO, rfl⟩ := ndrop_plain_log evPC
  obtain ⟨evLenCpoO, rfl⟩ := ndrop_sym_log evLenCpo
  obtain ⟨evZ2O, rfl⟩ := ndrop_plain_log evZ2
  obtain ⟨evLtM1O, rfl⟩ := ndrop_plain_log evLtM1
  obtain ⟨evLtM2O, rfl⟩ := ndrop_plain_log evLtM2
  obtain ⟨evLenFpO, rfl⟩ := ndrop_sym_log evLenFp
  obtain ⟨evPow2O, rfl⟩ := ndrop_plain_log evPow2
  obtain ⟨evELAO, rfl⟩ := ndrop_plain_log evELA
  obtain ⟨evPOO, rfl⟩ := ndrop_plain_log evPO
  obtain ⟨evRO1O, rfl⟩ := ndrop_plain_log evRO1
  obtain ⟨evRO2O, rfl⟩ := ndrop_plain_log evRO2
  obtain ⟨evRO3O, rfl⟩ := ndrop_plain_log evRO3
  obtain ⟨evCatO, rfl⟩ := ndrop_sym_log evCat
  obtain ⟨evCHO, rfl⟩ := ndrop_plain_log evCH
  obtain ⟨evW0O, rfl⟩ := ndrop_plain_log evW0
  obtain ⟨evW1O, rfl⟩ := ndrop_plain_log evW1
  obtain ⟨evW2O, rfl⟩ := ndrop_plain_log evW2
  obtain ⟨evMOO, rfl⟩ := ndrop_plain_log evMO
  obtain ⟨evK1O, rfl⟩ := ndrop_plain_log evK1
  obtain ⟨evK2O, rfl⟩ := ndrop_plain_log evK2
  obtain ⟨evKLtO, rfl⟩ := ndrop_plain_log evKLt
  obtain ⟨evTW1O, rfl⟩ := ndrop_plain_log evTW1
  obtain ⟨evTW2O, rfl⟩ := ndrop_plain_log evTW2
  obtain ⟨evERO, rfl⟩ := ndrop_plain_log evER
  obtain ⟨evCat2O, rfl⟩ := ndrop_sym_log evCat2
  obtain ⟨evOLAO, rfl⟩ := ndrop_plain_log evOLA
  obtain ⟨evLtO, rfl⟩ := ndrop_plain_log evLt
  obtain ⟨evHFO, rfl⟩ := ndrop_plain_log evHF
  obtain ⟨evFSO, rfl⟩ := ndrop_plain_log evFS
  obtain ⟨evNEQO, rfl⟩ := ndrop_plain_log evNEQ
  obtain ⟨evHAO, rfl⟩ := ndrop_plain_log evHA
  obtain ⟨evIBO, rfl⟩ := ndrop_plain_log evIB
  obtain ⟨evHIO, rfl⟩ := ndrop_plain_log evHI
  obtain ⟨evESO, rfl⟩ := ndrop_plain_log evES
  obtain ⟨evQLO, rfl⟩ := ndrop_plain_log evQL
  obtain ⟨rfl, rfl⟩ := nLength_spec (listTy Refine.digestPTy) evLenCO (repMerkleCapList_mono ext1 hcpcR)
  obtain ⟨rfl, rfl⟩ := nLength_spec (.array .field 8) evLenPwO (repU64List_mono ext1 hpwR)
  subst hz1
  obtain ⟨hpwEq, rfl⟩ := nEq_of_sub_isZero (lt_trans hpwLt countBound_lt_p)
    (lt_trans hcpLt countBound_lt_p) opS1 evZ1O
  obtain ⟨rfl, rfl⟩ := nLength_spec (.named "ProofDeserialize::BatchMultiOpening" [])
    evLenIoO (repBatchOpeningList_mono ext1 hioR)
  obtain ⟨rfl, rfl⟩ := prep_count_refines hPO
    (narrow_to_aggr_obs evPCO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  obtain rfl := add_eval opA3
  have hioEq : opening.inputOpenings.toL.length = 3 + prepCnt (pinPrep pinning prepOpt fixedPins) := by
    have hcl3 : prepCnt (pinPrep pinning prepOpt fixedPins) ≤ 1 := by unfold prepCnt; split <;> omega
    have hc : Canon (3 + prepCnt (pinPrep pinning prepOpt fixedPins)) := by
      unfold Canon Refine.p; show _ < 18446744069414584321; omega
    apply natCast_inj (lt_trans hioLt countBound_lt_p) hc
    have := Value.field.inj hio3; rw [this]; push_cast; rfl
  obtain ⟨rfl, rfl⟩ := nLength_spec (.named "ProofDeserialize::CommitPhaseMultiStep" [])
    evLenCpoO (repCommitStepList_mono ext1 hcpoR)
  subst hz2
  obtain ⟨hcpoEq, rfl⟩ := nEq_of_sub_isZero (lt_trans hstLt countBound_lt_p)
    (lt_trans hcpLt countBound_lt_p) opS2 evZ2O
  subst hltm1 hltm2
  have h0eq : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]
  have h4eq : (Value.field 4 : SourceValue F) = natV 4 := by simp [natV]
  rw [h4eq] at evLtM2O
  obtain ⟨hmlaPos, hmlaLt4, rfl⟩ := nLt_range_obs hmlaC ((canon_iff 4).2 (by decide)) evLtM1O evLtM2O
  obtain ⟨rfl, rfl⟩ := nLength_spec extTy evLenFpO (repExtList_mono ext1 hfpR)
  have hlfpC : Canon logFinalPolyLen := (canon_iff _).2 (by rw [glPrime_val]; omega)
  obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.pow2_refines_b logFinalPolyLen hlfpC
    (narrow_to_aggr_obs evPow2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hpow2Lt : pow2NatExact logFinalPolyLen < Refine.p := by
    rw [Refine.StarkVerifier.pow2NatExact_eq]
    have : 2 ^ logFinalPolyLen ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlfp
    unfold Refine.p; show _ < 18446744069414584321; omega
  have hfpLen : extGlListLen opening.finalPoly = pow2NatExact logFinalPolyLen := by
    rw [extGlListLen_toL]
    exact natCast_inj (lt_trans (by rw [← Refine.StarkVerifier.extsL_toL]; exact hfpLt) countBound_lt_p)
      hpow2Lt (Value.field.inj hfpEq)
  obtain ⟨extELA, hstArB, hsumLeMla, varities, helaT, harR⟩ :=
    extract_log_arities_obs opening.commitPhaseOpenings (repCommitStepList_mono ext1 hcpoR)
      (by omega) (by omega) hstLt evELAO
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at helaT
  obtain ⟨rfl, rfl⟩ := helaT
  have e8e := ext1.trans extELA
  -- 3. Opened values onto transcript & heights & widths
  subst hm13
  have e13 : Heap.Extends h (m8e ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []]) :=
    e8e.trans (Heap.Extends.snoc _ _)
  obtain ⟨x12, hpro⟩ := L.prepOnto (repPrep_mono (extELA.trans (Heap.Extends.snoc _ _)) hPO)
    (nBytes_nil m8e)
    (narrow_to_aggr_obs evPOO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨x11, hro1⟩ := L.roundOnto (repRound_mono (e13.trans x12) hq) hpro
    (narrow_to_aggr_obs evRO1O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨x10, hro2⟩ := L.roundOnto (repRound_mono ((e13.trans x12).trans x11) hs2) hro1
    (narrow_to_aggr_obs evRO2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨x9, hro3⟩ := L.roundOnto
    (repRound_mono (((extELA.trans (Heap.Extends.snoc _ _)).trans x12).trans (x11.trans x10)) hS1)
    hro2 (narrow_to_aggr_obs evRO3O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  have e9 : Heap.Extends h m9 := (((e13.trans x12).trans x11).trans x10).trans x9
  obtain ⟨csCat, evCatA⟩ := narrow_to_aggr_sym (name := "Lists::concat") (targs := [.field])
    (s2 := MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<Field>») (o := evCatO)
  obtain ⟨x14, hin0⟩ := concat_bytes evCatA (RepBytes.mono e9 hin) hro3
  have e14 := e9.trans x14
  subst hm16
  have hnil16 : RepNatList (m14 ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m14.length) := by
    rw [nName_field]; exact natList_store_nil m14
  obtain ⟨x15, hhs⟩ := collect_heights_desc_obs logBlowup hlb logDegrees
    (repU8List_mono (e14.trans (Heap.Extends.snoc _ _)) hldR) hnil16
    (narrow_to_aggr_obs evCHO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have e15 := (e14.trans (Heap.Extends.snoc _ _)).trans x15
  rw [h0eq] at evW0O evMOO
  have rows (r' : OpenedRound) (hw : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound r') :
      ∀ mat ∈ r'.toL, ∀ row ∈ mat.toL, extGlListLen row < Refine.p :=
    fun mat hm row hr => lt_trans (rows_lt hw mat hm row hr) countBound_lt_p
  have y8e : Heap.Extends m8e m9 := (((Heap.Extends.snoc _ _).trans x12).trans x11).trans x10 |>.trans x9
  have y9 : Heap.Extends m9 m15 := x14.trans ((Heap.Extends.snoc _ _).trans x15)
  have y1_15 := (extELA.trans y8e).trans y9
  obtain ⟨rfl, rfl, hw0⟩ := L.roundMaxWidth (repRound_mono y1_15 hS1)
    (by norm_num) (rows _ wfS1)
    (narrow_to_aggr_obs evW0O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨rfl, rfl, hw1⟩ := L.roundMaxWidth (repRound_mono e15 hs2) hw0 (rows _ wfS2)
    (narrow_to_aggr_obs evW1O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨rfl, rfl, hw2⟩ := L.roundMaxWidth (repRound_mono e15 hq) hw1 (rows _ wfQ)
    (narrow_to_aggr_obs evW2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  have hW : vw = natV (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) ∧
      pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins) < 2 ^ 32 ∧ m20 = m19 := by
    rcases prep_shape (repPrep_mono y1_15 hPO) with ⟨hP, hv⟩ | ⟨rd, a, hP, hv, hrd⟩
    · rw [hP]
      rcases seg2 with ⟨-, rfl, rfl, -, -⟩ | ⟨pr, cs', _, hne, hpo2, -, -, -⟩
      · exact ⟨rfl, hw2, rfl⟩
      · rw [hv] at hpo2; simp at hpo2
    · rw [hP] at wfP; rw [hP]
      rcases seg2 with ⟨hpo2, -, -, -, -⟩ | ⟨pr, cs', _, hne, hpo2, evw, hcs2, _⟩
      · rw [hv] at hpo2; simp at hpo2
      · rw [hv] at hpo2
        injection hpo2 with _ _ hargs
        injection hargs with hpr
        subst hpr
        obtain ⟨evwO, rfl⟩ := ndrop_plain_log evw
        obtain ⟨rfl, rfl, hw3⟩ := L.roundMaxWidth hrd hw2 (rows _ wfP)
          (narrow_to_aggr_obs evwO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
          (bnd fun c hc => by simp [hcl, hcs2, narrow_to_aggr_obs_subset _ _ hc])
        exact ⟨rfl, hw3, rfl⟩
  obtain ⟨rfl, hWlt, rfl⟩ := hW
  have hldLen : natListLen logDegrees < 2 ^ 56 := by rw [natListLen_toL]; exact hldLt
  obtain ⟨rfl, rfl, hmoLt⟩ := L.maxOpenings hhs hlb (repU8List_mono e15 hldR)
    (repPrep_mono y1_15 hPO) (repOptIdxList_mono e15 hpi)
    hpin01 (by norm_num) hldLen
    (narrow_to_aggr_obs evMOO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hWlt)
    (narrow_to_aggr_obs evK1O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hmoLt)
    (narrow_to_aggr_obs evK2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  obtain rfl := add_eval opK
  subst hkLt1
  have hk33C : Canon (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0)) := by
    have h1 := tncFuel_le 32 (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) 1 0
    have h2 := tncFuel_le 32 (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
      logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0) 1 0
    unfold Canon Refine.p tensorNumChallenges; show _ < 18446744069414584321; omega
  have hkSumN : (.field (((tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) : Nat) : F) +
      ((tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0) : Nat) : F)) :
      SourceValue F) = natV (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0)) := by simp [natV]
  rw [hkSumN, show (.field 33 : SourceValue F) = natV 33 by simp [natV]] at evKLtO
  obtain ⟨hk33, -, -, hm23b⟩ := lt_one hk33C
    (by unfold Canon Refine.p; show 33 < 18446744069414584321; omega)
    (narrow_to_aggr_obs evKLtO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m23b
  -- 4. Folding height bound < 33
  have hlfhEq : vlfh = natV (logBlowup + logFinalPolyLen) := by
    obtain rfl := add_eval opLfh; simp [natV]
  subst hlfhEq
  have hgEq : vgmax = natV (sumNatList (extractStepArities opening.commitPhaseOpenings) +
      (logBlowup + logFinalPolyLen)) := by
    obtain rfl := add_eval opG; simp [natV]
  subst hgEq
  subst hlt1
  have h33 : (Value.field 33 : SourceValue F) = natV 33 := by simp [natV]
  rw [h33] at evLtO
  have hgC : Canon (sumNatList (extractStepArities opening.commitPhaseOpenings) +
      (logBlowup + logFinalPolyLen)) := by
    unfold Canon Refine.p; show _ < 18446744069414584321
    have hmul3 : maxLogArity * opening.commitPhaseOpenings.toL.length ≤ 3 * Refine.ProofDes.countBound :=
      Nat.mul_le_mul (by omega) (Nat.le_of_lt hstLt)
    have hcb : Refine.ProofDes.countBound = 2 ^ 56 := rfl
    omega
  obtain ⟨hg33, -, -, hm35⟩ := lt_one hgC
    (by unfold Canon Refine.p; show 33 < 18446744069414584321; omega)
    (narrow_to_aggr_obs evLtO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  -- 5. Challenges under G (tracking logs)
  subst hm25
  obtain ⟨_, hEvS1, hSubS1⟩ := transfer_aggrG_ex (ob := evS1)
  obtain ⟨x24, hcolOk, hl60_1, hout1, ⟨vl, vi', vo', heq1, hcolR, hin1R, hout1R⟩, hLogS1⟩ :=
    RefineG.PcsSmall.sample_ext_n_obsGF (G := G) (fuel := fuel)
      (st := ⟨byteListAppend postZetaInput
        (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)), .nil⟩) _
      (RepBytes.mono (((Heap.Extends.snoc _ _).trans x15).trans (Heap.Extends.snoc _ _)) hin0)
      (nBytes_nil m23) hobs (.inl rfl) (tnc_canon _)
      (RefineG.Combine.pcsSmallSampleBoundG_of_transcript
        (RefineG.Transcript.SampleBoundG.mono (fun c hc => by
          have hc' := hSubS1 hc; rw [hcl]; simp [hc']) hsamp)) hEvS1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl, rfl⟩ := heq1
  obtain ⟨_, hEvS2, hSubS2⟩ := transfer_aggrG_ex (ob := evS2)
  obtain ⟨x26, hopenOk, hl60_2, -, ⟨vl, vi', vo', heq2, hopenR, hin2R, hout2R⟩, hLogS2⟩ :=
    RefineG.PcsSmall.sample_ext_n_obsGF (G := G) (fuel := fuel) _
      hin1R hout1R hl60_1 hout1 (tnc_canon _)
      (RefineG.Combine.pcsSmallSampleBoundG_of_transcript
        (RefineG.Transcript.SampleBoundG.mono (fun c hc => by
          have hc' := hSubS2 hc; rw [hcl]; simp [hc']) hsamp)) hEvS2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl, rfl⟩ := heq2
  obtain ⟨x27, hcwR⟩ := L.tensorWeights (repExtList_mono x26 hcolR) hWlt
    (narrow_to_aggr_obs evTW1O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨x28, hlowR⟩ := L.tensorWeights (repExtList_mono x27 hopenR) hmoLt
    (narrow_to_aggr_obs evTW2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  have e28 : Heap.Extends h m28 :=
    (((e14.trans ((Heap.Extends.snoc _ _).trans x15)).trans (Heap.Extends.snoc _ _)).trans
      (x24.trans x26)).trans (x27.trans x28)
  have hlenW : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits := by
    rw [u64ListLen_toL, merkleCapListLen_toL, hpwEq]
  obtain ⟨_, hEvB, hSubB⟩ := transfer_aggrG_ex (ob := evB)
  obtain ⟨x29, hbOk, hl60_3, ⟨vb, vi3, heq3, hbetR, hin3R⟩, hLogB⟩ :=
    RefineG.PcsSmall.pcs_betas_obsGF (RefineG.Combine.smallCalleesG G fuel)
      opening.commitPhaseCommits
      (RepBytes.mono (x27.trans x28) hin2R) (repMerkleCapList_mono e28 hcpcR)
      (repU64List_mono e28 hpwR) hcb hlenW hl60_2
      (RefineG.Combine.pcsSmallSampleBoundG_of_transcript
        (RefineG.Transcript.SampleBoundG.mono (fun c hc => by
          have hc' := hSubB hc; rw [hcl]; simp [hc']) hsamp)) hEvB
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq3
  obtain ⟨rfl, rfl⟩ := heq3
  have e29 := e28.trans x29
  subst hm32
  obtain ⟨x31, hrowR⟩ := L.extRowOnto
    (repExtList_mono (e29.trans (Heap.Extends.snoc _ _)) hfpR) (nBytes_nil m29)
    (narrow_to_aggr_obs evERO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨csCat2, evCat2A⟩ := narrow_to_aggr_sym (name := "Lists::concat") (targs := [.field])
    (s2 := MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<Field>») (o := evCat2O)
  obtain ⟨x30, hin4R⟩ := concat_bytes evCat2A
    (RepBytes.mono ((Heap.Extends.snoc _ _).trans x31) hin3R) hrowR
  have e30 := ((e29.trans (Heap.Extends.snoc _ _)).trans x31).trans x30
  have hst256 : ∀ st ∈ opening.commitPhaseOpenings.toL, st.logArity < 256 := fun st hst => by
    have := hstArB st hst; omega
  obtain ⟨x33, holaR⟩ := obs_log_arities_narrow_obs opening.commitPhaseOpenings
    (repCommitStepList_mono e30 hcpoR) hin4R hst256 evOLAO
  have harPos : ∀ a ∈ (extractStepArities opening.commitPhaseOpenings).toL, 1 ≤ a ∧ a ≤ maxLogArity :=
    fun a ha =>
      let ⟨st, hst, heq⟩ := mem_extractStepArities_n _ ha
      heq ▸ hstArB st hst
  have hstepsLe : opening.commitPhaseOpenings.toL.length ≤
      sumNatList (extractStepArities opening.commitPhaseOpenings) :=
    steps_len_le_sumNatList _ (fun a ha => (harPos a ha).1)
  have hpow2Le : pow2NatExact logFinalPolyLen ≤ 256 := by
    rw [Refine.StarkVerifier.pow2NatExact_eq]
    exact Nat.pow_le_pow_right (by omega) hlfp
  obtain ⟨x34, hqOk, ⟨vi5, vo5, heq4, hin5R, hout5R, hlen5⟩, hLogPW⟩ :=
    RefineG.PcsSmall.pcs_check_witness_refinesG (RefineG.Combine.smallCalleesG G fuel)
      holaR hqpwOk hqb
      (by
        rw [byteListLen_obsLogArities, CompressWrapSpec.byteListLen_append, byteListLen_extRowOnto',
          byteListLen, hfpLen]
        omega)
      (transfer_aggrG (ob := evPW))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq4
  obtain ⟨rfl, rfl⟩ := heq4
  have e34 := (e30.trans x33).trans x34
  subst hm35
  rw [hnc] at evHFO
  obtain ⟨rfl, rfl⟩ := heights_fit_obs logBlowup _ hlb (by omega) logDegrees
    (repU8List_mono e34 hldR) (lt_trans (by rw [natListLen_toL]; exact hldLt) countBound_lt_p)
    (narrow_to_aggr_obs evHFO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hfit1 : heightsFit logDegrees logBlowup
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen)) = 1 := by
    have hle := heightsFit_le logDegrees logBlowup
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen))
    exact natCast_inj (by unfold Canon Refine.p; show _ < 18446744069414584321; omega)
      (by unfold Canon Refine.p; show 1 < 18446744069414584321; omega)
      (by simpa using Value.field.inj hhf1)
  have y29_34 : Heap.Extends m29 _ :=
    (Heap.Extends.snoc m29 _).trans x31 |>.trans x30 |>.trans x33 |>.trans x34
  have y15_34 : Heap.Extends m23 _ :=
    (Heap.Extends.snoc m23 _).trans x24 |>.trans x26 |>.trans x27 |>.trans x28 |>.trans x29 |>.trans y29_34
  have y8e_34 : Heap.Extends m8e _ := (y8e.trans y9).trans y15_34
  obtain ⟨x36a, hschedR⟩ := fold_schedule_refines (repNatList_mono y15_34 hhs)
    (by omega) (by omega) (by omega) evFSO
  obtain ⟨hneqV, hm36b⟩ := nat_list_eq_narrow_obs
    (extractStepArities opening.commitPhaseOpenings)
    (listToNatList (WireBridge.foldScheduleNat (collectHeightsDesc logDegrees logBlowup .nil).toL
      (logBlowup + logFinalPolyLen) maxLogArity))
    (repNatList_mono (y8e_34.trans x36a) harR) hschedR evNEQO
  subst hm36b
  have harEq : extractStepArities opening.commitPhaseOpenings =
      listToNatList (WireBridge.foldScheduleNat (collectHeightsDesc logDegrees logBlowup .nil).toL
        (logBlowup + logFinalPolyLen) maxLogArity) := by
    by_contra hne
    simp [hne, natV] at hneqV
    exact zero_ne_one (Value.field.inj (hneqV.symm.trans hneq1))
  have hCanonSched : WireBridge.canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity
      (extractStepArities opening.commitPhaseOpenings) = true := by
    unfold WireBridge.canonicalScheduleOk
    rw [beq_iff_eq, harEq, natListToL_listToNatList, natListToL_eq_toL]
  obtain ⟨x37, hidxR, hLogSQ⟩ := RefineG.PcsSmall.sample_query_indices_refinesG
    (RefineG.Combine.smallCalleesG G fuel) _
    (by unfold Canon Refine.p; show _ < 18446744069414584321; omega) numQueries hnq
    ⟨RepBytes.mono x36a hin5R, RepBytes.mono x36a hout5R, hlen5⟩
    (transfer_aggrG (ob := evSQ))
  have e37 := (e34.trans x36a).trans x37
  rw [nName_bo] at ldio ldio1 ldio2
  obtain ⟨bo1, io1', hioE, hbo1, hio1R⟩ := batchOpenings_cons (repBatchOpeningList_mono e37 hioR) ldio
  obtain ⟨bo2, io2', rfl, hbo2, hio2R⟩ := batchOpenings_cons hio1R ldio1
  obtain ⟨bo3, io3', rfl, hbo3, hio3R⟩ := batchOpenings_cons hio2R ldio2
  obtain ⟨hr1R, hp1R⟩ := batchOpening_mk hbo1
  obtain ⟨hr2R, hp2R⟩ := batchOpening_mk hbo2
  obtain ⟨hr3R, hp3R⟩ := batchOpening_mk hbo3
  have hg32 : sumNatList (extractStepArities opening.commitPhaseOpenings) +
      (logBlowup + logFinalPolyLen) ≤ 32 := by omega
  have hioWf : ∀ bo ∈ opening.inputOpenings.toL, Refine.ProofDes.BatchOpeningWf Refine.ProofDes.countBound bo :=
    fun bo hbo => wfIO.2 bo (by rw [openingsL_eq]; exact hbo)
  have hmem1 : bo1 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem2 : bo2 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem3 : bo3 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  obtain ⟨x38, hallR⟩ := heights_all_obs logBlowup hlb logDegrees (repU8List_mono e37 hldR)
    (narrow_to_aggr_obs evHAO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have x39 : Heap.Extends m38 m39 := obsFnG_v6_heap_extends evM1
  have x40 : Heap.Extends m39 m40 := obsFnG_v6_heap_extends evM2
  have x41 : Heap.Extends m40 m41 := obsFnG_v6_heap_extends evM3
  have e41 : Heap.Extends h m41 := (((e37.trans x38).trans x39).trans x40).trans x41
  have x3741 : Heap.Extends m37 m41 := ((x38.trans x39).trans x40).trans x41
  have hfitAll := heightsFit_one logDegrees logBlowup _ hfit1
  -- 6. Preprocessed opening segment (seg3)
  let colRes := sampleExtNGF G fuel
    ⟨byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)), .nil⟩
    (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)))
  let openRes := sampleExtNGF G fuel colRes.state
    (tensorNumChallenges (pcsMaxOpen logDegrees logBlowup (pinPrep pinning prepOpt fixedPins)
      prepIndices pinning))
  let betaRes := pcsBetasGF G fuel openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits
  let qpwRes := pcsCheckWitnessG G (obsLogArities (byteListAppend betaRes.state.input
    (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings)
    opening.queryPowWitness queryPowBits
  let indices := sampleQueryIndicesG G qpwRes.state numQueries
    (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen))
  have hprepPre : ∃ prowsV : U64List3, RepU64List3 m42 prowsV vprows ∧ Heap.Extends m41 m42 ∧
      ((∀ rd, pinPrep pinning prepOpt fixedPins = .somePreprocessed rd →
          ∀ q ∈ prowsV.toL, Refine.Mmcs.LeafNative q) →
        PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV (fun boP =>
          mmcsVerifyMultiG G prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
            (dropIndexBits indices
              (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) -
                heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
            boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1) ∧
        (match pinPrep pinning prepOpt fixedPins, io3' with
         | .somePreprocessed _, .cons boP .nil =>
           ∀ e ∈ (mmcsVerifyMultiGWithLog G prepCommit boP.openedValues
             (heightsPrep logDegrees logBlowup prepIndices)
             (dropIndexBits indices
               (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) -
                 heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
             boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices))).2, e ∈ lgMP
         | _, _ => True)) ∧
      (∀ e ∈ lgMP, e ∈ log) := by
    rcases seg3 with ⟨hpo3, ld3, rfl, rfl, -, rfl⟩ |
      ⟨rd, io4, pr, pproof, vhp, ma, csa, _, vhm, mb, csb, _, vpidx, mc, csc, _, vsub, vmm, md, csd, lgmm,
        hne, hpo3, ld3, ld4, evhp, evhm, opP, evdrop, evmm, hmm, rfl, rfl, hcs3, hlg3⟩
    · refine ⟨.nil, ?_, Heap.Extends.snoc _ _, fun _ => ⟨?_, ?_⟩, fun _ h => by simp at h⟩
      · rw [nName_u64LL]; exact u64List3_store_nil m41
      · rcases prep_shape hPO with ⟨hP, -⟩ | ⟨rd, a, -, hv, -⟩
        · rw [hP]; rw [nName_bo] at ld3
          exact ⟨batchOpenings_nil (repBatchOpeningList_mono x3741 hio3R) ld3, rfl⟩
        · rw [hv] at hpo3; simp at hpo3
      · rcases prep_shape hPO with ⟨hP, -⟩ | ⟨rd, a, -, hv, -⟩
        · simp [hP]
        · rw [hv] at hpo3; simp at hpo3
    · rcases prep_shape hPO with ⟨-, hv⟩ | ⟨rd', a, hP, -, -⟩
      · exact absurd hv (hne [] rfl)
      · rw [nName_bo] at ld3 ld4
        obtain ⟨boP, io4', rfl, hboP, hio4R⟩ := batchOpenings_cons (repBatchOpeningList_mono x3741 hio3R) ld3
        have := batchOpenings_nil hio4R ld4; subst this
        obtain ⟨hrPR, hpPR⟩ := batchOpening_mk hboP
        obtain ⟨evhpO, rfl⟩ := ndrop_plain_log evhp
        obtain ⟨evhmO, rfl⟩ := ndrop_plain_log evhm
        obtain ⟨evdropO, rfl⟩ := ndrop_plain_log evdrop
        obtain ⟨xa, hphR⟩ := heights_prep_obs logBlowup hlb logDegrees (repU8List_mono e41 hldR)
          (repOptIdxList_mono e41 hpi)
          (narrow_to_aggr_obs evhpO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
        obtain ⟨rfl, hmC, rfl⟩ := heights_max_obs _ hphR
          (narrow_to_aggr_obs evhmO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
        have hmle : heightsMax (heightsPrep logDegrees logBlowup prepIndices) ≤
            sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) := by
          apply Refine.Pcs.heightsMax_le; intro x hx
          obtain ⟨ld, hld', rfl⟩ := mem_heightsPrep _ _ _ x hx
          exact hfitAll ld hld'
        obtain rfl := sub_eval opP
        have hsubN : (Value.field (((sumNatList (extractStepArities opening.commitPhaseOpenings) +
            (logBlowup + logFinalPolyLen) : Nat) : F) -
            ((heightsMax (heightsPrep logDegrees logBlowup prepIndices) : Nat) : F)) : SourceValue F) =
            natV (sumNatList (extractStepArities opening.commitPhaseOpenings) +
              (logBlowup + logFinalPolyLen) -
              heightsMax (heightsPrep logDegrees logBlowup prepIndices)) := by
          simp only [natV, Nat.cast_sub hmle]
        rw [hsubN] at evdropO
        obtain ⟨xc, hdropR⟩ := L.dropIndexBits (repBitListList_mono (x3741.trans xa) hidxR)
          (by unfold Canon Refine.p at hgC ⊢; omega)
          (narrow_to_aggr_obs evdropO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
          (bnd fun c hc => by simp [hcl, hcs3, narrow_to_aggr_obs_subset _ _ hc])
        have xd : Heap.Extends mc m42 := obsFnG_v6_heap_extends evmm
        refine ⟨boP.openedValues, repU64List3_mono ((xa.trans xc).trans xd) hrPR,
          (xa.trans xc).trans xd, fun hnatP => ?_, fun e he => by rw [hlogAll]; simp [he]⟩
        have hmemP : boP ∈ opening.inputOpenings.toL := by
          rw [hioE]; simp [BatchMultiOpeningList.toL]
        obtain ⟨hmmP, hlogP⟩ := nMmcs_batch_okG (repMerkleCap_mono ((e41.trans xa).trans xc) hpc)
          (repU64List3_mono (xa.trans xc) hrPR) (repNatList_mono xc hphR) hdropR
          (repMerkleCap_mono (xa.trans xc) hpPR) hmC hg32
          (dropIndexBits_shape _ _ _ (sampleQueryIndicesG_shape_local G numQueries qpwRes.state _))
          (hnatP rd' hP) (hioWf boP hmemP)
          (by rw [dropIndexBits_len, sampleQueryIndicesG_len_local]; exact hnq) evmm hmm
        rw [hP]
        exact ⟨⟨boP, rfl, rfl, hmmP⟩, fun e he => by rw [hlg3]; simp [hlogP e he]⟩
  obtain ⟨prowsV, hprowsR, x42, hprepFn, hLogMPAll⟩ := hprepPre
  have e42 := e41.trans x42
  have y29 : Heap.Extends m29 m42 := y29_34.trans x36a |>.trans x37 |>.trans x3741 |>.trans x42
  have y28 : Heap.Extends m28 m42 := x29.trans y29
  have y15 : Heap.Extends m23 m42 := (Heap.Extends.snoc m23 _).trans x24 |>.trans x26 |>.trans x27
    |>.trans x28 |>.trans y28
  obtain ⟨x43, hibR⟩ := build_init_buckets_obs _ (repNatList_mono y15 hhs) (repExtList_mono y28 hlowR)
    (narrow_to_aggr_obs evIBO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hhsB : ∀ x ∈ (collectHeightsDesc logDegrees logBlowup .nil).toL, logBlowup ≤ x ∧ x ≤ 32 := by
    intro x hx
    rcases mem_collectHeightsDesc _ _ _ x hx with h0 | ⟨ld, hld', rfl⟩
    · simp [NatList.toL] at h0
    · have := hfitAll ld hld'; omega
  obtain ⟨x44, hhiR⟩ := L.buildHeightInfos (repNatList_mono (y15.trans x43) hhs) hlb hzeta hhsB
    (narrow_to_aggr_obs evHIO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  obtain ⟨x45, hssR⟩ := L.extractStepSibs (repCommitStepList_mono ((e42.trans x43).trans x44) hcpoR)
    (narrow_to_aggr_obs evESO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (bnd fun c hc => by simp [hcl, narrow_to_aggr_obs_subset _ _ hc])
  have y42 : Heap.Extends m42 m45 := (x43.trans x44).trans x45
  have y27 : Heap.Extends m27 m45 := (x28.trans y28).trans y42
  -- 7. Evaluate multi-arity `query_loop` to derive `LeafNative`
  have hlds28 : logDegrees.toL.length < 2 ^ 28 := by rw [← natListLen_toL, ← hnc]; exact hnc28
  have hlfhC : Canon (logBlowup + logFinalPolyLen) := by unfold Canon Refine.p at hgC ⊢; omega
  have hidxEx : ∀ bs ∈ bitssL indices,
      bitListLen bs = sumNatList (extractStepArities opening.commitPhaseOpenings) +
        (logBlowup + logFinalPolyLen) ∧ ∀ b ∈ bitsL bs, b < 2 :=
    sampleQueryIndicesG_exact G qpwRes.state numQueries hg32
  have y8e_45 : Heap.Extends m8e m45 := (y8e.trans y9).trans (y15.trans y42)
  obtain ⟨x46, hqlOk, hfriR, hnat1, hnat2, hnat3, hnatP⟩ := query_loop_narrow_obs
    hzeta hlb hgC hlfhC hpin01 hz0 (by omega) (by omega) harPos hg32 (by omega)
    (bucketsDesc_buildInitBuckets _ _ _ (heightsDesc_collectHeightsDesc logDegrees logBlowup .nil _ trivial hfitAll))
    hlds28 hWlt indices
    (repBitListList_mono (x3741.trans (x42.trans y42)) hidxR)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr1R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr2R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr3R)
    (repU64List3_mono y42 hprowsR) hssR
    (repBucketList_mono (x44.trans x45) hibR) (repHeightInfoList_mono x45 hhiR)
    (repExtList_mono y27 hcwR) (repRound_mono (y1_15.trans (y15.trans y42)) hS1)
    (repRound_mono (e42.trans y42) hs2) (repRound_mono (e42.trans y42) hq)
    (repPrep_mono (y1_15.trans (y15.trans y42)) hPO) (repOptIdxList_mono (e42.trans y42) hpi)
    (repU8List_mono (e42.trans y42) hldR) (repExtList_mono (y29.trans y42) hbetR)
    (repNatList_mono y8e_45 harR) (repExtList_mono (e42.trans y42) hfpR) hidxEx evQLO
  -- 8. Discharge MMCS checks & logs
  have hidxSh : IndicesShape
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen))
      indices := sampleQueryIndicesG_shape_local G numQueries qpwRes.state _
  have hidxLen : bitListListLen indices < Refine.p := by rw [sampleQueryIndicesG_len_local]; exact hnq
  obtain ⟨hmm1, hLogM1⟩ := nMmcs_batch_okG (repMerkleCap_mono (e37.trans x38) hs1c)
    (repU64List3_mono x38 hr1R) hallR (repBitListList_mono x38 hidxR) (repMerkleCap_mono x38 hp1R)
    hgC hg32 hidxSh hnat1 (hioWf bo1 hmem1) hidxLen evM1 hm1
  obtain ⟨hmm2, hLogM2⟩ := nMmcs_batch_okG (repMerkleCap_mono ((e37.trans x38).trans x39) hs2c)
    (repU64List3_mono (x38.trans x39) hr2R) (repNatList_mono x39 hallR)
    (repBitListList_mono (x38.trans x39) hidxR) (repMerkleCap_mono (x38.trans x39) hp2R)
    hgC hg32 hidxSh hnat2 (hioWf bo2 hmem2) hidxLen evM2 hm2
  obtain ⟨hmm3, hLogM3⟩ := nMmcs_batch_okG (repMerkleCap_mono (((e37.trans x38).trans x39).trans x40) hqc)
    (repU64List3_mono ((x38.trans x39).trans x40) hr3R) (repNatList_mono (x39.trans x40) hallR)
    (repBitListList_mono ((x38.trans x39).trans x40) hidxR)
    (repMerkleCap_mono ((x38.trans x39).trans x40) hp3R)
    hgC hg32 hidxSh hnat3 (hioWf bo3 hmem3) hidxLen evM3 hm3
  obtain ⟨hprepM, hLogMP⟩ := hprepFn hnatP
  -- 9. Multi-arity commit-phase Merkle checks & log
  have hstWf : ∀ st ∈ opening.commitPhaseOpenings.toL,
      Refine.ProofDes.CommitStepWf Refine.ProofDes.countBound st :=
    fun st hst => wfSt.2 st (by rw [stepsL_eq]; exact hst)
  obtain ⟨hvc, hLogVC⟩ := verify_commit_multi_narrow_okG opening.commitPhaseOpenings
    (repCommitStepList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpoR)
    (repMerkleCapList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpcR)
    hfriR (repBitListList_mono ((x3741.trans (x42.trans y42)).trans x46) hidxR) hgC
    (by omega) (by omega) hcpoEq.symm (by omega)
    (fun st hst => (commitStep_lens (hstWf st hst)).1) hidxLen
    (indicesShape_mono hg32 hidxSh)
    (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    (lt_of_le_of_lt (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 hidxLen)
    (fun st hst => (commitStep_lens (hstWf st hst)).2)
    evVC (bnd fun c hc => by simp [hcl, hc]) hr1
  -- 10. Assemble `canonicalScheduleOk = true`, `pcsFriVerifyGF = 1`, and log inclusion
  have hPcsF : pcsFriVerifyGF G fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
      zeta logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning
      z0 = 1 := by
    have hnR : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits := by
      rw [commitStepListLen_toL, merkleCapListLen_toL, hcpoEq]
    rw [hioE] at hioEq
    refine pcsFriVerifyGF_multi_one (boS1 := bo1) (boS2 := bo2) (boQ := bo3) (io3 := io3')
      (prows := prowsV) rfl rfl rfl rfl rfl hlenW ?_ hnR hfpLen hk33 hcolOk hopenOk hbOk hqOk hg33
      hfit1 hioE hmm1 hmm2 hmm3 hprepM rfl hqlOk hvc
    rw [hioE, batchOpeningListLen_toL]; simpa [BatchMultiOpeningList.toL] using hioEq
  refine ⟨hCanonSched, hPcsF, fun hle e he => ?_⟩
  have ⟨_, hMem⟩ := pcsFriVerifyGWithLog_snd_of_le hle hPcsF
  rcases hMem e he with h | h | h | h | h | h | h | h | h | h
  · rw [hlogAll]; simp [hLogS1 hle e h]
  · rw [hlogAll]; simp [hLogS2 hle e h]
  · rw [hlogAll]; simp [hLogB hle e h]
  · rw [hlogAll]; simp [hLogPW e h]
  · rw [hlogAll]; simp [hLogSQ e h]
  · simp only [hioE] at h; rw [hlogAll]; simp only [List.mem_append, hLogM1 e h, true_or, or_true]
  · simp only [hioE] at h; rw [hlogAll]; simp only [List.mem_append, hLogM2 e h, true_or, or_true]
  · simp only [hioE] at h; rw [hlogAll]; simp only [List.mem_append, hLogM3 e h, true_or, or_true]
  · obtain ⟨rd, bo1', bo2', bo3', boP, heqP, heqIO, h⟩ := h
    rw [heqP] at hprepM
    obtain ⟨boP', hio3Eq, -, -⟩ := hprepM
    subst hio3Eq
    rw [hioE] at heqIO
    simp only [BatchMultiOpeningList.cons.injEq] at heqIO
    obtain ⟨-, -, -, rfl, -⟩ := heqIO
    simp only [heqP] at hLogMP
    exact hLogMPAll e (hLogMP e h)
  · simp only [hioE] at h
    cases hP : pinPrep pinning prepOpt fixedPins with
    | noPreprocessed =>
      rw [hP] at hprepM
      simp only [hP, pcsProwsOf, colRes, openRes, betaRes, qpwRes, indices] at h hLogVC
      rw [hprepM.2] at hLogVC
      rw [hlogAll]; simp only [List.mem_append, hLogVC e h, or_true]
    | somePreprocessed rd =>
      rw [hP] at hprepM
      obtain ⟨boP, hio3Eq, hprEq, -⟩ := hprepM
      subst hio3Eq
      simp only [hP, pcsProwsOf, colRes, openRes, betaRes, qpwRes, indices] at h hLogVC
      rw [hprEq] at hLogVC
      rw [hlogAll]; simp only [List.mem_append, hLogVC e h, or_true]

end PcsMultiArityG

/-! ## Section 3: `StarkVerifierOuterHop` Refinement Under `ObsFnV6` -/

section StarkVerifierOuterHopG

open Refine (Canon natV extV ExtOk RepBytes RepU64List RepU64ListList RepNatList
  repU64List_mono repU64ListList_mono repNatList_mono)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL countBound)
open Refine.Pcs (pinStage1 pinPrep PinsFit pcsObs PcsWf RepU8List)
open Refine.StarkVerifier hiding W
open MultiStarkSource.Aggregate.Sample (stream_mono)

private theorem vs_ite_ok_eq_one {c : Prop} [Decidable c] {b : VerifyShardOut}
    (h : (if c then { ok := 0, lastAcc := extZero } else b).ok = 1) :
    ¬ c ∧ b.ok = 1 := by
  by_cases hc : c
  · simp [hc] at h
  · exact ⟨hc, by simpa [hc] using h⟩

private theorem vs_ite_ok_eq_one_bool {c : Bool} {b : VerifyShardOut}
    (h : (if c = true then { ok := 0, lastAcc := extZero } else b).ok = 1) :
    c = false ∧ b.ok = 1 := by
  cases c
  · exact ⟨rfl, by simpa using h⟩
  · simp at h

private theorem shardFiatShamirGF_ok_eq_one_of_ne {G : ByteOracleFn} {fuel : Nat}
    {inp : ByteList} {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    (h : (shardFiatShamirGF G fuel inp shard s2 q accs).ok ≠ 0) :
    (shardFiatShamirGF G fuel inp shard s2 q accs).ok = 1 := by
  unfold shardFiatShamirGF at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · exact absurd rfl h
  · exact absurd rfl h
  · rfl

private theorem shardFiatShamirGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat}
    {inp : ByteList} {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    (hle : fuel ≤ 64) (h : (shardFiatShamirGF G fuel inp shard s2 q accs).ok ≠ 0) :
    shardFiatShamirG G inp shard s2 q accs = shardFiatShamirGF G fuel inp shard s2 q accs := by
  let inp3 : ByteList := byteListAppend (snocCap (snocU64 inp (u64BytesOfU32 shard)) s2)
    (accsOnto accs .nil)
  unfold shardFiatShamirGF at h
  unfold shardFiatShamirG shardFiatShamirGF
  dsimp only at h ⊢
  let badFs : ShardFsOut := { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
  change (if (chSampleExtGF G fuel ⟨inp3, .nil⟩).ok == 0 then badFs else _).ok ≠ 0 at h
  change (if (chSampleExtG G ⟨inp3, .nil⟩).ok == 0 then badFs else _) =
    (if (chSampleExtGF G fuel ⟨inp3, .nil⟩).ok == 0 then badFs else _)
  split at h
  · exact absurd rfl h
  · rename_i hsa
    have hsa1 : (chSampleExtGF G fuel ⟨inp3, .nil⟩).ok ≠ 0 := by intro hz; exact hsa (by rw [hz]; rfl)
    have hsaEq := chSampleExtGF_eq_pureG_of_le hle hsa1
    dsimp only [inp3] at hsaEq
    rw [← hsaEq] at h ⊢
    have hsaG : ¬ ((chSampleExtG G ⟨byteListAppend (snocCap (snocU64 inp (u64BytesOfU32 shard)) s2)
        (accsOnto accs .nil), .nil⟩).ok == 0) = true := by
      intro hz; exact hsa (by dsimp only [inp3]; rw [← hsaEq]; exact hz)
    rw [ite_eq_right hsaG, ite_eq_right hsaG]
    have hsz : ¬ ((chSampleExtGF G fuel ⟨snocCap (chSampleExtG G
        ⟨byteListAppend (snocCap (snocU64 inp (u64BytesOfU32 shard)) s2)
          (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩).ok == 0) = true := by
      intro hz; simp [hz] at h
    have hsz1 : (chSampleExtGF G fuel ⟨snocCap (chSampleExtG G
        ⟨byteListAppend (snocCap (snocU64 inp (u64BytesOfU32 shard)) s2)
          (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩).ok ≠ 0 :=
      fun hz => hsz (by rw [hz]; rfl)
    rw [chSampleExtGF_eq_pureG_of_le hle hsz1]

private theorem sysCircuitListLen_toL : ∀ cs : SysCircuitList,
    sysCircuitListLen cs = cs.toL.length
  | .nil => rfl
  | .cons _ rest => by
    simp only [sysCircuitListLen, SysCircuitList.toL, List.length_cons, sysCircuitListLen_toL rest]
    omega

private theorem verifyShardWithFloorGWithLog_snd_of_le {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hle : fuel ≤ 64)
    (hok : (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1) :
    (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2,
        let sfs := shardFiatShamirGF G fuel inp shard q.commitments.stage2
          q.commitments.quotient q.intermediateAccs
        let po := pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
          (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened
          q.preprocessedOpened
        e ∈ (shardFiatShamirGWithLog G inp shard q.commitments.stage2
              q.commitments.quotient q.intermediateAccs).2 ∨
        e ∈ (pcsFriVerifyGWithLog G sfs.postZetaInput po.stage1 q.stage2Opened q.quotientOpened
              po.prepOpt q.openingProof q.commitments.stage1 q.commitments.stage2
              q.commitments.quotient (optCommitCap S.prepCommit)
              (selectActivePrep S.prepIndices q.active).prepIndices q.logDegrees sfs.zeta
              S.params.logBlowup S.params.logFinalPolyLen S.params.maxLogArity
              S.params.numQueries S.params.commitPowBits S.params.queryPowBits
              S.params.pinning z0).2 := by
  have h64 := verifyShardWithFloorGF_eq_pureG_of_le hle (by rw [hok]; exact Nat.one_ne_zero)
  refine ⟨by rw [h64]; exact hok, fun e he => ?_⟩
  unfold verifyShardWithFloorGF at hok
  unfold verifyShardWithFloorGWithLog at he
  dsimp only at hok he
  obtain ⟨c1, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c1])] at he
  obtain ⟨c2, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c2])] at he
  obtain ⟨c3, hok⟩ := vs_ite_ok_eq_one hok; rw [ite_eq_right c3] at he
  have c4 : (1 != 0 && checkSecurityFloor S.params == 0) = false := by
    cases h' : (1 != 0 && checkSecurityFloor S.params == 0)
    · rfl
    · rw [ite_eq_left h'] at hok; simp at hok
  rw [ite_eq_right (fun hc => Bool.false_ne_true (c4.symm.trans hc))] at hok he
  obtain ⟨c5, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c5])] at he
  obtain ⟨c6, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c6])] at he
  obtain ⟨c7, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c7])] at he
  obtain ⟨c8, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c8])] at he
  obtain ⟨c9, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c9])] at he
  obtain ⟨c10, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c10])] at he
  obtain ⟨c11, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c11])] at he
  obtain ⟨c12, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c12])] at he
  obtain ⟨c13, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c13])] at he
  obtain ⟨c14, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c14])] at he
  obtain ⟨c15, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c15])] at he
  obtain ⟨c16, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c16])] at he
  obtain ⟨c17, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c17])] at he
  obtain ⟨c18, hok⟩ := vs_ite_ok_eq_one_bool hok
  change e ∈ (if _ = true then logPure _ else _).2 at he
  rw [ite_eq_right (by
    cases hpc : S.prepCommit <;> cases hpo : q.preprocessedOpened <;>
      simp only [hpc, hpo] at c18 ⊢ <;> simp at c18 ⊢)] at he
  obtain ⟨c19, hok⟩ := vs_ite_ok_eq_one_bool hok
  have hfsNe : (shardFiatShamirGF G fuel inp shard q.commitments.stage2 q.commitments.quotient
      q.intermediateAccs).ok ≠ 0 := by
    intro hz; rw [hz] at c19; simp at c19
  have hfsEq : (shardFiatShamirGWithLog G inp shard q.commitments.stage2 q.commitments.quotient
      q.intermediateAccs).1 = shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs :=
    ((shardFiatShamirGWithLog_tracks inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).val_eq G).trans
      (shardFiatShamirGF_eq_pureG_of_le hle
        (by rw [shardFiatShamirGF_ok_eq_one_of_ne hfsNe]; exact Nat.one_ne_zero))
  rw [mem_logBind_snd] at he
  rcases he with he | he
  · exact .inl he
  · rw [hfsEq, ite_eq_right (by simp [c19])] at he
    obtain ⟨c20, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c20])] at he
    obtain ⟨c21, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c21])] at he
    obtain ⟨c22, hok⟩ := vs_ite_ok_eq_one_bool hok; rw [ite_eq_right (by simp [c22])] at he
    rw [mem_logMap_snd] at he
    exact .inr he

private theorem nVsk_seg_udG {G : ByteOracleFn} {lb : Nat} (hlb : Refine.Canon lb)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (s : NarrowRec.Obs.«StarkVerifier::verify_shard».SegG_bkcbjuvi v6IsOracle (V6OracleRel G)
      (natV lb) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
      h r h' cs log) :
    (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ r = natV (vsUd lb) ∧ h' = h ∧ cs = [] ∧ log = [] := by
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) → lb = k :=
    fun k hk e => Refine.natCast_inj hlb (canon_of_lt (by omega)) (Value.field.inj e)
  cases s with
  | n1 e hr hh hc hl =>
    have := arm 1 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc, hl⟩
  | n2 _ e hr hh hc hl =>
    have := arm 2 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc, hl⟩
  | n3 _ _ e hr hh hc hl =>
    have := arm 3 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc, hl⟩
  | n4 _ _ _ e hr hh hc hl =>
    have := arm 4 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc, hl⟩

set_option maxHeartbeats 2400000 in
/-- **Oracle-parametric outer-hop refinement of `StarkVerifier::verify_shard` in `NarrowRec.W`**,
yielding `outerHopPresetOk`, `canonicalScheduleOk`, `verifyShardWithFloorGF G fuel 1`, and
`verifyShardWithFloorGWithLog` oracle log inclusion when `fuel ≤ 64`. -/
theorem verify_shard_narrow_refinesGF_outerHop {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : Refine.ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      outerHopPresetOk S.params = true ∧
      WireBridge.canonicalScheduleOk q.logDegrees S.params.logBlowup S.params.logFinalPolyLen
        S.params.maxLogArity (extractStepArities q.openingProof.commitPhaseOpenings) = true ∧
      (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log) := by
  have extAll := obsFnG_v6_heap_extends ob
  obtain ⟨xTl, xCirc, xCom, xIdx, xLb, xCh, xLf, xMla, xNq, xCpb, xQpb, xPin, v1,
    m1, cs1, _, v2, m2, cs2, _, v3, m3, cs3, _, v4, m4,
    cs4, _, v5, m5, cs5, _, v6, m6, cs6, _, vpkn, xtn, ved,
    m7, cs7, _, vt7, m8, cs8, _, vcres, xmfn, yfdn, vfix, xcgi, vqdc,
    m9, cs9, _, vxha, xnbb, ydau, vIsInner, mI1, xT1, yI1, mI2, xT2, yI2,
    mI3, xT3, yI3, mI4, xT4, yI4, mI5, csI1, _, vLb2, csI2, _, csI3,
    _, vMla1, csI4, _, csI5, _, vQpb20, vOuterQ, mO2, xQ1, yQ2, mO3, xQ1a,
    yQ1b, mO4, csQ1, _, vN55, csQ2, _, vQ30, xQ2a, yQ2b, mO5, csQ3, _,
    vN58, csQ4, _, vQ28, vIsOuter, xO4, mO1, xO3, yO4, mO6, xO2, yO3, mO7,
    xLb4, yO2, mO8, csO1, _, vLb4, csO2, _, vLfp8, csO3, _, vMla3, csO4,
    _, vSum, xHact, xHcap, xHlds, xHcl, xAct, xAccs, xLds, xQop, xPop, xS1, xS2,
    xFc, xCpw, xFio, xFcpo, xFfp, xQpw, vrxb, m11, cs11, _, vszk, m12, cs12,
    _, vNc, m13, cs13, _, vNc0, m14, cs14, _, vLs1, m15, cs15, _,
    vLs2, m16, cs16, _, vLq, m17, cs17, _, vAb, m18, cs18, _, vZact,
    m19, cs19, _, vSub1, m20, xLa, yLc, m21, csLa, _, csLc, _, vAc,
    m22, cs22, _, vAp, m23, cs23, _, vZac, m24, cs24, _, vSub2, m25,
    xLac, yLacc, m26, csLac, _, csLacc, _, xS1c, xS2c, xQc, vSb, m27, cs27,
    _, vSc, m28, cs28, _, vSu, m29, cs29, _, vLdok, m30, cs30, _,
    vCo, vLld, m31, cs31, _, m32, cs32, _, vPcap, m33, cs33, _, vPm,
    m34, cs34, _, m35, cs35, lgSfs, xAlpha, xZeta, xPzi, vZ0, m36, cs36, _,
    vAcc0, m37, cs37, _, vOod, m38, cs38, _, m39, cs39, _, xMp, xFp,
    vPcs, m40, cs40, lgPcs, cs41, _,
    hsysEq, hch0, l1, e1, l2, e2, l3, e3, l4, e4, l5, e5,
    m1op, m2op, l6, e6, segUd, m3op, m4op, m5op, l7, e7, m6op, m7op, m8op, m9op, m10op, l8, e8,
    opLb2, ezLb2, ezLfp0, opI1, opMla1, ezMla1, opI2, eltNq, opI3, opQpb20, ezQpb20, opI4,
    opN55, ezN55, opQ30, ezQ30, opQ1, opN58, ezN58, opQ28, ezQ28, opQ2, opOuterQ,
    opLb4, ezLb4, opLfp8, ezLfp8, opO1, opMla3, ezMla3, opO2, ezCpb0, opO3, opO4, opSum, hSum1,
    hhdEq, hprEq, segCpw, segQpw,
    evLacc, evNc0, hNc0, evLs1, hLs1, evLs2, hLs2, evLq, hLq, evAb, hAb,
    evLa, evLc, opSub1, evZ1, hZ1, evAc, evAp, evLac, evLacc2, opSub2, evZ2, hZ2,
    evSb, hSb, evSc, hSc, evSu, hSu, evLdok, hLdok, evCo, evLld, hCoEq,
    evPcap, segPm, evSfs, evZeta0, hZeta0, evClAcc, evOod, segPin, evPcs, hPcs1, evLast,
    hcl, hlogAll⟩ :=
    NarrowRec.Obs.«StarkVerifier::verify_shard».obsG rfl ob
  -- 1. Unpack system, header, proof representations
  obtain ⟨tlV, cV, comV, idxV, hSv, hPcan, hTlR, hCR, hComR, hIdxR⟩ := hS
  rw [hSv] at hsysEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true, Refine.sysParamsV] at hsysEq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hsysEq
  obtain ⟨haH, hcH, hlH, hclH, hHdv, hHactR, hHcapR, hHldsR, hHclR⟩ := hHd
  rw [hHdv] at hhdEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hhdEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hhdEq
  obtain ⟨aP, cP, iP, lP, fP, qoP, poP, s1P, s2P, hQv, hPactR, hPcomR, hPaccR, hPldsR,
    hPfriR, hPqR, hPpoR, hPs1R, hPs2R⟩ := hQ
  rw [hQv] at hprEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hprEq
  obtain ⟨rfl, hcPeq, rfl, rfl, hfPeq, rfl, rfl, rfl, rfl⟩ := hprEq
  obtain ⟨s1cV, s2cV, qcV, hComPv, hS1cR, hS2cR, hQcR⟩ := hPcomR
  rw [hComPv] at hcPeq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hcPeq
  obtain ⟨rfl, rfl, rfl⟩ := hcPeq
  -- 2. Drop all oracle-free sub-calls to `ObsFn`
  obtain ⟨l1O, rfl⟩ := ndrop_plain_log l1; obtain ⟨l2O, rfl⟩ := ndrop_plain_log l2
  obtain ⟨l3O, rfl⟩ := ndrop_plain_log l3; obtain ⟨l4O, rfl⟩ := ndrop_plain_log l4
  obtain ⟨l5O, rfl⟩ := ndrop_plain_log l5; obtain ⟨l6O, rfl⟩ := ndrop_plain_log l6
  obtain ⟨l7O, rfl⟩ := ndrop_plain_log l7; obtain ⟨l8O, rfl⟩ := ndrop_plain_log l8
  obtain ⟨evLaccO, rfl⟩ := ndrop_sym_log evLacc
  obtain ⟨evNc0O, rfl⟩ := ndrop_plain_log evNc0
  obtain ⟨evLs1O, rfl⟩ := ndrop_sym_log evLs1
  obtain ⟨evLs2O, rfl⟩ := ndrop_sym_log evLs2
  obtain ⟨evLqO, rfl⟩ := ndrop_sym_log evLq
  obtain ⟨evAbO, rfl⟩ := ndrop_plain_log evAb
  obtain ⟨evLaO, rfl⟩ := ndrop_sym_log evLa
  obtain ⟨evLcO, rfl⟩ := ndrop_sym_log evLc
  obtain ⟨evZ1O, rfl⟩ := ndrop_plain_log evZ1
  obtain ⟨evAcO, rfl⟩ := ndrop_plain_log evAc
  obtain ⟨evApO, rfl⟩ := ndrop_plain_log evAp
  obtain ⟨evLacO, rfl⟩ := ndrop_sym_log evLac
  obtain ⟨evLacc2O, rfl⟩ := ndrop_sym_log evLacc2
  obtain ⟨evZ2O, rfl⟩ := ndrop_plain_log evZ2
  obtain ⟨evSbO, rfl⟩ := ndrop_plain_log evSb
  obtain ⟨evScO, rfl⟩ := ndrop_plain_log evSc
  obtain ⟨evSuO, rfl⟩ := ndrop_plain_log evSu
  obtain ⟨evLdokO, rfl⟩ := ndrop_plain_log evLdok
  obtain ⟨evCoO, rfl⟩ := ndrop_plain_log evCo
  obtain ⟨evLldO, rfl⟩ := ndrop_sym_log evLld
  obtain ⟨evPcapO, rfl⟩ := ndrop_plain_log evPcap
  obtain ⟨evZeta0O, rfl⟩ := ndrop_plain_log evZeta0
  obtain ⟨evClAccO, rfl⟩ := ndrop_plain_log evClAcc
  obtain ⟨evOodO, rfl⟩ := ndrop_plain_log evOod
  obtain ⟨evLastO, rfl⟩ := ndrop_plain_log evLast
  have tagg : ∀ {n : String} {as : List (SourceValue F)} {a b : Heap F} {v : SourceValue F}
      {c : List (Call F)},
      (hne : NarrowRecElab.narrowExcluded.contains n = false := by decide +kernel) →
      (hh : n.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel) →
      ObsFn W n as a v b c → ∃ c', ObsFn MultiStarkSource.Aggregate.W n as a v b c' ∧ c' ⊆ c :=
    fun hne hh o => ⟨_, narrow_to_aggr_obs o (isNarrowShared_of_contains _ hne hh),
      narrow_to_aggr_obs_subset o (isNarrowShared_of_contains _ hne hh)⟩
  -- 3. Security floor + strict preset gate
  have clb : Canon S.params.logBlowup := canon_of_lt (by have := hSok.1; omega)
  have cch : Canon S.params.capHeight := canon_of_lt (by have := hSok.2.1; omega)
  have clf : Canon S.params.logFinalPolyLen := canon_of_lt (by have := hSok.2.2.1; omega)
  have cmla : Canon S.params.maxLogArity := canon_of_lt (by have := hSok.2.2.2.1; omega)
  have cnq : Canon S.params.numQueries := canon_of_lt (by have := hSok.2.2.2.2.1; omega)
  have ccp : Canon S.params.commitPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.1; omega)
  have cqp : Canon S.params.queryPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.2.1; omega)
  have cpin := nSysPinningCanon hSok
  have hChEq : S.params.capHeight = 0 :=
    Refine.natCast_inj cch (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hch0)
  obtain ⟨-, hUdEq, hm7, -, -⟩ := nVsk_seg_udG clb segUd
  subst m7
  obtain ⟨hm9, hKf⟩ := vs_key_checks clb cnq ccp cqp
    (narrow_to_aggr_obs l1O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e1
    (narrow_to_aggr_obs l2O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e2
    (narrow_to_aggr_obs l3O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e3
    (narrow_to_aggr_obs l4O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e4
    (narrow_to_aggr_obs l5O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e5
    m1op m2op
    (narrow_to_aggr_obs l6O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e6
    hUdEq m3op m4op m5op
    (narrow_to_aggr_obs l7O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e7
    m6op m7op m8op m9op m10op
    (narrow_to_aggr_obs l8O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))) e8
  subst m9
  obtain ⟨ezLb2O, rfl⟩ := ndrop_plain_log ezLb2
  obtain ⟨ezLfp0O, rfl⟩ := ndrop_plain_log ezLfp0
  obtain ⟨ezMla1O, rfl⟩ := ndrop_plain_log ezMla1
  obtain ⟨eltNqO, rfl⟩ := ndrop_plain_log eltNq
  obtain ⟨ezQpb20O, rfl⟩ := ndrop_plain_log ezQpb20
  obtain ⟨ezN55O, rfl⟩ := ndrop_plain_log ezN55
  obtain ⟨ezQ30O, rfl⟩ := ndrop_plain_log ezQ30
  obtain ⟨ezN58O, rfl⟩ := ndrop_plain_log ezN58
  obtain ⟨ezQ28O, rfl⟩ := ndrop_plain_log ezQ28
  obtain ⟨ezLb4O, rfl⟩ := ndrop_plain_log ezLb4
  obtain ⟨ezLfp8O, rfl⟩ := ndrop_plain_log ezLfp8
  obtain ⟨ezMla3O, rfl⟩ := ndrop_plain_log ezMla3
  obtain ⟨ezCpb0O, rfl⟩ := ndrop_plain_log ezCpb0
  obtain ⟨hmO1, hPresetOk⟩ := narrow_preset_gate_ok (ch := S.params.capHeight)
    (pin := S.params.pinning) hKf.lb_pos hKf.lb_lt (by have := hKf.cp_le; omega)
    clf cmla cnq ccp cqp opLb2 ezLb2O ezLfp0O opI1 opMla1 ezMla1O opI2 eltNqO opI3 opQpb20 ezQpb20O opI4
    opN55 ezN55O opQ30 ezQ30O opQ1 opN58 ezN58O opQ28 ezQ28O opQ2 opOuterQ
    opLb4 ezLb4O opLfp8 ezLfp8O opO1 opMla3 ezMla3O opO2 ezCpb0O opO3 opO4 opSum hSum1
  subst mO1
  have hPresetOk' : outerHopPresetOk S.params = true := by
    cases hpS : S.params with | mk _ _ _ _ _ _ _ _ => simpa [hpS] using hPresetOk
  obtain ⟨hLfLe8, hMlaGe1, hMlaLe3⟩ := outerHopPresetOk_bounds hPresetOk'
  have hPresetFloor : (if S.params.pinning == 1 then
      (isInnerProvedPreset S.params || isOuterPinnedProvedPreset S.params)
      else (isInnerProvedPreset S.params || isOuterUnpinnedProvedPreset S.params)) = true := by
    unfold outerHopPresetOk at hPresetOk'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPresetOk'
    rcases hPresetOk' with (⟨⟨⟨⟨⟨hlb, hlf⟩, hmla⟩, hnq⟩, hcp⟩, hqp⟩ |
      ⟨⟨⟨⟨⟨hlb, hlf⟩, hmla⟩, hnq⟩, hcp⟩, hqp⟩) |
      ⟨⟨⟨⟨⟨hlb, hlf⟩, hmla⟩, hnq⟩, hcp⟩, hqp⟩
    · have hi : isInnerProvedPreset S.params = true := by
        simp [isInnerProvedPreset, hChEq, hlb, hlf, hmla, hnq, hcp, hqp]
      split_ifs <;> simp [hi]
    · have ho : isOuterPinnedProvedPreset S.params = true := by
        simp [isOuterPinnedProvedPreset, hChEq, hlb, hlf, hmla, hnq, hcp, hqp]
      split_ifs <;> simp [isOuterUnpinnedProvedPreset, ho]
    · have ho : isOuterPinnedProvedPreset S.params = true := by
        simp [isOuterPinnedProvedPreset, hChEq, hlb, hlf, hmla, hnq, hcp, hqp]
      split_ifs <;> simp [isOuterUnpinnedProvedPreset, ho]
  have hFloor : checkSecurityFloor S.params = 1 :=
    checkSecurityFloor_of hKf.lb_pos hKf.lb_lt hKf.nq_pos hKf.cp_le hKf.qp_le
      hKf.floor hKf.ud hKf.johnson hPresetFloor
  have x11 : Heap.Extends h m11 := by
    cases segCpw with
    | n0 _ _ _ _ _ ob' _ _ hh _ _ => rw [hh]; exact obsFnG_v6_heap_extends ob'
    | other _ _ hh _ _ => rw [hh]
  have x12 : Heap.Extends m11 m12 := by
    cases segQpw with
    | n0 _ _ _ _ _ ob' _ _ hh _ _ => rw [hh]; exact obsFnG_v6_heap_extends ob'
    | other _ _ hh _ _ => rw [hh]
  have e12 : Heap.Extends h m12 := x11.trans x12
  -- 4. Unpack Wf & lengths
  obtain ⟨wfPact, _, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  obtain ⟨wfHact, _, wfHlds, wfHcl, wfHclP⟩ := wfHd
  have hAccR12 : Refine.RepExtList m12 q.intermediateAccs iP := Refine.repExtList_mono e12 hPaccR
  obtain ⟨hVnc, hm13⟩ := nLength_spec Refine.extTy evLaccO hAccR12
  subst m13
  rw [hVnc] at evNc0O hLs1 hLs2 hLq evPcs
  rw [hNc0] at evNc0O
  obtain ⟨hNcNe0, hm14⟩ := nIsZero_eq_zero evNc0O
  subst m14
  have hAccLenLt : q.intermediateAccs.toL.length < countBound := by rw [← extsL_toL]; exact wfPacc.1
  have hNcPos : extGlListLen q.intermediateAccs ≠ 0 := by
    rw [extGlListLen_toL', extsL_toL]; intro h0; exact hNcNe0 (by simp [h0])
  obtain ⟨hS1Len, hm15⟩ := nOpenedRoundLen_eq (Refine.repOpenedRound_mono e12 hPs1R) wfPs1 hAccLenLt
    evLs1O hLs1
  subst m15
  obtain ⟨hS2Len, hm16⟩ := nOpenedRoundLen_eq (Refine.repOpenedRound_mono e12 hPs2R) wfPs2 hAccLenLt
    evLs2O hLs2
  subst m16
  obtain ⟨hQLen, hm17⟩ := nOpenedRoundLen_eq (Refine.repOpenedRound_mono e12 hPqR) wfPq hAccLenLt
    evLqO hLq
  subst m17
  have hpB : countBound < Refine.p := by decide
  -- 5. Active circuits, header consistency, optCommitCap, prepMatch
  obtain ⟨hm18, -, hBits1⟩ := assert_bits_refines q.active (Refine.repNatList_mono e12 hPactR)
    (narrow_to_aggr_obs evAbO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m18
  obtain ⟨hLaEq, hm21⟩ := nLength_spec .field evLaO (Refine.repNatList_mono e12 hPactR)
  subst m21 hLaEq
  obtain ⟨hLcEq, hm20⟩ := nLength_spec (.named "SystemDeserialize::SysCircuit" [])
    evLcO (Refine.repSysCircuitList_mono e12 hCR)
  subst m20 hLcEq
  have hCircLenLt : S.circuits.toL.length < 2 ^ 16 := by rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  rw [hZ1] at evZ1O
  obtain ⟨hActLenEq, hm19⟩ := nEq_of_sub_isZero (lt_trans wfPact.1 hpB) (canon_of_lt (by omega))
    opSub1 evZ1O
  subst m19
  have hActLenEq' : natListLen q.active = sysCircuitListLen S.circuits := by
    rw [natListLen_toL', sysCircuitListLen_toL, hActLenEq]
  have hCR12 : RepSysCircuits m12 S.circuits cV :=
    repSysCircuits_iff_rep.2 (Refine.repSysCircuitList_mono e12 hCR)
  have hIdxR12 : RepOptIdxs m12 S.prepIndices idxV :=
    repOptIdxs_iff_rep.2 (Refine.repOptIdxList_mono e12 hIdxR)
  obtain ⟨x22, hAcOk, hAcR⟩ := select_active_circuits_refines S.circuits hCR12
    (Refine.repNatList_mono e12 hPactR) (by rw [circuitsL_toL]; exact hActLenEq)
    (narrow_to_aggr_obs evAcO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have e22 := e12.trans x22
  obtain ⟨x23, hApOk, hApR⟩ := select_active_prep_refines S.prepIndices (repOptIdxs_mono x22 hIdxR12)
    (Refine.repNatList_mono e22 hPactR)
    (by rw [hActLenEq, ← circuitsL_toL, ← hSok.2.2.2.2.2.2.2.2.2.1])
    (narrow_to_aggr_obs evApO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have e23 := e22.trans x23
  have hAcR23 : Refine.RepSysCircuitList m23 (selectActiveCircuits S.circuits q.active).circuits vAc :=
    repSysCircuits_iff_rep.1 (repSysCircuits_mono x23 hAcR)
  have hApR23 : Refine.RepOptIdxList m23 (selectActivePrep S.prepIndices q.active).prepIndices vAp :=
    repOptIdxs_iff_rep.1 hApR
  obtain ⟨hLacEq, hm26⟩ := nLength_spec (.named "SystemDeserialize::SysCircuit" []) evLacO hAcR23
  subst m26 hLacEq
  obtain ⟨hLaccEq, hm25⟩ := nLength_spec Refine.extTy evLacc2O (Refine.repExtList_mono e23 hPaccR)
  subst m25 hLaccEq
  obtain ⟨hAcLenLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  rw [hZ2] at evZ2O
  obtain ⟨hAcLenEq, hm24⟩ := nEq_of_sub_isZero (canon_of_lt (by omega)) (lt_trans hAccLenLt hpB)
    opSub2 evZ2O
  subst m24
  have hAcLenEq' : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
      extGlListLen q.intermediateAccs := by
    rw [sysCircuitListLen_toL, extGlListLen_toL', extsL_toL, hAcLenEq]
  obtain ⟨hm27, -, hSameAct⟩ := assert_same_bits_refines hd.active
    (Refine.repNatList_mono e23 hHactR) (Refine.repNatList_mono e23 hPactR)
    (narrow_to_aggr_obs evSbO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m27
  obtain ⟨hm28, -, hSameCap⟩ := assert_same_cap_refines hd.stage1
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hHcapR))
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hS1cR))
    (narrow_to_aggr_obs evScO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m28
  obtain ⟨hm29, -, hSameLds⟩ := assert_same_u8s_refines hd.logDegrees
    (Refine.repNatList_mono e23 hHldsR) (Refine.repNatList_mono e23 hPldsR)
    (narrow_to_aggr_obs evSuO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m29
  obtain ⟨hm30, -, hLdOk⟩ := assert_log_degrees_ok_refines q.logDegrees
    (Refine.repNatList_mono e23 hPldsR)
    (narrow_to_aggr_obs evLdokO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m30
  obtain ⟨hm31, hCoVal⟩ := count_ones_refines q.active (Refine.repNatList_mono e23 hPactR)
    (narrow_to_aggr_obs evCoO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m31; subst hCoVal
  obtain ⟨hLldVal, hm32⟩ := nLength_spec .field evLldO (Refine.repNatList_mono e23 hPldsR)
  subst m32 hLldVal
  have hCoLe : countOnes q.active ≤ q.active.toL.length := by
    rw [← natListLen_toL']; exact countOnes_le q.active hBits1
  have hCoEqLds : countOnes q.active = natListLen q.logDegrees := by
    rw [natListLen_toL']
    exact Refine.natCast_inj (canon_of_lt (by omega)) (lt_trans wfPlds.1 hpB) (Value.field.inj hCoEq)
  obtain ⟨x33, hPcapR⟩ := opt_commit_cap_rep (Refine.repOptCommit_mono e23 hComR)
    (narrow_to_aggr_obs evPcapO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have e33 := e23.trans x33
  have hPm : ((S.prepCommit = .noCommit ∧ q.preprocessedOpened = .noPreprocessed) ∨
      (∃ c rd, S.prepCommit = .someCommit c ∧ q.preprocessedOpened = .somePreprocessed rd)) ∧
      m34 = m33 := by
    cases segPm with
    | NoCommit hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | someCommit _ =>
        rw [hSc] at hComR; simp only [Refine.RepOptCommit] at hComR
        obtain ⟨_, hv', -⟩ := hComR; rw [hv'] at hc; simp at hc
      | noCommit =>
        cases hPp : q.preprocessedOpened with
        | somePreprocessed _ =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          obtain ⟨_, hv', -⟩ := hPpoR; rw [hv'] at hpo; simp at hpo
        | noPreprocessed => exact ⟨.inl ⟨rfl, rfl⟩, hh⟩
    | SomeCommit _ _ _ hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | noCommit =>
        rw [hSc] at hComR; simp only [Refine.RepOptCommit] at hComR; rw [hComR] at hc; simp at hc
      | someCommit c =>
        cases hPp : q.preprocessedOpened with
        | noPreprocessed =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR; rw [hPpoR] at hpo; simp at hpo
        | somePreprocessed rd => exact ⟨.inr ⟨c, rd, rfl, rfl⟩, hh⟩
  obtain ⟨hPrepMatch, hm34⟩ := hPm
  subst m34
  -- 6. Shard Fiat-Shamir under G, claims_acc, ood_loop, pinning
  have hShardInpOk : Refine.Transcript.ShardInputOk inp shard q.commitments.stage2 q.intermediateAccs := by
    unfold Refine.Transcript.ShardInputOk
    rw [CompressWrapSpec.byteListLen_append, nByteListLen_accsOnto, byteListLen]
    have hcap := Refine.Transcript.len_snocCap_le (snocU64 inp (u64BytesOfU32 shard)) q.commitments.stage2
    have hu64 : byteListLen (snocU64 inp (u64BytesOfU32 shard)) = byteListLen inp + 8 := by
      simp [snocU64, CompressWrapSpec.byteListLen_append, byteListLen]
    omega
  obtain ⟨_, hEvSfs, hSubSfs⟩ := transfer_aggrG_ex (ob := evSfs)
  obtain ⟨x35, hSfsOk, hPzi32, ⟨vA, vZ, vI, hSfsR, hAlphaR, hZetaR, hPziR⟩, hSfsLog⟩ :=
    RefineG.Transcript.shard_fiat_shamir_refinesGF (G := G) (fuel := fuel)
      (RepBytes.mono e33 hInp) hShard
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hS2cR))
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hQcR))
      (repExtList_iff_rep.2 (Refine.repExtList_mono e33 hPaccR))
      hShardInpOk (hsamp.mono fun c hc => by simp [hcl, hSubSfs hc]) hEvSfs
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSfsR
  obtain ⟨hvA, hvZ, hvI⟩ := hSfsR
  subst vA; subst vZ; subst vI
  have e35 := e33.trans x35
  obtain ⟨x36, hZ0Eq⟩ := ext_is_zero_refines hZetaR
    (narrow_to_aggr_obs evZeta0O (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hZetaNz : extIsZero (shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta = 0 := by
    rcases WireBridge.extIsZero_zero_or_one _ with e | e
    · exact e
    · rw [e] at hZ0Eq; rw [hZ0Eq] at hZeta0; simp [natV] at hZeta0
  have e36 := e35.trans x36
  obtain ⟨hLv, hLchOk⟩ := repExt_iff_rep.2 hLch
  obtain ⟨hFv, hFchOk⟩ := repExt_iff_rep.2 hFch
  subst lv; subst fv
  have hZeroV : Value.tuple [Value.field 0, Value.field 0, Value.field 0] = extV extZero := by
    simp [extV, extZero, natV]
  rw [hZeroV] at evClAccO
  obtain ⟨hm37, hClAccOk, hVacc0, hAcc0Ok⟩ := claims_acc_refines hd.claims extOk_zero hLchOk hFchOk
    (Refine.repU64ListList_mono e36 hHclR)
    (narrow_to_aggr_obs evClAccO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  subst m37; subst vAcc0
  have hOodAc := oodKeyOk_select S.circuits S.prepIndices q.active hOod hAcOk hApOk
  have hShort : RoundShort q.stage1Opened ∧ RoundShort q.stage2Opened ∧
      RoundShort q.quotientOpened ∧ PrepShort q.preprocessedOpened :=
    ⟨roundShort_of_wf wfPs1, roundShort_of_wf wfPs2, roundShort_of_wf wfPq, prepShort_of_wf wfPpo⟩
  obtain ⟨x38, hOodOk, -⟩ := ood_loop_refines
    (Refine.repSysCircuitList_mono (x33.trans (x35.trans x36)) hAcR23)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans x36)) hApR23)
    (Refine.repNatList_mono e36 hPldsR) (Refine.repExtList_mono e36 hPaccR)
    (Refine.repOpenedRound_mono e36 hPs1R) (Refine.repOpenedRound_mono e36 hPs2R)
    (Refine.repPrepOpt_mono e36 hPpoR) (Refine.repOpenedRound_mono e36 hPqR)
    ⟨rfl, hAcc0Ok⟩ ⟨rfl, hLchOk⟩ ⟨rfl, hFchOk⟩
    (repExt_iff_rep.1 (Refine.StarkVerifier.repExt_mono x36 hAlphaR))
    (repExt_iff_rep.1 (Refine.StarkVerifier.repExt_mono x36 hZetaR))
    hOodAc hShort
    (narrow_to_aggr_obs evOodO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))).erase
  have e38 := e36.trans x38
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hSok.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOodOk
  have hLdsU8 : RepU8List m38 q.logDegrees lP := ⟨Refine.repNatList_mono e38 hPldsR, wfPlds.2⟩
  have hPinSeg : ∃ (mp fp : ExtGlListList),
      Heap.Extends m38 m39 ∧
      Refine.RepExtListList m39 mp xMp ∧
      Refine.RepExtListList m39 fp xFp ∧
      (S.params.pinning = 1 → pinningPointOk z0 q.logDegrees S.params.logBlowup = 1 ∧
        (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).ok = 1 ∧
        mp = (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).mains ∧
        fp = (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).fixeds) ∧
      (S.params.pinning = 1 →
        Refine.ProofDes.ExtListListWf countBound mp ∧ Refine.ProofDes.ExtListListWf countBound fp ∧
        (∀ row ∈ mp.toL, extGlListLen row < 2 ^ 17) ∧
        (∀ row ∈ fp.toL, extGlListLen row < 2 ^ 17)) := by
    cases segPin with
    | n0 ma mb hp0 hres hma hmb hh _ =>
      have hp0' : S.params.pinning = 0 :=
        Refine.natCast_inj cpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp0)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      subst hh hmb hma
      refine ⟨.nil, .nil, (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), ?_, ?_,
        fun h1 => by omega, fun h1 => by omega⟩
      · rw [nName_extL]
        exact Refine.repExtListList_mono (Heap.Extends.snoc _ _) (Refine.Pcs.extListList_store_nil m38)
      · rw [nName_extL]; exact Refine.Pcs.extListList_store_nil _
    | n1 _ mA _ _ _ _ _ hp1 ePpt hPpt1 eSp _ _ =>
      have hp1' : S.params.pinning = 1 :=
        Refine.natCast_inj cpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp1)
      obtain ⟨ePptO, rfl⟩ := ndrop_plain_log ePpt
      obtain ⟨eSpO, rfl⟩ := ndrop_plain_log eSp
      obtain ⟨xA, -, hPptOk⟩ := pinning_point_ok_refines (Refine.repExt_mono e38 hZ0) hLdsU8
        hSok.1 (narrow_to_aggr_obs ePptO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
      obtain ⟨xB, hSpOk, mv, fv, hSpR, hMpR, hFpR⟩ := split_pins_refines _
        (Refine.repSysCircuitList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hAcR23)
        (Refine.repOptIdxList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hApR23)
        (Refine.repExtListList_mono (e38.trans xA) hPins)
        (narrow_to_aggr_obs eSpO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSpR
      obtain ⟨rfl, rfl⟩ := hSpR
      obtain ⟨hMw, hFw, hM17, hF17⟩ := splitPins_wf_and_bounds _ _ _ wfPins (hPinsSmall hp1') hSpOk
      exact ⟨_, _, xA.trans xB, hMpR, hFpR, fun _ => ⟨hPptOk, hSpOk, rfl, rfl⟩,
        fun _ => ⟨hMw, hFw, hM17, hF17⟩⟩
  obtain ⟨mp, fp, x39, hMpR, hFpR, hPinEq, hPinWf⟩ := hPinSeg
  have e39 := e38.trans x39
  -- 7. Invoke `pcs_fri_verify_narrow_refinesGF`
  have hNumCirc : q.intermediateAccs.toL.length = natListLen q.logDegrees := by
    rw [← hCoEqLds, ← selectActiveCircuits_len S.circuits q.active hBits1 hAcOk, hAcLenEq',
      extGlListLen_toL', extsL_toL]
  have hNumCirc28 : q.intermediateAccs.toL.length < 2 ^ 28 := by omega
  have hS1Pin : Refine.ProofDes.OpenedRoundWf countBound (pinStage1 S.params.pinning q.stage1Opened mp) ∧
      RoundBounded (2 ^ 16) 3 (2 ^ 17) (pinStage1 S.params.pinning q.stage1Opened mp) := by
    unfold pinStage1
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      obtain ⟨hMw, -, hM17, -⟩ := hPinWf hp1
      exact appendPinRows_wf_and_bounds q.stage1Opened mp (2 ^ 16) wfPs1
        (nRoundBounded_mono (by omega) (le_refl _) (le_refl _) hB1) hMw hM17
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPs1, nRoundBounded_mono (by omega) (by omega) (by omega) hB1⟩
  have hPoPin : Refine.ProofDes.PrepWf countBound (pinPrep S.params.pinning q.preprocessedOpened fp) ∧
      ∀ rd, pinPrep S.params.pinning q.preprocessedOpened fp = .somePreprocessed rd →
        RoundBounded (2 ^ 16) 3 (2 ^ 17) rd := by
    unfold pinPrep
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      cases hPpo : q.preprocessedOpened with
      | noPreprocessed => exact ⟨trivial, fun _ hc => by cases hc⟩
      | somePreprocessed rd0 =>
        rw [hPpo] at wfPpo
        obtain ⟨-, hFw, -, hF17⟩ := hPinWf hp1
        obtain ⟨hwf', hb'⟩ := appendPinRows_wf_and_bounds rd0 fp (2 ^ 16) wfPpo
          (nRoundBounded_mono (by omega) (le_refl _) (le_refl _) (hBp rd0 hPpo)) hFw hF17
        exact ⟨hwf', fun _ hc => by cases hc; exact hb'⟩
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPpo, fun rd hrd => nRoundBounded_mono (by omega) (by omega) (by omega) (hBp rd hrd)⟩
  have hPcsWf : PcsWf (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
      (pinPrep S.params.pinning q.preprocessedOpened fp) q.openingProof q.logDegrees :=
    ⟨hS1Pin.1, wfPs2, wfPq, hPoPin.1, wfPfri, wfPlds⟩
  have hObsLt : byteListLen (byteListAppend
      (shardFiatShamirGF G fuel inp shard q.commitments.stage2 q.commitments.quotient
        q.intermediateAccs).postZetaInput
      (pcsObs (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
        (pinPrep S.params.pinning q.preprocessedOpened fp))) < 2 ^ 60 := by
    rw [CompressWrapSpec.byteListLen_append, hPzi32]
    unfold pcsObs
    have hLpo : byteListLen (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil) ≤
        24 * (2 ^ 16) * 3 * (2 ^ 17) := by
      cases hEq : pinPrep S.params.pinning q.preprocessedOpened fp with
      | noPreprocessed => simp [prepOnto]
      | somePreprocessed rd =>
        have h := nByteListLen_roundOnto_le rd .nil (hPoPin.2 rd hEq)
        simp only [prepOnto, byteListLen, Nat.add_zero] at h ⊢
        exact h
    have hLq := nByteListLen_roundOnto_le q.quotientOpened
      (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)
      (nRoundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hBq)
    have hLs2 := nByteListLen_roundOnto_le q.stage2Opened
      (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil))
      (nRoundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hB2)
    have hLs1 := nByteListLen_roundOnto_le (pinStage1 S.params.pinning q.stage1Opened mp)
      (roundOnto q.stage2Opened
        (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)))
      hS1Pin.2
    omega
  obtain ⟨hZv, hZ0Ok⟩ := repExt_iff_rep.2 hZ0
  subst zv
  have hZetaR39 : Refine.RepExt m39 (shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta xZeta :=
    repExt_iff_rep.1 (Refine.StarkVerifier.repExt_mono (x36.trans (x38.trans x39)) hZetaR)
  obtain ⟨hXzeta, hZetaOk⟩ := hZetaR39
  subst xZeta
  have hNcV : (Value.field (q.intermediateAccs.toL.length : F) : SourceValue F) =
      natV q.intermediateAccs.toL.length := rfl
  rw [hNcV] at evPcs
  have hFri39 : Refine.RepFriProof m39 q.openingProof
      (.construct "ProofDeserialize::FriProof" "Mk" [xFc, xCpw, xFio, xFcpo, xFfp, xQpw]) := by
    rw [← hfPeq]; exact Refine.repFriProof_mono e39 hPfriR
  obtain ⟨x40, hPin01, hPinsFit, hPcsOkFn⟩ := pcs_fri_verify_narrow_refinesGF
    (RepBytes.mono (x36.trans (x38.trans x39)) hPziR)
    (Refine.repOpenedRound_mono e39 hPs1R)
    (Refine.repOpenedRound_mono e39 hPs2R)
    (Refine.repOpenedRound_mono e39 hPqR)
    (Refine.repPrepOpt_mono e39 hPpoR)
    hFri39
    (Refine.repMerkleCap_mono e39 hS1cR)
    (Refine.repMerkleCap_mono e39 hS2cR)
    (Refine.repMerkleCap_mono e39 hQcR)
    (Refine.repMerkleCap_mono (x35.trans (x36.trans (x38.trans x39))) hPcapR)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans (x38.trans x39)))) hApR23)
    ⟨Refine.repNatList_mono e39 hPldsR, wfPlds.2⟩
    hZetaOk hZ0Ok hMpR hFpR hNumCirc hNumCirc28
    (by have := hSok.1; omega) hLfLe8 cmla cnq (by have := hKf.cp_le; omega)
    (by have := hKf.qp_le; omega) cpin hPcsWf hObsLt
    (hb.mono fun c hc => by simp [hcl, hc]) (hsamp.mono fun c hc => by simp [hcl, hc])
    evPcs
  obtain ⟨hCanonOk, hPcsOk, hPcsLog⟩ := hPcsOkFn hPcs1
  -- 8. last_acc, mirror assembly, and log inclusion
  have e40 := e39.trans x40
  obtain ⟨hm41, -, hLastR⟩ := last_acc_refines q.intermediateAccs
    (repExtList_iff_rep.2 (Refine.repExtList_mono e40 hPaccR))
    (narrow_to_aggr_obs evLastO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hPoEq : pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
      (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened =
      { ok := 1
        stage1 := pinStage1 S.params.pinning q.stage1Opened mp
        prepOpt := pinPrep S.params.pinning q.preprocessedOpened fp } := by
    rcases hPin01 with hp0 | hp1
    · exact pinnedOpenings_unpinned (by omega) z0 q.logDegrees S.params.logBlowup _ _ pins
        q.stage1Opened q.preprocessedOpened mp fp
    · obtain ⟨hPpt, hSp, rfl, rfl⟩ := hPinEq hp1
      rw [hp1]
      exact pinnedOpenings_pinned hPpt hSp (hPinsFit hp1)
  have hShardEq : verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins =
      { ok := 1, lastAcc := lastAcc q.intermediateAccs } := by
    unfold verifyShardWithFloorGF
    have hMlaNe0 : S.params.maxLogArity ≠ 0 := by omega
    have hMlaLe3' : ¬ (S.params.maxLogArity > 3) := by omega
    have hLbGe1 : ¬ (S.params.logBlowup < 1) := by have := hKf.lb_pos; omega
    have hNqGe1 : ¬ (S.params.numQueries < 1) := by have := hKf.nq_pos; omega
    have hCpLe32 : ¬ (S.params.commitPowBits > 32) := by have := hKf.cp_le; omega
    have hQpLe32 : ¬ (S.params.queryPowBits > 32) := by have := hKf.qp_le; omega
    simp only [hChEq, hMlaLe3', hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
      hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
      hLdOk, hCoEqLds, hSfsOk, hZetaNz, hClAccOk, hOodOk, hPoEq, hPcsOk,
      bne_self_eq_false, Nat.one_ne_zero, Bool.false_eq_true, Bool.or_self, ↓reduceIte, beq_iff_eq]
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2, hMlaNe0]
  refine ⟨extAll, hPresetOk', hCanonOk, by rw [hShardEq],
    by rw [hShardEq, hm41]; exact repExt_iff_rep.1 hLastR, fun hle e he => ?_⟩
  have hok1 : (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 := by
    rw [hShardEq]
  rcases (verifyShardWithFloorGWithLog_snd_of_le hle hok1).2 e he with h | h
  · rw [hlogAll]; simp [hSfsLog e h]
  · rw [hlogAll]; rw [hPoEq] at h; simp [hPcsLog hle e h]

/-- **Oracle-parametric refinement of `StarkVerifier::verify_shard` in `NarrowRec.W`**
(projection of `verify_shard_narrow_refinesGF_outerHop`). -/
theorem verify_shard_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : Refine.ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log) := by
  obtain ⟨hex, -, -, hok, hrep, hlg⟩ := verify_shard_narrow_refinesGF_outerHop hS hSok hOod hS2w
    hHd wfHd hShard hQ wfQ hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp
  exact ⟨hex, hok, hrep, hlg⟩

/-- **Oracle-parametric refinement of `StarkVerifier::verify_shards` in `NarrowRec.W`**. -/
theorem verify_shards_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl}
    {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ctx : ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hInpLen : byteListLen inp < 2 ^ 58)
    (hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : Refine.StarkVerifier.RepExt h acc av)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (H ≠ .nil → outerHopPresetOk S.params = true) ∧
      outerHopCanonicalScheduleOk S.params P = true ∧
      (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      Refine.StarkVerifier.RepExt h'
        (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H P N shard inp lch fch z0 acc).2, e ∈ log) := by
  induction hn : cs.length using Nat.strong_induction_on generalizing
    S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs log with
  | _ n ih =>
    have eH : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::ShardHeader>» =
        Refine.headerNodeEnum := by decide +kernel
    have eP : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::Proof>» =
        Refine.proofNodeEnum := by decide +kernel
    rcases NarrowRec.Obs.«StarkVerifier::verify_shards».obsG rfl ob with
      ⟨ldH, ldP, hr, hh, -, rfl⟩ |
      ⟨xh, xhr, xp, xpr, m1, csNP, _, xpins, xprest, vR, m2, csVS, lgVS, csRec, lgRec, vS, vA, m3,
        csAdd, _, ldH, ldP, eNP, eVS, hAdd, eAdd, eRec, hcalls, hlog⟩
    · rw [eH] at ldH; rw [eP] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, fun hne => absurd rfl hne, rfl,
        by simp [verifyShardsWithFloorGF], by simpa [verifyShardsWithFloorGF] using hacc,
        fun _ _ he => by simp [verifyShardsWithFloorGWithLog] at he⟩
    · rw [eH] at ldH; rw [eP] at ldP
      obtain ⟨hd, hds, eH', hhd, hHr⟩ := repList_cons ctx.headers ldH
      obtain ⟨q, qs, eP', hq, hPr⟩ := repList_cons ctx.proofs ldP
      obtain ⟨Hr, rfl, eHr⟩ := headers_toL_cons eH'
      obtain ⟨Pr, rfl, ePr⟩ := proofs_toL_cons eP'
      obtain ⟨eNPO, rfl⟩ := ndrop_plain_log eNP
      obtain ⟨eAddO, rfl⟩ := ndrop_plain_log eAdd
      have hlen : csRec.length < n := by
        rw [← hn, hcalls]; simp only [List.length_cons, List.length_append]; omega
      obtain ⟨x1, pv1, rv1, hpr, hpins, hrest⟩ := next_pins_refines ctx.pinned
        (narrow_to_aggr_obs eNPO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      have hlenH : (headersL (.cons hd Hr)).length = hds.length + 1 := by
        simp [headersL, headersL_toL, eHr]
      have hShardLt : shard < 2 ^ 32 := by omega
      obtain ⟨x2, hPreOk, hCanonOk, hok, hlast, hLogVS⟩ := verify_shard_narrow_refinesGF_outerHop
        (Refine.repSys_mono x1 ctx.sys) ctx.sysOk hOod hS2w
        (Refine.repShardHeader_mono x1 hhd) (ctx.headersWf hd (by simp [headersL])) hShardLt
        (Refine.repProof_mono x1 hq) (ctx.proofsWf q (by simp [proofsL]))
        (RepBytes.mono x1 ctx.input) hInpLen
        (Refine.StarkVerifier.repExt_mono x1 ctx.lch)
        (Refine.StarkVerifier.repExt_mono x1 ctx.fch)
        (Refine.StarkVerifier.repExt_mono x1 ctx.z0)
        (repExtListList_iff_rep.1 hpins) (nextPins_wf ctx.pinnedWf)
        (fun hp1 => nNextPins_small (hPinsAll hp1))
        eVS (hb.mono fun c hc => by simp [hcalls, hc])
        (hsamp.mono fun c hc => by simp [hcalls, hc])
      have hS := natV_add_one hAdd
      subst hS
      obtain ⟨x3, hsum⟩ := eg3Add_leaf (Refine.StarkVerifier.repExt_mono (x1.trans x2) hacc) hlast
        (narrow_to_aggr_obs eAddO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
      have x123 := x1.trans (x2.trans x3)
      have ctx' : ShardsCtx S Hr Pr (restPins N) inp lch fch z0 m3 sv xhr xpr xprest iv lv fv zv :=
        { sys := Refine.repSys_mono x123 ctx.sys
          sysOk := ctx.sysOk
          headers := by
            show Aiur.Library.List.RepList Refine.headerNodeEnum Refine.RepShardHeader _ Hr.toL _
            rw [eHr]; exact repList_heapMono₂ _ Refine.repShardHeader_mono x123 hHr
          headersWf := fun hd' hm => ctx.headersWf hd' (by simp [headersL]; exact .inr hm)
          proofs := by
            show Aiur.Library.List.RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
            rw [ePr]; exact repList_heapMono₂ _ Refine.repProof_mono x123 hPr
          proofsWf := fun q' hm => ctx.proofsWf q' (by simp [proofsL]; exact .inr hm)
          pinned := Refine.StarkVerifier.repRound_mono (x2.trans x3) hrest
          pinnedWf := restPins_wf ctx.pinnedWf
          input := RepBytes.mono x123 ctx.input
          lch := Refine.StarkVerifier.repExt_mono x123 ctx.lch
          fch := Refine.StarkVerifier.repExt_mono x123 ctx.fch
          z0 := Refine.StarkVerifier.repExt_mono x123 ctx.z0 }
      have hsh' : shard + 1 + (headersL Hr).length < 2 ^ 32 := by
        rw [hlenH] at hsh; rw [headersL_toL, eHr]; omega
      obtain ⟨x4, -, hCanonRest, hok', hlast', hLogRec⟩ := ih csRec.length hlen ctx' hOod hS2w
        hInpLen (fun hp1 => nRestPins_small (hPinsAll hp1)) hsh' hsum eRec
        (hb.mono fun c hc => by simp [hcalls, hc])
        (hsamp.mono fun c hc => by simp [hcalls, hc]) rfl
      refine ⟨x123.trans x4, fun _ => hPreOk,
        by simp [outerHopCanonicalScheduleOk, hCanonOk, hCanonRest],
        by simp only [verifyShardsWithFloorGF, hok]; simpa using hok',
        by simp only [verifyShardsWithFloorGF, hok]; simpa using hlast', fun hle e he => ?_⟩
      have hokG : (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 (nextPins N)).ok = 1 :=
        (verifyShardWithFloorGWithLog_snd_of_le hle hok).1
      have hokFst : (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 (nextPins N)).1 =
          verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 (nextPins N) :=
        ((verifyShardWithFloorGWithLog_tracks 1 S hd shard q inp lch fch z0 (nextPins N)).val_eq G).trans
          (verifyShardWithFloorGF_eq_pureG_of_le hle (by rw [hok]; exact Nat.one_ne_zero))
      unfold verifyShardsWithFloorGWithLog at he
      simp only [mem_logBind_snd, hokFst, hok, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at he
      rcases he with he | he
      · rw [hlog]; simp [hLogVS hle e he]
      · rw [hlog]; simp [hLogRec hle e he]

private theorem batch_challenges_narrow_segGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv capv xPar xTl xC xCom xIdx hv mv pv bv nv xZ xL xF xIn : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.StarkVerifier.RepSys h S sv) (hSok : SysOk S)
    (hTl : RepU64List h S.transcriptLimbs xTl)
    (hC : RepSysCircuits h S.circuits xC) (hIdx : RepOptIdxs h S.prepIndices xIdx)
    (hcap : RepDigestList h (optCommitCap S.prepCommit) capv)
    (hH : RepHeaders h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, Refine.StarkVerifier.HeaderOk hd)
    (hM : RepMessages h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hN : Refine.StarkVerifier.RepRound h N nv) (wfN : Refine.ProofDes.PinnedWf countBound S.params.pinning N)
    (seg : NarrowRec.Obs.«StarkVerifier::verify_batch».SegG_pgmiovbd v6IsOracle (V6OracleRel G)
      capv xPar xTl xC xCom xIdx hv mv pv nv sv bv h (.tuple [xZ, xL, xF, xIn]) h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ (batchChallengesGF G fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesGF G fuel S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      Refine.StarkVerifier.RepExt h' (batchChallengesGF G fuel S H M N).z0 xZ ∧
      Refine.StarkVerifier.RepExt h' (batchChallengesGF G fuel S H M N).lch xL ∧
      Refine.StarkVerifier.RepExt h' (batchChallengesGF G fuel S H M N).fch xF ∧
      RepBytes h' (batchChallengesGF G fuel S H M N).input xIn ∧
      (fuel ≤ 64 → ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) := by
  have hpinC := nSysPinningCanon hSok
  have hHn32 : (headersL H).length < 2 ^ 32 := by omega
  cases seg with
  | n0 m1 cs1 _ m2 cs2 lgFs l f i ePin ldN eFs hr hh hcalls hlog =>
    obtain ⟨ePinO, rfl⟩ := ndrop_plain_log ePin
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS
      (narrow_to_aggr_obs ePinO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    have hp0 : S.params.pinning = 0 :=
      Refine.natCast_inj hpinC (by simp [Canon, Refine.p])
        (by simpa using (Value.field.inj hpin).symm)
    have eR : NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» =
        Refine.StarkVerifier.roundNodeEnum := by decide +kernel
    rw [eR] at ldN
    have hN0 := round_eq_nil (repList_nil hN ldN)
    subst hN0 hh
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    obtain ⟨_, hEvFs, hSubFs⟩ := transfer_aggrG_ex (ob := eFs)
    obtain ⟨x, hok, hlen56, ⟨l', f', i', hr', hl, hf, hi⟩, hLogFs⟩ :=
      RefineG.Transcript.batch_fiat_shamir_refinesGF (G := G) (fuel := fuel)
        hTl hcap hH hM hHok hHn32 hMok hBinp
        (hsamp.mono fun c hc => by simp [hcalls, hSubFs hc]) hEvFs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesGF G fuel S H M .nil =
        let bfs := batchFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallengesGF, hp0]
    refine ⟨x, by rw [hbc]; exact hok, by rw [hbc]; exact hlen56, fun h1 => by omega,
      by rw [hbc]; exact ⟨extV_extZero.symm, extOk_zero⟩,
      by rw [hbc]; exact hl, by rw [hbc]; exact hf, by rw [hbc]; exact hi, fun hle e he => ?_⟩
    simp only [batchChallengesGWithLog, hp0] at he
    rw [hlog]; exact hLogFs e he
  | n1 m1 cs1 _ v m2 cs2 _ cs3 lgFs ePin ePins hv1 eFs hcalls hlog =>
    obtain ⟨ePinO, rfl⟩ := ndrop_plain_log ePin
    obtain ⟨ePinsO, rfl⟩ := ndrop_plain_log ePins
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS
      (narrow_to_aggr_obs ePinO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : Refine.ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩
      · omega
      · exact w
    obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.pins_ok_refines len3_leaf H hC hIdx hH hN wfN'
      hSok.widths (narrow_to_aggr_obs ePinsO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hPinInp := (pinsInputOk_of_pinsOk hSok hHlen hpo).1
    obtain ⟨_, hEvFs, hSubFs⟩ := transfer_aggrG_ex (ob := eFs)
    obtain ⟨x, hok, hlen56, ⟨z', l', f', i', hr', hz, hl, hf, hi⟩, hLogFs⟩ :=
      RefineG.Transcript.pinned_fiat_shamir_refinesGF (G := G) (fuel := fuel)
        hTl hcap hH hM hN hHok hHn32 hMok hBinp hPinInp
        (hb.mono fun c hc => by simp [hcalls, hSubFs hc])
        (hsamp.mono fun c hc => by simp [hcalls, hSubFs hc]) hEvFs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesGF G fuel S H M N =
        pinnedFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallengesGF, hp1, hpo]
    refine ⟨x, by rw [hbc]; exact hok, by rw [hbc]; exact hlen56, fun _ => hpo,
      by rw [hbc]; exact hz, by rw [hbc]; exact hl, by rw [hbc]; exact hf, by rw [hbc]; exact hi,
      fun hle e he => ?_⟩
    simp only [batchChallengesGWithLog, hp1, hpo, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at he
    rw [hlog]; exact hLogFs e he

private theorem verify_batch_narrow_claims_refinesG {G : ByteOracleFn}
    {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hBr : Refine.RepBatch h B bv)
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log) :
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims B.headers) r := by
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, -, -, -⟩ := id hB
  rcases NarrowRec.Obs.«StarkVerifier::verify_batch».obsG rfl ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, _, vLen, m1, csLen, _, vBnd, m3, csBnd, _, vBud, m4,
      csBud, _, vLP, vLH, m5, csLP, _, m6, csLH, _, vPr, m7, csPr, _, xPar, xTl, xC, xCom, xIdx,
      vFM, mFM, csFM, _, vW, m8, csW, _, vUr, mUr, csUr, _, vCap, m9, csCap, _, m10, csSeg,
      lgSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, _, vTot, m12, csSh, lgSh, vZ, m13, csZ, _,
      csCl, _,
      hbat, eLen, eCnt, _, eBnd, _, eBud, _, eLP, eLH, _, ePr, _, _, eFM, _, eW, _, eUr, _, eCap,
      seg, eAcc, eSh, eZ, _, eCl, _, _⟩
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  obtain ⟨eClO, rfl⟩ := ndrop_plain_log eCl
  have xSeg : Heap.Extends m9 m10 := by
    cases seg with
    | n0 _ _ _ _ _ _ _ _ _ ePin _ eFs _ hh _ _ =>
      subst hh; exact (obsFnG_v6_heap_extends ePin).trans (obsFnG_v6_heap_extends eFs)
    | n1 _ _ _ _ _ _ _ _ _ ePin ePins _ eFs _ _ =>
      exact ((obsFnG_v6_heap_extends ePin).trans (obsFnG_v6_heap_extends ePins)).trans
        (obsFnG_v6_heap_extends eFs)
  have ext13 : Heap.Extends h m13 :=
    (((((((((((((obsFnG_v6_heap_extends eLen).trans (obsFnG_v6_heap_extends eCnt)).trans
      (obsFnG_v6_heap_extends eBnd)).trans (obsFnG_v6_heap_extends eBud)).trans
      (obsFnG_v6_heap_extends eLP)).trans (obsFnG_v6_heap_extends eLH)).trans
      (obsFnG_v6_heap_extends ePr)).trans (obsFnG_v6_heap_extends eFM)).trans
      (obsFnG_v6_heap_extends eW)).trans (obsFnG_v6_heap_extends eUr)).trans
      (obsFnG_v6_heap_extends eCap)).trans xSeg).trans (obsFnG_v6_heap_extends eAcc)).trans
      (obsFnG_v6_heap_extends eSh) |>.trans (obsFnG_v6_heap_extends eZ)
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers (repHeaders_mono ext13 hH)
    (narrow_to_aggr_obs eClO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  exact ⟨ext13.trans x14, hcl⟩

/-- **Oracle-parametric outer-hop refinement of `StarkVerifier::verify_batch` in `NarrowRec.W`**. -/
theorem verify_batch_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat} {S : SysKey} {B : BatchProof}
    {sv bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : Refine.ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ OuterHopBatchOk S B ∧
      (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 S B).claims r ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log) := by
  have hS := repSys_of_rep hSr
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, hM, hP, hN⟩ := id hB
  have hHP : Refine.RepShardHeaderList h B.headers xH0 ∧ Refine.RepProofList h B.proofs xP0 := by
    obtain ⟨a, b, c, d, hv', ha, -, hc, -⟩ := hBr
    rw [hbv] at hv'
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv'
    obtain ⟨rfl, -, rfl, -⟩ := hv'
    exact ⟨ha, hc⟩
  obtain ⟨xPar0, xTl0, xC0, xCom0, xIdx0, hsv, hPar, hTl, hC, hCom, hIdx⟩ := id hS
  obtain ⟨wfH, wfM, wfP, wfN⟩ := hBok
  rcases NarrowRec.Obs.«StarkVerifier::verify_batch».obsG rfl ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, _, vLen, m1, csLen, _, vBnd, m3, csBnd, _, vBud, m4,
      csBud, _, vLP, vLH, m5, csLP, _, m6, csLH, _, vPr, m7, csPr, _, xPar, xTl, xC, xCom, xIdx,
      vFM, mFM, csFM, _, vW, m8, csW, _, vUr, mUr, csUr, _, vCap, m9, csCap, _, m10, csSeg,
      lgSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, _, vTot, m12, csSh, lgSh, vZ, m13, csZ, _,
      csCl, _,
      hbat, eLen, eCnt, hCnt, eBnd, hBnd, eBud, hBud, eLP, eLH, hLeq, ePr, hPr, hsys, eFM, hFM,
      eW, hW, eUr, hUr, eCap, seg, eAcc, eSh, eZ, hZ, eCl, hcalls, hlog⟩
  have sub : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → Refine.FieldArgsBounded l Refine.callBound :=
    fun hl => hb.mono hl
  have subS : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → RefineG.Transcript.SampleBoundG G fuel l :=
    fun hl => hsamp.mono hl
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  rw [hsv] at hsys
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
  obtain ⟨eLenO, rfl⟩ := ndrop_sym_log eLen
  obtain ⟨eCntO, rfl⟩ := ndrop_plain_log eCnt
  obtain ⟨eBndO, rfl⟩ := ndrop_plain_log eBnd
  obtain ⟨eBudO, rfl⟩ := ndrop_plain_log eBud
  obtain ⟨eLPO, rfl⟩ := ndrop_sym_log eLP
  obtain ⟨eLHO, rfl⟩ := ndrop_sym_log eLH
  obtain ⟨ePrO, rfl⟩ := ndrop_plain_log ePr
  obtain ⟨eFMO, rfl⟩ := ndrop_plain_log eFM
  obtain ⟨eWO, rfl⟩ := ndrop_plain_log eW
  obtain ⟨eUrO, rfl⟩ := ndrop_plain_log eUr
  obtain ⟨eCapO, rfl⟩ := ndrop_plain_log eCap
  obtain ⟨eAccO, rfl⟩ := ndrop_plain_log eAcc
  obtain ⟨eZO, rfl⟩ := ndrop_plain_log eZ
  obtain ⟨eClO, rfl⟩ := ndrop_plain_log eCl
  -- 1. shard count
  obtain ⟨csLenA, eLenA⟩ := narrow_to_aggr_sym (name := "Lists::length")
    (targs := [.named "ProofDeserialize::ShardHeader" []])
    (s2 := MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::ShardHeader>»)
    (o := eLenO)
  obtain ⟨hm1, hvLen⟩ := lenHeaders_leaf Refine.StarkVerifier.RepHeader hH eLenA
  clear eLenO eLenA
  subst hvLen; rw [hm1] at eCntO hcalls
  have hnB : (headersL B.headers).length < countBound := wfH.1
  have hp : Refine.p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnp : (headersL B.headers).length < Refine.p := by omega
  obtain ⟨x2, hcnt⟩ := shardCountLeaf
    (narrow_to_aggr_obs eCntO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (sub fun c hc => by simp [hcalls, narrow_to_aggr_obs_subset _ _ hc])
  have hcnt1 := hcnt hCnt
  rw [Refine.StarkVerifier.val_natCast hnp] at hcnt1
  have hHlenPos : 0 < (headersL B.headers).length := by
    unfold shardCountOk at hcnt1; split at hcnt1
    · simp at hcnt1
    · rename_i hne; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hne; omega
  have hHlenLe : (headersL B.headers).length ≤ 65536 := by
    unfold shardCountOk at hcnt1; split at hcnt1
    · simp at hcnt1
    · rename_i hne; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hne; omega
  -- 2. key & header bounds, preset-specific row budget
  obtain ⟨x3, hbnd⟩ := batchBoundsLeaf_of_lookupCounts (Refine.StarkVerifier.repSys_mono x2 hS) hSok
    hSok.lookupCounts (repHeaders_mono x2 hH)
    (narrow_to_aggr_obs eBndO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hbnd1 := hbnd hBnd
  have x23 := x2.trans x3
  have hclLt : ∀ hd ∈ headersL B.headers, ∀ c ∈ hd.claims.toL, c.toL.length < Refine.p := by
    intro hd hm c hc; have hlt := ((wfH.2 hd hm).2.2.2.1.2 c hc).1; rw [hp, hcb] at *; omega
  obtain ⟨-, xBud, hohBud, hbud1⟩ := assert_row_budget_narrow_refines
    (Refine.StarkVerifier.repSys_mono x23 hS) hSok (repHeaders_mono x23 hH) wfH.1 hclLt hbnd1 eBudO
  have x24 := x23.trans xBud
  obtain ⟨hlk, hcpulls, hrows⟩ : ¬ (lookupsCountOk S.circuits == 0) = true ∧
      ¬ (circuitCallPullsOk S.circuits == 0) = true ∧
      batchRowsOk (circuitRowWeights S.circuits) B.headers 0 = 1 := by
    unfold batchBoundsOk at hbnd1
    split at hbnd1; · simp at hbnd1
    · split at hbnd1; · simp at hbnd1
      · exact ⟨by assumption, by assumption, hbnd1⟩
  -- 3. one proof per header
  obtain ⟨csLPA, eLPA⟩ := narrow_to_aggr_sym (name := "Lists::length")
    (targs := [.named "ProofDeserialize::Proof" []])
    (s2 := MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::Proof>»)
    (o := eLPO)
  obtain ⟨hm5, hvLP⟩ := lenProofs_leaf Refine.StarkVerifier.RepProof (repProofs_mono x24 hP) eLPA
  clear eLPO eLPA
  subst hvLP; rw [hm5] at eLHO hcalls
  obtain ⟨csLHA, eLHA⟩ := narrow_to_aggr_sym (name := "Lists::length")
    (targs := [.named "ProofDeserialize::ShardHeader" []])
    (s2 := MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::ShardHeader>»)
    (o := eLHO)
  obtain ⟨hm6, hvLH⟩ := lenHeaders_leaf Refine.StarkVerifier.RepHeader (repHeaders_mono x24 hH) eLHA
  clear eLHO eLHA
  subst hvLH; rw [hm6] at ePrO hcalls
  have hpB : (proofsL B.proofs).length < countBound := wfP.1
  have hpl : (proofsL B.proofs).length = (headersL B.headers).length :=
    Refine.natCast_inj (by unfold Canon; omega) hnp (Value.field.inj hLeq)
  -- 4. closure messages & widths, unsegmented-ROM 1-shard gate
  obtain ⟨x7, hpr⟩ := closurePairsLeaf (repMessages_mono x24 hM) wfM
    (narrow_to_aggr_obs ePrO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (sub fun c hc => by simp [hcalls, narrow_to_aggr_obs_subset _ _ hc])
  have hpr1 := hpr hPr
  have x27 := x24.trans x7
  obtain ⟨-, xFM, hfm⟩ := assert_no_forbidden_memseg_refines
    (repSysCircuits_mono x27 hC) hSok.circuitOk
    (narrow_to_aggr_obs eFMO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have x27f := x27.trans xFM
  obtain ⟨x8, hw⟩ := closureWidthsLeaf (repSysCircuits_mono x27f hC) hSok (repHeaders_mono x27f hH)
    wfH (repMessages_mono x27f hM) wfM
    (narrow_to_aggr_obs eWO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (sub fun c hc => by simp [hcalls, narrow_to_aggr_obs_subset _ _ hc])
  have hw1 := hw hW
  have x28 := x27f.trans x8
  obtain ⟨-, xUr, hunseg⟩ := assert_unsegmented_rom_shards_ok_refines
    (repSysCircuits_mono x28 hC) hSok.circuitOk (repHeaders_mono x28 hH) wfH.1
    (narrow_to_aggr_obs eUrO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have x28u := x28.trans xUr
  have hohUr : outerHopUnsegmentedRomOk S.circuits B.headers = true := by
    unfold outerHopUnsegmentedRomOk
    unfold assertUnsegmentedRomShardsOk at hunseg
    by_cases h1 : shardHeaderListLen B.headers == 1
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hunseg
      cases hsr : sysHasUnsegmentedRom S.circuits <;> simp [hsr] at hunseg ⊢
  obtain ⟨x9, hcap⟩ := opt_commit_cap_refines (Refine.StarkVerifier.repOptCommit_mono x28u hCom)
    (narrow_to_aggr_obs eCapO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have x29 := x28u.trans x9
  -- 5. derive HeaderOk, MessagesOk, BatchInputOk
  have hHdrBnds := batchRowsOk_header_bounds _ _ _ hrows
  have hCircLt := hSok.2.2.2.2.2.2.2.2.1
  have hClHdr := (header_claimsOk_of_batch hClTotal).1
  have hHok : ∀ hd ∈ headersL B.headers, Refine.StarkVerifier.HeaderOk hd := by
    intro hd hhd; have hb := hHdrBnds hd hhd; rw [Refine.StarkVerifier.circuitRowWeights_len] at hb
    exact ⟨by omega, (wfH.2 hd hhd).2.2.1.2, hClHdr hd hhd⟩
  have hMpair := closurePairsBoundsLeaf_closed (by rw [hpr1]; exact Nat.one_ne_zero)
  have hMok : MessagesOk B.messages := ⟨by omega, fun m hm => by have := hMpair.2 m hm; omega⟩
  have hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit)
      B.headers B.messages := by
    refine batchInputOk_of_bounds hTlLen hCapLen hHlenLe (fun hd hhd => ?_) hClTotal hMpair
    have hb := hHdrBnds hd hhd; rw [Refine.StarkVerifier.circuitRowWeights_len] at hb
    obtain ⟨d, hdEq, -⟩ := (wfH.2 hd hhd).2.1
    exact ⟨by omega, by omega, by rw [hdEq]; rfl⟩
  -- 6. batch challenges under G
  obtain ⟨x10, hch, hInp56, hPo1, hz, hl, hf, hi, hLogCh⟩ := batch_challenges_narrow_segGF
    (Refine.StarkVerifier.repSys_mono x29 hS) hSok (Refine.repU64List_mono x29 hTl)
    (repSysCircuits_mono x29 hC) (repOptIdxs_mono x29 hIdx) hcap (repHeaders_mono x29 hH)
    hHlenLe hHok (repMessages_mono x29 hM) hMok hBinp (Refine.StarkVerifier.repRound_mono x29 hN)
    wfN seg (sub fun c hc => by simp [hcalls, hc]) (subS fun c hc => by simp [hcalls, hc])
  have x210 := x29.trans x10
  -- 7. messages accumulator & shard loop under G
  obtain ⟨x11, hmok, hacc⟩ := messagesAccLeaf ⟨extV_extZero.symm, extOk_zero⟩
    (repMessages_mono x210 hM) wfM hl hf
    (narrow_to_aggr_obs eAccO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
    (sub fun c hc => by simp [hcalls, narrow_to_aggr_obs_subset _ _ hc])
  rw [← natV_zero] at eSh
  have x211 := x210.trans x11
  have ctx : ShardsCtx S B.headers B.proofs B.pinned
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).input
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).z0 m11 sv xH0 xP0 xN0 xIn xL xF xZ :=
    { sys := Refine.repSys_mono x211 hSr
      sysOk := hSok
      headers := Refine.repShardHeaderList_mono x211 hHP.1
      headersWf := wfH.2
      proofs := Refine.repProofList_mono x211 hHP.2
      proofsWf := wfP.2
      pinned := Refine.StarkVerifier.repRound_mono x211 hN
      pinnedWf := by
        rcases wfN with ⟨-, e⟩ | ⟨-, w⟩
        · rw [e]; simp [roundL]
        · exact w.2
      input := RepBytes.mono x11 hi
      lch := Refine.StarkVerifier.repExt_mono x11 hl
      fch := Refine.StarkVerifier.repExt_mono x11 hf
      z0 := Refine.StarkVerifier.repExt_mono x11 hz }
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 :=
    fun hp1 => (pinsInputOk_of_pinsOk hSok hHlenLe (hPo1 hp1)).2
  obtain ⟨x12, hPresetFn, hohSched, hsok, htot, hLogSh⟩ := verify_shards_narrow_refinesGF
    ctx hOod hS2w (by omega) hPinsAll (by omega) hacc eSh
    (sub fun c hc => by simp [hcalls, hc]) (subS fun c hc => by simp [hcalls, hc])
  have hHneNil : B.headers ≠ .nil := by
    intro h0; rw [h0] at hHlenPos; simp [headersL] at hHlenPos
  have hohPreset : outerHopPresetOk S.params = true := hPresetFn hHneNil
  obtain ⟨x13, hz0⟩ := extIsZero_leaf htot
    (narrow_to_aggr_obs eZO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  rw [hZ] at hz0
  have hz1 : extIsZero (verifyShardsWithFloorGF G fuel 1 S B.headers B.proofs B.pinned 0
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).input
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch).lastAcc).lastAcc = 1 := by
    rcases extIsZero_bit _ with e | e
    · rw [e] at hz0; simp [natV] at hz0
    · exact e
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers
    (repHeaders_mono (x211.trans (x12.trans x13)) hH)
    (narrow_to_aggr_obs eClO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  have hcnt2 : ¬ ((shardHeaderListLen B.headers == 0 || shardHeaderListLen B.headers > 65536) = true) := by
    rw [Refine.StarkVerifier.shardHeaderListLen_eq]
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · assumption
  have hcw : ¬ (((assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).fst == 0 ||
      (assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).snd >
        shardHeaderListLen B.headers * natListLen (systemRomWidths S.circuits)) = true) := by
    unfold closureWidthsOk at hw1; simp only at hw1
    split at hw1
    · simp at hw1
    · assumption
  have hpl' : shardProofListLen B.proofs = shardHeaderListLen B.headers := by
    rw [Refine.StarkVerifier.shardProofListLen_eq, Refine.StarkVerifier.shardHeaderListLen_eq, hpl]
  have hmir : verifyBatchWithFloorGF G fuel 1 S B = { ok := 1, claims := batchClaims B.headers } := by
    unfold verifyBatchWithFloorGF
    have hbud1' : rowBudgetOkWithFloor 1 S B.headers = 1 := hbud1
    simp [hcnt2, hpl', hlk, hcpulls, hrows, hbud1', hpr1, hfm, hcw, hunseg, hch, hmok, hsok, hz1]
  refine ⟨x211.trans (x12.trans (x13.trans x14)), ⟨hohPreset, hohBud, hohUr, hohSched⟩,
    by rw [hmir], by rw [hmir]; exact hcl, fun hle e he => ?_⟩
  have hBchFst : (batchChallengesGWithLog G S B.headers B.messages B.pinned).1 =
      batchChallengesGF G fuel S B.headers B.messages B.pinned := by
    have hEq := batchChallengesGF_eq_pureG_of_le hle (by rw [hch]; exact Nat.one_ne_zero)
    exact ((batchChallengesGWithLog_tracks S B.headers B.messages B.pinned).val_eq G).trans hEq
  have hbud1' : rowBudgetOkWithFloor 1 S B.headers = 1 := hbud1
  unfold verifyBatchWithFloorGWithLog at he
  simp only [hcnt2, hpl', hlk, hcpulls, hrows, hbud1', hpr1, hfm, hcw, hunseg,
    Bool.false_eq_true, bne_self_eq_false, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte,
    mem_logBind_snd, hBchFst, hch, hmok, mem_logMap_snd] at he
  rcases he with he | he
  · rw [hlog]; simp [hLogCh hle e he]
  · rw [hlog]; simp [hLogSh hle e he]

/-- **Oracle-parametric refinement of `StarkVerifier::verify_batch_at` in `NarrowRec.W`**. -/
theorem verify_batch_at_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        OuterHopBatchOk S B ∧
        (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorGF G fuel 1 S B).claims C = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log) := by
  have ext := obsFnG_v6_heap_extends ob
  obtain ⟨m1, cs1, _, vpin, m0, cs0, _, xb, xstop, vadd, vfound, m2, cs2, lgVer, vsame, m3,
    cs3, _, ePin, eRead, _, _, eVer, eSame, _, hr, _, hcalls, hlog⟩ :=
    NarrowRec.Obs.«StarkVerifier::verify_batch_at».obsG rfl ob
  obtain ⟨ePinO, rfl⟩ := ndrop_plain_log ePin
  obtain ⟨eReadO, rfl⟩ := ndrop_plain_log eRead
  obtain ⟨eSameO, rfl⟩ := ndrop_plain_log eSame
  have hpinC := nSysPinningCanon hSok
  obtain ⟨rfl, rfl⟩ := sys_pinning_refines (repSys_of_rep hS)
    (narrow_to_aggr_obs ePinO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)))
  obtain ⟨x1, B, bv, hok, hB, hrb⟩ := Refine.ProofDes.read_batch_shape_rep hpinC
    (narrow_to_aggr_obs eReadO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))).erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
  obtain ⟨rfl, -⟩ := hrb
  obtain ⟨x2', hcl'⟩ := verify_batch_narrow_claims_refinesG hB eVer
  obtain ⟨-, hsame1, -⟩ := Refine.Mmcs.assert_same_claims_refines
    (narrow_to_aggr_obs eSameO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))).erase
    hcl' (repU64ListList_mono (x1.trans x2') hC)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    claimsTotalOk_of_same hsame1 hCtotal
  obtain ⟨x2, hoh, hvok, hcl, hVerLog⟩ := verify_batch_narrow_refinesGF
    (Refine.repSys_mono x1 hS) hSok hOod hS2w hTlLen hCapLen hB hok hBtotal eVer
    (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    (hsamp.mono fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨-, hsame2, -⟩ := Refine.Mmcs.assert_same_claims_refines
    (narrow_to_aggr_obs eSameO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel))).erase
    hcl (repU64ListList_mono (x1.trans x2) hC)
  refine ⟨ext, hr, B, hok, hoh, hvok, hsame2, fun hle e he => ?_⟩
  rw [hlog]; simp [hVerLog hle e he]

/-- **Byte-core oracle-parametric refinement of `StarkVerifier::verify_batch_at` in `NarrowRec.W`**:
produces a canonical proof `ByteArray` accepted by `verifyBatchBytesCoreGF G fuel 1` (and
`verifyBatchBytesCoreG G 1` with `verifyBatchBytesCoreGWithLog` trace inclusion when `fuel ≤ 64`). -/
theorem verify_batch_at_narrow_coreGF {G : ByteOracleFn} {fuel : Nat}
    {kb cb : ByteList} {i : F} {sv lenv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hSys : (readSystem kb).ok = 1) (hCl : (readClaims cb).ok = 1)
    (hS : Refine.RepSys h (readSystem kb).val sv)
    (hC : RepU64ListList h (readClaims cb).val cv)
    (hCtotal : ClaimsTotalOk (readClaims cb).val (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ pb : ByteArray,
        verifyBatchBytesCoreGF G fuel 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 ∧
        (fuel ≤ 64 →
          verifyBatchBytesCoreG G 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 ∧
          ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 kb cb (WireBridge.ofBytes pb.data.toList)).2,
            e ∈ log) := by
  obtain ⟨hSok, hOod, hS2w, hTlLen, hCapLen⟩ := readSystem_extra_ok hSys
  obtain ⟨ext, hr, B, hBok, -, hvok, hsame, hVerLog⟩ :=
    verify_batch_at_narrow_refinesGF hS hSok hOod hS2w hTlLen hCapLen hC hCtotal ob hb hsamp
  have hBclaims := RefineG.AggrSlice.verifyBatchWithFloorGF_claims_eq hvok
  have hsame' := hsame; rw [hBclaims] at hsame'
  have hBshort : Refine.StarkVerifier.ClaimsShort (batchClaims B.headers) := by
    have hfa := Refine.StarkVerifier.assertSameClaims_lengths _ _ hsame'
    refine ⟨by rw [hfa.length_eq]; exact hCtotal.toShort.1, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hrel := (List.forall₂_iff_get.1 hfa).2 i hi (by rwa [← hfa.length_eq])
    simp only [List.get_eq_getElem] at hrel
    rw [hrel]
    exact hCtotal.toShort.2 _ (List.getElem_mem _)
  have wf32 := RefineG.AggrSlice.batchProofWf_of_acceptGF hvok hSok hS2w hBshort hBok
  have hrt := Refine.ProofDes.readBatchProof_encode (le_refl (2 ^ 32)) wf32
  let pb : ByteArray := ⟨(CompressWrapSpec.byteListToUInt8List
    (encodeBatchProof (readSystem kb).val.params.pinning B)).toArray⟩
  have hpb : WireBridge.ofBytes pb.data.toList =
      encodeBatchProof (readSystem kb).val.params.pinning B := by
    simpa [pb] using Refine.StarkVerifier.ofBytes_byteListToUInt8List
      (Refine.StarkVerifier.validBytes_encodeBatchProof wf32)
  have hrb : readBatchProof (readSystem kb).val.params.pinning
      (WireBridge.ofBytes pb.data.toList) = ⟨1, B, .nil⟩ := by
    rw [hpb]; exact hrt
  have hcoreF : verifyBatchBytesCoreGF G fuel 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 := by
    unfold verifyBatchBytesCoreGF
    simp [hSys, hCl, hrb, hvok, hsame]
  refine ⟨ext, hr, pb, hcoreF, fun hle => ?_⟩
  have hcoreG : verifyBatchBytesCoreG G 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 :=
    (verifyBatchBytesCoreGF_eq_pureG_of_le hle (by rw [hcoreF]; exact Nat.one_ne_zero)).trans hcoreF
  refine ⟨hcoreG, fun e he => ?_⟩
  unfold verifyBatchBytesCoreGWithLog at he
  simp only [hSys, hCl, hrb, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, mem_logMap_snd] at he
  exact hVerLog hle e he

end StarkVerifierOuterHopG

/-! ## Section 4: Arbitrary-Heap Top-Level Entry Refinement (`MultiStark::verify_multi_stark_proof`) -/

section NarrowEntryG

open WireBridge (ofBytes digest8OfWords digestWordsEqNat_self)
open Refine (Canon natV RepBytes RepU64ListList FieldArgsBounded callBound)
open Refine.Outer (fieldArgsBounded_of_retainedRec)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)

private theorem ngObsArgsG_cons_lit {G : ByteOracleFn} {locals : Environment F Nat} {x : F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (a : ObsArgsG W v6IsOracle (V6OracleRel G) [] locals (.literal x :: es) h vs h' cs log) :
    ∃ vs', vs = .field x :: vs' ∧
      ObsArgsG W v6IsOracle (V6OracleRel G) [] locals es h vs' h' cs log := by
  obtain ⟨_, vs', _, _, cs', _, _, rfl, d, a', hc, hl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := d.literal_inv
  subst hc
  simp only [List.nil_append] at hl
  subst hl
  exact ⟨vs', rfl, a'⟩

private theorem ngObsArgsG_cons_var {G : ByteOracleFn} {locals : Environment F Nat}
    {n : String} {v : SourceValue F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (a : ObsArgsG W v6IsOracle (V6OracleRel G) [] locals (.var n :: es) h vs h' cs log)
    (hlk : locals.find? (·.1 == n) = some (n, v)) :
    ∃ vs', vs = v :: vs' ∧
      ObsArgsG W v6IsOracle (V6OracleRel G) [] locals es h vs' h' cs log := by
  obtain ⟨_, vs', _, _, cs', _, _, rfl, d, a', hc, hl⟩ := a.cons_inv
  obtain ⟨l, rfl, rfl, rfl⟩ := d.var_inv
  rw [hlk] at l; injection l with hp; injection hp with _ hv
  subst hv hc
  simp only [List.nil_append] at hl
  subst hl
  exact ⟨vs', rfl, a'⟩

private theorem ng_matchPattern_pair_bind_inv {h : Heap F} {n1 n2 : String}
    {v : SourceValue F} {bs : Environment F Nat}
    (mt : W.matchPattern [] h (.tuple [.bind n1, .bind n2]) v = .ok (some bs)) :
    ∃ v1 v2, v = .tuple [v1, v2] ∧ bs = [(n1, v1), (n2, v2)] := by
  obtain ⟨vs, hv, hlen, ml⟩ := matchPattern_tuple_inv mt
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  exact ⟨v1, v2, hv, ml.symm⟩

private theorem ng_let_hint_pair_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {n1 n2 ch : String} {k0 k1 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [.literal k0, .literal k1]) ch)
        rest) h r h' cs log) :
    ∃ (x1 x2 : F),
      ObsExprG W v6IsOracle (V6OracleRel G) []
        ((n1, .field x1) :: (n2, .field x2) :: locals) rest h r h' cs log := by
  obtain ⟨_, _, _, _, _, _, _, dh, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, dk, ht, rfl⟩ := dh.hint_inv
  obtain ⟨_, ak, rfl⟩ := dk.tuple_inv
  obtain ⟨_, rfl, ak1⟩ := ngObsArgsG_cons_lit ak
  obtain ⟨_, rfl, ak2⟩ := ngObsArgsG_cons_lit ak1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ak2.nil_inv
  obtain ⟨x1, x2, hcv⟩ := Refine.Outer.hint_pair_fields (w := NarrowRec.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht)
  rw [hcv] at mt
  obtain ⟨_, _, hvs, rfl⟩ := ng_matchPattern_pair_bind_inv mt
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs
  obtain ⟨rfl, rfl⟩ := hvs
  subst hc hl
  exact ⟨x1, x2, drest⟩

private theorem ng_let_read_byte_stream_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {outName idxName lenName : String} {tag xidx xlen : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.bind outName)
        (.call "StarkIO::read_byte_stream" (some []) [.literal tag, .var idxName, .var lenName])
        rest) h r h' cs log)
    (hIdx : locals.find? (·.1 == idxName) = some (idxName, .field xidx))
    (hLen : locals.find? (·.1 == lenName) = some (lenName, .field xlen)) :
    ∃ (bytes : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field tag, .field xidx, .field xlen] h bytes m cs1 ∧
      ObsExprG W v6IsOracle (V6OracleRel G) [] ((outName, bytes) :: locals) rest m r h' cs2 log ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨bytes, m, _, _, cs2, _, _, dc, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, _, _, ac, ev, hca, hla⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := ngObsArgsG_cons_lit ac
  obtain ⟨_, rfl, aa2⟩ := ngObsArgsG_cons_var aa1 hIdx
  obtain ⟨_, rfl, aa3⟩ := ngObsArgsG_cons_var aa2 hLen
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aa3.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt; subst hmt
  obtain ⟨evO, rfl⟩ := ndrop_plain_log ev
  simp only [List.nil_append] at hla hl
  subst hla hl
  exact ⟨bytes, m, _, cs2,
    narrow_to_aggr_obs evO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)),
    drest, fun c hc' => by simp [hc, hca, narrow_to_aggr_obs_subset _ _ hc'],
    fun c hc' => by simp [hc, hc']⟩

private theorem ng_let_assert_blake3_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {bytesName digName : String} {bytesV digV : SourceValue F} {a : Aiur.Assertion}
    {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue .wildcard
        (.builtin (.assertEq a)
          [.call "Blake3::pack_digest" (some []) [.call "Blake3::hash" (some []) [.var bytesName]],
           .var digName])
        rest) h r h' cs log)
    (hBytes : locals.find? (·.1 == bytesName) = some (bytesName, bytesV))
    (hDig : locals.find? (·.1 == digName) = some (digName, digV)) :
    ∃ (dh : SourceValue F) (m1 m2 : Heap F) (csH csP cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] h dh m1 csH ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh] m1 digV m2 csP ∧
      ObsExprG W v6IsOracle (V6OracleRel G) [] locals rest m2 r h' cs2 log ∧
      cs2 ⊆ cs := by
  obtain ⟨_, m2, _, _, cs2, _, _, db, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, ab, ap⟩ := db.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dp, ab1, _, hl1⟩ := ab.cons_inv
  obtain ⟨_, m1, _, csP, _, _, apc, evPack, _, hlp⟩ := dp.call_inv
  obtain ⟨dh, _, _, _, _, _, _, rfl, dhc, ap1, _, hl2⟩ := apc.cons_inv
  obtain ⟨_, _, _, csH, _, _, ah, evHash, _, hlh⟩ := dhc.call_inv
  obtain ⟨_, rfl, ah1⟩ := ngObsArgsG_cons_var ah hBytes
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ah1.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ap1.nil_inv
  obtain ⟨_, rfl, ab2⟩ := ngObsArgsG_cons_var ab1 hDig
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ab2.nil_inv
  obtain ⟨hpd, rfl⟩ := Builtin.assertEq_inv ap
  subst hpd
  rw [instanceName_plain_some] at evHash evPack
  obtain ⟨evHashO, rfl⟩ := ndrop_plain_log evHash
  obtain ⟨evPackO, rfl⟩ := ndrop_plain_log evPack
  simp only [List.nil_append] at hlh hl2 hlp hl1 hl
  subst hlh hl2 hlp hl1 hl
  have hmt := matchPattern_wildcard_inv mt; subst hmt
  exact ⟨dh, m1, m2, _, _, cs2, narrow_blake3_hash_to_aggr evHashO,
    narrow_to_aggr_obs evPackO (isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)),
    drest, fun c hc' => by simp [hc, hc']⟩

private theorem ng_let_read_pair_nil_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {valName restName fnName bytesName : String} {bytesV : SourceValue F}
    {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.tuple [.bind valName, .bind restName]) (.call fnName (some []) [.var bytesName])
        (.letValue (.construct (.named "Lists::Node" [.field]) "Nil" []) (.load (.var restName))
          rest)) h r h' cs log)
    (hBytes : locals.find? (·.1 == bytesName) = some (bytesName, bytesV))
    (hsafeFn : isNarrowSafeName fnName = true := by decide +kernel)
    (hne : (valName == restName) = false := by decide)
    (hneFn : NarrowRecElab.narrowExcluded.contains fnName = false := by decide +kernel)
    (hhFn : fnName.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel) :
    ∃ (valV restV : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W fnName [bytesV] h (.tuple [valV, restV]) m cs1 ∧
      loadValue m restV = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsExprG W v6IsOracle (V6OracleRel G) [] ((valName, valV) :: (restName, restV) :: locals)
        rest m r h' cs2 log ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨_, m, _, _, csb1, _, _, dc, mt1, dload, hc1, hl1⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, _, _, ac, ev, hca, hla⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := ngObsArgsG_cons_var ac hBytes
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aa1.nil_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨evO, rfl⟩ := ndrop_plain_log ev hsafeFn
  obtain ⟨valV, restV, rfl, rfl⟩ := ng_matchPattern_pair_bind_inv mt1
  obtain ⟨_, _, _, _, cs2, _, _, dl, mt2, drest, hc2, hl2⟩ := dload.letValue_inv
  obtain ⟨_, dv, hld⟩ := dl.load_inv
  obtain ⟨lv, rfl, rfl, rfl⟩ := dv.var_inv
  simp [hne] at lv; subst lv
  obtain ⟨vs2, hv2, hlen2, ml2⟩ := matchPattern_construct_inv mt2
  rcases vs2 with _ | ⟨_, _⟩ <;> simp at hlen2
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hv2
  subst hv2
  simp [matchListWith, pure, Except.pure] at ml2
  simp only [List.nil_append] at hla hl1 hl2
  subst ml2 hla hl1 hl2
  exact ⟨valV, restV, _, _, cs2,
    narrow_to_aggr_obs evO (isNarrowShared_of_contains _ hneFn hhFn),
    hld, drest, fun c hc' => by simp [hc1, hca, narrow_to_aggr_obs_subset _ _ hc'],
    fun c hc' => by simp [hc1, hc2, hc']⟩

/-- **Oracle-parametric inversion of `MultiStark::verify_multi_stark_proof` in `NarrowRec.W`**
from an arbitrary initial heap `h`: all wrapper steps are oracle-free, so the oracle log `log`
comes verbatim from `StarkVerifier::verify_batch_at`. -/
theorem verify_multi_stark_proof_narrow_obsG {G : ByteOracleFn}
    {sdV cdV r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G MultiStark.StarkShrinkNarrow.recursionEntry [sdV, cdV] h r h' cs log) :
    r = .tuple [] ∧
    ∃ (idx len sidx slen cidx clen : F)
      (sbytes dh1 sysV srest cbytes dh2 claimsV crest : SourceValue F)
      (m1 m2 m3 m4 m5 m6 m7 m8 : Heap F)
      (cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 1, .field sidx, .field slen] h sbytes m1 cs1 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [sbytes] m1 dh1 m2 cs2 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh1] m2 sdV m3 cs3 ∧
      ObsFn MultiStarkSource.Aggregate.W "SystemDeserialize::read_system"
        [sbytes] m3 (.tuple [sysV, srest]) m4 cs4 ∧
      loadValue m4 srest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 2, .field cidx, .field clen] m4 cbytes m5 cs5 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [cbytes] m5 dh2 m6 cs6 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh2] m6 cdV m7 cs7 ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkVerifier::read_claims"
        [cbytes] m7 (.tuple [claimsV, crest]) m8 cs8 ∧
      loadValue m8 crest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsFnV6 W G "StarkVerifier::verify_batch_at"
        [sysV, .field idx, .field len, claimsV] m8 (.field 1) h' cs9 log ∧
      cs1 ⊆ cs ∧ cs5 ⊆ cs ∧ cs8 ⊆ cs ∧ cs9 ⊆ cs := by
  have body := ob.function_inv (s := NarrowRec.source)
    NarrowRec.Entry.verify_multi_stark_proof.lookup verify_multi_stark_proof_narrow_noControl rfl
  simp only [NarrowRec.Entry.verify_multi_stark_proof, List.map, List.zip] at body
  obtain ⟨idx, len, d2⟩ := ng_let_hint_pair_inv body
  obtain ⟨sidx, slen, d3⟩ := ng_let_hint_pair_inv d2
  obtain ⟨sbytes, m1, cs1, c3, tRbs1, d4, hsub1, hsub3⟩ := ng_let_read_byte_stream_inv d3 rfl rfl
  obtain ⟨dh1, m2, m3, cs2, cs3, c4, tHash1, tPack1, d5, hsub4⟩ := ng_let_assert_blake3_inv d4 rfl rfl
  obtain ⟨sysV, srest, m4, cs4, c6, tSys, hldS, d7, -, hsub6⟩ := ng_let_read_pair_nil_inv d5 rfl
  obtain ⟨cidx, clen, d8⟩ := ng_let_hint_pair_inv d7
  obtain ⟨cbytes, m5, cs5, c8, tRbs2, d9, hsub5', hsub8'⟩ := ng_let_read_byte_stream_inv d8 rfl rfl
  obtain ⟨dh2, m6, m7, cs6, cs7, c9, tHash2, tPack2, d10, hsub9'⟩ := ng_let_assert_blake3_inv d9 rfl rfl
  obtain ⟨claimsV, crest, m8, cs8, c11, tCl, hldC, d12, hsub8a, hsub11⟩ :=
    ng_let_read_pair_nil_inv d10 rfl
  obtain ⟨_, _, _, _, _, _, _, d12b, mt12, d13, hc12, hl12⟩ := d12.letValue_inv
  obtain ⟨_, a12b, ap12⟩ := d12b.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, d12v, a12b1, hc12a, hl12a⟩ := a12b.cons_inv
  obtain ⟨_, _, _, cs9, _, lg9, a12v, evBat, hc12v, hl12v⟩ := d12v.call_inv
  obtain ⟨_, rfl, a12v1⟩ := ngObsArgsG_cons_var a12v rfl
  obtain ⟨_, rfl, a12v2⟩ := ngObsArgsG_cons_var a12v1 rfl
  obtain ⟨_, rfl, a12v3⟩ := ngObsArgsG_cons_var a12v2 rfl
  obtain ⟨_, rfl, a12v4⟩ := ngObsArgsG_cons_var a12v3 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a12v4.nil_inv
  obtain ⟨_, rfl, a12b2⟩ := ngObsArgsG_cons_lit a12b1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a12b2.nil_inv
  obtain ⟨hbat1, rfl⟩ := Builtin.assertEq_inv ap12
  subst hbat1
  rw [instanceName_plain_some] at evBat
  have hmt12 := matchPattern_wildcard_inv mt12; subst hmt12
  obtain ⟨_, a13, rfl⟩ := d13.tuple_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a13.nil_inv
  simp only [List.nil_append, List.append_nil] at hl12v hl12a hl12
  subst hl12v hl12a hl12
  have h6 : c6 ⊆ cs := List.Subset.trans hsub6 (List.Subset.trans hsub4 hsub3)
  have h11 : c11 ⊆ cs := List.Subset.trans hsub11 (List.Subset.trans hsub9' (List.Subset.trans hsub8' h6))
  refine ⟨rfl, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, _, _, _, _, _, _, _, _, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    tRbs1, tHash1, tPack1, tSys, hldS, tRbs2, tHash2, tPack2, tCl, hldC, evBat,
    hsub1, List.Subset.trans hsub5' h6,
    List.Subset.trans hsub8a (List.Subset.trans hsub9' (List.Subset.trans hsub8' h6)), ?_⟩
  exact fun c hc => h11 (by simp [hc12, hc12a, hc12v, hc])

private theorem narrow_stream_hash_packG {tag xidx xlen : F} {dig : Digest8}
    {bytesV dhV : SourceValue F} {h m1 m2 m3 : Heap F} {cs1 cs2 cs3 : List (Call F)}
    (evRbs : ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
      [.field tag, .field xidx, .field xlen] h bytesV m1 cs1)
    (evH : ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] m1 dhV m2 cs2)
    (evP : ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest"
      [dhV] m2 (IxVM.Refinement.digestValue dig) m3 cs3)
    (hfb : FieldArgsBounded cs1 callBound) :
    ∃ (ba : ByteArray) (dw : Digest32Words),
      Heap.Extends h m3 ∧
      ba.size ≤ 8 * callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes ba.data.toList)) = dw ∧
      packDigest8V05 (AddressV05.blake3Pure ba) = dig ∧
      digest8OfWords dw = dig ∧
      RepBytes m3 (ofBytes ba.data.toList) bytesV := by
  obtain ⟨e1, l, hlLen, hst⟩ := read_byte_stream_bounded evRbs hfb
  have hl64 : l.length < 2 ^ 64 := lt_of_le_of_lt hlLen (by decide)
  obtain ⟨e2, hdwEq⟩ := Refine.Aggregation.pack_hash_spec hst hl64 evH.erase evP.erase
  let ba : ByteArray := ⟨l.toArray⟩
  let dw : Digest32Words := packDigest (blake3HashBytes (ofBytes l))
  have hbaSize : ba.size ≤ 8 * callBound + 7 := by simpa [ba, ByteArray.size] using hlLen
  have hba64 : ba.size < 2 ^ 64 := lt_of_le_of_lt hbaSize (by decide)
  have hdwDig : digest8OfWords dw = dig := nDigest8OfWords_of_digestWV_eq hdwEq
  have hbaDig : packDigest8V05 (AddressV05.blake3Pure ba) = dig := by
    rw [WireBridge.packDigest8_blake3Pure_eq ba hba64]
    simpa [ba] using hdwDig
  refine ⟨ba, dw, e1.trans e2, hbaSize, by simp [ba, dw], hbaDig, hdwDig, ?_⟩
  have htoL : ba.data.toList = l := by simp [ba]
  rw [htoL]
  exact ⟨l, rfl, stream_mono e2 hst⟩

/-- **Arbitrary-heap oracle-parametric refinement of `MultiStark.StarkShrinkNarrow.recursionProgram`**
at arbitrary oracle `G : ByteOracleFn` and arbitrary sampler fuel `fuel`, tracking
`verifyMultiStarkProofPureGWithLog` oracle trace inclusion when `fuel ≤ 64`. -/
theorem verify_multi_stark_proof_narrow_refinesGF_heap {G : ByteOracleFn} {fuel : Nat}
    {a b : Digest8} {value : SourceValue Fp} {h₀ heap : Heap Fp}
    {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 W G MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] h₀ value heap calls log)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : RefineG.Transcript.SampleBoundG G fuel calls) :
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * callBound + 7 ∧ cb.size ≤ 8 * callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureGF G fuel sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          (fuel ≤ 64 →
            verifyMultiStarkProofPureG G sd cd
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            ∀ e ∈ (verifyMultiStarkProofPureGWithLog G sd cd
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2,
              e ∈ log)) := by
  obtain ⟨_, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, m1, m2, m3, m4, m5, m6, m7, m8, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    evRbs1, evH1, evP1, evSys, hldS, evRbs2, evH2, evP2, evCl, hldC, evBat,
    hsub1, hsub5, hsub8, hsub9⟩ := verify_multi_stark_proof_narrow_obsG ob
  have hfb : FieldArgsBounded calls callBound := fieldArgsBounded_of_retainedRec hb
  obtain ⟨kb, sd, -, hkbSize, hsdEq, hkbDig, hsdA, hkbRep⟩ :=
    narrow_stream_hash_packG evRbs1 evH1 evP1 (hfb.mono hsub1)
  obtain ⟨-, sysV', srest', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines evSys.erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil (nRepBytes_nil_of_load_nil hrbS hldS)
  obtain ⟨cb, cd, e47, hcbSize, hcdEq, hcbDig, hcdB, hcbRep⟩ :=
    narrow_stream_hash_packG evRbs2 evH2 evP2 (hfb.mono hsub5)
  obtain ⟨e6, hClLaxOk, claimsV', crest', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax evCl hcbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil :=
    nRepBytes_nil_of_load_nil hrbC hldC
  refine ⟨kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hkbDig, hsdA, hcdEq, hcbDig, hcdB,
    hSysOk, hClLaxOk, hClLaxRest, fun hcb35 => ?_⟩
  have hcl35 : cb.data.toList.length < 2 ^ 35 := by rw [Array.length_toList]; exact hcb35
  have hClEq : readClaims (ofBytes cb.data.toList) =
      Refine.SysDes.readClaimsLax (ofBytes cb.data.toList) :=
    Refine.SysDes.readClaims_of_lax hClLaxOk hClLaxRest hcl35
  have hClOk : (readClaims (ofBytes cb.data.toList)).ok = 1 := by rw [hClEq]; exact hClLaxOk
  have hClRep : RepU64ListList m8 (readClaims (ofBytes cb.data.toList)).val claimsV := by
    rw [hClEq]; exact hClLaxRep
  have hClTotal : Refine.StarkVerifier.ClaimsTotalOk (readClaims (ofBytes cb.data.toList)).val (2 ^ 32) := by
    rw [hClEq]; exact Refine.StarkVerifier.claimsTotalOk_of_readClaimsLax hClLaxOk hClLaxRest hcl35
  obtain ⟨-, -, pb, hcoreF, hle64⟩ := verify_batch_at_narrow_coreGF hSysOk hClOk
    (Refine.repSys_mono (e47.trans e6) hSysRep) hClRep hClTotal evBat
    (hfb.mono hsub9) (hsamp.mono fun c hc => hsub9 hc)
  have hpureF : verifyMultiStarkProofPureGF G fuel sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureGF verifyMultiStarkProofWithFloorGF
    simp [hsdEq, hcdEq, digestWordsEqNat_self, hcoreF]
  refine ⟨pb, hpureF, fun hle => ?_⟩
  obtain ⟨hcoreG, hlogCore⟩ := hle64 hle
  have hpureG : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG
    simp [hsdEq, hcdEq, digestWordsEqNat_self, hcoreG]
  refine ⟨hpureG, fun e he => ?_⟩
  unfold verifyMultiStarkProofPureGWithLog verifyMultiStarkProofWithFloorGWithLog at he
  simp only [hsdEq, hcdEq, digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at he
  exact hlogCore e he

/-- **Strict fuel-64 arbitrary-heap corollary** targeting `verifyMultiStarkProofPureG G` and
`Ix.Cert.Aggr.Recursion.CallsLogged` against `oracleTraceToLog log`. -/
theorem verify_multi_stark_proof_narrow_strict64G_heap {G : ByteOracleFn}
    {a b : Digest8} {value : SourceValue Fp} {h₀ heap : Heap Fp}
    {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 W G MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] h₀ value heap calls log)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * callBound + 7 ∧ cb.size ≤ 8 * callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureG G sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) := by
  obtain ⟨kb, cb, sd, cd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hacc⟩ :=
    verify_multi_stark_proof_narrow_refinesGF_heap ob hb h64
  refine ⟨kb, cb, sd, cd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun h35 => ?_⟩
  obtain ⟨pb, -, hle⟩ := hacc h35
  obtain ⟨hpure, hlog⟩ := hle (le_refl 64)
  exact ⟨pb, hpure, obsFnG_v6_callsLogged_of_subset ob hlog⟩

/-! ## Axiom Audits -/

/-- info: 'RefineG.Narrow.narrow_to_aggr_obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.Narrow.narrow_to_aggr_obsG

/-- info: 'RefineG.Narrow.pcs_fri_verify_narrow_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.Narrow.pcs_fri_verify_narrow_refinesGF

/-- info: 'RefineG.Narrow.verify_shard_narrow_refinesGF_outerHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.Narrow.verify_shard_narrow_refinesGF_outerHop

/-- info: 'RefineG.Narrow.verify_batch_at_narrow_coreGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.Narrow.verify_batch_at_narrow_coreGF

/-- info: 'RefineG.Narrow.verify_multi_stark_proof_narrow_refinesGF_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.Narrow.verify_multi_stark_proof_narrow_refinesGF_heap

end NarrowEntryG

end RefineG.Narrow

