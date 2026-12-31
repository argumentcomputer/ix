import IxCCAiur.Compression.Oracle.RefG.NarrowRefinesG
import IxCCAiur.Compression.Oracle.Wb.OuterHopWeakG
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines

/-! # Oracle-Parametric Refinement of `MultiStark.StarkShrinkNarrow.FixedHopKey.program` (`RefineG.NarrowFixedHop`)

Lifts `Refine.Outer.StarkShrinkNarrowFixedHopRefines` from concrete `ObsFn (NarrowFixedHop.W key)`
to `Oracle.ObsFnGBridge.ObsFnV6 (NarrowFixedHop.W key) G` against an arbitrary byte oracle
`G : CompressWrapPureG.ByteOracleFn` and arbitrary predecessor verifying key `predKey : ByteArray`
(`predKey.size < 2 ^ 64`), tracking oracle query logs explicitly throughout:

1. **`obsFnG_transferSub` & `fixedHop_to_narrow_obsG`**: one-way `SubWorld` lift
   `NarrowFixedHop.W key → NarrowRec.W` under `ObsFnV6`, preserving both `calls` and `log`
   verbatim.
2. **Oracle-free drops** (`key_stream_refinesG`, `skip_bytes_refinesG`, `key_bytes_stream_refinesG`,
   `key_digest_refinesG`, `statement_bytes_refinesG`): certified via static complement check
   `fixedHop_closedSafe` + `obsFnG_v6_toObsFn_of_closedSafe`, yielding `log = []` and reusing the
   existing `Refine.Outer` helper lemmas verbatim.
3. **Top-level refinements (`verify_root_fixedHop_narrow_refinesGF`,
   `verify_pinned_fixedHop_narrow_refinesGF`)**: arbitrary-`fuel`, arbitrary-`G`, tracking
   `verifyRootBytesGWithLog` / `verifyBatchBytesCoreGWithLog` / `verifyMultiStarkProofPureGWithLog`
   log inclusion whenever `fuel ≤ 64`.
4. **Strict fuel-64 & `CallsLogged` corollaries**
   (`verify_root_fixedHop_narrow_strict64G`, `verify_pinned_fixedHop_narrow_strict64G`,
   `verify_root_fixedHop_narrow_prepared_strict64G`,
   `verify_pinned_fixedHop_narrow_prepared_strict64G`).

Strict proof hygiene: ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/
`native_decide`/`bv_decide`, zero warnings. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefineG.NarrowFixedHop

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open Oracle.ObsFnGBridge Refine.LenientG
open MultiStark (F)
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Outer (SubWorld SubClosed)
open Refine.Outer.NarrowFixedHop (W IsNarrowBase fixedHop_to_narrow_subWorld)
open RefineG.Narrow (narrow_to_aggr_obsG narrow_to_aggr_obsG_subset)

open private Refine.Outer.fixedHop_verify_root_noControl
  Refine.Outer.fixedHop_verify_pinned_noControl
  Refine.Outer.fh_digest8_eq_zero_of_repeat
  Refine.Outer.fh_digest8OfWords_of_digestWV_eq
  Refine.Outer.fh_transfer_aggr
  Refine.Outer.fh_isNarrowBase_verify_batch_at
  Refine.Outer.fh_repBytes_nil_of_load_nil
  Refine.Outer.fh_matchPattern_pair_bind_inv
  Refine.Outer.packDigest8_compressWrapPreimage_eq
  from IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines

open Refine.Outer (fixedHop_verify_root_noControl fixedHop_verify_pinned_noControl
  fh_digest8_eq_zero_of_repeat fh_digest8OfWords_of_digestWV_eq fh_transfer_aggr
  fh_isNarrowBase_verify_batch_at fh_repBytes_nil_of_load_nil fh_matchPattern_pair_bind_inv
  packDigest8_compressWrapPreimage_eq
  fixedHop_key_stream_spec fixedHop_skip_bytes_spec fixedHop_key_bytes_stream_spec
  fixedHop_key_digest_spec compressWrap_statement_bytes_spec
  narrow_to_aggr_obs_subset read_byte_stream_bounded)
open WireBridge (ofBytes byteListLen_ofBytes digest8OfWords packDigest8_blake3Pure_eq digestWordsEqNat_self)
open Refine.StarkHash (cvV)
open RecursionEntryPure (digestWordsEqNat)

/-! ## Section 1: Generic `SubWorld` Lift for `ObsFnG` & `fixedHop_to_narrow_obsG` -/

/-- One-way `SubWorld` transfer for `ObsFnG`: preserves both `calls` and `log` identically
(oracle steps do not inspect the world). -/
theorem obsFnG_transferSub {α : Type} {w₁ w₂ : World F} {S : String → Prop}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (sub : SubWorld w₁ w₂ S)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (ev : ObsFnG w₁ isOracle O name args before result after calls log) (hS : S name) :
    ObsFnG w₂ isOracle O name args before result after calls log := by
  revert hS
  induction ev using ObsFnG.rec
    (motive_1 := fun types locals e b r a cs lg _ =>
      SubClosed w₁ w₂ S types e → ObsExprG w₂ isOracle O types locals e b r a cs lg)
    (motive_2 := fun types locals es b vs a cs lg _ =>
      (∀ e ∈ es, SubClosed w₁ w₂ S types e) → ObsArgsG w₂ isOracle O types locals es b vs a cs lg)
    (motive_4 := fun types locals e b t r a cs lg _ =>
      SubClosed w₁ w₂ S types e → ObsExitG w₂ isOracle O types locals e b t r a cs lg)
    (motive_5 := fun types locals es b t r a cs lg _ =>
      (∀ e ∈ es, SubClosed w₁ w₂ S types e) →
        ObsArgsExitG w₂ isOracle O types locals es b t r a cs lg) with
  | literal _ => exact .literal
  | var lk _ => exact .var lk
  | nil _ => exact .nil
  | oracle ho spec => exact fun _ => .oracle ho spec
  | block _ ih hc => cases hc with | control hb => exact .block (ih hb)
  | blockExit _ ih hc => cases hc with | control hb => exact .blockExit (ih hb)
  | exit _ ih hc => cases hc with | control hb => exact .exit (ih hb)
  | exitPayload _ ih hc => cases hc with | control hb => exact .exitPayload (ih hb)
  | fromBlock hd _ ih hc => cases hc with | control hb => exact .fromBlock hd (ih hb)
  | global lk interp _ ih hc =>
    cases hc with | global hag hbody =>
      exact .global (hag _ lk) interp (ih (hbody _ _ lk interp))
  | fromGlobal lk interp _ ih hc =>
    cases hc with | global hag hbody =>
      exact .fromGlobal (hag _ lk) interp (ih (hbody _ _ lk interp))
  | tuple _ ih hc => cases hc with | tuple hi => exact .tuple (ih hi)
  | array _ ih hc => cases hc with | array hi => exact .array (ih hi)
  | «repeat» _ ih hc => cases hc with | «repeat» hv => exact .«repeat» (ih hv)
  | index _ hp ih hc => cases hc with | index hv => exact .index (ih hv) hp
  | slice _ hs ih hc => cases hc with | slice hv => exact .slice (ih hv) hs
  | builtin _ ha ih hc => cases hc with | builtin hi => exact .builtin (ih hi) ha
  | update _ hu ih hc => cases hc with | update hi => exact .update (ih hi) hu
  | record _ ih hc => cases hc with | record hi => exact .record (ih hi)
  | member _ hm ih hc => cases hc with | member hv => exact .member (ih hv) hm
  | construct _ ih hc => cases hc with | construct hi => exact .construct (ih hi)
  | constructAs _ ih hc => cases hc with | constructAs hi => exact .constructAs (ih hi)
  | project _ hp ih hc => cases hc with | project hv => exact .project (ih hv) hp
  | store _ ih hc => cases hc with | store hv => exact .store (ih hv)
  | load _ hl ih hc => cases hc with | load hv => exact .load (ih hv) hl
  | hint _ ht ih hc => cases hc with | hint hk => exact .hint (ih hk) (sub.typed _ _ ht)
  | neg _ ho ih hc => cases hc with | neg hv => exact .neg (ih hv) ho
  | letValue _ hm _ ih₁ ih₂ hc =>
    cases hc with | letValue hp hv hb => exact .letValue (ih₁ hv) (hp _ _ ▸ hm) (ih₂ hb)
  | binary _ _ ho ih₁ ih₂ hc =>
    cases hc with | binary hl hr => exact .binary (ih₁ hl) (ih₂ hr) ho
  | call _ _ ih₁ ih₂ hc =>
    cases hc with | call hS hi => exact .call (ih₁ hi) (ih₂ hS)
  | matchValue _ hsel _ ih₁ ih₂ hc =>
    cases hc with | matchValue hv hp hb =>
      obtain ⟨p, hpm⟩ := MultiStarkSource.Transfer.selectArm_mem hsel
      exact .matchValue (ih₁ hv) (MultiStarkSource.Transfer.selectArm_agree hp ▸ hsel)
        (ih₂ (hb _ hpm))
  | cons _ _ ih₁ ih₂ hc =>
    exact .cons (ih₁ (hc _ List.mem_cons_self)) (ih₂ fun e he => hc e (List.mem_cons_of_mem _ he))
  | head _ ih hc => exact .head (ih (hc _ List.mem_cons_self))
  | tail _ _ ih₁ ih₂ hc =>
    exact .tail (ih₁ (hc _ List.mem_cons_self)) (ih₂ fun e he => hc e (List.mem_cons_of_mem _ he))
  | intro hno hprep _ ih =>
    intro hS
    exact .intro hno (sub.prepare _ hS _ _ hprep) (ih (sub.closed _ hS _ _ _ _ hprep))
  | returned hno hprep _ ih =>
    intro hS
    exact .returned hno (sub.prepare _ hS _ _ hprep) (ih (sub.closed _ hS _ _ _ _ hprep))
  | fromTuple _ ih hc => cases hc with | tuple hi => exact .fromTuple (ih hi)
  | fromArray _ ih hc => cases hc with | array hi => exact .fromArray (ih hi)
  | fromRepeat _ ih hc => cases hc with | «repeat» hv => exact .fromRepeat (ih hv)
  | fromIndex _ ih hc => cases hc with | index hv => exact .fromIndex (ih hv)
  | fromSlice _ ih hc => cases hc with | slice hv => exact .fromSlice (ih hv)
  | fromBuiltin _ ih hc => cases hc with | builtin hi => exact .fromBuiltin (ih hi)
  | fromUpdate _ ih hc => cases hc with | update hi => exact .fromUpdate (ih hi)
  | fromRecord _ ih hc => cases hc with | record hi => exact .fromRecord (ih hi)
  | fromMember _ ih hc => cases hc with | member hv => exact .fromMember (ih hv)
  | fromConstruct _ ih hc => cases hc with | construct hi => exact .fromConstruct (ih hi)
  | fromConstructAs _ ih hc => cases hc with | constructAs hi => exact .fromConstructAs (ih hi)
  | fromProject _ ih hc => cases hc with | project hv => exact .fromProject (ih hv)
  | fromStore _ ih hc => cases hc with | store hv => exact .fromStore (ih hv)
  | fromLoad _ ih hc => cases hc with | load hv => exact .fromLoad (ih hv)
  | fromHint _ ih hc => cases hc with | hint hk => exact .fromHint (ih hk)
  | fromNeg _ ih hc => cases hc with | neg hv => exact .fromNeg (ih hv)
  | fromLetValue _ ih hc => cases hc with | letValue _ hv _ => exact .fromLetValue (ih hv)
  | letBody _ hm _ ih₁ ih₂ hc =>
    cases hc with | letValue hp hv hb => exact .letBody (ih₁ hv) (hp _ _ ▸ hm) (ih₂ hb)
  | binaryLeft _ ih hc => cases hc with | binary hl _ => exact .binaryLeft (ih hl)
  | binaryRight _ _ ih₁ ih₂ hc =>
    cases hc with | binary hl hr => exact .binaryRight (ih₁ hl) (ih₂ hr)
  | fromCall _ ih hc => cases hc with | call _ hi => exact .fromCall (ih hi)
  | fromMatchValue _ ih hc => cases hc with | matchValue hv _ _ => exact .fromMatchValue (ih hv)
  | matchBody _ hsel _ ih₁ ih₂ hc =>
    cases hc with | matchValue hv hp hb =>
      obtain ⟨p, hpm⟩ := MultiStarkSource.Transfer.selectArm_mem hsel
      exact .matchBody (ih₁ hv) (MultiStarkSource.Transfer.selectArm_agree hp ▸ hsel)
        (ih₂ (hb _ hpm))

/-- Lift any `ObsFnV6` derivation of a base callee (`IsNarrowBase`, including
`StarkVerifier::verify_batch_at` and `Blake3::hash`) from `NarrowFixedHop.W key` into
`NarrowRec.W`, preserving both `calls` and `log` identically. -/
theorem fixedHop_to_narrow_obsG (key : ByteArray) {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 (W key) G name args h r h' cs log) (hB : IsNarrowBase name) :
    ObsFnV6 Refine.Outer.NarrowRec.W G name args h r h' cs log :=
  obsFnG_transferSub (fixedHop_to_narrow_subWorld key) ob hB

/-! ## Section 2: Static `v6IsOracle`-Freeness & Oracle-Free Helper Drops -/

private def fhUnsafeNames : List String :=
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
    "MultiStark::ix_aggr", "MultiStark::verify_multi_stark_proof",
    "CompressWrap::verify_root", "FixedHop::verify_root", "FixedHop::verify_pinned" ]

private def fhUnsafeKeys : List Nat := fhUnsafeNames.map nameKey

private def isFhSafeName (s : String) : Bool :=
  !v6IsOracle s && isPlainName s && !fhUnsafeKeys.contains (nameKey s)

private def checkClosedSafeFhList (fns : List (Generic.Function F)) : Bool :=
  fns.all fun f =>
    fhUnsafeKeys.contains (nameKey f.name) ||
      (!v6IsOracle f.name && isPlainName f.name &&
        (exprDirectCallees f.body).all isFhSafeName)

private theorem fh_closedSafe_list :
    checkClosedSafeFhList Refine.Outer.NarrowFixedHop.functions = true := by
  decide +kernel

theorem fixedHop_closedSafe (key : ByteArray) :
    ClosedSafe (Refine.Outer.NarrowFixedHop.program key) (fun s => isFhSafeName s = true) := by
  have h := fh_closedSafe_list
  unfold checkClosedSafeFhList at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro name hs
  have hs' : v6IsOracle name = false ∧ isPlainName name = true ∧
      fhUnsafeKeys.contains (nameKey name) = false := by
    simpa [isFhSafeName, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using hs
  refine ⟨hs'.1, head_ne_dollar_of_isPlainName hs'.2.1, fun f hf c hc => ?_⟩
  have hfmem : f ∈ Refine.Outer.NarrowFixedHop.functions := List.mem_of_find?_eq_some hf
  have hfname : f.name = name :=
    beq_iff_eq.mp (List.find?_some (p := fun g : Aiur.Generic.Function F => g.name == name) hf)
  rcases h f hfmem with hbad | ⟨⟨-, -⟩, hdeps⟩
  · rw [hfname, hs'.2.2] at hbad
    cases hbad
  · exact hdeps c hc

private theorem fh_drop_plain_log {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 (W key) G name args h r h' cs log)
    (hsafe : isFhSafeName name = true := by decide +kernel) :
    ObsFn (W key) name args h r h' cs ∧ log = [] := by
  have hw := Refine.Outer.NarrowFixedHop.source_world_eq key hsz
  have ob' : ObsFnV6 (Refine.Outer.NarrowFixedHop.source key hsz).world G name args h r h' cs log :=
    hw.symm ▸ ob
  obtain ⟨o, hl⟩ := obsFnG_v6_toObsFn_of_closedSafe_plain (fixedHop_closedSafe key) hsafe ob'
  exact ⟨hw ▸ o, hl⟩

/-- Oracle-free drop of `FixedHop::key_stream` under `ObsFnV6`. -/
theorem key_stream_refinesG {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} (rem idx : Nat) (hb : 4 * (idx + rem) ≤ (Refine.Outer.NarrowFixedHop.padded key).size)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 (W key) G "FixedHop::key_stream" [.field (idx : F), .field (rem : F)] h r h' cs log) :
    Heap.Extends h h' ∧
      MultiStarkSource.Aggregate.Leaf.Stream h'
        (((Refine.Outer.NarrowFixedHop.padded key).data.toList.drop (4 * idx)).take (4 * rem)) r ∧
      log = [] := by
  obtain ⟨ob', hlog⟩ := fh_drop_plain_log hsz ob
  have hrem : idx + rem ≤ Refine.Outer.NarrowFixedHop.words key := by
    have h4 := Refine.Outer.NarrowFixedHop.four_mul_words key
    rw [← Refine.Outer.NarrowFixedHop.padded_size] at h4
    omega
  obtain ⟨ext, hst⟩ := fixedHop_key_stream_spec hsz rem idx hrem ob'
  exact ⟨ext, hst, hlog⟩

/-- Oracle-free drop of `FixedHop::skip_bytes` under `ObsFnV6`. -/
theorem skip_bytes_refinesG {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} (n : Nat) (hn : n < Refine.p) {bs : List UInt8}
    {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hst : MultiStarkSource.Aggregate.Leaf.Stream h bs s)
    (ob : ObsFnV6 (W key) G "FixedHop::skip_bytes" [s, .field (n : F)] h r h' cs log) :
    h' = h ∧ n ≤ bs.length ∧ (∀ b ∈ bs.take n, b = 0) ∧
      MultiStarkSource.Aggregate.Leaf.Stream h' (bs.drop n) r ∧ log = [] := by
  obtain ⟨ob', hlog⟩ := fh_drop_plain_log hsz ob
  obtain ⟨heq, hle, hz, hst'⟩ := fixedHop_skip_bytes_spec key n hn hst ob'
  exact ⟨heq, hle, hz, heq ▸ hst', hlog⟩

/-- Combined oracle-free drop for `FixedHop::skip_bytes (FixedHop::key_stream 0 KEY_WORDS) KEY_OFFSET`. -/
theorem key_bytes_stream_refinesG {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} {s1 s2 : SourceValue F} {h m1 m2 : Heap F}
    {cs1 cs2 : List (Call F)} {lg1 lg2 : List V6Entry}
    (obStream : ObsFnV6 (W key) G "FixedHop::key_stream"
      [.field 0, .field (Refine.Outer.NarrowFixedHop.words key : F)] h s1 m1 cs1 lg1)
    (obSkip : ObsFnV6 (W key) G "FixedHop::skip_bytes"
      [s1, .field (Refine.Outer.NarrowFixedHop.pad key : F)] m1 s2 m2 cs2 lg2) :
    Heap.Extends h m2 ∧ m2 = m1 ∧
      MultiStarkSource.Aggregate.Leaf.Stream m2 key.data.toList s2 ∧ lg1 = [] ∧ lg2 = [] := by
  obtain ⟨o1, h1⟩ := fh_drop_plain_log hsz obStream
  obtain ⟨o2, h2⟩ := fh_drop_plain_log hsz obSkip
  obtain ⟨ext, hm, hst⟩ := fixedHop_key_bytes_stream_spec hsz o1 o2
  exact ⟨ext, hm, hst, h1, h2⟩

/-- Oracle-free drop of `FixedHop::key_digest` under `ObsFnV6`. -/
theorem key_digest_refinesG {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 (W key) G "FixedHop::key_digest" [] h r h' cs log) :
    h' = h ∧ r = cvV (blake3HashBytes (ofBytes key.data.toList)) ∧ log = [] := by
  obtain ⟨ob', hlog⟩ := fh_drop_plain_log hsz ob
  obtain ⟨heq, hr⟩ := fixedHop_key_digest_spec hsz ob'
  exact ⟨heq, hr, hlog⟩

/-- Oracle-free drop of `CompressWrap::statement_bytes` in `NarrowFixedHop.W key` under `ObsFnV6`. -/
theorem statement_bytes_refinesG {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} {kd cd : Digest32} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 (W key) G "CompressWrap::statement_bytes" [cvV kd, cvV cd] h r h' cs log) :
    Heap.Extends h h' ∧ Refine.RepBytes h' (statementPreimage kd cd) r ∧ log = [] := by
  obtain ⟨ob', hlog⟩ := fh_drop_plain_log hsz ob
  obtain ⟨ext, rep⟩ := compressWrap_statement_bytes_spec key ob'
  exact ⟨ext, rep, hlog⟩

/-! ## Section 3: Shared `ObsExprG` Helpers & `fixedHopVerifyTail` Refinement -/

private theorem fhObsArgsG_cons_lit {key : ByteArray} {G : ByteOracleFn}
    {locals : Environment F Nat} {x : F} {es : List (Generic.Expr F)}
    {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (a : ObsArgsG (W key) v6IsOracle (V6OracleRel G) [] locals (.literal x :: es) h vs h' cs log) :
    ∃ vs', vs = .field x :: vs' ∧
      ObsArgsG (W key) v6IsOracle (V6OracleRel G) [] locals es h vs' h' cs log := by
  obtain ⟨_, vs', _, _, _, _, _, rfl, d, a', hc, hl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := d.literal_inv
  subst hc hl
  exact ⟨vs', rfl, a'⟩

private theorem fhObsArgsG_cons_var {key : ByteArray} {G : ByteOracleFn}
    {locals : Environment F Nat} {n : String} {v : SourceValue F} {es : List (Generic.Expr F)}
    {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (a : ObsArgsG (W key) v6IsOracle (V6OracleRel G) [] locals (.var n :: es) h vs h' cs log)
    (hlk : locals.find? (·.1 == n) = some (n, v)) :
    ∃ vs', vs = v :: vs' ∧
      ObsArgsG (W key) v6IsOracle (V6OracleRel G) [] locals es h vs' h' cs log := by
  obtain ⟨_, vs', _, _, _, _, _, rfl, d, a', hc, hl⟩ := a.cons_inv
  obtain ⟨l, rfl, rfl, rfl⟩ := d.var_inv
  rw [hlk] at l
  injection l with hp
  injection hp with _ hv
  subst hv hc hl
  exact ⟨vs', rfl, a'⟩

private theorem fhG_let_hint_pair_inv {key : ByteArray} (hsz : key.size < 2 ^ 64) {G : ByteOracleFn}
    {locals : Environment F Nat} {n1 n2 ch : String} {k0 k1 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG (W key) v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [.literal k0, .literal k1]) ch)
        rest) h r h' cs log) :
    ∃ (x1 x2 : F),
      ObsExprG (W key) v6IsOracle (V6OracleRel G) []
        ((n1, .field x1) :: (n2, .field x2) :: locals) rest h r h' cs log := by
  obtain ⟨_, _, _, _, _, _, _, dh, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, dk, ht, rfl⟩ := dh.hint_inv
  obtain ⟨_, ak, rfl⟩ := dk.tuple_inv
  obtain ⟨_, rfl, ak1⟩ := fhObsArgsG_cons_lit ak
  obtain ⟨_, rfl, ak2⟩ := fhObsArgsG_cons_lit ak1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ak2.nil_inv
  obtain ⟨v1, v2, hcv⟩ := Refine.Outer.hint_pair_fields
    (w := Refine.Outer.NarrowFixedHop.source key hsz)
    (by
      rw [Refine.Outer.NarrowFixedHop.source_world_eq key hsz]
      simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht)
  rw [hcv] at mt
  obtain ⟨vs, htv, hlen, ml⟩ := matchPattern_tuple_inv mt
  rcases vs with _ | ⟨v1', _ | ⟨v2', _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htv
  obtain ⟨rfl, rfl⟩ := htv
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  subst ml hc hl
  exact ⟨v1, v2, drest⟩

private theorem fhG_let_read_byte_stream_inv {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {G : ByteOracleFn} {locals : Environment F Nat}
    {outName idxName lenName : String} {tag xidx xlen : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG (W key) v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.bind outName)
        (.call "StarkIO::read_byte_stream" (some []) [.literal tag, .var idxName, .var lenName])
        rest) h r h' cs log)
    (hIdx : locals.find? (·.1 == idxName) = some (idxName, .field xidx))
    (hLen : locals.find? (·.1 == lenName) = some (lenName, .field xlen)) :
    ∃ (bytes : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field tag, .field xidx, .field xlen] h bytes m cs1 ∧
      ObsExprG (W key) v6IsOracle (V6OracleRel G) [] ((outName, bytes) :: locals) rest m r h' cs2 log ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨bytes, m, _, _, cs2, _, _, dc, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, _, _, ac, ev, hca, hla⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := fhObsArgsG_cons_lit ac
  obtain ⟨_, rfl, aa2⟩ := fhObsArgsG_cons_var aa1 hIdx
  obtain ⟨_, rfl, aa3⟩ := fhObsArgsG_cons_var aa2 hLen
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aa3.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  obtain ⟨evO, rfl⟩ := fh_drop_plain_log hsz ev
  subst hla hl
  have evA := fh_transfer_aggr key evO
  exact ⟨bytes, m, _, cs2, evA, drest,
    fun c hc' => by
      simp only [hc, hca, List.mem_append, List.mem_cons]
      exact .inl (.inr (.inr (narrow_to_aggr_obs_subset _ _ hc'))),
    fun c hc' => by simp [hc, hc']⟩

private theorem fhG_verify_tail_spec {G : ByteOracleFn} {fuel : Nat} {predKey cb : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    {locals : Environment F Nat} {kbytes cbytes r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hKeyBind : locals.find? (·.1 == "key_bytes") = some ("key_bytes", kbytes))
    (hkbRep : Refine.RepBytes h (ofBytes predKey.data.toList) kbytes)
    (hClBind : locals.find? (·.1 == "claims_bytes") = some ("claims_bytes", cbytes))
    (hcbRep : Refine.RepBytes h (ofBytes cb.data.toList) cbytes)
    (d : ObsExprG (W predKey) v6IsOracle (V6OracleRel G) [] locals
      Refine.Outer.NarrowFixedHop.fixedHopVerifyTail h r h' cs log)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    r = .tuple [] ∧
    (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ pb : ByteArray,
        verifyBatchBytesCoreGF G fuel 1 (ofBytes predKey.data.toList)
          (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
        (fuel ≤ 64 →
          verifyBatchBytesCoreG G 1 (ofBytes predKey.data.toList)
            (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (ofBytes predKey.data.toList)
            (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ log)) := by
  -- 1. read_system(key_bytes)
  obtain ⟨_, mSys, _, _, csAfterSys, _, _, dSys, mtSys, dLoadS, hcSys, hlSys⟩ := d.letValue_inv
  obtain ⟨_, _, _, _, _, _, aSys, evSys, _, hlSysC⟩ := dSys.call_inv
  obtain ⟨_, rfl, aSys1⟩ := fhObsArgsG_cons_var aSys hKeyBind
  obtain ⟨rfl, hmSysArg, rfl, rfl⟩ := aSys1.nil_inv
  rw [hmSysArg] at evSys
  rw [instanceName_plain_some] at evSys
  obtain ⟨evSysO, rfl⟩ := fh_drop_plain_log hsz evSys
  subst hlSysC hlSys
  obtain ⟨sysV, srestV, rfl, rfl⟩ := fh_matchPattern_pair_bind_inv mtSys
  -- 2. let Nil = *srest
  obtain ⟨_, mAfterS, _, _, csAfterNilS, _, _, dlS, mtNilS, dClLet, hcNilS, hlNilS⟩ := dLoadS.letValue_inv
  obtain ⟨_, dvsS, hldS⟩ := dlS.load_inv
  obtain ⟨lvsS, hmS, rfl, rfl⟩ := dvsS.var_inv
  rw [hmS] at hldS dClLet
  simp at lvsS; subst lvsS
  obtain ⟨vsNilS, hvNilS, hlenNilS, mlNilS⟩ := matchPattern_construct_inv mtNilS
  rcases vsNilS with _ | ⟨_, _⟩ <;> simp at hlenNilS
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hvNilS
  subst hvNilS
  simp [matchListWith, pure, Except.pure] at mlNilS
  subst mlNilS hlNilS
  obtain ⟨extSys, sysV', srestV', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines (fh_transfer_aggr predKey evSysO).erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil (fh_repBytes_nil_of_load_nil hrbS hldS)
  -- 3. read_claims(claims_bytes)
  obtain ⟨_, mCl, _, _, csAfterCl, _, _, dCl, mtCl, dLoadC, hcCl, hlCl⟩ := dClLet.letValue_inv
  obtain ⟨_, _, _, _, _, _, aCl, evCl, _, hlClC⟩ := dCl.call_inv
  have hClBind' : (("sys", sysV) :: ("srest", srestV) :: locals).find? (·.1 == "claims_bytes") =
      some ("claims_bytes", cbytes) := by simpa [List.find?] using hClBind
  obtain ⟨_, rfl, aCl1⟩ := fhObsArgsG_cons_var aCl hClBind'
  obtain ⟨rfl, hmClArg, rfl, rfl⟩ := aCl1.nil_inv
  rw [hmClArg] at evCl
  rw [instanceName_plain_some] at evCl
  obtain ⟨evClO, rfl⟩ := fh_drop_plain_log hsz evCl
  subst hlClC hlCl
  obtain ⟨claimsV, crestV, rfl, rfl⟩ := fh_matchPattern_pair_bind_inv mtCl
  -- 4. let Nil = *crest
  obtain ⟨_, mAfterC, _, _, csAfterNilC, _, _, dlC, mtNilC, dHint, hcNilC, hlNilC⟩ := dLoadC.letValue_inv
  obtain ⟨_, dvsC, hldC⟩ := dlC.load_inv
  obtain ⟨lvsC, hmC, rfl, rfl⟩ := dvsC.var_inv
  rw [hmC] at hldC dHint
  simp at lvsC; subst lvsC
  obtain ⟨vsNilC, hvNilC, hlenNilC, mlNilC⟩ := matchPattern_construct_inv mtNilC
  rcases vsNilC with _ | ⟨_, _⟩ <;> simp at hlenNilC
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hvNilC
  subst hvNilC
  simp [matchListWith, pure, Except.pure] at mlNilC
  subst mlNilC hlNilC
  have hcbRepM : Refine.RepBytes mSys (ofBytes cb.data.toList) cbytes := by
    obtain ⟨l, hl, hst⟩ := hcbRep
    exact ⟨l, hl, stream_mono extSys hst⟩
  obtain ⟨extCl, hClLaxOk, claimsV', crestV', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax (fh_transfer_aggr predKey evClO) hcbRepM
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil :=
    fh_repBytes_nil_of_load_nil hrbC hldC
  -- 5. hint + verify_batch_at
  obtain ⟨idx, len, dBat⟩ := fhG_let_hint_pair_inv hsz dHint
  obtain ⟨_, _, _, _, _, _, _, dBatB, mtBat, dUnit, hcBat, hlBat⟩ := dBat.letValue_inv
  obtain ⟨_, aBatB, apBat⟩ := dBatB.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dBatV, aBatB1, hcBatA, hlBatA⟩ := aBatB.cons_inv
  obtain ⟨_, _, _, csBat, lgBat, _, aBatV, evBat, hcBatV, hlBatV⟩ := dBatV.call_inv
  obtain ⟨_, rfl, aBatV1⟩ := fhObsArgsG_cons_var aBatV rfl
  obtain ⟨_, rfl, aBatV2⟩ := fhObsArgsG_cons_var aBatV1 rfl
  obtain ⟨_, rfl, aBatV3⟩ := fhObsArgsG_cons_var aBatV2 rfl
  obtain ⟨_, rfl, aBatV4⟩ := fhObsArgsG_cons_var aBatV3 rfl
  obtain ⟨rfl, hmBatArg, rfl, rfl⟩ := aBatV4.nil_inv
  rw [hmBatArg] at evBat
  obtain ⟨_, rfl, aBatB2⟩ := fhObsArgsG_cons_lit aBatB1
  obtain ⟨rfl, hmBatB, rfl, rfl⟩ := aBatB2.nil_inv
  obtain ⟨hbat1, rfl⟩ := Builtin.assertEq_inv apBat
  subst hbat1
  rw [instanceName_plain_some] at evBat
  have hmtBat := matchPattern_wildcard_inv mtBat; subst hmtBat
  obtain ⟨_, aUnit, rfl⟩ := dUnit.tuple_inv
  obtain ⟨rfl, hmUnit, rfl, rfl⟩ := aUnit.nil_inv
  subst hlBatV hlBatA hlBat
  simp only [List.append_nil] at evBat ⊢
  rw [← hmBatB, ← hmUnit] at evBat
  have hsubBat : csBat ⊆ cs := by
    intro c hc
    have h1 : c ∈ csAfterNilC := by simp [hcBat, hcBatA, hcBatV, hc]
    have h2 : c ∈ csAfterCl := by simp [hcNilC, h1]
    have h3 : c ∈ csAfterNilS := by simp [hcCl, h2]
    have h4 : c ∈ csAfterSys := by simp [hcNilS, h3]
    simp [hcSys, h4]
  have evBatN := fixedHop_to_narrow_obsG predKey evBat fh_isNarrowBase_verify_batch_at
  refine ⟨trivial, hSysOk, hClLaxOk, hClLaxRest, fun hcb35 => ?_⟩
  have hcl35 : cb.data.toList.length < 2 ^ 35 := by rw [Array.length_toList]; exact hcb35
  have hClEq : readClaims (ofBytes cb.data.toList) =
      Refine.SysDes.readClaimsLax (ofBytes cb.data.toList) :=
    Refine.SysDes.readClaims_of_lax hClLaxOk hClLaxRest hcl35
  have hClOk : (readClaims (ofBytes cb.data.toList)).ok = 1 := by rw [hClEq]; exact hClLaxOk
  have hClRep : Refine.RepU64ListList mCl (readClaims (ofBytes cb.data.toList)).val claimsV := by
    rw [hClEq]; exact hClLaxRep
  have hClTotal : Refine.StarkVerifier.ClaimsTotalOk (readClaims (ofBytes cb.data.toList)).val (2 ^ 32) := by
    rw [hClEq]; exact Refine.StarkVerifier.claimsTotalOk_of_readClaimsLax hClLaxOk hClLaxRest hcl35
  obtain ⟨-, -, pb, hcoreF, hle64⟩ := RefineG.Narrow.verify_batch_at_narrow_coreGF
    (fuel := fuel) hSysOk hClOk (Refine.repSys_mono extCl hSysRep) hClRep hClTotal evBatN
    (hb.mono hsubBat) (hsamp.mono fun c hc => hsubBat hc)
  exact ⟨pb, hcoreF, hle64⟩

/-! ## Section 4: Top-Level `FixedHop::verify_root` & `FixedHop::verify_pinned` Refinements -/

private theorem verifyRootBytesGWithLog_snd_eq_core_fh {G : ByteOracleFn}
    {kb cb pb : ByteList} :
    (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb).2 =
    (verifyBatchBytesCoreGWithLog G 1 kb cb pb).2 := by
  unfold verifyRootBytesGWithLog verifyRootBytesWithFloorGWithLog verifyBatchBytesCoreGWithLog
  dsimp only
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem verifyRootBytesG_and_log_of_core_fh {G : ByteOracleFn}
    {stmtDig : Digest8} {kb cb pb : ByteArray}
    (hkb : kb.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64)
    (hstmt : digest8OfWords
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) = stmtDig)
    (hcore : verifyBatchBytesCoreG G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) :
    verifyRootBytesG G 0 0 0 0 0 0 0 0
      (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
      (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
    (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
      (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
      (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 =
    (verifyBatchBytesCoreGWithLog G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 := by
  have hkbL : byteListLen (ofBytes kb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hkb; omega
  have hcbL : byteListLen (ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hcb; omega
  have hlt := (CompressWrapSpec.computeStatementDigest_eq_pure
    (Refine.Transcript.validBytes_ofBytes kb.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb.data.toList) hkbL hcbL).2
  have hword : ∀ (stmtW : Digest32Words) (i : Fin 8) (w : Nat),
      digest8OfWords stmtW = stmtDig → w < 2 ^ 32 →
      digest8OfWords stmtW i = (w : F) → (stmtDig i).val = w := by
    intro stmtW i w hst hw hi
    rw [← hst, hi]
    have hm : w < MultiStark.modulus := lt_trans hw (by decide)
    exact ZMod.val_natCast_of_lt hm
  have hdig : ∀ (stmtW : Digest32Words),
      digest8OfWords stmtW = stmtDig →
      (∀ w ∈ CompressWrapSpec.digest32WordsToList stmtW, w < 2 ^ 32) →
      (stmtDig 0).val = stmtW.w0 ∧ (stmtDig 1).val = stmtW.w1 ∧
      (stmtDig 2).val = stmtW.w2 ∧ (stmtDig 3).val = stmtW.w3 ∧
      (stmtDig 4).val = stmtW.w4 ∧ (stmtDig 5).val = stmtW.w5 ∧
      (stmtDig 6).val = stmtW.w6 ∧ (stmtDig 7).val = stmtW.w7 := by
    intro stmtW hst hlt'
    refine ⟨hword stmtW 0 stmtW.w0 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 1 stmtW.w1 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 2 stmtW.w2 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 3 stmtW.w3 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 4 stmtW.w4 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 5 stmtW.w5 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 6 stmtW.w6 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 7 stmtW.w7 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl⟩
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hdig _ hstmt hlt
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  exact ⟨WireBridgeG.OuterHopWeak.verifyRootBytesG_of_core G hcore,
    verifyRootBytesGWithLog_snd_eq_core_fh⟩

set_option maxHeartbeats 2000000 in
/-- **Oracle-parametric refinement of `FixedHop::verify_root(reserved, stmtDig)` at arbitrary
oracle `G`, sampler fuel `fuel`, and predecessor verifying key `predKey` (`predKey.size < 2 ^ 64`).** -/
theorem verify_root_fixedHop_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 (W predKey) G MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls log)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel calls) :
    reserved = (fun _ => 0) ∧
    ∃ (cb : ByteArray) (sd cd stmtW : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = stmtW ∧
      digest8OfWords stmtW = stmtDig ∧
      packDigest8V05 (AddressV05.blake3Pure
        (ByteArray.mk (Ix.Cert.AiurCompression.compressWrapPreimage
          (AddressV05.blake3Pure predKey).hash.data.toList
          (AddressV05.blake3Pure cb).hash.data.toList).toArray)) = stmtDig ∧
      (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyBatchBytesCoreGF G fuel 1 (ofBytes predKey.data.toList)
            (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          verifyMultiStarkProofPureGF G fuel sd cd
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          (fuel ≤ 64 →
            verifyBatchBytesCoreG G 1 (ofBytes predKey.data.toList)
              (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            verifyMultiStarkProofPureG G sd cd
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            verifyRootBytesG G 0 0 0 0 0 0 0 0
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (ofBytes predKey.data.toList)
              (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ log) ∧
            (∀ e ∈ (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2,
              e ∈ log))) := by
  have hw := Refine.Outer.NarrowFixedHop.source_world_eq predKey hsz
  have body := (hw.symm ▸ ob).function_inv (s := Refine.Outer.NarrowFixedHop.source predKey hsz)
    (Refine.Outer.NarrowFixedHop.verify_root_lookup predKey) fixedHop_verify_root_noControl rfl
  rw [hw] at body
  simp only [Refine.Outer.NarrowFixedHop.FixedHop.verify_root, List.map, List.zip] at body
  -- 1. assert_eq!(reserved, [0; 8])
  obtain ⟨_, _, _, _, csAfterRes, _, _, dRes, mtRes, dHintC, hcRes, hlRes⟩ := body.letValue_inv
  obtain ⟨_, aRes, apRes⟩ := dRes.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dVarRes, aRes1, _, hlResA⟩ := aRes.cons_inv
  obtain ⟨lvr, hlkR, rfl, rfl⟩ := dVarRes.var_inv
  simp at lvr; subst lvr
  obtain ⟨_, _, _, _, _, _, _, rfl, dRep0, aRes2, _, hlResB⟩ := aRes1.cons_inv
  obtain ⟨_, dLit0, rfl⟩ := dRep0.repeat_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dLit0.literal_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aRes2.nil_inv
  obtain ⟨hResEq, rfl⟩ := Builtin.assertEq_inv apRes
  subst hlResB hlResA hlRes
  have hResZero : reserved = fun _ => 0 := fh_digest8_eq_zero_of_repeat hResEq
  have hmtRes := matchPattern_wildcard_inv mtRes; subst hmtRes
  -- 2–3. read claims_bytes
  obtain ⟨cidx, clen, dRbs⟩ := fhG_let_hint_pair_inv hsz dHintC
  obtain ⟨cbytes, m1, csRbs, csAfterRbs, evRbs, dHashC, hsubRbs, hsubAfterRbs⟩ :=
    fhG_let_read_byte_stream_inv hsz dRbs rfl rfl
  have hsubRbsAll : csRbs ⊆ calls := fun c hc => by simp [hcRes, hsubRbs hc]
  obtain ⟨eRbs, lCl, hlClLen, hstCl⟩ := read_byte_stream_bounded evRbs (hb.mono hsubRbsAll)
  let cb : ByteArray := ⟨lCl.toArray⟩
  have hcbToList : cb.data.toList = lCl := by simp [cb]
  have hcbSize : cb.size ≤ 8 * Refine.callBound + 7 := by
    simpa [cb, ByteArray.size] using hlClLen
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hlCl64 : lCl.length < 2 ^ 64 := lt_of_le_of_lt hlClLen (by decide)
  -- 4. claims_digest = Blake3::hash(claims_bytes)
  obtain ⟨cdV, m2, _, _, csAfterHashC, _, _, dHashCExpr, mtHashC, dKeyBytes, hcHashC, hlHashC⟩ :=
    dHashC.letValue_inv
  obtain ⟨_, _, _, _, _, _, aHashC, evHashC, _, hlHashCC⟩ := dHashCExpr.call_inv
  obtain ⟨_, rfl, aHashC1⟩ := fhObsArgsG_cons_var aHashC rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aHashC1.nil_inv
  rw [instanceName_plain_some] at evHashC
  obtain ⟨evHashCO, rfl⟩ := fh_drop_plain_log hsz evHashC
  subst hlHashCC hlHashC
  have evHashCA := Refine.Outer.NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashCO
  obtain ⟨eHashC, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evHashCA.erase hstCl
  have hmtHashC := matchPattern_bind_inv mtHashC; subst hmtHashC
  have hcvCl : IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel lCl) =
      cvV (blake3HashBytes (ofBytes cb.data.toList)) := by
    rw [hcbToList, ← Refine.Aggregation.digest32ToCV_blake3HashBytes lCl hlCl64]
  -- 5. key_bytes = skip_bytes(key_stream(0, KEY_WORDS), KEY_OFFSET)
  obtain ⟨kbytes, mKey, _, _, csAfterKey, _, _, dKeyExpr, mtKey, dHashK, hcKey, hlKey⟩ :=
    dKeyBytes.letValue_inv
  obtain ⟨_, _, _, _, _, _, aSkip, evSkip, _, hlSkip⟩ := dKeyExpr.call_inv
  obtain ⟨sraw, mStream, _, _, _, _, _, rfl, dStream, aSkip1, _, hlStr1⟩ := aSkip.cons_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dOff, aSkip2, _, hlOff⟩ := aSkip1.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dOff.global_literal_inv
    (by simpa [Generic.Ty.subst] using Refine.Outer.NarrowFixedHop.constant_key_offset predKey)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aSkip2.nil_inv
  obtain ⟨_, _, _, _, _, _, aStream, evStream, _, hlStrC⟩ := dStream.call_inv
  obtain ⟨_, rfl, aStream1⟩ := fhObsArgsG_cons_lit aStream
  obtain ⟨_, _, _, _, _, _, _, rfl, dWords, aStream2, _, hlWords⟩ := aStream1.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dWords.global_literal_inv
    (by simpa [Generic.Ty.subst] using Refine.Outer.NarrowFixedHop.constant_key_words predKey)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aStream2.nil_inv
  rw [instanceName_plain_some] at evStream evSkip
  obtain ⟨eKey, -, hstKey, rfl, rfl⟩ := key_bytes_stream_refinesG hsz evStream evSkip
  subst hlWords hlStrC hlOff hlStr1 hlSkip hlKey
  have hmtKey := matchPattern_bind_inv mtKey; subst hmtKey
  -- 6. computed_key_digest = Blake3::hash(key_bytes)
  obtain ⟨ckdV, mHashK, _, _, csAfterHashK, _, _, dHashKExpr, mtHashK, dAsKey, hcHashK, hlHashK⟩ :=
    dHashK.letValue_inv
  obtain ⟨_, _, _, _, _, _, aHashK, evHashK, _, hlHashKC⟩ := dHashKExpr.call_inv
  obtain ⟨_, rfl, aHashK1⟩ := fhObsArgsG_cons_var aHashK rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aHashK1.nil_inv
  rw [instanceName_plain_some] at evHashK
  obtain ⟨evHashKO, rfl⟩ := fh_drop_plain_log hsz evHashK
  subst hlHashKC hlHashK
  have evHashKA := Refine.Outer.NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashKO
  obtain ⟨eHashK, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evHashKA.erase hstKey
  have hmtHashK := matchPattern_bind_inv mtHashK; subst hmtHashK
  have hcvKey : IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel predKey.data.toList) =
      cvV (blake3HashBytes (ofBytes predKey.data.toList)) := by
    rw [← Refine.Aggregation.digest32ToCV_blake3HashBytes predKey.data.toList
      (by rw [Array.length_toList]; exact hsz)]
  -- 7. assert_eq!(pack_digest(computed_key_digest), pack_digest(FixedHop::key_digest()))
  obtain ⟨_, mAsKey, _, _, csAfterAsKey, _, _, dAsKeyExpr, mtAsKey, dStmt, hcAsKey, hlAsKey⟩ :=
    dAsKey.letValue_inv
  obtain ⟨_, aAsKey, apAsKey⟩ := dAsKeyExpr.builtin_inv
  obtain ⟨_, mPackK1, _, _, _, _, _, rfl, dPackK1, aAsKey1, _, hlAsKey1⟩ := aAsKey.cons_inv
  obtain ⟨_, _, _, _, _, _, aPackK1, evPackK1, _, hlPk1⟩ := dPackK1.call_inv
  obtain ⟨_, rfl, aPackK1a⟩ := fhObsArgsG_cons_var aPackK1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aPackK1a.nil_inv
  obtain ⟨_, mPackK2, _, _, _, _, _, rfl, dPackK2, aAsKey2, _, hlAsKey2⟩ := aAsKey1.cons_inv
  obtain ⟨_, _, _, _, _, _, aPackK2, evPackK2, _, hlPk2⟩ := dPackK2.call_inv
  obtain ⟨_, mKd2, _, _, _, _, _, rfl, dKd2, aPackK2a, _, hlKd2a⟩ := aPackK2.cons_inv
  obtain ⟨_, _, _, _, _, _, aKd2, evKd2, _, hlKd2⟩ := dKd2.call_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aKd2.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aPackK2a.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aAsKey2.nil_inv
  obtain ⟨-, rfl⟩ := Builtin.assertEq_inv apAsKey
  obtain ⟨evPk1O, rfl⟩ := fh_drop_plain_log hsz evPackK1
  obtain ⟨evPk2O, rfl⟩ := fh_drop_plain_log hsz evPackK2
  obtain ⟨evKd2O, rfl⟩ := fh_drop_plain_log hsz evKd2
  subst hlKd2 hlKd2a hlPk2 hlAsKey2 hlPk1 hlAsKey1 hlAsKey
  have eAsKey : Heap.Extends _ _ :=
    evPk1O.heap_extends.trans (evKd2O.heap_extends.trans evPk2O.heap_extends)
  have hmtAsKey := matchPattern_wildcard_inv mtAsKey; subst hmtAsKey
  -- 8. bytes = CompressWrap::statement_bytes(computed_key_digest, claims_digest)
  obtain ⟨bytesV, m3, _, _, csAfterStmt, _, _, dStmtExpr, mtStmt, dAssertStmt, hcStmt, hlStmt⟩ :=
    dStmt.letValue_inv
  obtain ⟨_, _, _, _, _, _, aStmt, evStmt, _, hlStmtC⟩ := dStmtExpr.call_inv
  obtain ⟨_, rfl, aStmt1⟩ := fhObsArgsG_cons_var aStmt rfl
  obtain ⟨_, rfl, aStmt2⟩ := fhObsArgsG_cons_var aStmt1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aStmt2.nil_inv
  rw [instanceName_plain_some] at evStmt
  rw [hcvKey, hcvCl] at evStmt
  obtain ⟨eStmt, hRepPre, rfl⟩ := statement_bytes_refinesG hsz evStmt
  subst hlStmtC hlStmt
  have hmtStmt := matchPattern_bind_inv mtStmt; subst hmtStmt
  -- 9. assert_eq!(pack_digest(hash(bytes)), statement_digest)
  obtain ⟨_, m5, _, _, csTail, _, _, dAsStmt, mtAsStmt, dTail, hcAsStmt, hlAsStmt⟩ :=
    dAssertStmt.letValue_inv
  obtain ⟨_, aAsStmt, apAsStmt⟩ := dAsStmt.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dPack, aAsStmt1, _, hlAsStmt1⟩ := aAsStmt.cons_inv
  obtain ⟨_, _, _, _, _, _, aPack, evPack, _, hlPack⟩ := dPack.call_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dHashP, aPack1, _, hlPack1⟩ := aPack.cons_inv
  obtain ⟨_, _, _, _, _, _, aHashP, evHashP, _, hlHashP⟩ := dHashP.call_inv
  obtain ⟨_, rfl, aHashP1⟩ := fhObsArgsG_cons_var aHashP rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aHashP1.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aPack1.nil_inv
  obtain ⟨_, rfl, aAsStmt2⟩ := fhObsArgsG_cons_var aAsStmt1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aAsStmt2.nil_inv
  obtain ⟨hStmtEq, rfl⟩ := Builtin.assertEq_inv apAsStmt
  subst hStmtEq
  rw [instanceName_plain_some] at evHashP evPack
  obtain ⟨evHashPO, rfl⟩ := fh_drop_plain_log hsz evHashP
  obtain ⟨evPackO, rfl⟩ := fh_drop_plain_log hsz evPack
  subst hlHashP hlPack1 hlPack hlAsStmt1 hlAsStmt
  obtain ⟨lPre, hlPreEq, hstPre⟩ := hRepPre
  have hlPre64 : lPre.length < 2 ^ 64 := by
    have h84 : lPre.length = 84 := by
      have := congrArg byteListLen hlPreEq
      rw [byteListLen_ofBytes, CompressWrapSpec.statementPreimage_length] at this
      exact this.symm
    omega
  obtain ⟨ePack, hStmtWV⟩ := Refine.Aggregation.pack_hash_spec hstPre hlPre64
    (Refine.Outer.NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashPO).erase
    (fh_transfer_aggr predKey evPackO).erase
  rw [← hlPreEq] at hStmtWV
  have hStmtDig :
      digest8OfWords (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList)) =
        stmtDig := fh_digest8OfWords_of_digestWV_eq hStmtWV
  have hmtAsStmt := matchPattern_wildcard_inv mtAsStmt; subst hmtAsStmt
  -- 10. Shared `fixedHopVerifyTail`
  simp only [List.nil_append] at dTail ⊢
  have hsubTail : csTail ⊆ calls := by
    intro c hc
    have h1 : c ∈ csAfterStmt := by simp [hcAsStmt, hc]
    have h2 : c ∈ csAfterAsKey := by simp [hcStmt, h1]
    have h3 : c ∈ csAfterHashK := by simp [hcAsKey, h2]
    have h4 : c ∈ csAfterKey := by simp [hcHashK, h3]
    have h5 : c ∈ csAfterHashC := by simp [hcKey, h4]
    have h6 : c ∈ csAfterRbs := by simp [hcHashC, h5]
    have h7 : c ∈ csAfterRes := hsubAfterRbs h6
    simp [hcRes, h7]
  have eKeyToM5 : Heap.Extends _ _ := eHashK.trans (eAsKey.trans (eStmt.trans ePack))
  have hkbRepM5 : Refine.RepBytes m5 (ofBytes predKey.data.toList) kbytes :=
    ⟨predKey.data.toList, rfl, stream_mono eKeyToM5 hstKey⟩
  have hcbRepM5 : Refine.RepBytes m5 (ofBytes cb.data.toList) cbytes :=
    ⟨lCl, by rw [hcbToList], stream_mono (eHashC.trans (eKey.trans eKeyToM5)) hstCl⟩
  obtain ⟨-, hSysOk, hClLaxOk, hClLaxRest, hCore⟩ :=
    fhG_verify_tail_spec hsz (by rfl) hkbRepM5 (by rfl) hcbRepM5 dTail
      (hb.mono hsubTail) (hsamp.mono fun c hc => hsubTail hc)
  let sd := packDigest (blake3HashBytes (ofBytes predKey.data.toList))
  let cd := packDigest (blake3HashBytes (ofBytes cb.data.toList))
  let stmtW := computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList)
  refine ⟨hResZero, cb, sd, cd, stmtW, hcbSize, rfl, rfl, rfl, hStmtDig,
    (packDigest8_compressWrapPreimage_eq hsz hcb64).trans hStmtDig,
    hSysOk, hClLaxOk, hClLaxRest, fun hcb35 => ?_⟩
  obtain ⟨pb, hcoreF, hle64⟩ := hCore hcb35
  have hpureF : verifyMultiStarkProofPureGF G fuel sd cd
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureGF verifyMultiStarkProofWithFloorGF
    simp [sd, cd, digestWordsEqNat_self, hcoreF]
  refine ⟨pb, hcoreF, hpureF, fun h64 => ?_⟩
  obtain ⟨hcoreG, hlogCore⟩ := hle64 h64
  have hpureG : verifyMultiStarkProofPureG G sd cd
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG
    simp [sd, cd, digestWordsEqNat_self, hcoreG]
  obtain ⟨hrootG, hrootLogEq⟩ := verifyRootBytesG_and_log_of_core_fh hsz hcb64 hStmtDig hcoreG
  refine ⟨hcoreG, hpureG, hrootG, hlogCore, fun e he => ?_⟩
  rw [hrootLogEq] at he
  exact hlogCore e he

/-- **Strict fuel-64 refinement of `FixedHop::verify_root`** hitting `verifyRootBytesG G = 1`
and `CallsLogged` against `oracleTraceToLog log`. -/
theorem verify_root_fixedHop_narrow_strict64G {G : ByteOracleFn}
    {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 (W predKey) G MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls log)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    reserved = (fun _ => 0) ∧
    ∃ (cb : ByteArray) (stmtW : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = stmtW ∧
      digest8OfWords stmtW = stmtDig ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyRootBytesG G 0 0 0 0 0 0 0 0
            (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
            (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) := by
  obtain ⟨hres, cb, _, _, stmtW, hcb, _, _, hstmt, hstmtDig, _, _, _, _, hacc⟩ :=
    verify_root_fixedHop_narrow_refinesGF hsz ob hb h64
  refine ⟨hres, cb, stmtW, hcb, hstmt, hstmtDig, fun h35 => ?_⟩
  obtain ⟨pb, -, -, hle⟩ := hacc h35
  obtain ⟨-, -, hroot, -, hlog⟩ := hle (le_refl 64)
  exact ⟨pb, hroot, obsFnG_v6_callsLogged_of_subset ob hlog⟩

/-- **Prepared-world strict fuel-64 refinement of `FixedHop::verify_root`**. -/
theorem verify_root_fixedHop_narrow_prepared_strict64G {G : ByteOracleFn}
    {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 prepared.environment.source.world G
      MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls log)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    reserved = (fun _ => 0) ∧
    ∃ (cb : ByteArray) (stmtW : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = stmtW ∧
      digest8OfWords stmtW = stmtDig ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyRootBytesG G 0 0 0 0 0 0 0 0
            (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
            (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) :=
  verify_root_fixedHop_narrow_strict64G hsz (hm.world_eq ▸ ob) hb h64

set_option maxHeartbeats 2000000 in
/-- **Oracle-parametric refinement of `FixedHop::verify_pinned(a, b)` at arbitrary oracle `G`,
sampler fuel `fuel`, and predecessor verifying key `predKey` (`predKey.size < 2 ^ 64`).** -/
theorem verify_pinned_fixedHop_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64) {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 (W predKey) G MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls log)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel calls) :
    ∃ (cb : ByteArray) (sd cd : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure predKey) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyBatchBytesCoreGF G fuel 1 (ofBytes predKey.data.toList)
            (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          verifyMultiStarkProofPureGF G fuel sd cd
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          (fuel ≤ 64 →
            verifyBatchBytesCoreG G 1 (ofBytes predKey.data.toList)
              (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            verifyMultiStarkProofPureG G sd cd
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (ofBytes predKey.data.toList)
              (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ log) ∧
            (∀ e ∈ (verifyMultiStarkProofPureGWithLog G sd cd (ofBytes predKey.data.toList)
              (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ log))) := by
  have hw := Refine.Outer.NarrowFixedHop.source_world_eq predKey hsz
  have body := (hw.symm ▸ ob).function_inv (s := Refine.Outer.NarrowFixedHop.source predKey hsz)
    (Refine.Outer.NarrowFixedHop.verify_pinned_lookup predKey) fixedHop_verify_pinned_noControl rfl
  rw [hw] at body
  simp only [Refine.Outer.NarrowFixedHop.FixedHop.verify_pinned, List.map, List.zip] at body
  -- 1. key_bytes
  obtain ⟨kbytes, mKey, _, _, csAfterKey, _, _, dKeyExpr, mtKey, dHashK, hcKey, hlKey⟩ :=
    body.letValue_inv
  obtain ⟨_, _, _, _, _, _, aSkip, evSkip, _, hlSkip⟩ := dKeyExpr.call_inv
  obtain ⟨sraw, mStream, _, _, _, _, _, rfl, dStream, aSkip1, _, hlStr1⟩ := aSkip.cons_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dOff, aSkip2, _, hlOff⟩ := aSkip1.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dOff.global_literal_inv
    (by simpa [Generic.Ty.subst] using Refine.Outer.NarrowFixedHop.constant_key_offset predKey)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aSkip2.nil_inv
  obtain ⟨_, _, _, _, _, _, aStream, evStream, _, hlStrC⟩ := dStream.call_inv
  obtain ⟨_, rfl, aStream1⟩ := fhObsArgsG_cons_lit aStream
  obtain ⟨_, _, _, _, _, _, _, rfl, dWords, aStream2, _, hlWords⟩ := aStream1.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dWords.global_literal_inv
    (by simpa [Generic.Ty.subst] using Refine.Outer.NarrowFixedHop.constant_key_words predKey)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aStream2.nil_inv
  rw [instanceName_plain_some] at evStream evSkip
  obtain ⟨eKey, -, hstKey, rfl, rfl⟩ := key_bytes_stream_refinesG hsz evStream evSkip
  subst hlWords hlStrC hlOff hlStr1 hlSkip hlKey
  have hmtKey := matchPattern_bind_inv mtKey; subst hmtKey
  -- 2. computed_key_digest
  obtain ⟨ckdV, mHashK, _, _, csAfterHashK, _, _, dHashKExpr, mtHashK, dPackKLet, hcHashK, hlHashK⟩ :=
    dHashK.letValue_inv
  obtain ⟨_, _, _, _, _, _, aHashK, evHashK, _, hlHashKC⟩ := dHashKExpr.call_inv
  obtain ⟨_, rfl, aHashK1⟩ := fhObsArgsG_cons_var aHashK rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aHashK1.nil_inv
  rw [instanceName_plain_some] at evHashK
  obtain ⟨evHashKO, rfl⟩ := fh_drop_plain_log hsz evHashK
  subst hlHashKC hlHashK
  have hmtHashK := matchPattern_bind_inv mtHashK; subst hmtHashK
  -- 3. packed_key_digest
  obtain ⟨pkdV, mPackK, _, _, csAfterPackK, _, _, dPackKExpr, mtPackK, dAsKey, hcPackK, hlPackK⟩ :=
    dPackKLet.letValue_inv
  obtain ⟨_, _, _, _, _, _, aPackK, evPackK, _, hlPackKC⟩ := dPackKExpr.call_inv
  obtain ⟨_, rfl, aPackK1⟩ := fhObsArgsG_cons_var aPackK rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aPackK1.nil_inv
  rw [instanceName_plain_some] at evPackK
  obtain ⟨evPackKO, rfl⟩ := fh_drop_plain_log hsz evPackK
  subst hlPackKC hlPackK
  obtain ⟨eKeyHP, hPkdWV⟩ := Refine.Aggregation.pack_hash_spec hstKey
    (by rw [Array.length_toList]; exact hsz)
    (Refine.Outer.NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashKO).erase
    (fh_transfer_aggr predKey evPackKO).erase
  have hmtPackK := matchPattern_bind_inv mtPackK; subst hmtPackK
  -- 4. assert_eq!(packed_key_digest, pack_digest(FixedHop::key_digest()))
  obtain ⟨_, mAsKey, _, _, csAfterAsKey, _, _, dAsKeyExpr, mtAsKey, dAsVk, hcAsKey, hlAsKey⟩ :=
    dAsKey.letValue_inv
  obtain ⟨_, aAsKey, apAsKey⟩ := dAsKeyExpr.builtin_inv
  obtain ⟨_, rfl, aAsKey1⟩ := fhObsArgsG_cons_var aAsKey rfl
  obtain ⟨_, mPackK2, _, _, _, _, _, rfl, dPackK2, aAsKey2, _, hlAsKey2⟩ := aAsKey1.cons_inv
  obtain ⟨_, _, _, _, _, _, aPackK2, evPackK2, _, hlPk2⟩ := dPackK2.call_inv
  obtain ⟨_, mKd2, _, _, _, _, _, rfl, dKd2, aPackK2a, _, hlKd2a⟩ := aPackK2.cons_inv
  obtain ⟨_, _, _, _, _, _, aKd2, evKd2, _, hlKd2⟩ := dKd2.call_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aKd2.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aPackK2a.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aAsKey2.nil_inv
  obtain ⟨-, rfl⟩ := Builtin.assertEq_inv apAsKey
  obtain ⟨evPk2O, rfl⟩ := fh_drop_plain_log hsz evPackK2
  obtain ⟨evKd2O, rfl⟩ := fh_drop_plain_log hsz evKd2
  subst hlKd2 hlKd2a hlPk2 hlAsKey2 hlAsKey
  have eAsKey : Heap.Extends _ _ := evKd2O.heap_extends.trans evPk2O.heap_extends
  have hmtAsKey := matchPattern_wildcard_inv mtAsKey; subst hmtAsKey
  -- 5. assert_eq!(packed_key_digest, inner_vk_digest)
  obtain ⟨_, m1, _, _, csAfterVk, _, _, dVk, mtVk, dHintC, hcVk, hlVk⟩ := dAsVk.letValue_inv
  obtain ⟨_, aVk, apVk⟩ := dVk.builtin_inv
  obtain ⟨_, rfl, aVk1⟩ := fhObsArgsG_cons_var aVk rfl
  obtain ⟨_, rfl, aVk2⟩ := fhObsArgsG_cons_var aVk1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aVk2.nil_inv
  obtain ⟨hVkEq, rfl⟩ := Builtin.assertEq_inv apVk
  subst hlVk
  have hVkWV : IxVM.Refinement.digest8Value a =
      Refine.Aggregation.digestWV (packDigest (blake3HashBytes (ofBytes predKey.data.toList))) :=
    hVkEq.symm.trans hPkdWV
  have hsdA : digest8OfWords (packDigest (blake3HashBytes (ofBytes predKey.data.toList))) = a :=
    fh_digest8OfWords_of_digestWV_eq hVkWV
  have hpkA : packDigest8V05 (AddressV05.blake3Pure predKey) = a := by
    rw [packDigest8_blake3Pure_eq predKey hsz]
    exact hsdA
  have hmtVk := matchPattern_wildcard_inv mtVk; subst hmtVk
  -- 6–7. read claims_bytes
  obtain ⟨cidx, clen, dRbs⟩ := fhG_let_hint_pair_inv hsz dHintC
  obtain ⟨cbytes, m2, csRbs, csAfterRbs, evRbs, dHashC, hsubRbs, hsubAfterRbs⟩ :=
    fhG_let_read_byte_stream_inv hsz dRbs rfl rfl
  have hsubRbsAll : csRbs ⊆ calls := by
    intro c hc
    have h1 : c ∈ csAfterVk := hsubRbs hc
    have h2 : c ∈ csAfterAsKey := by simp [hcVk, h1]
    have h3 : c ∈ csAfterPackK := by simp [hcAsKey, h2]
    have h4 : c ∈ csAfterHashK := by simp [hcPackK, h3]
    have h5 : c ∈ csAfterKey := by simp [hcHashK, h4]
    simp [hcKey, h5]
  obtain ⟨eRbs, lCl, hlClLen, hstCl⟩ := read_byte_stream_bounded evRbs (hb.mono hsubRbsAll)
  let cb : ByteArray := ⟨lCl.toArray⟩
  have hcbToList : cb.data.toList = lCl := by simp [cb]
  have hcbSize : cb.size ≤ 8 * Refine.callBound + 7 := by
    simpa [cb, ByteArray.size] using hlClLen
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hlCl64 : lCl.length < 2 ^ 64 := lt_of_le_of_lt hlClLen (by decide)
  -- 8. claims_digest
  obtain ⟨cdV, m3, _, _, csAfterHashC, _, _, dHashCExpr, mtHashC, dAssertCl, hcHashC, hlHashC⟩ :=
    dHashC.letValue_inv
  obtain ⟨_, _, _, _, _, _, aHashC, evHashC, _, hlHashCC⟩ := dHashCExpr.call_inv
  obtain ⟨_, rfl, aHashC1⟩ := fhObsArgsG_cons_var aHashC rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aHashC1.nil_inv
  rw [instanceName_plain_some] at evHashC
  obtain ⟨evHashCO, rfl⟩ := fh_drop_plain_log hsz evHashC
  subst hlHashCC hlHashC
  have hmtHashC := matchPattern_bind_inv mtHashC; subst hmtHashC
  -- 9. assert_eq!(pack_digest(claims_digest), claims_digest_words)
  obtain ⟨_, m4, _, _, csTail, _, _, dAsCl, mtAsCl, dTail, hcAsCl, hlAsCl⟩ :=
    dAssertCl.letValue_inv
  obtain ⟨_, aAsCl, apAsCl⟩ := dAsCl.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, dPackC, aAsCl1, _, hlAsCl1⟩ := aAsCl.cons_inv
  obtain ⟨_, _, _, _, _, _, aPackC, evPackC, _, hlPackC⟩ := dPackC.call_inv
  obtain ⟨_, rfl, aPackC1⟩ := fhObsArgsG_cons_var aPackC rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aPackC1.nil_inv
  obtain ⟨_, rfl, aAsCl2⟩ := fhObsArgsG_cons_var aAsCl1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aAsCl2.nil_inv
  obtain ⟨hClDigEq, rfl⟩ := Builtin.assertEq_inv apAsCl
  subst hClDigEq
  rw [instanceName_plain_some] at evPackC
  obtain ⟨evPackCO, rfl⟩ := fh_drop_plain_log hsz evPackC
  subst hlPackC hlAsCl1 hlAsCl
  obtain ⟨eClHP, hClWV⟩ := Refine.Aggregation.pack_hash_spec hstCl hlCl64
    (Refine.Outer.NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashCO).erase
    (fh_transfer_aggr predKey evPackCO).erase
  have hcdB : digest8OfWords (packDigest (blake3HashBytes (ofBytes cb.data.toList))) = b := by
    rw [hcbToList]; exact fh_digest8OfWords_of_digestWV_eq hClWV
  have hcbB : packDigest8V05 (AddressV05.blake3Pure cb) = b := by
    rw [packDigest8_blake3Pure_eq cb hcb64]; exact hcdB
  have hmtAsCl := matchPattern_wildcard_inv mtAsCl; subst hmtAsCl
  -- 10. Shared `fixedHopVerifyTail`
  simp only [List.nil_append] at dTail ⊢
  have hsubTail : csTail ⊆ calls := by
    intro c hc
    have h1 : c ∈ csAfterHashC := by simp [hcAsCl, hc]
    have h2 : c ∈ csAfterRbs := by simp [hcHashC, h1]
    have h3 : c ∈ csAfterVk := hsubAfterRbs h2
    have h4 : c ∈ csAfterAsKey := by simp [hcVk, h3]
    have h5 : c ∈ csAfterPackK := by simp [hcAsKey, h4]
    have h6 : c ∈ csAfterHashK := by simp [hcPackK, h5]
    have h7 : c ∈ csAfterKey := by simp [hcHashK, h6]
    simp [hcKey, h7]
  have eKeyToM4 : Heap.Extends _ _ := eKeyHP.trans (eAsKey.trans (eRbs.trans eClHP))
  have hkbRepM4 : Refine.RepBytes m4 (ofBytes predKey.data.toList) kbytes :=
    ⟨predKey.data.toList, rfl, stream_mono eKeyToM4 hstKey⟩
  have hcbRepM4 : Refine.RepBytes m4 (ofBytes cb.data.toList) cbytes :=
    ⟨lCl, by rw [hcbToList], stream_mono eClHP hstCl⟩
  obtain ⟨-, hSysOk, hClLaxOk, hClLaxRest, hCore⟩ :=
    fhG_verify_tail_spec hsz (by rfl) hkbRepM4 (by rfl) hcbRepM4 dTail
      (hb.mono hsubTail) (hsamp.mono fun c hc => hsubTail hc)
  let sd := packDigest (blake3HashBytes (ofBytes predKey.data.toList))
  let cd := packDigest (blake3HashBytes (ofBytes cb.data.toList))
  refine ⟨cb, sd, cd, hcbSize, rfl, hpkA, hsdA, rfl, hcbB, hcdB, hSysOk, hClLaxOk, hClLaxRest,
    fun hcb35 => ?_⟩
  obtain ⟨pb, hcoreF, hle64⟩ := hCore hcb35
  have hpureF : verifyMultiStarkProofPureGF G fuel sd cd
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureGF verifyMultiStarkProofWithFloorGF
    simp [sd, cd, digestWordsEqNat_self, hcoreF]
  refine ⟨pb, hcoreF, hpureF, fun h64 => ?_⟩
  obtain ⟨hcoreG, hlogCore⟩ := hle64 h64
  have hpureG : verifyMultiStarkProofPureG G sd cd
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG
    simp [sd, cd, digestWordsEqNat_self, hcoreG]
  have hpureLogEq :
      (verifyMultiStarkProofPureGWithLog G sd cd
        (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 =
      (verifyBatchBytesCoreGWithLog G 1
        (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 := by
    unfold verifyMultiStarkProofPureGWithLog verifyMultiStarkProofWithFloorGWithLog
    simp [sd, cd, digestWordsEqNat_self]
  refine ⟨hcoreG, hpureG, hlogCore, fun e he => ?_⟩
  rw [hpureLogEq] at he
  exact hlogCore e he

/-- **Strict fuel-64 refinement of `FixedHop::verify_pinned`** hitting
`verifyMultiStarkProofPureG G = 1` and `CallsLogged` against `oracleTraceToLog log`. -/
theorem verify_pinned_fixedHop_narrow_strict64G {G : ByteOracleFn}
    {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64) {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 (W predKey) G MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls log)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    ∃ (cb : ByteArray) (sd cd : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure predKey) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureG G sd cd
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) := by
  obtain ⟨cb, sd, cd, hcb, hsd, hpkA, hsdA, hcd, hcbB, hcdB, hsys, hcl, hcr, hacc⟩ :=
    verify_pinned_fixedHop_narrow_refinesGF hsz ob hb h64
  refine ⟨cb, sd, cd, hcb, hsd, hpkA, hsdA, hcd, hcbB, hcdB, hsys, hcl, hcr, fun h35 => ?_⟩
  obtain ⟨pb, -, -, hle⟩ := hacc h35
  obtain ⟨-, hpure, -, hlog⟩ := hle (le_refl 64)
  exact ⟨pb, hpure, obsFnG_v6_callsLogged_of_subset ob hlog⟩

/-- **Prepared-world strict fuel-64 refinement of `FixedHop::verify_pinned`**. -/
theorem verify_pinned_fixedHop_narrow_prepared_strict64G {G : ByteOracleFn}
    {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared) {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 prepared.environment.source.world G
      MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls log)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    ∃ (cb : ByteArray) (sd cd : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure predKey) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureG G sd cd
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
              (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) :=
  verify_pinned_fixedHop_narrow_strict64G hsz (hm.world_eq ▸ ob) hb h64

/-! ## Axiom Audits -/
/-- info: 'RefineG.NarrowFixedHop.fixedHop_to_narrow_obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowFixedHop.fixedHop_to_narrow_obsG

/-- info: 'RefineG.NarrowFixedHop.key_digest_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowFixedHop.key_digest_refinesG

/-- info: 'RefineG.NarrowFixedHop.verify_root_fixedHop_narrow_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowFixedHop.verify_root_fixedHop_narrow_refinesGF

/-- info: 'RefineG.NarrowFixedHop.verify_pinned_fixedHop_narrow_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowFixedHop.verify_pinned_fixedHop_narrow_refinesGF

end RefineG.NarrowFixedHop
