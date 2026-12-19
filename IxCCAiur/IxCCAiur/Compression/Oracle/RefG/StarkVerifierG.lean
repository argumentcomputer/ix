import IxCCAiur.Compression.Refine.StarkVerifier.VerifyShard
import IxCCAiur.Compression.Refine.StarkVerifier.BatchAssembly
import IxCCAiur.Compression.Oracle.DerivedObsGVerifyShard
import IxCCAiur.Compression.Oracle.DerivedObsGCore
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase

/-! # Oracle-Parametric Refinement of `StarkVerifier` (`RefineG.StarkVerifier`)

Lifts the unconditional lenient and strict (`fuel = 64`) refinements of the five oracle-reaching
`StarkVerifier` functions of `MultiStarkSource.Aggregate.source` to `Oracle.ObsFnGBridge.ObsFnV6`
against an arbitrary byte oracle `G : CompressWrapPureG.ByteOracleFn`, targeting
`Refine.LenientG.*GF G fuel` and `CompressWrapPureG.*G G` while establishing query-log inclusion
`∀ e ∈ (CallsLogBase.<fn>GWithLog G ...).2, e ∈ log` whenever `fuel ≤ 64`.

## Architecture

1. **Static `v6IsOracle`-freeness drop (`drop_sym`, `drop_inst`):**
   Every function of `MultiStarkSource.Aggregate.program` outside the 43 functions transitively
   reaching the three Protocol `v6` oracle primitives (`Transcript::ch_sample8`,
   `Pcs::leaf_hash_at`, `Mmcs::mmcs_compress`) is plain and closed under syntactic calls,
   verified once via `decide +kernel` over `Aiur.Generic.nameKey`. Any `ObsFnV6` derivation rooted
   in such a template (plain or polymorphically instantiated) drops directly to `ObsFn` via
   `Oracle.ObsFnGBridge.obsFnG_v6_toObsFn_of_closedSafe`, reusing all existing hash-free
   refinement lemmas in `Refine.*` unchanged.

2. **Four-callee interface (`SvCalleesG`):**
   Bundles the `ObsFnV6 W G` refinements (with `fuel ≤ 64` `CallsLogBase.*GWithLog` inclusion) of
   the exact four hash-calling callees:
   - `Transcript::batch_fiat_shamir`
   - `Transcript::pinned_fiat_shamir`
   - `Transcript::shard_fiat_shamir`
   - `Pcs::pcs_fri_verify`
   parameterized by a call-subset-monotone predicate `SB : List (Call F) → Prop` (instantiated by
   the caller's oracle-parametric `SampleBoundG G fuel`, or `fun _ => True` when discharged).

3. **Exported refinements (lenient `GF` at arbitrary `fuel`, strict `G` at `fuel = 64`):**
   - `verify_shard_refinesGF` & `verify_shard_refinesG`
   - `verify_shards_refinesGF` & `verify_shards_refinesG`
   - `batch_challenges_refinesGF` & `batch_challenges_refinesG`
   - `verify_batch_claims_refinesG`, `verifyBatchWithFloorGF_claims_eq`,
     `verify_batch_refinesGF`, `verify_batch_refinesG`, `verify_batch_refinesG_of_readSystem`
   - `verify_batch_at_refinesGF` & `verify_batch_at_refinesG`

## Note on `Refine.Aggr.WeakLeaf.verify_batch_rest`

`Refine.Aggr.WeakLeaf` (`IxCCAiur/Compression/Refine/Aggr/Weak.lean`) is an abstract interface
parameter (never inhabited in `Refine/`) because `restDerivedBQ (fun _ => 0)` requires
key/stream bounds (`programKeyBoundsOk`, `streamsFit`) not carried by `WeakLeaf`. Its concrete
oracle-parametric counterpart is already proved at `WireBridgeG.FixedChild.RunG.weakRest`
(`IxCCAiur/Compression/Oracle/Wb/FixedChildDomainG.lean`), with non-oracle full-wire-size
counterparts in `WireBridge/ChildWeak.lean` (`restDerivedBQ_weak_of_sizeLt`),
`WireBridge/RecursiveClosed.lean` (`restDerivedBQ_weak_of_root`), and
`WireBridge/Row11BufferBound.lean` (`restDerivedBQ_weak_of_root_wireSizes`). -/

set_option autoImplicit false

namespace RefineG.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapPureG Refine.LenientG CallsLogBase Oracle.ObsFnGBridge
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Refine (Canon natV extV ExtOk natCast_inj p callBound FieldArgsBounded
  RepBytes RepU64List RepU64ListList RepNatList
  repU64List_mono repU64ListList_mono repNatList_mono)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL countBound)
open Refine.Pcs (pinStage1 pinPrep PinsFit pcsObs PcsWf RepU8List)
open Refine.StarkVerifier

/-! ## Section 1: Static `v6IsOracle`-Freeness via Complement Check -/

/-- The 43 functions in `MultiStarkSource.Aggregate.program` that transitively reach the three
Protocol `v6` oracle primitives (`Transcript::ch_sample8`, `Pcs::leaf_hash_at`,
`Mmcs::mmcs_compress`). -/
private def v6UnsafeNames : List String :=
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
    "MultiStark::ix_aggr" ]

private def v6UnsafeKeys : List Nat := v6UnsafeNames.map nameKey

/-- A template name is safe if it is plain, not itself a `v6IsOracle` entry point, and its
`nameKey` avoids `v6UnsafeKeys`. -/
private def isSafeName (s : String) : Bool :=
  !v6IsOracle s && isPlainName s && !v6UnsafeKeys.contains (nameKey s)

/-- Single-pass `nameKey` check that every function of `prog` outside `v6UnsafeKeys` is safe and
only syntactically calls safe template names. -/
private def checkClosedSafeComplement (prog : Generic.Program F) : Bool :=
  prog.functions.all fun f =>
    v6UnsafeKeys.contains (nameKey f.name) ||
      (!v6IsOracle f.name && isPlainName f.name &&
        (exprDirectCallees f.body).all isSafeName)

private theorem closedSafe_of_complement {prog : Generic.Program F}
    (h : checkClosedSafeComplement prog = true) :
    ClosedSafe prog (fun s => isSafeName s = true) := by
  unfold checkClosedSafeComplement at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro name hs
  have hs' : v6IsOracle name = false ∧ isPlainName name = true ∧
      v6UnsafeKeys.contains (nameKey name) = false := by
    simpa [isSafeName, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using hs
  refine ⟨hs'.1, head_ne_dollar_of_isPlainName hs'.2.1, fun f hf c hc => ?_⟩
  have hfmem : f ∈ prog.functions := List.mem_of_find?_eq_some hf
  have hfname : f.name = name :=
    beq_iff_eq.mp (List.find?_some (p := fun g : Aiur.Generic.Function F => g.name == name) hf)
  rcases h f hfmem with hbad | ⟨⟨-, -⟩, hdeps⟩
  · rw [hfname, hs'.2.2] at hbad
    cases hbad
  · exact hdeps c hc

private theorem aggregate_closedSafe :
    ClosedSafe MultiStarkSource.Aggregate.program (fun s => isSafeName s = true) :=
  closedSafe_of_complement (by decide +kernel)

/-- Decidable check that a symbol (plain or polymorphically instantiated) is not an oracle and
names a safe template in `MultiStarkSource.Aggregate.program`. -/
private def isSafeSym (name : String) : Bool :=
  !v6IsOracle name &&
    match Instance.ofSymbol name with
    | .ok k => isSafeName k.name
    | .error _ => false

/-- Drop an `ObsFnV6` derivation of any statically oracle-free symbol (plain or instantiated) in
`MultiStarkSource.Aggregate.W` to an ordinary `ObsFn` derivation. -/
private theorem drop_sym {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : isSafeSym name = true := by decide +kernel) :
    ObsFn W name args h r h' cs := by
  simp only [isSafeSym, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  refine (obsFnG_v6_toObsFn_of_closedSafe aggregate_closedSafe hsafe.1 ?_ ob).1
  intro k hk
  simpa [hk] using hsafe.2

/-- Drop an `ObsFnV6` derivation of a polymorphic instance `(Instance.mk callee (t :: ts)).symbol`
whose template `callee` is safe to an ordinary `ObsFn` derivation. -/
private theorem drop_inst_cons {G : ByteOracleFn} {callee : String} {t : Generic.Ty}
    {ts : List Generic.Ty} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hsafe : isSafeName callee = true)
    (ob : ObsFnV6 W G (Instance.mk callee (t :: ts)).symbol args h r h' cs log) :
    ObsFn W (Instance.mk callee (t :: ts)).symbol args h r h' cs := by
  obtain ⟨-, hplain, -⟩ := aggregate_closedSafe callee hsafe
  have hof : Instance.ofSymbol (Instance.mk callee (t :: ts)).symbol = .ok ⟨callee, t :: ts⟩ :=
    Instance.ofSymbol_symbol ⟨callee, t :: ts⟩ (fun _ => hplain)
  have hroot : v6IsOracle (Instance.mk callee (t :: ts)).symbol = false := by
    have hdollar : (Instance.mk callee (t :: ts)).symbol.toList.head? = some '$' := by
      simp [Instance.symbol, String.toList_ofList]
    have ne : ∀ (u : String), u.toList.head? ≠ some '$' →
        (Instance.mk callee (t :: ts)).symbol ≠ u := by
      intro u hu heq
      exact hu (heq ▸ hdollar)
    simp only [v6IsOracle, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨ne _ (by decide), ne _ (by decide)⟩, ne _ (by decide)⟩
  refine (obsFnG_v6_toObsFn_of_closedSafe aggregate_closedSafe hroot ?_ ob).1
  intro k hk
  rw [hof] at hk
  cases hk
  exact hsafe

/-! ## Section 2: Unconditional Output-Length Lemmas for `LenientMirrorG` -/

private theorem byteListLen_digest32Onto (d : Digest32) (tail : ByteList) :
    byteListLen (digest32Onto d tail) = 32 + byteListLen tail := by
  simp only [digest32Onto, u32Onto, byteListLen]
  omega

private theorem chSampleGlFuelG_input_len (G : ByteOracleFn) :
    ∀ (fuel : Nat) (st : ChallengerState),
      (st.output = .nil ∨ byteListLen st.input = 32) →
      (chSampleGlFuelG G fuel st).ok = 1 →
      byteListLen (chSampleGlFuelG G fuel st).state.input = 32
  | 0, st, _, hok => by simp [chSampleGlFuelG] at hok
  | fuel' + 1, st, hst, hok => by
    have hstep : byteListLen (chSample8G G st).state.input = 32 := by
      unfold chSample8G
      cases ho : st.output with
      | nil =>
        simp [byteListLen_digest32Onto, byteListLen]
      | cons _ _ =>
        rcases hst with hnil | h32
        · rw [ho] at hnil; cases hnil
        · simpa using h32
    unfold chSampleGlFuelG at hok ⊢
    dsimp only at hok ⊢
    split at hok
    · rename_i hc
      simpa [hc] using hstep
    · rename_i hc
      simp only [hc]
      exact chSampleGlFuelG_input_len G fuel' (chSample8G G st).state (.inr hstep) hok

private theorem chSampleExtGF_input_len (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState)
    (hst : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    byteListLen (chSampleExtGF G fuel st).state.input = 32 := by
  unfold chSampleExtGF chSampleGlGF at hok ⊢
  dsimp only at hok ⊢
  split at hok; · simp at hok
  rename_i h0
  have ok0 : (chSampleGlFuelG G fuel st).ok = 1 := by
    rcases chSampleGlGF_ok01 G fuel st with e | e
    · exact absurd (by simpa [chSampleGlGF] using e) h0
    · simpa [chSampleGlGF] using e
  have l0 := chSampleGlFuelG_input_len G fuel st hst ok0
  split at hok; · simp at hok
  rename_i h1
  have ok1 : (chSampleGlFuelG G fuel (chSampleGlFuelG G fuel st).state).ok = 1 := by
    rcases chSampleGlGF_ok01 G fuel (chSampleGlFuelG G fuel st).state with e | e
    · exact absurd (by simpa [chSampleGlGF] using e) h1
    · simpa [chSampleGlGF] using e
  have l1 := chSampleGlFuelG_input_len G fuel _ (.inr l0) ok1
  split at hok; · simp at hok
  rename_i h2
  have ok2 : (chSampleGlFuelG G fuel
      (chSampleGlFuelG G fuel (chSampleGlFuelG G fuel st).state).state).ok = 1 := by
    rcases chSampleGlGF_ok01 G fuel
        (chSampleGlFuelG G fuel (chSampleGlFuelG G fuel st).state).state with e | e
    · exact absurd (by simpa [chSampleGlGF] using e) h2
    · simpa [chSampleGlGF] using e
  simpa [h0, h1, h2] using chSampleGlFuelG_input_len G fuel _ (.inr l1) ok2

private theorem chSampleExtGF_ok_of_ne (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState)
    (h : ¬ ((chSampleExtGF G fuel st).ok == 0) = true) :
    (chSampleExtGF G fuel st).ok = 1 := by
  unfold chSampleExtGF at h ⊢
  dsimp only at h ⊢
  split
  · next hc => simp [hc] at h
  · next hc =>
    simp only [hc] at h
    split
    · next hc1 => simp [hc1] at h
    · next hc1 =>
      simp only [hc1] at h
      split
      · next hc2 => simp [hc2] at h
      · rfl

private theorem batchFiatShamirGF_input_len {G : ByteOracleFn} {fuel : Nat}
    {tl : U64List} {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
    (hok : (batchFiatShamirGF G fuel tl prep hs ms).ok = 1) :
    byteListLen (batchFiatShamirGF G fuel tl prep hs ms).input = 56 := by
  unfold batchFiatShamirGF at hok ⊢
  dsimp only at hok ⊢
  split
  · next hc => simp [hc] at hok
  · next hc =>
    simp only [hc] at hok
    split
    · next hc1 => simp [hc1] at hok
    · next hc1 =>
      dsimp only
      rw [CompressWrapSpec.byteListLen_append, CompressWrapSpec.byteListLen_u64BytesOnto,
        CompressWrapSpec.byteListLen_u64BytesOnto, CompressWrapSpec.byteListLen_u64BytesOnto,
        byteListLen, chSampleExtGF_input_len G fuel _ (.inl rfl) (chSampleExtGF_ok_of_ne G fuel _ hc1)]

private theorem pinnedFiatShamirGF_input_len {G : ByteOracleFn} {fuel : Nat}
    {tl : U64List} {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
    {pinned : OpenedRound}
    (hok : (pinnedFiatShamirGF G fuel tl prep hs ms pinned).ok = 1) :
    byteListLen (pinnedFiatShamirGF G fuel tl prep hs ms pinned).input = 56 := by
  unfold pinnedFiatShamirGF at hok ⊢
  dsimp only at hok ⊢
  split
  · next hc => simp [hc] at hok
  · next hc =>
    simp only [hc] at hok
    generalize roundOnto pinned .nil = pins at hok ⊢
    cases pins
    all_goals
      dsimp only at hok ⊢
      split
      · next hc1 => simp [hc1] at hok
      · next hc1 =>
        simp only [hc1] at hok
        split
        · next hc2 => simp [hc2] at hok
        · next hc2 =>
          dsimp only
          rw [CompressWrapSpec.byteListLen_append, CompressWrapSpec.byteListLen_u64BytesOnto,
            CompressWrapSpec.byteListLen_u64BytesOnto, CompressWrapSpec.byteListLen_u64BytesOnto,
            byteListLen,
            chSampleExtGF_input_len G fuel _ (.inl rfl) (chSampleExtGF_ok_of_ne G fuel _ hc2)]

private theorem shardFiatShamirGF_input_len {G : ByteOracleFn} {fuel : Nat}
    {input : ByteList} {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    (hok : (shardFiatShamirGF G fuel input shard s2 q accs).ok = 1) :
    byteListLen (shardFiatShamirGF G fuel input shard s2 q accs).postZetaInput = 32 := by
  unfold shardFiatShamirGF at hok ⊢
  dsimp only at hok ⊢
  split
  · next hc => simp [hc] at hok
  · next hc =>
    simp only [hc] at hok
    split
    · next hc1 => simp [hc1] at hok
    · next hc1 =>
      exact chSampleExtGF_input_len G fuel _ (.inl rfl) (chSampleExtGF_ok_of_ne G fuel _ hc1)

/-! ## Section 3: Pure Helper Copies and Small `ObsG` Helpers -/

private theorem roundBounded_mono {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} {r : OpenedRound}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (h : RoundBounded a₁ b₁ c₁ r) :
    RoundBounded a₂ b₂ c₂ r :=
  ⟨le_trans h.1 ha, fun m hm =>
    ⟨le_trans (h.2 m hm).1 hb, fun row hr => le_trans ((h.2 m hm).2 row hr) hc⟩⟩

private theorem byteListLen_extRowOnto : ∀ (row : ExtGlList) (tail : ByteList),
    byteListLen (extRowOnto row tail) = 24 * extGlListLen row + byteListLen tail
  | .nil, _ => by simp [extRowOnto, extGlListLen]
  | .cons _ rest, tail => by
    simp only [extRowOnto, extGlListLen, byteListLen_extRowOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem byteListLen_pointsOnto_le : ∀ (m : ExtGlListList) (tail : ByteList) {W' : Nat},
    (∀ row ∈ m.toL, extGlListLen row ≤ W') →
    byteListLen (pointsOnto m tail) ≤ 24 * m.toL.length * W' + byteListLen tail
  | .nil, _, _, _ => by simp [pointsOnto, ExtGlListList.toL]
  | .cons r rest, tail, W', hw => by
    simp only [pointsOnto, ExtGlListList.toL, List.length_cons, byteListLen_extRowOnto]
    have h1 := hw r (by simp [ExtGlListList.toL])
    have h2 := byteListLen_pointsOnto_le rest tail
      (fun x hx => hw x (by simp [ExtGlListList.toL, hx]))
    have h3 : 24 * extGlListLen r ≤ 24 * W' := Nat.mul_le_mul_left 24 h1
    have h4 : 24 * (rest.toL.length + 1) * W' = 24 * W' + 24 * rest.toL.length * W' := by ring
    omega

private theorem byteListLen_roundOnto_le : ∀ (r : OpenedRound) (tail : ByteList) {M R W' : Nat},
    RoundBounded M R W' r →
    byteListLen (roundOnto r tail) ≤ 24 * M * R * W' + byteListLen tail
  | .nil, _, _, _, _, _ => by simp [roundOnto]
  | .cons m rest, tail, M, R, W', ⟨hM, hB⟩ => by
    cases M with
    | zero => simp [OpenedRound.toL] at hM
    | succ M' =>
      simp only [roundOnto]
      have hmB := hB m (by simp [OpenedRound.toL])
      have hrestB : RoundBounded M' R W' rest :=
        ⟨by simp [OpenedRound.toL] at hM; omega, fun x hx => hB x (by simp [OpenedRound.toL, hx])⟩
      have h1 := byteListLen_pointsOnto_le m (roundOnto rest tail) hmB.2
      have h2 := byteListLen_roundOnto_le rest tail hrestB
      have h3 : 24 * m.toL.length * W' ≤ 24 * R * W' :=
        Nat.mul_le_mul_right W' (Nat.mul_le_mul_left 24 hmB.1)
      have h4 : 24 * (M' + 1) * R * W' = 24 * R * W' + 24 * M' * R * W' := by ring
      omega

private theorem byteListLen_accsOnto : ∀ (accs : ExtGlList) (tail : ByteList),
    byteListLen (accsOnto accs tail) = 24 * accs.toL.length + byteListLen tail
  | .nil, _ => by simp [accsOnto, ExtGlList.toL]
  | .cons _ rest, tail => by
    simp only [accsOnto, ExtGlList.toL, List.length_cons, byteListLen_accsOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem len_atG {G : ByteOracleFn} {α : Type} {t : Generic.Ty} {fname : String}
    (hf : fname = (Instance.mk "Lists::length" [t]).symbol)
    {R : Heap F → α → SourceValue F → Prop} {xs : List α} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hl : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName t) R h xs v)
    (ob : ObsFnV6 W G fname [v] h r h' cs log) :
    h' = h ∧ r = .field (xs.length : F) := by
  rw [hf] at ob
  obtain ⟨hr, hh⟩ := Refine.Pcs.length_spec (t := t) (R := R)
    (drop_inst_cons (by decide +kernel) ob) hl
  exact ⟨hh, hr⟩

private theorem isZero_eq_zeroG {G : ByteOracleFn} {x : F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Fields::is_zero" [.field x] h (.field 0) h' cs log) :
    x ≠ 0 ∧ h' = h := by
  obtain ⟨hr, hh⟩ := fields_is_zero (drop_sym ob).erase
  exact ⟨fun h0 => by simp [h0] at hr, hh⟩

private theorem isZero_eq_oneG {G : ByteOracleFn} {x : F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Fields::is_zero" [.field x] h (.field 1) h' cs log) :
    x = 0 ∧ h' = h := by
  obtain ⟨hr, hh⟩ := fields_is_zero (drop_sym ob).erase
  refine ⟨?_, hh⟩
  by_contra hne
  rw [ite_eq_right hne] at hr
  exact absurd (Value.field.inj hr).symm zero_ne_one_F

private theorem repRound_of_rep_ext {h : Heap F} {r : OpenedRound} {v : SourceValue F}
    (hr : Refine.RepOpenedRound h r v) :
    Aiur.Library.List.RepList
      (Aiur.Library.List.nodeEnumName (Refine.listTy (Refine.listTy Refine.extTy)))
      Refine.RepExtListList h r.toL v :=
  hr

private theorem vsk_seg_udG {G : ByteOracleFn} {lb : Nat} (hlb : Canon lb)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (s : MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».SegG_bkcbjuvi
      v6IsOracle (V6OracleRel G) (natV lb)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 h r h' cs log) :
    (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ r = natV (vsUd lb) ∧ h' = h ∧ cs = [] := by
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) → lb = k :=
    fun k hk e => natCast_inj hlb (canon_of_lt (by omega)) (Value.field.inj e)
  cases s with
  | n1 e hr hh hc _ =>
    have := arm 1 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n2 _ e hr hh hc _ =>
    have := arm 2 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n3 _ _ e hr hh hc _ =>
    have := arm 3 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n4 _ _ _ e hr hh hc _ =>
    have := arm 4 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩

/-- Any non-empty `StarkVerifier::verify_shards` derivation under `ObsFnV6` forces
`S.params.logBlowup = 2` via shard 0's inner-preset check. -/
private theorem verify_shards_obsG_lb2 {G : ByteOracleFn} {S : SysKey} {H : ShardHeaderList}
    {sv hv pv nv shv iv lv fv zv av r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : RepSys h S sv) (hSok : SysOk S) (hH : RepHeaders h H hv) (hne : H ≠ .nil)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, shv, iv, lv, fv, zv, av] h r h' cs log) :
    S.params.logBlowup = 2 := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obsG rfl ob with
    ⟨ldH, -, -, -, -, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldH, _, _, eVS, _, _, _, _, _⟩
  · cases hdrL_nil hH ldH; exact (hne rfl).elim
  · obtain ⟨_, _, _, _, xLb, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      hsysEq, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hlb2, _⟩ :=
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».obsG rfl eVS
    obtain ⟨pv0, _, _, _, _, hSv, ⟨hpv0, _⟩, -⟩ := hS
    rw [hSv, hpv0] at hsysEq
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsysEq
    obtain ⟨⟨rfl, -⟩, -⟩ := hsysEq
    have clb : Canon S.params.logBlowup := by
      have := hSok.1; have hp : p = 18446744069414584321 := rfl; unfold Canon; omega
    exact natCast_inj clb (canon_of_lt (by omega)) (by simpa using Value.field.inj hlb2)

private theorem circuitRowWeights_len' (C : SysCircuitList) :
    (circuitRowWeights C).toL.length = C.toL.length := by
  rw [circuitRowWeights_len, circuitsL_toL]

private theorem nextPins_small {N : OpenedRound}
    (hN : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) :
    (nextPins N).toL.length < 2 ^ 16 ∧ ∀ row ∈ (nextPins N).toL, extGlListLen row < 2 ^ 17 := by
  cases N with
  | nil =>
    exact ⟨by simp [nextPins, ExtGlListList.toL],
      fun _ h => by simp [nextPins, ExtGlListList.toL] at h⟩
  | cons p _ => exact hN p (by simp [OpenedRound.toL])

private theorem restPins_small {N : OpenedRound}
    (hN : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) :
    ∀ pins ∈ (restPins N).toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  cases N with
  | nil => intro _ h; simp [restPins, OpenedRound.toL] at h
  | cons _ rest => exact fun p hp => hN p (by simp [restPins] at hp; simp [OpenedRound.toL, hp])

/-! ## Section 4: The Four Hash-Calling Callees (`SvCalleesG`) -/

/-- **Oracle-parametric callee bundle for `StarkVerifier`** at byte oracle `G`, sampler fuel
`fuel`, and call-subset-monotone predicate `SB : List (Call F) → Prop` (typically an
oracle-parametric `SampleBoundG G fuel`, or `fun cs => ∀ c ∈ cs, c ∈ csTop`, or `fun _ => True`).

Bundles the `ObsFnV6 W G` refinements and `fuel ≤ 64` `CallsLogBase.*GWithLog` query-log
inclusions for the exact four hash-calling callees of `StarkVerifier::{verify_shard,
verify_shards, batch_challenges, verify_batch, verify_batch_at}`:
`Transcript::batch_fiat_shamir`, `Transcript::pinned_fiat_shamir`,
`Transcript::shard_fiat_shamir`, and `Pcs::pcs_fri_verify`. -/
structure SvCalleesG (G : ByteOracleFn) (fuel : Nat) (SB : List (Call F) → Prop) : Prop where
  sb_mono : ∀ {cs₁ cs₂ : List (Call F)}, (∀ c ∈ cs₁, c ∈ cs₂) → SB cs₂ → SB cs₁
  batchFs :
    ∀ {tl : U64List} {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
      {tv cv hv mv r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      RepU64List h tl tv → RepDigestList h prep cv → RepHeaders h hs hv →
      RepMessages h ms mv → (∀ hd ∈ headersL hs, HeaderOk hd) →
      (headersL hs).length < 2 ^ 32 → MessagesOk ms →
      Refine.Transcript.BatchInputOk tl prep hs ms →
      Bounded cs → SB cs →
      ObsFnV6 W G "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs log →
      Heap.Extends h h' ∧ (batchFiatShamirGF G fuel tl prep hs ms).ok = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (batchFiatShamirGWithLog G tl prep hs ms).2, e ∈ log) ∧
        ∃ lv fv iv, r = .tuple [lv, fv, iv] ∧
          RepExt h' (batchFiatShamirGF G fuel tl prep hs ms).lch lv ∧
          RepExt h' (batchFiatShamirGF G fuel tl prep hs ms).fch fv ∧
          RepBytes h' (batchFiatShamirGF G fuel tl prep hs ms).input iv
  pinnedFs :
    ∀ {tl : U64List} {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
      {pinned : OpenedRound} {tv cv hv mv pv r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      RepU64List h tl tv → RepDigestList h prep cv → RepHeaders h hs hv →
      RepMessages h ms mv → RepRound h pinned pv →
      (∀ hd ∈ headersL hs, HeaderOk hd) → (headersL hs).length < 2 ^ 32 →
      MessagesOk ms → Refine.Transcript.BatchInputOk tl prep hs ms →
      Refine.Transcript.PinsInputOk pinned →
      Bounded cs → SB cs →
      ObsFnV6 W G "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs log →
      Heap.Extends h h' ∧ (pinnedFiatShamirGF G fuel tl prep hs ms pinned).ok = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2, e ∈ log) ∧
        ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
          RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).z0 zv ∧
          RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).lch lv ∧
          RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).fch fv ∧
          RepBytes h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).input iv
  shardFs :
    ∀ {input : ByteList} {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
      {ip sp qp ap r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      RepBytes h input ip → shard < 2 ^ 32 → RepDigestList h s2 sp →
      RepDigestList h q qp → RepExtList h accs ap →
      Refine.Transcript.ShardInputOk input shard s2 accs →
      Bounded cs → SB cs →
      ObsFnV6 W G "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs log →
      Heap.Extends h h' ∧ (shardFiatShamirGF G fuel input shard s2 q accs).ok = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (shardFiatShamirGWithLog G input shard s2 q accs).2, e ∈ log) ∧
        ∃ av zv iv, r = .tuple [av, zv, iv] ∧
          RepExt h' (shardFiatShamirGF G fuel input shard s2 q accs).alpha av ∧
          RepExt h' (shardFiatShamirGF G fuel input shard s2 q accs).zeta zv ∧
          RepBytes h' (shardFiatShamirGF G fuel input shard s2 q accs).postZetaInput iv
  pcsFri :
    ∀ {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound}
      {prepOpt : PreprocessedOpt} {opening : FriProof}
      {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
      {logDegrees : NatList} {zeta z0 : ExtGl}
      {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
      {mainPins fixedPins : ExtGlListList}
      {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
      RepBytes h postZetaInput vin → Refine.RepOpenedRound h stage1 vs1 →
      Refine.RepOpenedRound h stage2 vs2 → Refine.RepOpenedRound h qOpened vq →
      Refine.RepPrepOpt h prepOpt vpo → Refine.RepFriProof h opening vop →
      Refine.RepMerkleCap h s1c vs1c → Refine.RepMerkleCap h s2c vs2c →
      Refine.RepMerkleCap h qc vqc → Refine.RepMerkleCap h prepCommit vpc →
      Refine.RepOptIdxList h prepIndices vpi → RepU8List h logDegrees vld →
      ExtOk zeta → ExtOk z0 →
      Refine.RepExtListList h mainPins vmp → Refine.RepExtListList h fixedPins vfp →
      numCircuits = natListLen logDegrees → numCircuits < 2 ^ 28 →
      logBlowup < 2 ^ 32 → Canon numQueries →
      commitPowBits ≤ 32 → queryPowBits ≤ 32 → Canon pinning →
      PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins) opening logDegrees →
      byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
        stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60 →
      Bounded cs → SB cs →
      ObsFnV6 W G "Pcs::pcs_fri_verify"
        [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
          natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
          extV z0, vmp, vfp] h r h' cs log →
      Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
        (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
        (r = .field 1 →
          pcsFriVerifyGF G fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
            (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
            logDegrees zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
          (fuel ≤ 64 →
            ∀ e ∈ (pcsFriVerifyGWithLog G postZetaInput (pinStage1 pinning stage1 mainPins) stage2
              qOpened (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
              logDegrees zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0).2,
              e ∈ log))

/-! ## Section 5: `StarkVerifier::verify_shard` -/

local macro "sub%" hcl:ident : term =>
  `(fun c hc => by rw [$hcl:ident]; simp [hc])

/-- **Oracle-parametric lenient refinement of `StarkVerifier::verify_shard`**: matches
`Refine.LenientG.verifyShardWithFloorGF G fuel 1` and, whenever `fuel ≤ 64`, includes every entry
of `(CallsLogBase.verifyShardWithFloorGWithLog G 1 ...).2` in `log`. -/
theorem verify_shard_refinesGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB)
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
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log) := by
  have extAll := obsFnG_v6_heap_extends ob
  obtain ⟨xTl, xCirc, xCom, xIdx, xLb, xCh, xLf, xMla, xNq, xCpb, xQpb, xPin,
    v1, m1, cs1, _, v2, m2, cs2, _, v3, m3, cs3, _, v4, m4, cs4, _, v5, m5, cs5, _,
    v6, m6, cs6, _,
    vpkn, xtn, ved, m7, cs7, _, vt7, m8, cs8, _, vcres, xmfn, yfdn, vfix, xcgi, vqdc,
    m9, cs9, _,
    vxha, xnbb, ydau, vblo, m10, cs10, _,
    xHact, xHcap, xHlds, xHcl, xAct, xAccs, xLds, xQop, xPop, xS1, xS2,
    xFc, xCpw, xFio, xFcpo, xFfp, xQpw, vrxb, m11, cs11, _, vszk, m12, cs12, _,
    vNc, m13, cs13, _, vNc0, m14, cs14, _, vLs1, m15, cs15, _, vLs2, m16, cs16, _,
    vLq, m17, cs17, _,
    vAb, m18, cs18, _, vZact, m19, cs19, _, vSub1, m20, xLa, yLc, m21, csLa, _, csLc, _,
    vAc, m22, cs22, _, vAp, m23, cs23, _, vZac, m24, cs24, _, vSub2, m25, xLac, yLacc,
    m26, csLac, _, csLacc, _,
    xS1c, xS2c, xQc, vSb, m27, cs27, _, vSc, m28, cs28, _, vSu, m29, cs29, _,
    vLdok, m30, cs30, _,
    vCo, vLld, m31, cs31, _, m32, cs32, _, vPcap, m33, cs33, _, vPm, m34, cs34, _,
    m35, cs35, lgSfs,
    xAlpha, xZeta, xPzi, vZ0, m36, cs36, _, vAcc0, m37, cs37, _,
    vQd, mQd, csQd, _, vPow2, mPow2, csPow2, _,
    vOod, m38, cs38, _, m39, cs39, _,
    xMp, xFp, vPcs, m40, cs40, lgPcs, cs41, _,
    hsysEq, hch0, hlf0, hmla1, l1, e1, l2, e2, l3, e3, l4, e4, l5, e5,
    m1op, m2op, l6, e6, segUd, m3op, m4op, m5op, l7, e7, m6op, m7op, m8op, m9op, m10op, l8, e8,
    hlb2, l9, e9, hqpb20, hhdEq, hprEq, segCpw, segQpw,
    evLacc, evNc0, hNc0, evLs1, hLs1, evLs2, hLs2, evLq, hLq, evAb, hAb,
    evLa, evLc, opSub1, evZ1, hZ1, evAc, evAp, evLac, evLacc2, opSub2, evZ2, hZ2,
    evSb, hSb, evSc, hSc, evSu, hSu, evLdok, hLdok, evCo, evLld, hCoEq,
    evPcap, segPm, evSfs, evZeta0, hZeta0, evClAcc,
    evPow2, evQdOk, hQdOk,
    evOod, segPin, evPcs, hPcs1, evLast, hcl, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».obsG rfl ob
  -- Unpack system, header, proof representations
  obtain ⟨tlV, cV, comV, idxV, hSv, hPcan, hTlR, hCR, hComR, hIdxR⟩ := hS
  rw [hSv] at hsysEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true,
    Refine.sysParamsV] at hsysEq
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
  -- Unpack key checks
  have clb : Canon S.params.logBlowup := canon_of_lt (by have := hSok.1; omega)
  have cch : Canon S.params.capHeight := canon_of_lt (by have := hSok.2.1; omega)
  have clf : Canon S.params.logFinalPolyLen := canon_of_lt (by have := hSok.2.2.1; omega)
  have cmla : Canon S.params.maxLogArity := canon_of_lt (by have := hSok.2.2.2.1; omega)
  have cnq : Canon S.params.numQueries := canon_of_lt (by have := hSok.2.2.2.2.1; omega)
  have ccp : Canon S.params.commitPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.1; omega)
  have cqp : Canon S.params.queryPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.2.1; omega)
  have cpin : Canon S.params.pinning := canon_of_lt (by have := hSok.pinning_lt; omega)
  have hChEq : S.params.capHeight = 0 :=
    natCast_inj cch (by simp [Canon, p]) (by simpa using Value.field.inj hch0)
  have hLfEq : S.params.logFinalPolyLen = 0 :=
    natCast_inj clf (by simp [Canon, p]) (by simpa using Value.field.inj hlf0)
  have hMlaEq : S.params.maxLogArity = 1 :=
    natCast_inj cmla (by simp [Canon, p]) (by simpa using Value.field.inj hmla1)
  obtain ⟨-, hUdEq, hm7, -⟩ := vsk_seg_udG clb segUd
  subst m7
  obtain ⟨hm9, hKf⟩ := vs_key_checks clb cnq ccp cqp
    (drop_sym l1) e1 (drop_sym l2) e2 (drop_sym l3) e3 (drop_sym l4) e4 (drop_sym l5) e5
    m1op m2op (drop_sym l6) e6 hUdEq m3op m4op m5op (drop_sym l7) e7
    m6op m7op m8op m9op m10op (drop_sym l8) e8
  subst m9
  have hLb2 : S.params.logBlowup = 2 :=
    natCast_inj clb (canon_of_lt (by omega)) (by simpa using Value.field.inj hlb2)
  have hQp20 : S.params.queryPowBits = 20 :=
    natCast_inj cqp (canon_of_lt (by omega)) (by simpa using Value.field.inj hqpb20)
  rw [vsk_natV_lit 127] at l9
  obtain ⟨hNq127, -, hm10⟩ := vsk_lt cnq (by rw [p_eq]; omega) (drop_sym l9) e9
  subst m10
  have hInnerPreset : isInnerProvedPreset S.params = true := by
    have hnq128 : 128 ≤ S.params.numQueries := by omega
    have hcp32 : S.params.commitPowBits ≤ 32 := by have := hKf.cp_le; omega
    simp [isInnerProvedPreset, hChEq, hLb2, hLfEq, hMlaEq, hQp20, hnq128, hcp32]
  have hFloor : checkSecurityFloor S.params = 1 :=
    checkSecurityFloor_of hKf.lb_pos hKf.lb_lt hKf.nq_pos hKf.cp_le hKf.qp_le
      hKf.floor hKf.ud hKf.johnson (by split_ifs <;> simp [hInnerPreset])
  have x11 : Heap.Extends h m11 := by
    cases segCpw with
    | n0 _ _ _ _ _ ob' _ _ hh _ _ => rw [hh]; exact obsFnG_v6_heap_extends ob'
    | other _ _ hh _ _ => rw [hh]
  have x12 : Heap.Extends m11 m12 := by
    cases segQpw with
    | n0 _ _ _ _ _ ob' _ _ hh _ _ => rw [hh]; exact obsFnG_v6_heap_extends ob'
    | other _ _ hh _ _ => rw [hh]
  have e12 : Heap.Extends h m12 := x11.trans x12
  -- Unpack Wf components
  obtain ⟨wfPact, _, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  obtain ⟨_, _, _, _, _⟩ := wfHd
  -- Lengths: accs, stage1, stage2, qOpened
  have hAccR12 : Refine.RepExtList m12 q.intermediateAccs iP := Refine.repExtList_mono e12 hPaccR
  obtain ⟨hm13, hVnc⟩ := len_atG (t := Refine.extTy) (by decide +kernel) hAccR12 evLacc
  subst m13
  rw [hVnc] at evNc0 hLs1 hLs2 hLq evPcs
  rw [hNc0] at evNc0
  obtain ⟨hNcNe0, hm14⟩ := isZero_eq_zeroG evNc0
  subst m14
  have hAccLenLt : q.intermediateAccs.toL.length < countBound := by
    rw [← extsL_toL]; exact wfPacc.1
  have hNcPos : extGlListLen q.intermediateAccs ≠ 0 := by
    rw [extGlListLen_toL', extsL_toL]
    intro h0; exact hNcNe0 (by simp [h0])
  obtain ⟨hm15, hLs1Eq⟩ := len_atG (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs1R)) evLs1
  subst m15
  obtain ⟨hm16, hLs2Eq⟩ := len_atG (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs2R)) evLs2
  subst m16
  obtain ⟨hm17, hLqEq⟩ := len_atG (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPqR)) evLq
  subst m17
  have hpB : countBound < p := by decide
  have hS1Len : openedRoundLen q.stage1Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs1.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs1Eq.symm.trans hLs1))
  have hS2Len : openedRoundLen q.stage2Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs2.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs2Eq.symm.trans hLs2))
  have hQLen : openedRoundLen q.quotientOpened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPq.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLqEq.symm.trans hLq))
  -- assert_bits, active.length = circuits.length
  obtain ⟨hm18, -, hBits1⟩ :=
    assert_bits_refines q.active (Refine.repNatList_mono e12 hPactR) (drop_sym evAb)
  subst m18
  obtain ⟨hm21, hLaEq⟩ := len_atG (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e12 hPactR) evLa
  subst m21; subst hLaEq
  obtain ⟨hm20, hLcEq⟩ := len_atG (t := .named "SystemDeserialize::SysCircuit" []) (by decide +kernel)
    (Refine.repSysCircuitList_mono e12 hCR) evLc
  subst m20; subst hLcEq
  rw [sub_field] at opSub1; cases opSub1
  rw [hZ1] at evZ1
  obtain ⟨hSub1z, hm19⟩ := isZero_eq_oneG evZ1
  subst m19
  have hCircLenLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hActLenEq : q.active.toL.length = S.circuits.toL.length :=
    natCast_inj (lt_trans wfPact.1 hpB) (canon_of_lt (by omega)) (sub_eq_zero.mp hSub1z)
  have hActLenEq' : natListLen q.active = sysCircuitListLen S.circuits := by
    rw [natListLen_toL', hActLenEq]
    clear hActLenEq
    induction S.circuits with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  -- select_active_circuits and select_active_prep
  have hCR12 : RepSysCircuits m12 S.circuits cV :=
    repSysCircuits_iff_rep.2 (Refine.repSysCircuitList_mono e12 hCR)
  have hIdxR12 : RepOptIdxs m12 S.prepIndices idxV :=
    repOptIdxs_iff_rep.2 (Refine.repOptIdxList_mono e12 hIdxR)
  obtain ⟨x22, hAcOk, hAcR⟩ := select_active_circuits_refines S.circuits hCR12
    (Refine.repNatList_mono e12 hPactR) (by rw [circuitsL_toL]; exact hActLenEq) (drop_sym evAc)
  have e22 := e12.trans x22
  obtain ⟨x23, hApOk, hApR⟩ := select_active_prep_refines S.prepIndices (repOptIdxs_mono x22 hIdxR12)
    (Refine.repNatList_mono e22 hPactR)
    (by rw [hActLenEq, ← circuitsL_toL, ← hSok.2.2.2.2.2.2.2.2.2.1]) (drop_sym evAp)
  have e23 := e22.trans x23
  have hAcR23 : Refine.RepSysCircuitList m23 (selectActiveCircuits S.circuits q.active).circuits vAc :=
    repSysCircuits_iff_rep.1 (repSysCircuits_mono x23 hAcR)
  have hApR23 : Refine.RepOptIdxList m23 (selectActivePrep S.prepIndices q.active).prepIndices vAp :=
    repOptIdxs_iff_rep.1 hApR
  -- acirc.length = accs.length
  obtain ⟨hm26, hLacEq⟩ := len_atG (t := .named "SystemDeserialize::SysCircuit" []) (by decide +kernel)
    hAcR23 evLac
  subst m26; subst hLacEq
  obtain ⟨hm25, hLaccEq⟩ := len_atG (t := Refine.extTy) (by decide +kernel)
    (Refine.repExtList_mono e23 hPaccR) evLacc2
  subst m25; subst hLaccEq
  rw [sub_field] at opSub2; cases opSub2
  rw [hZ2] at evZ2
  obtain ⟨hSub2z, hm24⟩ := isZero_eq_oneG evZ2
  subst m24
  obtain ⟨hAcLenLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  have hAcLenEq : (selectActiveCircuits S.circuits q.active).circuits.toL.length =
      q.intermediateAccs.toL.length :=
    natCast_inj (canon_of_lt (by omega)) (lt_trans hAccLenLt hpB) (sub_eq_zero.mp hSub2z)
  have hAcLenEq' : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
      extGlListLen q.intermediateAccs := by
    rw [selectActiveCircuits_len S.circuits q.active hBits1 hAcOk]
    rw [extGlListLen_toL', extsL_toL, ← hAcLenEq]
    have h1 := selectActiveCircuits_len S.circuits q.active hBits1 hAcOk
    rw [← h1]
    generalize (selectActiveCircuits S.circuits q.active).circuits = ac
    induction ac with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  -- assert_same_bits, assert_same_cap, assert_same_u8s, assert_log_degrees_ok, count_ones
  obtain ⟨hm27, -, hSameAct⟩ := assert_same_bits_refines hd.active
    (Refine.repNatList_mono e23 hHactR) (Refine.repNatList_mono e23 hPactR) (drop_sym evSb)
  subst m27
  obtain ⟨hm28, -, hSameCap⟩ := assert_same_cap_refines hd.stage1
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hHcapR))
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hS1cR)) (drop_sym evSc)
  subst m28
  obtain ⟨hm29, -, hSameLds⟩ := assert_same_u8s_refines hd.logDegrees
    (Refine.repNatList_mono e23 hHldsR) (Refine.repNatList_mono e23 hPldsR) (drop_sym evSu)
  subst m29
  obtain ⟨hm30, -, hLdOk⟩ := assert_log_degrees_ok_refines q.logDegrees
    (Refine.repNatList_mono e23 hPldsR) (drop_sym evLdok)
  subst m30
  obtain ⟨hm31, hCoVal⟩ := count_ones_refines q.active (Refine.repNatList_mono e23 hPactR)
    (drop_sym evCo)
  subst m31; subst hCoVal
  obtain ⟨hm32, hLldVal⟩ := len_atG (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e23 hPldsR) evLld
  subst m32; subst hLldVal
  have hCoLe : countOnes q.active ≤ q.active.toL.length := by
    rw [← natListLen_toL']; exact countOnes_le q.active hBits1
  have hCoEqLds : countOnes q.active = natListLen q.logDegrees := by
    rw [natListLen_toL']
    exact natCast_inj (canon_of_lt (by omega)) (lt_trans wfPlds.1 hpB) (Value.field.inj hCoEq)
  -- opt_commit_cap and prepMatch
  obtain ⟨x33, hPcapR⟩ := opt_commit_cap_rep (Refine.repOptCommit_mono e23 hComR) (drop_sym evPcap)
  have e33 := e23.trans x33
  have hPm : ((S.prepCommit = .noCommit ∧ q.preprocessedOpened = .noPreprocessed) ∨
      (∃ c rd, S.prepCommit = .someCommit c ∧ q.preprocessedOpened = .somePreprocessed rd)) ∧
      m34 = m33 := by
    cases segPm with
    | NoCommit hc hpo _ hh _ _ =>
      cases hSc' : S.prepCommit with
      | someCommit _ =>
        rw [hSc'] at hComR; simp only [Refine.RepOptCommit] at hComR
        obtain ⟨_, hv', -⟩ := hComR; rw [hv'] at hc; simp at hc
      | noCommit =>
        cases hPp : q.preprocessedOpened with
        | somePreprocessed _ =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          obtain ⟨_, hv', -⟩ := hPpoR; rw [hv'] at hpo; simp at hpo
        | noPreprocessed => exact ⟨.inl ⟨rfl, rfl⟩, hh⟩
    | SomeCommit _ _ _ hc hpo _ hh _ _ =>
      cases hSc' : S.prepCommit with
      | noCommit =>
        rw [hSc'] at hComR; simp only [Refine.RepOptCommit] at hComR
        rw [hComR] at hc; simp at hc
      | someCommit c =>
        cases hPp : q.preprocessedOpened with
        | noPreprocessed =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          rw [hPpoR] at hpo; simp at hpo
        | somePreprocessed rd => exact ⟨.inr ⟨c, rd, rfl, rfl⟩, hh⟩
  obtain ⟨hPrepMatch, hm34⟩ := hPm
  subst m34
  -- shard_fiat_shamir
  have hShardInpOk : Refine.Transcript.ShardInputOk inp shard q.commitments.stage2 q.intermediateAccs := by
    unfold Refine.Transcript.ShardInputOk
    rw [CompressWrapSpec.byteListLen_append, byteListLen_accsOnto, byteListLen]
    have hcap := Refine.Transcript.len_snocCap_le (snocU64 inp (u64BytesOfU32 shard)) q.commitments.stage2
    have hu64 : byteListLen (snocU64 inp (u64BytesOfU32 shard)) = byteListLen inp + 8 := by
      simp [snocU64, CompressWrapSpec.byteListLen_append, byteListLen]
    omega
  obtain ⟨x35, hSfsOk, hSfsLog, vA, vZ, vI, hSfsR, hAlphaR, hZetaR, hPziR⟩ :=
    callees.shardFs (RepBytes.mono e33 hInp) hShard
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hS2cR))
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hQcR))
      (repExtList_iff_rep.2 (Refine.repExtList_mono e33 hPaccR))
      hShardInpOk (hb.mono (sub% hcl)) (callees.sb_mono (sub% hcl) hsamp) evSfs
  have hPzi32 := shardFiatShamirGF_input_len hSfsOk
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSfsR
  obtain ⟨hvA, hvZ, hvI⟩ := hSfsR
  subst vA; subst vZ; subst vI
  have e35 := e33.trans x35
  -- ext_is_zero zeta = 0
  obtain ⟨x36, hZ0Eq⟩ := ext_is_zero_refines hZetaR (drop_sym evZeta0)
  have hZetaNz : extIsZero (shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta = 0 := by
    rcases WireBridge.extIsZero_zero_or_one _ with e | e
    · exact e
    · rw [e] at hZ0Eq; rw [hZ0Eq] at hZeta0; simp [natV] at hZeta0
  have e36 := e35.trans x36
  -- claims_acc
  obtain ⟨hLv, hLchOk⟩ := repExt_iff_rep.2 hLch
  obtain ⟨hFv, hFchOk⟩ := repExt_iff_rep.2 hFch
  subst lv; subst fv
  have hZeroV : (Value.tuple [Value.field 0, Value.field 0, Value.field 0] : SourceValue F) =
      extV extZero := by
    simp [extV, extZero, natV]
  rw [hZeroV] at evClAcc
  obtain ⟨hm37, hClAccOk, hVacc0, hAcc0Ok⟩ := claims_acc_refines hd.claims extOk_zero hLchOk hFchOk
    (Refine.repU64ListList_mono e36 hHclR) (drop_sym evClAcc)
  subst m37; subst vAcc0
  have xQd : Heap.Extends m36 mQd :=
    (obsFnG_v6_heap_extends evPow2).trans (obsFnG_v6_heap_extends evQdOk)
  have e36q := e36.trans xQd
  -- ood_loop
  have hOodAc := oodKeyOk_select S.circuits S.prepIndices q.active hOod hAcOk hApOk
  have hShort : RoundShort q.stage1Opened ∧ RoundShort q.stage2Opened ∧
      RoundShort q.quotientOpened ∧ PrepShort q.preprocessedOpened :=
    ⟨roundShort_of_wf wfPs1, roundShort_of_wf wfPs2, roundShort_of_wf wfPq, prepShort_of_wf wfPpo⟩
  obtain ⟨x38', hOodOk, -⟩ := ood_loop_refines
    (Refine.repSysCircuitList_mono (x33.trans (x35.trans (x36.trans xQd))) hAcR23)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans xQd))) hApR23)
    (Refine.repNatList_mono e36q hPldsR)
    (Refine.repExtList_mono e36q hPaccR)
    (Refine.repOpenedRound_mono e36q hPs1R)
    (Refine.repOpenedRound_mono e36q hPs2R)
    (Refine.repPrepOpt_mono e36q hPpoR)
    (Refine.repOpenedRound_mono e36q hPqR)
    ⟨rfl, hAcc0Ok⟩ ⟨rfl, hLchOk⟩ ⟨rfl, hFchOk⟩
    (repExt_iff_rep.1 (repExt_mono (x36.trans xQd) hAlphaR))
    (repExt_iff_rep.1 (repExt_mono (x36.trans xQd) hZetaR))
    hOodAc hShort (drop_sym evOod).erase
  have x38 : Heap.Extends m36 m38 := xQd.trans x38'
  have e38 := e36.trans x38
  -- Extract round bounds from oodLoop = 1
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hSok.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOodOk
  -- SegG_rrcpjias (pinning = 0 vs pinning = 1)
  have hLdsU8 : RepU8List m38 q.logDegrees lP :=
    ⟨Refine.repNatList_mono e38 hPldsR, wfPlds.2⟩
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
    | n0 ma mb hp0 hres hma hmb hh _ _ =>
      have hp0' : S.params.pinning = 0 :=
        natCast_inj cpin (by simp [Canon, p]) (by simpa using Value.field.inj hp0)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      subst hh hmb hma
      refine ⟨.nil, .nil, (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        Refine.repExtListList_mono (Heap.Extends.snoc _ _) (Refine.Pcs.extListList_store_nil m38),
        Refine.Pcs.extListList_store_nil _, fun h1 => by omega, fun h1 => by omega⟩
    | n1 _ mA _ _ _ _ _ hp1 ePpt _ eSp _ _ =>
      have hp1' : S.params.pinning = 1 :=
        natCast_inj cpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      obtain ⟨xA, -, hPptOk⟩ := pinning_point_ok_refines (Refine.repExt_mono e38 hZ0) hLdsU8
        hSok.1 (drop_sym ePpt)
      obtain ⟨xB, hSpOk, mv, fv', hSpR, hMpR, hFpR⟩ := split_pins_refines _
        (Refine.repSysCircuitList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hAcR23)
        (Refine.repOptIdxList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hApR23)
        (Refine.repExtListList_mono (e38.trans xA) hPins) (drop_sym eSp)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSpR
      obtain ⟨rfl, rfl⟩ := hSpR
      obtain ⟨hMw, hFw, hM17, hF17⟩ :=
        splitPins_wf_and_bounds _ _ _ wfPins (hPinsSmall hp1') hSpOk
      exact ⟨_, _, xA.trans xB, hMpR, hFpR, fun _ => ⟨hPptOk, hSpOk, rfl, rfl⟩,
        fun _ => ⟨hMw, hFw, hM17, hF17⟩⟩
  obtain ⟨mp, fp, x39, hMpR, hFpR, hPinEq, hPinWf⟩ := hPinSeg
  have e39 := e38.trans x39
  -- Build PcsWf and byteListLen < 2^60 for callees.pcsFri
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
        (roundBounded_mono (by omega) (le_refl _) (le_refl _) hB1) hMw hM17
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPs1, roundBounded_mono (by omega) (by omega) (by omega) hB1⟩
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
          (roundBounded_mono (by omega) (le_refl _) (le_refl _) (hBp rd0 hPpo)) hFw hF17
        exact ⟨hwf', fun _ hc => by cases hc; exact hb'⟩
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPpo, fun rd hrd => roundBounded_mono (by omega) (by omega) (by omega) (hBp rd hrd)⟩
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
        have h' := byteListLen_roundOnto_le rd .nil (hPoPin.2 rd hEq)
        simp only [prepOnto, byteListLen, Nat.add_zero] at h' ⊢
        exact h'
    have hLq' := byteListLen_roundOnto_le q.quotientOpened
      (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hBq)
    have hLs2' := byteListLen_roundOnto_le q.stage2Opened
      (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil))
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hB2)
    have hLs1' := byteListLen_roundOnto_le (pinStage1 S.params.pinning q.stage1Opened mp)
      (roundOnto q.stage2Opened
        (roundOnto q.quotientOpened
          (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)))
      hS1Pin.2
    omega
  -- Invoke callees.pcsFri
  obtain ⟨hZv, hZ0Ok⟩ := repExt_iff_rep.2 hZ0
  subst zv
  have hZetaR39 : Refine.RepExt m39 (shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta xZeta :=
    repExt_iff_rep.1 (repExt_mono (x36.trans (x38.trans x39)) hZetaR)
  obtain ⟨hXzeta, hZetaOk⟩ := hZetaR39
  subst xZeta
  have hNcV : (Value.field (q.intermediateAccs.toL.length : F) : SourceValue F) =
      natV q.intermediateAccs.toL.length := rfl
  rw [hNcV] at evPcs
  have hFri39 : Refine.RepFriProof m39 q.openingProof
      (.construct "ProofDeserialize::FriProof" "Mk" [xFc, xCpw, xFio, xFcpo, xFfp, xQpw]) := by
    rw [← hfPeq]; exact Refine.repFriProof_mono e39 hPfriR
  obtain ⟨x40, hPin01, hPinsFit, hPcsOkFn⟩ := callees.pcsFri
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
    (by have := hSok.1; omega) cnq (by have := hKf.cp_le; omega) (by have := hKf.qp_le; omega)
    cpin hPcsWf hObsLt (hb.mono (sub% hcl)) (callees.sb_mono (sub% hcl) hsamp) evPcs
  obtain ⟨hPcsOk, hPcsLog⟩ := hPcsOkFn hPcs1
  -- last_acc
  have e40 := e39.trans x40
  obtain ⟨hm41, -, hLastR⟩ := last_acc_refines q.intermediateAccs
    (repExtList_iff_rep.2 (Refine.repExtList_mono e40 hPaccR)) (drop_sym evLast)
  -- Assemble verifyShardWithFloorGF and verifyShardWithFloorGWithLog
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
  have hLbGe1 : ¬ (S.params.logBlowup < 1) := by have := hKf.lb_pos; omega
  have hNqGe1 : ¬ (S.params.numQueries < 1) := by have := hKf.nq_pos; omega
  have hCpLe32 : ¬ (S.params.commitPowBits > 32) := by have := hKf.cp_le; omega
  have hQpLe32 : ¬ (S.params.queryPowBits > 32) := by have := hKf.qp_le; omega
  have hShardEq : verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins =
      { ok := 1, lastAcc := lastAcc q.intermediateAccs } := by
    unfold verifyShardWithFloorGF
    simp only [hChEq, hMlaEq, hLfEq, hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
      hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
      hLdOk, hCoEqLds, hSfsOk, hZetaNz, hClAccOk, hOodOk, hPoEq, hPcsOk,
      bne_self_eq_false, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2]
  rw [hShardEq]
  refine ⟨extAll, rfl, by rw [hm41]; exact repExt_iff_rep.1 hLastR, ?_⟩
  intro hle e he
  have hFsEq : shardFiatShamirG G inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs =
      shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs :=
    shardFiatShamirGF_64 G ▸ shardFiatShamirGF_mono hle (by omega)
  have hFsFst : (shardFiatShamirGWithLog G inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).1 =
      shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs :=
    ((shardFiatShamirGWithLog_tracks inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).val_eq G).trans hFsEq
  unfold verifyShardWithFloorGWithLog at he
  simp [hChEq, hMlaEq, hLfEq, hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
    hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
    hLdOk, hCoEqLds, hClAccOk, hPoEq] at he
  rw [ite_eq_right] at he
  swap
  · intro hbad
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2] at hbad
  rcases (mem_logBind_snd _ _ _).mp he with he | he
  · have hm := hSfsLog hle e he
    rw [hlog]; simp [hm]
  · rw [hFsFst] at he
    simp only [hSfsOk, hZetaNz, hOodOk, Nat.one_ne_zero, Nat.zero_ne_one, or_self,
      ↓reduceIte, mem_logMap_snd] at he
    have hm := hPcsLog hle e he
    rw [hlog]; simp [hm]

/-- **Strict `fuel = 64` specialization of `verify_shard_refinesGF`** targeting
`CompressWrapPureG.verifyShardWithFloorG G 1`. -/
theorem verify_shard_refinesG {G : ByteOracleFn} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G 64 SB)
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
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log := by
  obtain ⟨ext, hok, hrep, hlg⟩ := verify_shard_refinesGF callees hS hSok hOod hS2w hHd wfHd
    hShard hQ wfQ hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp
  rw [← verifyShardWithFloorGF_64 G]
  exact ⟨ext, hok, hrep, hlg (Nat.le_refl 64)⟩

/-! ## Section 6: `StarkVerifier::verify_shards` -/

private theorem verify_shards_leGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB) (n : Nat) :
    ∀ {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
      {inp : ByteList} {lch fch z0 acc : ExtGl}
      {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
    cs.length ≤ n →
    ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv →
    OodKeyOk S.circuits S.prepIndices →
    (∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) →
    byteListLen inp < 2 ^ 58 →
    (S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) →
    shard + (headersL H).length < 2 ^ 32 →
    RepExt h acc av →
    ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs log →
    Bounded cs → SB cs →
    Heap.Extends h h' ∧
      (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H P N shard inp lch fch z0 acc).2,
          e ∈ log) := by
  induction n with
  | zero =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs log hcs ctx
      _ _ _ _ _ hacc ob _ _
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obsG rfl ob with
      ⟨ldH, ldP, hr, hh, -, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcalls, _⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloorGF],
        by simpa [verifyShardsWithFloorGF] using hacc,
        fun _ _ he => by simp [verifyShardsWithFloorGWithLog] at he⟩
    · subst hcalls; simp at hcs
  | succ n ih =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs log hcs ctx
      hOod hS2w hInpLen hPinsAll hsh hacc ob hb hsamp
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obsG rfl ob with
      ⟨ldH, ldP, hr, hh, -, -⟩ |
      ⟨xh, xhr, xp, xpr, m1, csNP, _, xpins, xprest, vR, m2, csVS, lgVS, csRec, lgRec, vS, vA,
        m3, csAdd, _, ldH, ldP, eNP, eVS, hAdd, eAdd, eRec, hcalls, hlog⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloorGF],
        by simpa [verifyShardsWithFloorGF] using hacc,
        fun _ _ he => by simp [verifyShardsWithFloorGWithLog] at he⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      obtain ⟨hd, hds, eH, hhd, hHr⟩ := repList_cons ctx.headers ldH
      obtain ⟨q, qs, eP, hq, hPr⟩ := repList_cons ctx.proofs ldP
      obtain ⟨Hr, rfl, eHr⟩ := headers_toL_cons eH
      obtain ⟨Pr, rfl, ePr⟩ := proofs_toL_cons eP
      have sub : ∀ {c : Call F} {l : List (Call F)}, c ∈ l →
          (l = csNP ∨ l = csVS ∨ l = csAdd ∨ l = csRec) → c ∈ cs := by
        intro c l hc hl
        rw [hcalls]
        rcases hl with rfl | rfl | rfl | rfl <;> simp [hc]
      have hlen : csRec.length ≤ n := by
        rw [hcalls] at hcs
        simp only [List.length_cons, List.length_append] at hcs
        omega
      -- `next_pins`
      obtain ⟨x1, pv1, rv1, hpr, hpins, hrest⟩ := next_pins_refines ctx.pinned (drop_sym eNP)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      -- `verify_shard`
      have hlenH : (headersL (.cons hd Hr)).length = hds.length + 1 := by
        simp [headersL, headersL_toL, eHr]
      have hShardLt : shard < 2 ^ 32 := by omega
      obtain ⟨x2, hok, hlast, hLogVS⟩ := verify_shard_refinesGF callees
        (Refine.repSys_mono x1 ctx.sys) ctx.sysOk hOod hS2w
        (Refine.repShardHeader_mono x1 hhd) (ctx.headersWf hd (by simp [headersL])) hShardLt
        (Refine.repProof_mono x1 hq) (ctx.proofsWf q (by simp [proofsL]))
        (RepBytes.mono x1 ctx.input) hInpLen
        (repExt_mono x1 ctx.lch) (repExt_mono x1 ctx.fch) (repExt_mono x1 ctx.z0)
        (repExtListList_iff_rep.1 hpins) (nextPins_wf ctx.pinnedWf)
        (fun hp1 => nextPins_small (hPinsAll hp1))
        eVS (hb.mono fun c hc => sub hc (.inr (.inl rfl)))
        (callees.sb_mono (fun c hc => sub hc (.inr (.inl rfl))) hsamp)
      -- next index & accumulator
      have hS := natV_add_one hAdd
      subst hS
      obtain ⟨x3, hsum⟩ := eg3Add_leaf (repExt_mono (x1.trans x2) hacc) hlast (drop_sym eAdd)
      have x123 := x1.trans (x2.trans x3)
      have ctx' : ShardsCtx S Hr Pr (restPins N) inp lch fch z0 m3 sv xhr xpr xprest iv lv fv zv :=
        { sys := Refine.repSys_mono x123 ctx.sys
          sysOk := ctx.sysOk
          headers := by
            show Aiur.Library.List.RepList Refine.headerNodeEnum Refine.RepShardHeader _ Hr.toL _
            rw [eHr]
            exact Aiur.Library.List.repList_heapMono₂ _ Refine.repShardHeader_mono x123 hHr
          headersWf := fun hd' hm => ctx.headersWf hd' (by simp [headersL]; exact .inr hm)
          proofs := by
            show Aiur.Library.List.RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
            rw [ePr]
            exact Aiur.Library.List.repList_heapMono₂ _ Refine.repProof_mono x123 hPr
          proofsWf := fun q' hm => ctx.proofsWf q' (by simp [proofsL]; exact .inr hm)
          pinned := repRound_mono (x2.trans x3) hrest
          pinnedWf := restPins_wf ctx.pinnedWf
          input := RepBytes.mono x123 ctx.input
          lch := repExt_mono x123 ctx.lch
          fch := repExt_mono x123 ctx.fch
          z0 := repExt_mono x123 ctx.z0 }
      have hsh' : shard + 1 + (headersL Hr).length < 2 ^ 32 := by
        rw [hlenH] at hsh
        rw [headersL_toL, eHr]
        omega
      obtain ⟨x4, hok', hlast', hLogRec⟩ := ih hlen ctx' hOod hS2w hInpLen
        (fun hp1 => restPins_small (hPinsAll hp1)) hsh' hsum eRec
        (hb.mono fun c hc => sub hc (.inr (.inr (.inr rfl))))
        (callees.sb_mono (fun c hc => sub hc (.inr (.inr (.inr rfl)))) hsamp)
      refine ⟨x123.trans x4, ?_, ?_, ?_⟩
      · simp only [verifyShardsWithFloorGF, hok]; simpa using hok'
      · simp only [verifyShardsWithFloorGF, hok]; simpa using hlast'
      · intro hle e he
        have hShFst : (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0
            (nextPins N)).1 =
            verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 (nextPins N) :=
          ((verifyShardWithFloorGWithLog_tracks 1 S hd shard q inp lch fch z0
            (nextPins N)).val_eq G).trans (verifyShardWithFloorGF_eq_pureG_of_le hle (by omega))
        unfold verifyShardsWithFloorGWithLog at he
        simp only [mem_logBind_snd, hShFst, hok, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at he
        rcases he with he | he
        · have hm := hLogVS hle e he
          rw [hlog]; simp [hm]
        · have hm := hLogRec hle e he
          rw [hlog]; simp [hm]

/-- **Oracle-parametric lenient refinement of `StarkVerifier::verify_shards`** against
`Refine.LenientG.verifyShardsWithFloorGF G fuel 1`, with `CallsLogBase.verifyShardsWithFloorGWithLog`
inclusion when `fuel ≤ 64`. -/
theorem verify_shards_refinesGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB)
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
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : RepExt h acc av)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧
      (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H P N shard inp lch fch z0 acc).2,
          e ∈ log) :=
  verify_shards_leGF callees cs.length (le_refl _) ctx hOod hS2w hInpLen hPinsAll hsh hacc ob hb
    hsamp

/-- **Strict `fuel = 64` specialization of `verify_shards_refinesGF`** targeting
`CompressWrapPureG.verifyShardsWithFloorG G 1`. -/
theorem verify_shards_refinesG {G : ByteOracleFn} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G 64 SB)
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
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : RepExt h acc av)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧
      (verifyShardsWithFloorG G 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorG G 1 S H P N shard inp lch fch z0 acc).lastAcc r ∧
      ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H P N shard inp lch fch z0 acc).2, e ∈ log := by
  obtain ⟨ext, hok, hrep, hlg⟩ := verify_shards_refinesGF callees ctx hOod hS2w hInpLen hPinsAll
    hsh hacc ob hb hsamp
  rw [← verifyShardsWithFloorGF_64 G]
  exact ⟨ext, hok, hrep, hlg (Nat.le_refl 64)⟩

/-! ## Section 7: `StarkVerifier::batch_challenges` and Batch-Challenge Segment -/

/-- **Oracle-parametric lenient refinement of `StarkVerifier::batch_challenges`** against
`Refine.LenientG.batchChallengesGF G fuel`, fixing `byteListLen input = 56` and proving
`CallsLogBase.batchChallengesGWithLog` inclusion when `fuel ≤ 64`. -/
theorem batch_challenges_refinesGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB)
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv hv mv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hHr : Refine.RepShardHeaderList h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, HeaderOk hd)
    (hMr : Refine.RepBatchMessageList h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hNr : Refine.RepOpenedRound h N nv) (wfN : Refine.ProofDes.PinnedWf countBound S.params.pinning N)
    (ob : ObsFnV6 W G "StarkVerifier::batch_challenges" [sv, hv, mv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ (batchChallengesGF G fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesGF G fuel S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      (fuel ≤ 64 → ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (batchChallengesGF G fuel S H M N).z0 zv ∧
        RepExt h' (batchChallengesGF G fuel S H M N).lch lv ∧
        RepExt h' (batchChallengesGF G fuel S H M N).fch fv ∧
        RepBytes h' (batchChallengesGF G fuel S H M N).input iv := by
  have hS := repSys_of_rep hSr
  have hH := repHeaders_of_rep hHr
  have hM := repMessages_iff_rep.2 hMr
  have hN := repRound_iff_rep.2 hNr
  obtain ⟨xPar0, xTl0, xC0, xCom0, xIdx0, hsv, _, hTl, hC, hCom, hIdx⟩ := id hS
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  have hHn32 : (headersL H).length < 2 ^ 32 := by omega
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_challenges».obsG rfl ob with
    ⟨xPar, xTl, xC, xCom, xIdx, vcap, m1, cs1, _, m2, cs2, _, m3, cs3, lgFs, l, f, i, hsys, eCap,
      ePin, ldN, eFs, hr, hh, hcalls, hlog⟩ |
    ⟨xPar, xTl, xC, xCom, xIdx, vcap, m1, cs1, _, m2, cs2, _, v, m3, cs3, _, cs4, lgFs, hsys, eCap,
      ePin, ePins, hv1, eFs, hcalls, hlog⟩
  · rw [hsv] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
    obtain ⟨x1, hcap⟩ := opt_commit_cap_refines hCom (drop_sym eCap)
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines (repSys_mono x1 hS) (drop_sym ePin)
    have hp0 : S.params.pinning = 0 :=
      natCast_inj hpinC (by simp [Canon, p]) (by simpa using (Value.field.inj hpin).symm)
    rw [← roundNodeEnum_eq] at ldN
    have hN0 := round_eq_nil (repList_nil (repRound_mono x1 hN) ldN)
    subst hN0 hh hr
    obtain ⟨x2, hok, hFsLog, l', f', i', hr', hl, hf, hi⟩ :=
      callees.batchFs (repU64List_mono x1 hTl) hcap (repHeaders_mono x1 hH)
        (repMessages_mono x1 hM) hHok hHn32 hMok hBinp
        (hb.mono fun c hc => by rw [hcalls]; simp [hc])
        (callees.sb_mono (fun c hc => by rw [hcalls]; simp [hc]) hsamp) eFs
    have hlen56 := batchFiatShamirGF_input_len hok
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesGF G fuel S H M .nil =
        let bfs := batchFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallengesGF, hp0]
    rw [hbc]
    refine ⟨x1.trans x2, hok, hlen56, fun h1 => by omega, ?_,
      _, _, _, _, rfl, ⟨extV_extZero.symm, extOk_zero⟩, hl, hf, hi⟩
    intro hle e he
    unfold batchChallengesGWithLog at he
    simp only [hp0, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, mem_logMap_snd] at he
    have hm := hFsLog hle e he
    rw [hlog]; simp [hm]
  · rw [hsv] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
    obtain ⟨x1, hcap⟩ := opt_commit_cap_refines hCom (drop_sym eCap)
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines (repSys_mono x1 hS) (drop_sym ePin)
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : Refine.ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩
      · omega
      · exact w
    obtain ⟨rfl, rfl⟩ := pins_ok_refines len3_leaf H (repSysCircuits_mono x1 hC)
      (repOptIdxs_mono x1 hIdx) (repHeaders_mono x1 hH) (repRound_mono x1 hN) wfN' hSok.widths
      (drop_sym ePins)
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hPinInp := (pinsInputOk_of_pinsOk hSok hHlen hpo).1
    obtain ⟨x2, hok, hFsLog, z', l', f', i', hr', hz, hl, hf, hi⟩ :=
      callees.pinnedFs (repU64List_mono x1 hTl) hcap (repHeaders_mono x1 hH)
        (repMessages_mono x1 hM) (repRound_mono x1 hN) hHok hHn32 hMok hBinp hPinInp
        (hb.mono fun c hc => by rw [hcalls]; simp [hc])
        (callees.sb_mono (fun c hc => by rw [hcalls]; simp [hc]) hsamp) eFs
    have hlen56 := pinnedFiatShamirGF_input_len hok
    have hbc : batchChallengesGF G fuel S H M N =
        pinnedFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallengesGF, hp1, hpo]
    rw [hbc]
    refine ⟨x1.trans x2, hok, hlen56, fun _ => hpo, ?_, z', l', f', i', hr', hz, hl, hf, hi⟩
    intro hle e he
    unfold batchChallengesGWithLog at he
    simp only [hp1, hpo, beq_iff_eq, ↓reduceIte, Nat.one_ne_zero] at he
    have hm := hFsLog hle e he
    rw [hlog]; simp [hm]

/-- **Strict `fuel = 64` specialization of `batch_challenges_refinesGF`** targeting
`CompressWrapPureG.batchChallengesG G`. -/
theorem batch_challenges_refinesG {G : ByteOracleFn} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G 64 SB)
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv hv mv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hHr : Refine.RepShardHeaderList h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, HeaderOk hd)
    (hMr : Refine.RepBatchMessageList h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hNr : Refine.RepOpenedRound h N nv) (wfN : Refine.ProofDes.PinnedWf countBound S.params.pinning N)
    (ob : ObsFnV6 W G "StarkVerifier::batch_challenges" [sv, hv, mv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ (batchChallengesG G S H M N).ok = 1 ∧
      byteListLen (batchChallengesG G S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      (∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (batchChallengesG G S H M N).z0 zv ∧
        RepExt h' (batchChallengesG G S H M N).lch lv ∧
        RepExt h' (batchChallengesG G S H M N).fch fv ∧
        RepBytes h' (batchChallengesG G S H M N).input iv := by
  obtain ⟨ext, hok, hlen56, hpo, hlg, rest⟩ := batch_challenges_refinesGF callees hSr hSok hHr
    hHlen hHok hMr hMok hBinp hNr wfN ob hb hsamp
  rw [← batchChallengesGF_64 G]
  exact ⟨ext, hok, hlen56, hpo, hlg (Nat.le_refl 64), rest⟩

private theorem batch_challenges_segGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB)
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv capv xPar xTl xC xCom xIdx hv mv pv bv nv xZ xL xF xIn : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hS : RepSys h S sv) (hSok : SysOk S) (hTl : RepU64List h S.transcriptLimbs xTl)
    (hC : RepSysCircuits h S.circuits xC) (hIdx : RepOptIdxs h S.prepIndices xIdx)
    (hcap : RepDigestList h (optCommitCap S.prepCommit) capv)
    (hH : RepHeaders h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, HeaderOk hd)
    (hM : RepMessages h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hN : RepRound h N nv) (wfN : Refine.ProofDes.PinnedWf countBound S.params.pinning N)
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».SegG_pgmiovbd
      v6IsOracle (V6OracleRel G) capv xPar xTl xC xCom xIdx hv mv pv nv sv bv
      h (.tuple [xZ, xL, xF, xIn]) h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ (batchChallengesGF G fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesGF G fuel S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      (fuel ≤ 64 → ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) ∧
      RepExt h' (batchChallengesGF G fuel S H M N).z0 xZ ∧
      RepExt h' (batchChallengesGF G fuel S H M N).lch xL ∧
      RepExt h' (batchChallengesGF G fuel S H M N).fch xF ∧
      RepBytes h' (batchChallengesGF G fuel S H M N).input xIn := by
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  have hHn32 : (headersL H).length < 2 ^ 32 := by omega
  cases seg with
  | n0 m1 cs1 _ m2 cs2 lgFs l f i ePin ldN eFs hr hh hcalls hlog =>
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS (drop_sym ePin)
    have hp0 : S.params.pinning = 0 :=
      natCast_inj hpinC (by simp [Canon, p]) (by simpa using (Value.field.inj hpin).symm)
    rw [← roundNodeEnum_eq] at ldN
    have hN0 := round_eq_nil (repList_nil hN ldN)
    subst hN0 hh
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    obtain ⟨x, hok, hFsLog, l', f', i', hr', hl, hf, hi⟩ :=
      callees.batchFs hTl hcap hH hM hHok hHn32 hMok hBinp
        (hb.mono fun c hc => by rw [hcalls]; simp [hc])
        (callees.sb_mono (fun c hc => by rw [hcalls]; simp [hc]) hsamp) eFs
    have hlen56 := batchFiatShamirGF_input_len hok
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesGF G fuel S H M .nil =
        let bfs := batchFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallengesGF, hp0]
    rw [hbc]
    refine ⟨x, hok, hlen56, fun h1 => by omega, ?_, ⟨extV_extZero.symm, extOk_zero⟩, hl, hf, hi⟩
    intro hle e he
    unfold batchChallengesGWithLog at he
    simp only [hp0, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, mem_logMap_snd] at he
    have hm := hFsLog hle e he
    rw [hlog]; simp [hm]
  | n1 m1 cs1 _ v m2 cs2 _ cs3 lgFs ePin ePins hv1 eFs hcalls hlog =>
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS (drop_sym ePin)
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : Refine.ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩
      · omega
      · exact w
    obtain ⟨rfl, rfl⟩ := pins_ok_refines len3_leaf H hC hIdx hH hN wfN' hSok.widths (drop_sym ePins)
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hPinInp := (pinsInputOk_of_pinsOk hSok hHlen hpo).1
    obtain ⟨x, hok, hFsLog, z', l', f', i', hr', hz, hl, hf, hi⟩ :=
      callees.pinnedFs hTl hcap hH hM hN hHok hHn32 hMok hBinp hPinInp
        (hb.mono fun c hc => by rw [hcalls]; simp [hc])
        (callees.sb_mono (fun c hc => by rw [hcalls]; simp [hc]) hsamp) eFs
    have hlen56 := pinnedFiatShamirGF_input_len hok
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesGF G fuel S H M N =
        pinnedFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallengesGF, hp1, hpo]
    rw [hbc]
    refine ⟨x, hok, hlen56, fun _ => hpo, ?_, hz, hl, hf, hi⟩
    intro hle e he
    unfold batchChallengesGWithLog at he
    simp only [hp1, hpo, beq_iff_eq, ↓reduceIte, Nat.one_ne_zero] at he
    have hm := hFsLog hle e he
    rw [hlog]; simp [hm]

/-! ## Section 8: `StarkVerifier::verify_batch` and `StarkVerifier::verify_batch_at` -/

/-- The claims returned by `StarkVerifier::verify_batch(sys, batch)` under `ObsFnV6` always
represent `batchClaims B.headers` in the final heap (independent of `G`, fuel, or claim bounds). -/
theorem verify_batch_claims_refinesG {G : ByteOracleFn} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hBr : Refine.RepBatch h B bv)
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log) :
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims B.headers) r := by
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, -, -, -⟩ := id hB
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».obsG rfl ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, _, vLen, m1, csLen, _, vBnd, m3, csBnd, _, vBud, m4,
      csBud, _, vLP, vLH, m5, csLP, _, m6, csLH, _, vPr, m7, csPr, _, xPar, xTl, xC, xCom, xIdx,
      vFM, mFM, csFM, _, vW, m8, csW, _, vU, mU, csU, _,
      vCap, m9, csCap, _, m10, csSeg, _, xZ, xL, xF, xIn, vAcc, m11, csAcc, _, vTot, m12,
      csSh, _, vZ, m13, csZ, _, csCl, _,
      hbat, eLen, eCnt, _, eBnd, _, eBud, _, eLP, eLH, _, ePr, _, _, eFM, _, eW, _, eU, _, eCap,
      seg, eAcc, eSh, eZ, _, eCl, _, _⟩
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  have xSeg : Heap.Extends m9 m10 := by
    cases seg with
    | n0 _ _ _ _ _ _ _ _ _ ePin _ eFs _ hh _ _ =>
      subst hh; exact (obsFnG_v6_heap_extends ePin).trans (obsFnG_v6_heap_extends eFs)
    | n1 _ _ _ _ _ _ _ _ _ ePin ePins _ eFs _ _ =>
      exact ((obsFnG_v6_heap_extends ePin).trans (obsFnG_v6_heap_extends ePins)).trans
        (obsFnG_v6_heap_extends eFs)
  have ext13 : Heap.Extends h m13 :=
    Heap.Extends.trans (obsFnG_v6_heap_extends eLen) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eCnt) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eBnd) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eBud) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eLP) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eLH) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends ePr) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eFM) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eW) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eU) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eCap) <|
      Heap.Extends.trans xSeg <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eAcc) <|
      Heap.Extends.trans (obsFnG_v6_heap_extends eSh) <|
      obsFnG_v6_heap_extends eZ
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers
    (repHeaders_mono ext13 hH) (drop_sym eCl)
  exact ⟨ext13.trans x14, hcl⟩

private theorem ite_claims_eq {c : Bool} {r : VerifyBatchOut} {cl : U64ListList}
    (hAcc : (if c = true then { ok := 0, claims := .nil } else r).ok = 1)
    (ih : r.ok = 1 → r.claims = cl) :
    (if c = true then { ok := 0, claims := .nil } else r).claims = cl := by
  cases c
  · exact ih hAcc
  · exact absurd hAcc Nat.zero_ne_one

/-- Whenever `verifyBatchWithFloorGF G fuel 1 S B` accepts, its claims are `batchClaims B.headers`. -/
theorem verifyBatchWithFloorGF_claims_eq {G : ByteOracleFn} {fuel : Nat} {S : SysKey}
    {B : BatchProof} (hAcc : (verifyBatchWithFloorGF G fuel 1 S B).ok = 1) :
    (verifyBatchWithFloorGF G fuel 1 S B).claims = batchClaims B.headers := by
  unfold verifyBatchWithFloorGF at hAcc ⊢
  refine ite_claims_eq hAcc fun hAcc => ite_claims_eq hAcc fun hAcc =>
    ite_claims_eq hAcc fun hAcc => ite_claims_eq hAcc fun hAcc =>
    ite_claims_eq hAcc fun hAcc => ite_claims_eq hAcc fun hAcc =>
    ite_claims_eq hAcc fun hAcc => ite_claims_eq hAcc fun hAcc =>
    ite_claims_eq hAcc fun hAcc => ite_claims_eq hAcc fun hAcc =>
    ite_claims_eq hAcc fun hAcc => ite_claims_eq hAcc fun hAcc =>
    ite_claims_eq hAcc fun _ => rfl

/-- **Oracle-parametric lenient refinement of `StarkVerifier::verify_batch`** against
`Refine.LenientG.verifyBatchWithFloorGF G fuel 1`, discharging all hash-free callees internally
and establishing `(CallsLogBase.verifyBatchWithFloorGWithLog G 1 S B).2 ⊆ log` when `fuel ≤ 64`. -/
theorem verify_batch_refinesGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB)
    {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : Refine.ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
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
  obtain ⟨xPar0, xTl0, xC0, xCom0, xIdx0, hsv, _, hTl, hC, hCom, hIdx⟩ := id hS
  obtain ⟨wfH, wfM, wfP, wfN⟩ := hBok
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».obsG rfl ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, _, vLen, m1, csLen, _, vBnd, m3, csBnd, _, vBud, m4,
      csBud, _, vLP, vLH, m5, csLP, _, m6, csLH, _, vPr, m7, csPr, _, xPar, xTl, xC, xCom, xIdx,
      vFM, mFM, csFM, _, vW, m8, csW, _, vU, mU, csU, _,
      vCap, m9, csCap, _, m10, csSeg, lgSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, _, vTot, m12,
      csSh, lgSh, vZ, m13, csZ, _, csCl, _,
      hbat, eLen, eCnt, hCnt, eBnd, hBnd, eBud, hBud, eLP, eLH, hLeq, ePr, hPr, hsys, eFM, _,
      eW, hW, eU, _, eCap, seg, eAcc, eSh, eZ, hZ, eCl, hcalls, hlog⟩
  have sub : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → Bounded l := fun hl => hb.mono hl
  have subS : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → SB l := fun hl => callees.sb_mono hl hsamp
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  rw [hsv] at hsys
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
  -- 1. shard count
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader hH (drop_sym eLen)
  have hnB : (headersL B.headers).length < countBound := wfH.1
  have hp : p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnp : (headersL B.headers).length < p := by omega
  obtain ⟨x2, hcnt⟩ := shardCountLeaf (drop_sym eCnt) (sub fun c hc => by rw [hcalls]; simp [hc])
  have hcnt1 := hcnt hCnt
  rw [val_natCast hnp] at hcnt1
  have hHlenLe : (headersL B.headers).length ≤ 65536 := by
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hne
      omega
  -- 2. key & header bounds, row budget
  obtain ⟨x3, hbnd⟩ := batchBoundsLeaf_of_lookupCounts (repSys_mono x2 hS) hSok
    hSok.lookupCounts (repHeaders_mono x2 hH) (drop_sym eBnd)
  have hbnd1 := hbnd hBnd
  have x23 := x2.trans x3
  obtain ⟨x4, hbud⟩ := rowBudgetLeaf (repSys_mono x23 hS) hSok (repHeaders_mono x23 hH) wfH hbnd1
    (drop_sym eBud) (sub fun c hc => by rw [hcalls]; simp [hc])
  have hbud1 := hbud hBud
  have x24 := x23.trans x4
  obtain ⟨hlk, hcpulls, hrows⟩ : ¬ (lookupsCountOk S.circuits == 0) = true ∧
      ¬ (circuitCallPullsOk S.circuits == 0) = true ∧
      batchRowsOk (circuitRowWeights S.circuits) B.headers 0 = 1 := by
    unfold batchBoundsOk at hbnd1
    split at hbnd1
    · simp at hbnd1
    · split at hbnd1
      · simp at hbnd1
      · exact ⟨by assumption, by assumption, hbnd1⟩
  -- 3. one proof per header
  obtain ⟨rfl, rfl⟩ := lenProofs_leaf RepProof (repProofs_mono x24 hP) (drop_sym eLP)
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader (repHeaders_mono x24 hH) (drop_sym eLH)
  have hpB : (proofsL B.proofs).length < countBound := wfP.1
  have hpl : (proofsL B.proofs).length = (headersL B.headers).length :=
    natCast_inj (by unfold Canon; omega) hnp (Value.field.inj hLeq)
  -- 4. closure messages & widths
  obtain ⟨x7, hpr⟩ := closurePairsLeaf (repMessages_mono x24 hM) wfM (drop_sym ePr)
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hpr1 := hpr hPr
  have x27 := x24.trans x7
  obtain ⟨-, xFM, hfm⟩ := assert_no_forbidden_memseg_refines
    (repSysCircuits_mono x27 hC) hSok.circuitOk (drop_sym eFM)
  have x27f := x27.trans xFM
  obtain ⟨x8, hw⟩ := closureWidthsLeaf (repSysCircuits_mono x27f hC) hSok (repHeaders_mono x27f hH)
    wfH (repMessages_mono x27f hM) wfM (drop_sym eW) (sub fun c hc => by rw [hcalls]; simp [hc])
  have hw1 := hw hW
  have x28 := x27f.trans x8
  obtain ⟨-, xU, hunseg⟩ := assert_unsegmented_rom_shards_ok_refines
    (repSysCircuits_mono x28 hC) hSok.circuitOk (repHeaders_mono x28 hH) wfH.1 (drop_sym eU)
  obtain ⟨x9, hcap⟩ := opt_commit_cap_refines (repOptCommit_mono (x28.trans xU) hCom) (drop_sym eCap)
  have x29 := (x28.trans xU).trans x9
  -- 5. derive HeaderOk, MessagesOk, and BatchInputOk
  have hHdrBnds := batchRowsOk_header_bounds _ _ _ hrows
  have hCircLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hClHdr := (header_claimsOk_of_batch hClTotal).1
  have hHok : ∀ hd ∈ headersL B.headers, HeaderOk hd := by
    intro hd hhd
    have hb' := hHdrBnds hd hhd
    rw [circuitRowWeights_len'] at hb'
    exact ⟨by omega, (wfH.2 hd hhd).2.2.1.2, hClHdr hd hhd⟩
  have hMpair := closurePairsBoundsLeaf_closed (by rw [hpr1]; exact Nat.one_ne_zero)
  have hMok : MessagesOk B.messages :=
    ⟨by omega, fun m hm => by have := hMpair.2 m hm; omega⟩
  have hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit)
      B.headers B.messages := by
    refine batchInputOk_of_bounds hTlLen hCapLen hHlenLe (fun hd hhd => ?_) hClTotal hMpair
    have hb' := hHdrBnds hd hhd
    rw [circuitRowWeights_len'] at hb'
    obtain ⟨d, hdEq, -⟩ := (wfH.2 hd hhd).2.1
    exact ⟨by omega, by omega, by rw [hdEq]; rfl⟩
  -- 6. batch challenges segment
  obtain ⟨x10, hch, hInp56, hPo1, hChLog, hz, hl, hf, hi⟩ := batch_challenges_segGF callees
    (repSys_mono x29 hS) hSok (repU64List_mono x29 hTl) (repSysCircuits_mono x29 hC)
    (repOptIdxs_mono x29 hIdx) hcap (repHeaders_mono x29 hH) hHlenLe hHok
    (repMessages_mono x29 hM) hMok hBinp (repRound_mono x29 hN) wfN seg
    (sub fun c hc => by rw [hcalls]; simp [hc])
    (subS fun c hc => by rw [hcalls]; simp [hc])
  have x210 := x29.trans x10
  -- 7. messages accumulator
  obtain ⟨x11, hmok, hacc⟩ := messagesAccLeaf ⟨extV_extZero.symm, extOk_zero⟩
    (repMessages_mono x210 hM) wfM hl hf (drop_sym eAcc)
    (sub fun c hc => by rw [hcalls]; simp [hc])
  -- 8. shard loop
  rw [← natV_zero] at eSh
  have x211 := x210.trans x11
  have ctx : ShardsCtx S B.headers B.proofs B.pinned
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).input
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).z0
      m11 sv xH0 xP0 xN0 xIn xL xF xZ :=
    { sys := Refine.repSys_mono x211 hSr
      sysOk := hSok
      headers := Refine.repShardHeaderList_mono x211 hHP.1
      headersWf := wfH.2
      proofs := Refine.repProofList_mono x211 hHP.2
      proofsWf := wfP.2
      pinned := repRound_mono x211 hN
      pinnedWf := by
        rcases wfN with ⟨-, e⟩ | ⟨-, w⟩
        · rw [e]; simp [roundL]
        · exact w.2
      input := RepBytes.mono x11 hi
      lch := repExt_mono x11 hl
      fch := repExt_mono x11 hf
      z0 := repExt_mono x11 hz }
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL, pins.toL.length < 2 ^ 16 ∧
        ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 :=
    fun hp1 => (pinsInputOk_of_pinsOk hSok hHlenLe (hPo1 hp1)).2
  obtain ⟨x12, hsok, htot, hShLog⟩ := verify_shards_refinesGF callees (shard := 0) ctx hOod hS2w
    (by omega) hPinsAll (by omega) hacc eSh
    (sub fun c hc => by rw [hcalls]; simp [hc])
    (subS fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨x13, hz0⟩ := extIsZero_leaf htot (drop_sym eZ)
  rw [hZ] at hz0
  have hz1 : extIsZero (verifyShardsWithFloorGF G fuel 1 S B.headers B.proofs B.pinned 0
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).input
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch).lastAcc).lastAcc = 1 := by
    rcases extIsZero_bit _ with e | e
    · rw [e] at hz0; simp [natV] at hz0
    · exact e
  -- 9. claims
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers
    (repHeaders_mono (x211.trans (x12.trans x13)) hH) (drop_sym eCl)
  -- 10. assemble verifyBatchWithFloorGF and verifyBatchWithFloorGWithLog
  have hcnt2 : ¬ ((shardHeaderListLen B.headers == 0 || shardHeaderListLen B.headers > 65536) =
      true) := by
    rw [shardHeaderListLen_eq]
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · assumption
  have hcw : ¬ (((assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).fst == 0 ||
      (assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).snd >
        shardHeaderListLen B.headers * natListLen (systemRomWidths S.circuits)) = true) := by
    unfold closureWidthsOk at hw1
    simp only at hw1
    split at hw1
    · simp at hw1
    · assumption
  have hpl' : shardProofListLen B.proofs = shardHeaderListLen B.headers := by
    rw [shardProofListLen_eq, shardHeaderListLen_eq, hpl]
  have hHne : B.headers ≠ .nil := by
    intro h0; rw [h0] at hcnt2; simp [shardHeaderListLen] at hcnt2
  have hlb2 : S.params.logBlowup = 2 :=
    verify_shards_obsG_lb2 (repSys_mono x211 hS) hSok (repHeaders_mono x211 hH) hHne eSh
  have hbud1' : rowBudgetOkWithFloor 1 S B.headers = 1 := by
    change rowBudgetOk S B.headers = 1
    rw [RowBudgetSpec.rowBudgetOk_eq_floor0_of_lb2 S B.headers hlb2]
    exact hbud1
  have hmir : verifyBatchWithFloorGF G fuel 1 S B =
      { ok := 1, claims := batchClaims B.headers } := by
    unfold verifyBatchWithFloorGF
    simp [hcnt2, hpl', hlk, hcpulls, hrows, hbud1', hpr1, hfm, hcw, hunseg, hch, hmok, hsok, hz1]
  refine ⟨x211.trans (x12.trans (x13.trans x14)), by rw [hmir], by rw [hmir]; exact hcl, ?_⟩
  intro hle e he
  have hBchFst : (batchChallengesGWithLog G S B.headers B.messages B.pinned).1 =
      batchChallengesGF G fuel S B.headers B.messages B.pinned :=
    ((batchChallengesGWithLog_tracks S B.headers B.messages B.pinned).val_eq G).trans
      (batchChallengesGF_eq_pureG_of_le hle (by omega))
  unfold verifyBatchWithFloorGWithLog at he
  simp only [hcnt2, hpl', hlk, hcpulls, hrows, hbud1', hpr1, hfm, hcw, hunseg,
    Bool.false_eq_true, bne_self_eq_false, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte,
    mem_logBind_snd, hBchFst, hch, hmok, mem_logMap_snd] at he
  rcases he with he | he
  · have hm := hChLog hle e he
    rw [hlog]; simp [hm]
  · have hm := hShLog hle e he
    rw [hlog]; simp [hm]

/-- **Strict `fuel = 64` specialization of `verify_batch_refinesGF`** targeting
`CompressWrapPureG.verifyBatchWithFloorG G 1`. -/
theorem verify_batch_refinesG {G : ByteOracleFn} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G 64 SB)
    {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : Refine.ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorG G 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorG G 1 S B).claims r ∧
      ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log := by
  obtain ⟨ext, hok, hrep, hlg⟩ := verify_batch_refinesGF callees hSr hSok hOod hS2w hTlLen
    hCapLen hBr hBok hClTotal ob hb hsamp
  rw [← verifyBatchWithFloorGF_64 G]
  exact ⟨ext, hok, hrep, hlg (Nat.le_refl 64)⟩

/-- `readSystem`-indexed wrapper of `verify_batch_refinesG` matching the shape of
`Refine.Aggr.SliceLeaves.verify_batch` (discharging `SysOk`, `OodKeyOk`, stage-2 width, transcript
limb count, and prep-cap length via `readSystem_extra_ok`). -/
theorem verify_batch_refinesG_of_readSystem {G : ByteOracleFn} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G 64 SB)
    {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    {kb : ByteList} {B : BatchProof}
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs)
    (hSys : (readSystem kb).ok = 1)
    (hSr : Refine.RepSys h (readSystem kb).val sysV)
    (hBok : Refine.ProofDes.BatchProofOk (readSystem kb).val.params.pinning B)
    (hBr : Refine.RepBatch h B bv)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32)) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims r ∧
      ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log := by
  obtain ⟨hSok, hOod, hS2w, hTlLen, hCapLen⟩ := readSystem_extra_ok hSys
  exact verify_batch_refinesG callees hSr hSok hOod hS2w hTlLen hCapLen hBr hBok hClTotal ob hb
    hsamp

/-- **Oracle-parametric lenient refinement of `StarkVerifier::verify_batch_at`** against
`Refine.LenientG.verifyBatchWithFloorGF G fuel 1`, matching the exact signature shape consumed by
`Refine.Aggr.verify_child_observedF`, with `CallsLogBase.verifyBatchWithFloorGWithLog` inclusion
when `fuel ≤ 64`. -/
theorem verify_batch_at_refinesGF {G : ByteOracleFn} {fuel : Nat} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G fuel SB)
    {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorGF G fuel 1 S B).claims C = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log) := by
  have ext := obsFnG_v6_heap_extends ob
  obtain ⟨m1, cs1, _, vpin, m0, cs0, _, xb, xstop, vadd, vfound, m2, cs2, lgVer, vsame, m3,
    cs3, _, ePin, eRead, _, _, eVer, eSame, _, hr, _, hcalls, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obsG rfl ob
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  obtain ⟨rfl, rfl⟩ := sys_pinning_refines (repSys_of_rep hS) (drop_sym ePin)
  obtain ⟨x1, B, bv, hok, hB, hrb⟩ := Refine.ProofDes.read_batch_shape_rep hpinC (drop_sym eRead).erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
  obtain ⟨rfl, -⟩ := hrb
  -- First extract `assertSameClaims (batchClaims B.headers) C = 1` to lift `ClaimsTotalOk`.
  obtain ⟨x2', hcl'⟩ := verify_batch_claims_refinesG hB eVer
  obtain ⟨-, hsame1, -⟩ := Refine.Mmcs.assert_same_claims_refines (drop_sym eSame).erase hcl'
    (repU64ListList_mono (x1.trans x2') hC)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    claimsTotalOk_of_same hsame1 hCtotal
  -- Run `verify_batch_refinesGF`.
  obtain ⟨x2, hvok, hcl, hVerLog⟩ := verify_batch_refinesGF callees
    (Refine.repSys_mono x1 hS) hSok hOod hS2w hTlLen hCapLen hB hok hBtotal eVer
    (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    (callees.sb_mono (fun c hc => by rw [hcalls]; simp [hc]) hsamp)
  obtain ⟨-, hsame2, -⟩ := Refine.Mmcs.assert_same_claims_refines (drop_sym eSame).erase hcl
    (repU64ListList_mono (x1.trans x2) hC)
  refine ⟨ext, hr, B, hok, hvok, hsame2, fun hle e he => ?_⟩
  have hm := hVerLog hle e he
  rw [hlog]; simp [hm]

/-- **Strict `fuel = 64` specialization of `verify_batch_at_refinesGF`** targeting
`CompressWrapPureG.verifyBatchWithFloorG G 1`. -/
theorem verify_batch_at_refinesG {G : ByteOracleFn} {SB : List (Call F) → Prop}
    (callees : SvCalleesG G 64 SB)
    {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SB cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorG G 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorG G 1 S B).claims C = 1 ∧
        ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log := by
  obtain ⟨ext, hr, B, hok, hvok, hsame, hlg⟩ := verify_batch_at_refinesGF callees hS hSok hOod
    hS2w hTlLen hCapLen hC hCtotal ob hb hsamp
  rw [← verifyBatchWithFloorGF_64 G]
  exact ⟨ext, hr, B, hok, hvok, hsame, hlg (Nat.le_refl 64)⟩

/-! ## Section 9: Axiom Guards -/

/-- info: 'RefineG.StarkVerifier.verify_shard_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shard_refinesGF

/-- info: 'RefineG.StarkVerifier.verify_batch_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_refinesGF

/-- info: 'RefineG.StarkVerifier.verify_batch_at_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_at_refinesGF

/-- info: 'RefineG.StarkVerifier.verify_batch_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_refinesG

end RefineG.StarkVerifier
