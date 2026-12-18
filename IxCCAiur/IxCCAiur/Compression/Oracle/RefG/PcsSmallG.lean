import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.DerivedObsGCore
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Refine.Pcs.OpenRow
import IxCCAiur.Compression.Refine.Pcs.FriPow
import IxCCAiur.Compression.Refine.Pcs.FriBetas
import IxCCAiur.Compression.Refine.Pcs.FriTranscript
import IxCCAiur.Compression.Refine.Pcs.MmcsBridge
import IxCCAiur.Compression.Refine.Pcs.FriCommit
import IxCCAiur.Compression.Refine.Pcs.FriCommitOk

/-! # Oracle-Parameterized Small PCS Refinements (`RefineG.PcsSmall`)

Lifts the small hash-calling PCS refinement modules (`Refine.Pcs.{OpenRow, FriPow, FriBetas,
FriTranscript, MmcsBridge, FriCommit, FriCommitOk}`) from concrete `ObsFn` against `keyedDigest`
to `Oracle.ObsFnGBridge.ObsFnV6 W G` against an arbitrary byte oracle
`G : CompressWrapPureG.ByteOracleFn`, targeting `CompressWrapPureG.*G G` and
`Refine.LenientG.*GF G fuel`, together with query-log inclusion in `CallsLogBase.*GWithLog G`.

To decouple compilation from the transcript and MMCS `ObsFnV6` lifts, the three oracle-reaching
callee refinements (`Transcript::ch_sample_ext`, `Transcript::ch_sample_bits`, and
`Mmcs::mmcs_verify_multi`) are bundled in `SmallCalleesG G fuel`. All oracle-free callees are
discharged in one pass through `Oracle.ObsFnGBridge.closedSafe_of_checkClosedSafeKeys` and the
existing `Refine.Pcs` / `Refine.StarkVerifier` / `Refine.ProofDes` lemmas.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false

namespace RefineG.PcsSmall

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Oracle.ObsFnGBridge (ObsFnV6 V6Entry v6IsOracle ClosedSafe checkClosedSafeKeys
  closedSafe_of_checkClosedSafeKeys obsFnG_v6_heap_extends obsFnG_v6_toObsFn_of_closedSafe
  obsFnG_v6_toObsFn_of_closedSafe_plain)
open Refine.LenientG (chSampleGlGF chSampleGlGF_ok01 chSampleGlGF_mono chSampleExtGF
  chSampleExtGF_64 chSampleExtGF_mono chSampleExtGF_eq_pureG_of_le
  sampleExtNGF sampleExtNGF_64 sampleExtNGF_mono sampleExtNGF_eq_pureG_of_le
  pcsBetasGF pcsBetasGF_64 pcsBetasGF_mono pcsBetasGF_eq_pureG_of_le)
open Refine
open Refine.Transcript (ChRep RepExtSample)
open Refine.Pcs

/-! ## Section 1: Oracle-Free Callee Closure -/

/-- Closed set of `v6IsOracle`-free template names covering all hash-free helpers invoked by the
small PCS functions (including polymorphic `Lists::length` instances and the three oracle-free
entry points `Pcs::ext_row_onto`, `Pcs::build_height_infos`, `Pcs::obs_log_arities`). -/
private def safeNames : List String :=
  [ "Pcs::obs_log_arities", "StarkVerifier::two_adic_gen", "Goldilocks::gl_add",
    "Goldilocks::gl_sub", "Goldilocks::gl_mul", "Goldilocks::eg_mul", "Pcs::eg3_mul",
    "Pcs::build_height_infos", "UInt8::range_pair", "UInt8::from_fields", "Goldilocks::gl_to_bytes",
    "Pcs::ext_row_onto", "Pcs::peel_round_rows", "Lists::drop", "Pcs::drop_index_bits",
    "Lists::length", "StarkVerifier::digest_onto", "StarkVerifier::snoc_cap", "Pcs::bits_to_num",
    "StarkVerifier::b8_onto", "Lists::concat", "StarkVerifier::snoc_b8", "UInt64::is_zero",
    "Fields::is_zero", "Goldilocks::gl_lt_p", "UInt8::to_field", "Goldilocks::gl_val" ]

private theorem safeNames_closed :
    ClosedSafe MultiStarkSource.Aggregate.source.program (· ∈ safeNames) :=
  closedSafe_of_checkClosedSafeKeys (by decide +kernel)

private theorem dropPlain {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (h : ObsFnV6 W G name args before result after cs log)
    (hmem : name ∈ safeNames := by decide) :
    ObsFn W name args before result after cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_closedSafe_plain safeNames_closed hmem h

private theorem dropInst {G : ByteOracleFn} {sym name : String} {ts : List Generic.Ty}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hsym : sym = (Instance.mk name ts).symbol)
    (h : ObsFnV6 W G sym args before result after cs log)
    (hmem : name ∈ safeNames := by decide)
    (hroot : v6IsOracle sym = false := by decide +kernel) :
    ObsFn W (Instance.mk name ts).symbol args before result after cs ∧ log = [] := by
  obtain ⟨-, hplain, -⟩ := safeNames_closed name hmem
  have hof := Instance.ofSymbol_symbol ⟨name, ts⟩ (fun _ => hplain)
  have hd := obsFnG_v6_toObsFn_of_closedSafe safeNames_closed hroot
    (fun k hk => by rw [hsym, hof] at hk; cases hk; exact hmem) h
  rwa [hsym] at hd

private theorem obsFnV6_v6_false_sampleExtN : v6IsOracle "Pcs::sample_ext_n" = false := rfl
private theorem obsFnV6_v6_false_checkWitness : v6IsOracle "Pcs::pcs_check_witness" = false := rfl
private theorem obsFnV6_v6_false_pcsBetas : v6IsOracle "Pcs::pcs_betas" = false := rfl
private theorem obsFnV6_v6_false_sampleQueryIndices :
    v6IsOracle "Pcs::sample_query_indices" = false := rfl
private theorem obsFnV6_v6_false_verifyCommitMulti :
    v6IsOracle "Pcs::verify_commit_multi" = false := rfl

/-! ## Section 2: Callee Bundle and `SampleBoundG` -/

/-- Oracle-parameterized refinements of the three oracle-reaching callees invoked by the small PCS
modules (`Transcript::ch_sample_ext`, `Transcript::ch_sample_bits`, and `Mmcs::mmcs_verify_multi`),
at sampler fuel `fuel`. -/
structure SmallCalleesG (G : ByteOracleFn) (fuel : Nat) : Prop where
  /-- Refinement of `Transcript::ch_sample_ext` against `chSampleExtGF G fuel`, with strict-mirror
  query-log inclusion whenever `fuel ≤ 64`. -/
  ch_sample_ext :
    ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      ChRep h st ip op →
      (chSampleExtGF G fuel st).ok = 1 →
      ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log →
      Heap.Extends h h' ∧ RepExtSample h' (chSampleExtGF G fuel st) r ∧
        (fuel ≤ 64 → ∀ e ∈ (chSampleExtGWithLog G st).2, e ∈ log)
  /-- Refinement of `Transcript::ch_sample_bits` against `chSampleBitsG G`, with query-log
  inclusion. -/
  ch_sample_bits :
    ∀ {st : ChallengerState} {n : Nat} {ip op r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      ChRep h st ip op →
      Canon n →
      ObsFnV6 W G "Transcript::ch_sample_bits" [ip, op, natV n] h r h' cs log →
      Heap.Extends h h' ∧
        (∃ bp i' o', r = .tuple [bp, i', o'] ∧
          Refine.Transcript.RepBitList h' (chSampleBitsG G st n).bits bp ∧
          ChRep h' (chSampleBitsG G st n).state i' o') ∧
        (∀ e ∈ (chSampleBitsGWithLog G st n).2, e ∈ log)
  /-- Refinement of `Mmcs::mmcs_verify_multi` against `mmcsVerifyMultiG G`, with query-log
  inclusion. -/
  mmcs_verify_multi :
    ∀ {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
      {indices : BitListList} {proof : DigestBytesList} {lm : Nat}
      {cp rp lp ip pp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      Refine.Mmcs.RepDigestList h cap cp →
      Refine.Mmcs.RepU64List3 h rows rp →
      RepNatList h lhs lp →
      Refine.Mmcs.RepBitListList h indices ip →
      Refine.Mmcs.RepDigestList h proof pp →
      Canon lm →
      Refine.Mmcs.LeavesOk indices rows →
      Refine.Mmcs.ListsCanon rows indices proof →
      ObsFnV6 W G "Mmcs::mmcs_verify_multi" [cp, rp, lp, ip, pp, natV lm] h r h' cs log →
      Heap.Extends h h' ∧
        r = natV (mmcsVerifyMultiG G cap rows lhs indices proof lm) ∧
        (∀ e ∈ (mmcsVerifyMultiGWithLog G cap rows lhs indices proof lm).2, e ∈ log)

/-- Oracle-parameterized `Refine.Lenient.SampleBound`: every `Transcript::ch_sample_ext`
sub-derivation whose recorded calls lie in `cs` is refined by `chSampleExtGF G fuel` (which
accepts), with strict-mirror query-log inclusion whenever `fuel ≤ 64`. -/
def SampleBoundG (G : ByteOracleFn) (fuel : Nat) (cs : List (Call F)) : Prop :=
  ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs' : List (Call F)} {log' : List V6Entry},
    (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
    ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs' log' →
    (chSampleExtGF G fuel st).ok = 1 ∧ Heap.Extends h h' ∧
      RepExtSample h' (chSampleExtGF G fuel st) r ∧
      (fuel ≤ 64 → ∀ e ∈ (chSampleExtGWithLog G st).2, e ∈ log')

theorem SampleBoundG.mono {G : ByteOracleFn} {fuel : Nat} {cs₁ cs₂ : List (Call F)}
    (hsub : ∀ c ∈ cs₁, c ∈ cs₂) (hb : SampleBoundG G fuel cs₂) : SampleBoundG G fuel cs₁ :=
  fun hsub' => hb (fun c hc => hsub c (hsub' c hc))

theorem SampleBoundG.of_ok {G : ByteOracleFn} {fuel : Nat} {cs : List (Call F)}
    (callees : SmallCalleesG G fuel)
    (hok : ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
      {cs' : List (Call F)} {log' : List V6Entry},
      (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
      ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs' log' →
      (chSampleExtGF G fuel st).ok = 1) :
    SampleBoundG G fuel cs := by
  intro st ip op r h h' cs' log' hsub hs ob
  have h1 := hok hsub hs ob
  exact ⟨h1, callees.ch_sample_ext hs h1 ob⟩

/-! ## Section 3: Pure Helper Lemmas on the Oracle-Parameterized Mirror -/

theorem chSample8G_len {G : ByteOracleFn} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32) :
    byteListLen (chSample8G G st).state.input = 32 := by
  unfold chSample8G
  cases ho : st.output with
  | nil => simp [CompressWrapSpec.byteListLen_digest32Onto, byteListLen]
  | cons _ _ =>
    rcases hs with hs | hs
    · rw [ho] at hs; cases hs
    · exact hs

theorem chSampleGlFuelG_val (G : ByteOracleFn) : ∀ (fuel : Nat) (st : ChallengerState),
    (chSampleGlFuelG G fuel st).ok = 1 →
      glLtPBytes (chSampleGlFuelG G fuel st).raw = 1 ∧
        (chSampleGlFuelG G fuel st).val = glValBytes (chSampleGlFuelG G fuel st).raw
  | 0, _, hok => by simp [chSampleGlFuelG] at hok
  | fuel + 1, st, hok => by
    unfold chSampleGlFuelG at hok ⊢
    dsimp only at hok ⊢
    split
    · next hlt => exact ⟨by simpa using hlt, rfl⟩
    · next hlt =>
      simp only [hlt] at hok
      exact chSampleGlFuelG_val G fuel _ hok

theorem chSampleGlFuelG_len (G : ByteOracleFn) : ∀ (fuel : Nat) (st : ChallengerState),
    (st.output = .nil ∨ byteListLen st.input = 32) → (chSampleGlFuelG G fuel st).ok = 1 →
      byteListLen (chSampleGlFuelG G fuel st).state.input = 32
  | 0, _, _, hok => by simp [chSampleGlFuelG] at hok
  | fuel + 1, st, hs, hok => by
    unfold chSampleGlFuelG at hok ⊢
    dsimp only at hok ⊢
    split
    · exact chSample8G_len hs
    · next hlt =>
      simp only [hlt] at hok
      exact chSampleGlFuelG_len G fuel _ (.inr (chSample8G_len hs)) hok

theorem chSampleExtGF_ok01 (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) :
    (chSampleExtGF G fuel st).ok = 0 ∨ (chSampleExtGF G fuel st).ok = 1 := by
  have o0 := chSampleGlGF_ok01 G fuel st
  unfold chSampleExtGF
  dsimp only
  generalize chSampleGlGF G fuel st = s0 at o0 ⊢
  have o1 := chSampleGlGF_ok01 G fuel s0.state
  generalize chSampleGlGF G fuel s0.state = s1 at o1 ⊢
  have o2 := chSampleGlGF_ok01 G fuel s1.state
  generalize chSampleGlGF G fuel s1.state = s2 at o2 ⊢
  rcases o0 with e0 | e0 <;> rcases o1 with e1 | e1 <;> rcases o2 with e2 | e2 <;>
    simp [e0, e1, e2]

theorem chSampleExtGF_ok_parts {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    (chSampleGlGF G fuel st).ok = 1 ∧
      (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).ok = 1 ∧
      (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).ok = 1 ∧
      chSampleExtGF G fuel st =
        { ok := 1
          r0 := (chSampleGlGF G fuel st).raw
          r1 := (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).raw
          r2 := (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).raw
          val :=
            ⟨(chSampleGlGF G fuel st).val,
             (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).val,
             (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).val⟩
          state :=
            (chSampleGlGF G fuel
              (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).state } := by
  have o0 := chSampleGlGF_ok01 G fuel st
  unfold chSampleExtGF at hok ⊢
  dsimp only at hok ⊢
  generalize chSampleGlGF G fuel st = s0 at hok o0 ⊢
  have o1 := chSampleGlGF_ok01 G fuel s0.state
  generalize chSampleGlGF G fuel s0.state = s1 at hok o1 ⊢
  have o2 := chSampleGlGF_ok01 G fuel s1.state
  generalize chSampleGlGF G fuel s1.state = s2 at hok o2 ⊢
  rcases o0 with e0 | e0 <;> rcases o1 with e1 | e1 <;> rcases o2 with e2 | e2 <;>
    simp [e0, e1, e2] at hok ⊢

theorem chSampleExtGF_vals {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    glLtPBytes (chSampleExtGF G fuel st).r0 = 1 ∧
      glLtPBytes (chSampleExtGF G fuel st).r1 = 1 ∧
      glLtPBytes (chSampleExtGF G fuel st).r2 = 1 ∧
      (chSampleExtGF G fuel st).val =
        ⟨glValBytes (chSampleExtGF G fuel st).r0,
         glValBytes (chSampleExtGF G fuel st).r1,
         glValBytes (chSampleExtGF G fuel st).r2⟩ := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtGF_ok_parts hok
  rw [he]
  obtain ⟨a0, b0⟩ := chSampleGlFuelG_val G fuel st k0
  obtain ⟨a1, b1⟩ := chSampleGlFuelG_val G fuel _ k1
  obtain ⟨a2, b2⟩ := chSampleGlFuelG_val G fuel _ k2
  exact ⟨a0, a1, a2, by simp only [chSampleGlGF] at b0 b1 b2 ⊢; rw [b0, b1, b2]⟩

theorem chSampleExtGF_val {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    (chSampleExtGF G fuel st).val =
      ExtGl.mk (glValBytes (chSampleExtGF G fuel st).r0)
        (glValBytes (chSampleExtGF G fuel st).r1)
        (glValBytes (chSampleExtGF G fuel st).r2) :=
  (chSampleExtGF_vals hok).2.2.2

theorem chSampleExtGF_len_of {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    byteListLen (chSampleExtGF G fuel st).state.input = 32 := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtGF_ok_parts hok
  rw [he]
  have l0 := chSampleGlFuelG_len G fuel st hs k0
  have l1 := chSampleGlFuelG_len G fuel _ (.inr l0) k1
  exact chSampleGlFuelG_len G fuel _ (.inr l1) k2

theorem chSampleExtGF_len {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hs : st.output = .nil) (hok : (chSampleExtGF G fuel st).ok = 1) :
    byteListLen (chSampleExtGF G fuel st).state.input = 32 :=
  chSampleExtGF_len_of (.inl hs) hok

theorem sampleExtNGF_succ_ok {G : ByteOracleFn} {fuel n : Nat} {st : ChallengerState}
    (hok : (sampleExtNGF G fuel st (n + 1)).ok = 1) :
    (chSampleExtGF G fuel st).ok = 1 ∧
      (sampleExtNGF G fuel (chSampleExtGF G fuel st).state n).ok = 1 ∧
      sampleExtNGF G fuel st (n + 1) =
        { ok := (sampleExtNGF G fuel (chSampleExtGF G fuel st).state n).ok
          vals := .cons (chSampleExtGF G fuel st).val
            (sampleExtNGF G fuel (chSampleExtGF G fuel st).state n).vals
          state := (sampleExtNGF G fuel (chSampleExtGF G fuel st).state n).state } := by
  have hs : (chSampleExtGF G fuel st).ok = 1 := by
    rcases chSampleExtGF_ok01 G fuel st with h0 | h1
    · simp [sampleExtNGF, h0] at hok
    · exact h1
  refine ⟨hs, ?_, by simp [sampleExtNGF, hs]⟩
  simpa [sampleExtNGF, hs] using hok

theorem sampleExtNG_succ_ok {G : ByteOracleFn} {n : Nat} {st : ChallengerState}
    (hok : (sampleExtNG G st (n + 1)).ok = 1) :
    (chSampleExtG G st).ok = 1 ∧
      (sampleExtNG G (chSampleExtG G st).state n).ok = 1 ∧
      sampleExtNG G st (n + 1) =
        { ok := (sampleExtNG G (chSampleExtG G st).state n).ok
          vals := .cons (chSampleExtG G st).val
            (sampleExtNG G (chSampleExtG G st).state n).vals
          state := (sampleExtNG G (chSampleExtG G st).state n).state } := by
  rw [← sampleExtNGF_64] at hok ⊢
  exact sampleExtNGF_succ_ok hok

/-- The bits `chSampleBitsG G` samples are below `2`, and at most `n` of them. -/
theorem chSampleBitsG_bits (G : ByteOracleFn) (st : ChallengerState) (n : Nat) :
    (∀ b ∈ bitsL (chSampleBitsG G st n).bits, b < 2) ∧
      bitListLen (chSampleBitsG G st n).bits ≤ n := by
  refine ⟨fun b hb => ?_, takeBits_len _ _⟩
  have := takeBits_sub _ _ b hb
  exact byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _
    (byteBitsOnto_bits _ _ (by simp [bitsL])))) b this

theorem chSampleBitsG_lt (G : ByteOracleFn) (st : ChallengerState) {n : Nat} (hn : n ≤ 32) :
    bitsToNum (chSampleBitsG G st n).bits < Refine.p := by
  obtain ⟨h2, hl⟩ := chSampleBitsG_bits G st n
  have := bitsToNum_lt _ h2
  have : 2 ^ bitListLen (chSampleBitsG G st n).bits ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  show _ < 18446744069414584321
  omega

theorem sampleQueryIndicesG_succ (G : ByteOracleFn) (st : ChallengerState) (n lg : Nat) :
    sampleQueryIndicesG G st (n + 1) lg =
      .cons (chSampleBitsG G st lg).bits
        (sampleQueryIndicesG G (chSampleBitsG G st lg).state n lg) := by
  simp [sampleQueryIndicesG]

theorem sampleQueryIndicesG_len (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState) (g : Nat),
      bitListListLen (sampleQueryIndicesG G st n g) = n
  | 0, _, _ => by simp [sampleQueryIndicesG, bitListListLen]
  | n + 1, st, g => by
    rw [sampleQueryIndicesG_succ, bitListListLen, sampleQueryIndicesG_len G n]; omega

theorem sampleQueryIndicesG_shape (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState) (g : Nat),
      IndicesShape g (sampleQueryIndicesG G st n g)
  | 0, _, _ => by
    intro bs hbs
    simp [sampleQueryIndicesG, bitssL] at hbs
  | n + 1, st, g => by
    intro bs hbs
    rw [sampleQueryIndicesG_succ] at hbs
    simp only [bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · obtain ⟨h2, hl⟩ := chSampleBitsG_bits G st g
      exact ⟨validBits_of _ h2, hl⟩
    · exact sampleQueryIndicesG_shape G n _ g bs hbs

theorem pcsBetasGF_len {G : ByteOracleFn} {fuel : Nat} :
    ∀ (input : ByteList) (comms : MerkleCapList) (ws : U64List) (bits : Nat),
      (pcsBetasGF G fuel input comms ws bits).ok = 1 →
      extGlListLen (pcsBetasGF G fuel input comms ws bits).vals = merkleCapListLen comms
  | _, .nil, .nil, _, _ => by simp [pcsBetasGF, extGlListLen, merkleCapListLen]
  | _, .nil, .cons _ _, _, h => by simp [pcsBetasGF] at h
  | _, .cons _ _, .nil, _, h => by simp [pcsBetasGF] at h
  | input, .cons c rest, .cons w wrest, bits, h => by
    unfold pcsBetasGF at h ⊢
    by_cases h1 : (pcsCheckWitnessG G (snocCap input c) w bits).ok = 0
    · simp [h1] at h
    · by_cases h2 :
          (chSampleExtGF G fuel (pcsCheckWitnessG G (snocCap input c) w bits).state).ok = 0
      · simp [h1, h2] at h
      · have h' : (pcsBetasGF G fuel (chSampleExtGF G fuel
            (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
            rest wrest bits).ok = 1 := by simpa [h1, h2] using h
        simp [h1, h2, extGlListLen, merkleCapListLen, pcsBetasGF_len _ rest wrest bits h']

theorem pcsBetasG_len {G : ByteOracleFn} (input : ByteList) (comms : MerkleCapList) (ws : U64List)
    (bits : Nat) (h : (pcsBetasG G input comms ws bits).ok = 1) :
    extGlListLen (pcsBetasG G input comms ws bits).vals = merkleCapListLen comms := by
  rw [← pcsBetasGF_64] at h ⊢
  exact pcsBetasGF_len input comms ws bits h

theorem mmcsVerifyMultiG_le (G : ByteOracleFn) (cap : DigestBytesList) (rows : U64List3)
    (lhs : NatList) (idx : BitListList) (proof : DigestBytesList) (lm : Nat) :
    mmcsVerifyMultiG G cap rows lhs idx proof lm ≤ 1 := by
  unfold mmcsVerifyMultiG
  dsimp only []
  repeat' split
  all_goals first | omega | exact digestBytesEq_le _ _

/-- Oracle- and fuel-parameterized `Refine.Pcs.BetasSampleOk`: at every round, the input with the
commitment and witness absorbed is below `2^64` bytes, and whenever the PoW check passes, the
extension sample succeeds within `fuel` rejections. -/
def BetasSampleOkGF (G : ByteOracleFn) (fuel : Nat) (input : ByteList) :
    MerkleCapList → U64List → Nat → Prop
  | .nil, _, _ => True
  | .cons _ _, .nil, _ => True
  | .cons c rest, .cons w wrest, bits =>
    byteListLen (snocCap input c) + 8 < 2 ^ 64 ∧
      ((pcsCheckWitnessG G (snocCap input c) w bits).ok = 1 →
        (chSampleExtGF G fuel (pcsCheckWitnessG G (snocCap input c) w bits).state).ok = 1 ∧
        BetasSampleOkGF G fuel
          (chSampleExtGF G fuel (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
          rest wrest bits)

/-- Strict fuel-`64` specialization of `BetasSampleOkGF`. -/
abbrev BetasSampleOkG (G : ByteOracleFn) : ByteList → MerkleCapList → U64List → Nat → Prop :=
  BetasSampleOkGF G 64

/-! ## Section 4: `Pcs::sample_ext_n` (`OpenRow.lean` and lenient `SampleBoundG` variant) -/

/-- Oracle- and fuel-parameterized refinement of `Pcs::sample_ext_n` against
`Refine.LenientG.sampleExtNGF G fuel`, given acceptance of the mirror sampler, with query-log
inclusion in `sampleExtNGWithLog G` when `fuel ≤ 64`. -/
theorem sample_ext_n_refinesGF {G : ByteOracleFn} {fuel : Nat} (callees : SmallCalleesG G fuel) :
    ∀ (n : Nat) {st : ChallengerState} {vi vo r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 64 →
      Canon n → (sampleExtNGF G fuel st n).ok = 1 →
      ObsFnV6 W G "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs log →
      Heap.Extends h h' ∧
        (∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
          RepExtList h' (sampleExtNGF G fuel st n).vals vl ∧
          RepBytes h' (sampleExtNGF G fuel st n).state.input vi' ∧
          RepBytes h' (sampleExtNGF G fuel st n).state.output vo' ∧
          byteListLen (sampleExtNGF G fuel st n).state.input < 2 ^ 64) ∧
        (fuel ≤ 64 → ∀ e ∈ (sampleExtNGWithLog G st n).2, e ∈ log)
  | n, st, vi, vo, r, h, h', cs, log, hi, ho, hl, hc, hok, ev => by
    have ext := obsFnG_v6_heap_extends ev
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_ext_n».obsG
        obsFnV6_v6_false_sampleExtN ev with
      ⟨m, hn, hr, hm, hh, -, -⟩ |
      ⟨m1, cs1, lg1, c0, c1, c2, i1, o1, m2, cs2, lg2, vsub, xrest, i2, o2, m3, g0v, g1v, g2v,
        m4, cs4, lg4, m5, cs5, lg5, m6, cs6, lg6, hne, ese, hsub, erec, hr, hm3, eg0, eg1, eg2,
        hh, -, hlog⟩
    · have hn0 : n = 0 :=
        natCast_inj hc ((canon_iff 0).2 (by decide)) (by simpa [natV] using hn)
      subst hn0 hr hm hh
      refine ⟨ext, ⟨_, _, _, rfl, ?_,
          by simpa [sampleExtNGF] using hi.mono (Heap.Extends.snoc _ _),
          by simpa [sampleExtNGF] using ho.mono (Heap.Extends.snoc _ _),
          by simpa [sampleExtNGF] using hl⟩,
        fun _ _ he => by simp [sampleExtNGWithLog] at he⟩
      simp only [sampleExtNGF]
      unfold RepExtList
      rw [extNodeEnum_eq]
      exact list_nil_snoc _ _ h
    · cases n with
      | zero => exact (hne (by simp [natV])).elim
      | succ k =>
      obtain ⟨okb, okr, hm⟩ := sampleExtNGF_succ_ok hok
      obtain ⟨_, ⟨hs0, hs1, hs2, i', o', hse, hch⟩, hlg1⟩ :=
        callees.ch_sample_ext ⟨hi, ho, hl⟩ okb ese
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      have hv : vsub = natV k := by
        obtain rfl := sub_eval hsub
        simp [natV]
      subst hv
      have hck : Canon k := by unfold Canon at hc ⊢; omega
      obtain ⟨_, ⟨vl, vi', vo', heq, hvals, hin, hout, hlen⟩, hlg2⟩ :=
        sample_ext_n_refinesGF callees k hch.1 hch.2.1 hch.2.2 hck okr erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg0).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg1).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg2).1
      subst hr hm3 hh
      have hbeta := chSampleExtGF_val okb
      rw [hm]
      refine ⟨ext, ⟨_, _, _, rfl, ?_, hin.mono (Heap.Extends.snoc _ _),
          hout.mono (Heap.Extends.snoc _ _), hlen⟩, fun hfuel e he => ?_⟩
      · unfold RepExtList at hvals ⊢
        rw [extNodeEnum_eq] at hvals ⊢
        refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
        · rw [hbeta]
          simp only [Refine.extV, natV, castF_glValBytes']
        · rw [hbeta]
          exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩
      · have hs1Eq : (chSampleExtGWithLog G st).1 = chSampleExtGF G fuel st :=
          ((chSampleExtGWithLog_tracksV6 st).val_eq G).trans
            (chSampleExtGF_eq_pureG_of_le hfuel (by omega))
        simp only [sampleExtNGWithLog, mem_logBind_snd, hs1Eq, okb, Nat.one_ne_zero, beq_iff_eq,
          ↓reduceIte, mem_logMap_snd] at he
        rcases he with he | he
        · rw [hlog]; exact List.mem_append_left _ (hlg1 hfuel e he)
        · rw [hlog]; exact List.mem_append_right _ (List.mem_append_left _ (hlg2 hfuel e he))

/-- Strict fuel-`64` specialization of `sample_ext_n_refinesGF` against
`CompressWrapPureG.sampleExtNG G`. -/
theorem sample_ext_n_refinesG {G : ByteOracleFn} (callees : SmallCalleesG G 64)
    (n : Nat) {st : ChallengerState} {vi vo r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h st.input vi) (ho : RepBytes h st.output vo)
    (hl : byteListLen st.input < 2 ^ 64) (hc : Canon n) (hok : (sampleExtNG G st n).ok = 1)
    (ev : ObsFnV6 W G "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs log) :
    Heap.Extends h h' ∧
      (∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
        RepExtList h' (sampleExtNG G st n).vals vl ∧
        RepBytes h' (sampleExtNG G st n).state.input vi' ∧
        RepBytes h' (sampleExtNG G st n).state.output vo' ∧
        byteListLen (sampleExtNG G st n).state.input < 2 ^ 64) ∧
      (∀ e ∈ (sampleExtNGWithLog G st n).2, e ∈ log) := by
  have hok' : (sampleExtNGF G 64 st n).ok = 1 := by rwa [sampleExtNGF_64]
  obtain ⟨ext, hrep, hlg⟩ := sample_ext_n_refinesGF callees n hi ho hl hc hok' ev
  rw [sampleExtNGF_64] at hrep
  exact ⟨ext, hrep, hlg (Nat.le_refl 64)⟩

/-- Lenient `SampleBoundG`-driven refinement of `Pcs::sample_ext_n` (matching
`Refine.Pcs.sample_ext_n_obsF`), with query-log inclusion in `sampleExtNGWithLog G` when
`fuel ≤ 64`. -/
theorem sample_ext_n_obsGF {G : ByteOracleFn} {fuel : Nat} :
    ∀ (n : Nat) {st : ChallengerState} {vi vo r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 60 →
      (st.output = .nil ∨ byteListLen st.input = 32) → Canon n → SampleBoundG G fuel cs →
      ObsFnV6 W G "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs log →
      Heap.Extends h h' ∧ (sampleExtNGF G fuel st n).ok = 1 ∧
        byteListLen (sampleExtNGF G fuel st n).state.input < 2 ^ 60 ∧
        ((sampleExtNGF G fuel st n).state.output = .nil ∨
          byteListLen (sampleExtNGF G fuel st n).state.input = 32) ∧
        (∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
          RepExtList h' (sampleExtNGF G fuel st n).vals vl ∧
          RepBytes h' (sampleExtNGF G fuel st n).state.input vi' ∧
          RepBytes h' (sampleExtNGF G fuel st n).state.output vo') ∧
        (fuel ≤ 64 → ∀ e ∈ (sampleExtNGWithLog G st n).2, e ∈ log)
  | n, st, vi, vo, r, h, h', cs, log, hi, ho, hl60, hout, hc, hsamp, ev => by
    have ext := obsFnG_v6_heap_extends ev
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_ext_n».obsG
        obsFnV6_v6_false_sampleExtN ev with
      ⟨m, hn, hr, hm, hh, -, -⟩ |
      ⟨m1, cs1, lg1, c0, c1, c2, i1, o1, m2, cs2, lg2, vsub, xrest, i2, o2, m3, g0v, g1v, g2v,
        m4, cs4, lg4, m5, cs5, lg5, m6, cs6, lg6, hne, ese, hsub, erec, hr, hm3, eg0, eg1, eg2,
        hh, hcalls, hlog⟩
    · have hn0 : n = 0 :=
        natCast_inj hc ((canon_iff 0).2 (by decide)) (by simpa [natV] using hn)
      subst hn0 hr hm hh
      refine ⟨ext, rfl, hl60, hout, ⟨_, _, _, rfl, ?_,
          by simpa [sampleExtNGF] using hi.mono (Heap.Extends.snoc _ _),
          by simpa [sampleExtNGF] using ho.mono (Heap.Extends.snoc _ _)⟩,
        fun _ _ he => by simp [sampleExtNGWithLog] at he⟩
      simp only [sampleExtNGF]
      unfold RepExtList
      rw [extNodeEnum_eq]
      exact list_nil_snoc _ _ h
    · cases n with
      | zero => exact (hne (by simp [natV])).elim
      | succ k =>
      have hl64 : byteListLen st.input < 2 ^ 64 := lt_trans hl60 (by decide)
      obtain ⟨okb, _, ⟨hs0, hs1, hs2, i', o', hse, hch⟩, hlg1⟩ :=
        hsamp (fun c hcm => by rw [hcalls]; simp [hcm]) ⟨hi, ho, hl64⟩ ese
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      have hv : vsub = natV k := by
        obtain rfl := sub_eval hsub
        simp [natV]
      subst hv
      have hck : Canon k := by unfold Canon at hc ⊢; omega
      have hlen32 : byteListLen (chSampleExtGF G fuel st).state.input = 32 :=
        chSampleExtGF_len_of hout okb
      have hlen60 : byteListLen (chSampleExtGF G fuel st).state.input < 2 ^ 60 := by omega
      obtain ⟨_, okr, hl60', hout', ⟨vl, vi', vo', heq, hvals, hin, houtR⟩, hlg2⟩ :=
        sample_ext_n_obsGF k hch.1 hch.2.1 hlen60 (.inr hlen32) hck
          (hsamp.mono fun c hcm => by rw [hcalls]; simp [hcm]) erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg0).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg1).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg2).1
      subst hr hm3 hh
      have hbeta := chSampleExtGF_val okb
      have hstep : sampleExtNGF G fuel st (k + 1) =
          { ok := (sampleExtNGF G fuel (chSampleExtGF G fuel st).state k).ok
            vals := .cons (chSampleExtGF G fuel st).val
              (sampleExtNGF G fuel (chSampleExtGF G fuel st).state k).vals
            state := (sampleExtNGF G fuel (chSampleExtGF G fuel st).state k).state } := by
        simp [sampleExtNGF, okb]
      rw [hstep]
      refine ⟨ext, okr, hl60', hout', ⟨_, _, _, rfl, ?_, hin.mono (Heap.Extends.snoc _ _),
          houtR.mono (Heap.Extends.snoc _ _)⟩, fun hfuel e he => ?_⟩
      · unfold RepExtList at hvals ⊢
        rw [extNodeEnum_eq] at hvals ⊢
        refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
        · rw [hbeta]
          simp only [Refine.extV, natV, castF_glValBytes']
        · rw [hbeta]
          exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩
      · have hs1Eq : (chSampleExtGWithLog G st).1 = chSampleExtGF G fuel st :=
          ((chSampleExtGWithLog_tracksV6 st).val_eq G).trans
            (chSampleExtGF_eq_pureG_of_le hfuel (by omega))
        simp only [sampleExtNGWithLog, mem_logBind_snd, hs1Eq, okb, Nat.one_ne_zero, beq_iff_eq,
          ↓reduceIte, mem_logMap_snd] at he
        rcases he with he | he
        · rw [hlog]; exact List.mem_append_left _ (hlg1 hfuel e he)
        · rw [hlog]; exact List.mem_append_right _ (List.mem_append_left _ (hlg2 hfuel e he))

/-! ## Section 5: `Pcs::pcs_check_witness` (`FriPow.lean`) -/

/-- Oracle-parameterized refinement of `Pcs::pcs_check_witness` against
`CompressWrapPureG.pcsCheckWitnessG G`, with query-log inclusion in `pcsCheckWitnessGWithLog G`. -/
theorem pcs_check_witness_refinesG {G : ByteOracleFn} {fuel : Nat} (callees : SmallCalleesG G fuel)
    {input : ByteList} {w : U64Bytes} {bits : Nat} {vi r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input vi) (hw : U64Ok w) (hb : bits ≤ 32)
    (hl : byteListLen input + 8 < 2 ^ 64)
    (ev : ObsFnV6 W G "Pcs::pcs_check_witness" [vi, u64V w, natV bits] h r h' cs log) :
    Heap.Extends h h' ∧ (pcsCheckWitnessG G input w bits).ok = 1 ∧
      (∃ vi' vo', r = .tuple [vi', vo'] ∧
        RepBytes h' (pcsCheckWitnessG G input w bits).state.input vi' ∧
        RepBytes h' (pcsCheckWitnessG G input w bits).state.output vo' ∧
        byteListLen (pcsCheckWitnessG G input w bits).state.input < 2 ^ 64) ∧
      (∀ e ∈ (pcsCheckWitnessGWithLog G input w bits).2, e ∈ log) := by
  have hbc : Canon bits := (canon_iff _).2 (by rw [glPrime_val]; omega)
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::pcs_check_witness».obsG
      obsFnV6_v6_false_checkWitness ev with
    ⟨vlt, m1, cs1, lg1, viz, m2, cs2, lg2, m3, glt, hlt, hb0, eiz, hiz, hr, hm3, hh, -, -⟩ |
    ⟨vlt, m1, cs1, lg1, m4, cs4, lg4, vsn, m2, cs2, lg2, m3, xpb, xi1, xo1, vnum, m5, cs5, lg5,
      glt, hlt, hb0, esn, hm3, eb, enm, hnum, hr, hh, -, hlog⟩
  · have e0 : bits = 0 := (cast_eq_zero_iff hbc).1 (Value.field.inj hb0)
    subst e0
    obtain ⟨rfl, hlt'⟩ := Refine.ProofDes.gl_lt_p_word hw (dropPlain glt).1
    obtain ⟨-, hglt⟩ := hlt' hlt
    obtain ⟨rfl, hiz'⟩ := u64_is_zero_word hw (dropPlain eiz).1
    have hz := u64BytesToNat_zero hw (hiz' hiz)
    subst hr hm3 hh
    have hm : pcsCheckWitnessG G input w 0 =
        { ok := 1, state := { input := input, output := .nil } } := by
      simp [pcsCheckWitnessG, hglt, hz]
    rw [hm]
    refine ⟨Heap.Extends.snoc _ _, rfl,
      ⟨_, _, rfl, hi.mono (Heap.Extends.snoc _ _), Refine.StarkVerifier.repBytes_nil_snoc _,
        lt_of_le_of_lt (Nat.le_add_right _ 8) hl⟩,
      fun _ he => by simp [pcsCheckWitnessGWithLog, hglt, hz] at he⟩
  · have hb0' : bits ≠ 0 := by
      rintro rfl
      exact hb0 (by simp)
    obtain ⟨rfl, hlt'⟩ := Refine.ProofDes.gl_lt_p_word hw (dropPlain glt).1
    obtain ⟨-, hglt⟩ := hlt' hlt
    obtain ⟨ext1, hsn⟩ := Refine.StarkVerifier.snoc_b8_refines hw hi (dropPlain esn).1
    subst hm3
    have hlen : byteListLen (snocU64 input w) < 2 ^ 64 := by
      simp only [snocU64, CompressWrapSpec.byteListLen_append,
        CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen]
      omega
    have hch : ChRep
        (m2 ++ [(.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []
          : SourceValue F)])
        { input := snocU64 input w, output := .nil } vsn
        (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») m2.length) :=
      ⟨hsn.mono (Heap.Extends.snoc _ _), Refine.StarkVerifier.repBytes_nil_snoc _, hlen⟩
    obtain ⟨ext2, ⟨bp, i', o', he, hbits, hst⟩, hlgb⟩ := callees.ch_sample_bits hch hbc eb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := bits_to_num_refines (repBits_of_transcript hbits) (dropPlain enm).1.erase
    have hz :
        bitsToNum (chSampleBitsG G { input := snocU64 input w, output := .nil } bits).bits = 0 :=
      natCast_inj (chSampleBitsG_lt G _ hb) ((canon_iff 0).2 (by decide))
        (by simpa using Value.field.inj hnum)
    subst hr hh
    obtain ⟨hsi, hso, hsl⟩ := hst
    have hm : pcsCheckWitnessG G input w bits =
        { ok := 1
          state := (chSampleBitsG G { input := snocU64 input w, output := .nil } bits).state } := by
      simp [pcsCheckWitnessG, hglt, hb0', hz]
    rw [hm]
    refine ⟨ext1.trans ((Heap.Extends.snoc _ _).trans ext2), rfl,
      ⟨_, _, rfl, hsi, hso, hsl⟩, fun e he => ?_⟩
    simp only [pcsCheckWitnessGWithLog, hglt, hb0', Nat.one_ne_zero, beq_iff_eq, ↓reduceIte,
      mem_logMap_snd] at he
    rw [hlog]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (hlgb e he)))

/-! ## Section 6: `Pcs::pcs_betas` (`FriBetas.lean` and lenient `SampleBoundG` variant) -/

/-- Oracle- and fuel-parameterized refinement of `Pcs::pcs_betas` against
`Refine.LenientG.pcsBetasGF G fuel`, under `BetasSampleOkGF G fuel`, with query-log inclusion in
`pcsBetasGWithLog G` when `fuel ≤ 64`. -/
theorem pcs_betas_refinesGF {G : ByteOracleFn} {fuel : Nat} (callees : SmallCalleesG G fuel) :
    ∀ (comms : MerkleCapList) {input : ByteList} {ws : U64List} {bits : Nat}
      {vi vc vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
      RepBytes h input vi → RepMerkleCapList h comms vc → RepU64List h ws vw → bits ≤ 32 →
      u64ListLen ws = merkleCapListLen comms → BetasSampleOkGF G fuel input comms ws bits →
      ObsFnV6 W G "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs log →
      Heap.Extends h h' ∧ (pcsBetasGF G fuel input comms ws bits).ok = 1 ∧
        (∃ vb vi', r = .tuple [vb, vi'] ∧
          RepExtList h' (pcsBetasGF G fuel input comms ws bits).vals vb ∧
          RepBytes h' (pcsBetasGF G fuel input comms ws bits).state.input vi') ∧
        (fuel ≤ 64 → ∀ e ∈ (pcsBetasGWithLog G input comms ws bits).2, e ∈ log)
  | comms, input, ws, bits, vi, vc, vw, r, h, h', cs, log, hi, hc, hw, hb, hlen, hok, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::pcs_betas».obsG
        obsFnV6_v6_false_pcsBetas ev with
      ⟨m1, ld, hr, hm1, hh, -, -⟩ |
      ⟨xc, xrest, xw, xwrest, m2, cs2, lg2, vsc, m1, cs1, lg1, xi1, xo1, m3, cs3, lg3,
        xb0, xb1, xb2, xi2, xo2, m4, cs4, lg4, xbs, xi3, m5, w0, w1, w2, m6, cs6, lg6,
        m7, cs7, lg7, m8, cs8, lg8, ldc, ldw, esc, ecw, ese, erec, hr, hm5, eg0, eg1, eg2,
        hh, -, hlog⟩
    · rcases repList_load hc ld with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      · cases comms with
        | nil =>
          cases ws with
          | nil =>
            subst hr hm1 hh
            refine ⟨Heap.Extends.snoc _ _, rfl,
              ⟨_, _, rfl, ?_, hi.mono (Heap.Extends.snoc _ _)⟩,
              fun _ _ he => by simp [pcsBetasGWithLog] at he⟩
            unfold RepExtList
            rw [extNodeEnum_eq]
            exact list_nil_snoc _ _ h
          | cons _ _ => simp [u64ListLen, merkleCapListLen] at hlen
        | cons _ _ => simp [MerkleCapList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hc ldc with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hcap, hcrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases comms with
      | nil => simp [MerkleCapList.toL] at hx
      | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have ha := construct_args he
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rcases repList_load hw ldw with ⟨-, he⟩ | ⟨y, ys', hv', q', hy, he', hword, hwrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases ws with
      | nil => simp [U64List.toL] at hy
      | cons w wrest =>
      simp only [U64List.toL, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have ha' := construct_args he'
      simp only [List.cons.injEq, and_true] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, hwok⟩ := hword
      obtain ⟨hl1, hnext⟩ := hok
      obtain ⟨ext1, hsc⟩ := Refine.StarkVerifier.snoc_cap_refines (cap_conv hcap) hi
        (dropPlain esc).1
      obtain ⟨ext2, okw, ⟨vi1, vo1, hio, hsi, hso, hsl⟩, hlgw⟩ :=
        pcs_check_witness_refinesG callees hsc hwok hb hl1 ecw
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hio
      obtain ⟨rfl, rfl⟩ := hio
      obtain ⟨okb, hnext'⟩ := hnext okw
      obtain ⟨ext3, ⟨hs0, hs1, hs2, i', o', hse, hch⟩, hlgb⟩ :=
        callees.ch_sample_ext ⟨hsi, hso, hsl⟩ okb ese
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      obtain ⟨ext4, okr, ⟨vb, vi', hbr, hvals, hinp⟩, hlgr⟩ := pcs_betas_refinesGF callees crest
        hch.1 (repMerkleCapList_mono (ext1.trans (ext2.trans ext3)) hcrest)
        (repU64List_mono (ext1.trans (ext2.trans ext3)) hwrest) hb
        (by simpa [u64ListLen, merkleCapListLen] using hlen) hnext' erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbr
      obtain ⟨rfl, rfl⟩ := hbr
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg0).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg1).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg2).1
      subst hr hm5 hh
      have hbeta := chSampleExtGF_val okb
      have hm : pcsBetasGF G fuel input (.cons c crest) (.cons w wrest) bits =
          { ok := (pcsBetasGF G fuel (chSampleExtGF G fuel
              (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
              crest wrest bits).ok
            vals := .cons (chSampleExtGF G fuel
              (pcsCheckWitnessG G (snocCap input c) w bits).state).val
              (pcsBetasGF G fuel (chSampleExtGF G fuel
                (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
                crest wrest bits).vals
            state := (pcsBetasGF G fuel (chSampleExtGF G fuel
              (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
              crest wrest bits).state } := by
        simp [pcsBetasGF, okw, okb]
      rw [hm]
      refine ⟨ext1.trans (ext2.trans (ext3.trans (ext4.trans (Heap.Extends.snoc _ _)))), okr,
        ⟨_, _, rfl, ?_, hinp.mono (Heap.Extends.snoc _ _)⟩, fun hfuel e he => ?_⟩
      · unfold RepExtList at hvals ⊢
        rw [extNodeEnum_eq] at hvals ⊢
        refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
        · rw [hbeta]
          simp only [Refine.extV, natV, castF_glValBytes']
        · rw [hbeta]
          exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩
      · have hpwEq : (pcsCheckWitnessGWithLog G (snocCap input c) w bits).1 =
            pcsCheckWitnessG G (snocCap input c) w bits :=
          (pcsCheckWitnessGWithLog_tracksV6 (snocCap input c) w bits).val_eq G
        have hsbEq :
            (chSampleExtGWithLog G (pcsCheckWitnessG G (snocCap input c) w bits).state).1 =
              chSampleExtGF G fuel (pcsCheckWitnessG G (snocCap input c) w bits).state :=
          ((chSampleExtGWithLog_tracksV6 _).val_eq G).trans
            (chSampleExtGF_eq_pureG_of_le hfuel (by omega))
        simp only [pcsBetasGWithLog, mem_logBind_snd, hpwEq, okw, hsbEq, okb, Nat.one_ne_zero,
          beq_iff_eq, ↓reduceIte, mem_logMap_snd] at he
        rw [hlog]
        rcases he with he | he | he
        · simp [hlgw e he]
        · simp [hlgb hfuel e he]
        · simp [hlgr hfuel e he]

/-- Strict fuel-`64` specialization of `pcs_betas_refinesGF` against
`CompressWrapPureG.pcsBetasG G`. -/
theorem pcs_betas_refinesG {G : ByteOracleFn} (callees : SmallCalleesG G 64)
    (comms : MerkleCapList) {input : ByteList} {ws : U64List} {bits : Nat}
    {vi vc vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input vi) (hc : RepMerkleCapList h comms vc) (hw : RepU64List h ws vw)
    (hb : bits ≤ 32) (hlen : u64ListLen ws = merkleCapListLen comms)
    (hok : BetasSampleOkG G input comms ws bits)
    (ev : ObsFnV6 W G "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs log) :
    Heap.Extends h h' ∧ (pcsBetasG G input comms ws bits).ok = 1 ∧
      (∃ vb vi', r = .tuple [vb, vi'] ∧
        RepExtList h' (pcsBetasG G input comms ws bits).vals vb ∧
        RepBytes h' (pcsBetasG G input comms ws bits).state.input vi') ∧
      (∀ e ∈ (pcsBetasGWithLog G input comms ws bits).2, e ∈ log) := by
  obtain ⟨ext, okr, hrep, hlg⟩ :=
    pcs_betas_refinesGF callees comms hi hc hw hb hlen hok ev
  rw [pcsBetasGF_64] at okr hrep
  exact ⟨ext, okr, hrep, hlg (Nat.le_refl 64)⟩

/-- Lenient `SampleBoundG`-driven refinement of `Pcs::pcs_betas` (matching
`Refine.Pcs.pcs_betas_obsF`), with query-log inclusion in `pcsBetasGWithLog G` when `fuel ≤ 64`. -/
theorem pcs_betas_obsGF {G : ByteOracleFn} {fuel : Nat} (callees : SmallCalleesG G fuel) :
    ∀ (comms : MerkleCapList) {input : ByteList} {ws : U64List} {bits : Nat}
      {vi vc vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
      RepBytes h input vi → RepMerkleCapList h comms vc → RepU64List h ws vw → bits ≤ 32 →
      u64ListLen ws = merkleCapListLen comms → byteListLen input < 2 ^ 60 →
      SampleBoundG G fuel cs →
      ObsFnV6 W G "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs log →
      Heap.Extends h h' ∧ (pcsBetasGF G fuel input comms ws bits).ok = 1 ∧
        byteListLen (pcsBetasGF G fuel input comms ws bits).state.input < 2 ^ 60 ∧
        (∃ vb vi', r = .tuple [vb, vi'] ∧
          RepExtList h' (pcsBetasGF G fuel input comms ws bits).vals vb ∧
          RepBytes h' (pcsBetasGF G fuel input comms ws bits).state.input vi') ∧
        (fuel ≤ 64 → ∀ e ∈ (pcsBetasGWithLog G input comms ws bits).2, e ∈ log)
  | comms, input, ws, bits, vi, vc, vw, r, h, h', cs, log, hi, hc, hw, hb, hlen, hl60, hsamp,
      ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::pcs_betas».obsG
        obsFnV6_v6_false_pcsBetas ev with
      ⟨m1, ld, hr, hm1, hh, -, -⟩ |
      ⟨xc, xrest, xw, xwrest, m2, cs2, lg2, vsc, m1, cs1, lg1, xi1, xo1, m3, cs3, lg3,
        xb0, xb1, xb2, xi2, xo2, m4, cs4, lg4, xbs, xi3, m5, w0, w1, w2, m6, cs6, lg6,
        m7, cs7, lg7, m8, cs8, lg8, ldc, ldw, esc, ecw, ese, erec, hr, hm5, eg0, eg1, eg2,
        hh, hcalls, hlog⟩
    · rcases repList_load hc ld with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      · cases comms with
        | nil =>
          cases ws with
          | nil =>
            subst hr hm1 hh
            refine ⟨Heap.Extends.snoc _ _, rfl, hl60,
              ⟨_, _, rfl, ?_, hi.mono (Heap.Extends.snoc _ _)⟩,
              fun _ _ he => by simp [pcsBetasGWithLog] at he⟩
            unfold RepExtList
            rw [extNodeEnum_eq]
            exact list_nil_snoc _ _ h
          | cons _ _ => simp [u64ListLen, merkleCapListLen] at hlen
        | cons _ _ => simp [MerkleCapList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hc ldc with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hcap, hcrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases comms with
      | nil => simp [MerkleCapList.toL] at hx
      | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have ha := construct_args he
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rcases repList_load hw ldw with ⟨-, he⟩ | ⟨y, ys', hv', q', hy, he', hword, hwrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases ws with
      | nil => simp [U64List.toL] at hy
      | cons w wrest =>
      simp only [U64List.toL, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have ha' := construct_args he'
      simp only [List.cons.injEq, and_true] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, hwok⟩ := hword
      have hl1 : byteListLen (snocCap input c) + 8 < 2 ^ 64 := by
        have := Refine.Transcript.len_snocCap_le input c
        omega
      obtain ⟨ext1, hsc⟩ := Refine.StarkVerifier.snoc_cap_refines (cap_conv hcap) hi
        (dropPlain esc).1
      obtain ⟨ext2, okw, ⟨vi1, vo1, hio, hsi, hso, hsl⟩, hlgw⟩ :=
        pcs_check_witness_refinesG callees hsc hwok hb hl1 ecw
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hio
      obtain ⟨rfl, rfl⟩ := hio
      obtain ⟨okb, ext3, ⟨hs0, hs1, hs2, i', o', hse, hch⟩, hlgb⟩ :=
        hsamp (fun cm hcm => by rw [hcalls]; simp [hcm]) ⟨hsi, hso, hsl⟩ ese
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      have hpwLen : (pcsCheckWitnessG G (snocCap input c) w bits).state.output = .nil ∨
          byteListLen (pcsCheckWitnessG G (snocCap input c) w bits).state.input = 32 := by
        unfold pcsCheckWitnessG
        split
        · exact .inl rfl
        · split
          · split <;> exact .inl rfl
          · dsimp only [chSampleBitsG]
            exact .inr (chSample8G_len (.inl rfl))
      have hnext32 : byteListLen (chSampleExtGF G fuel
          (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input = 32 :=
        chSampleExtGF_len_of hpwLen okb
      obtain ⟨ext4, okr, hl60', ⟨vb, vi', hbr, hvals, hinp⟩, hlgr⟩ := pcs_betas_obsGF callees crest
        hch.1 (repMerkleCapList_mono (ext1.trans (ext2.trans ext3)) hcrest)
        (repU64List_mono (ext1.trans (ext2.trans ext3)) hwrest) hb
        (by simpa [u64ListLen, merkleCapListLen] using hlen) (by omega)
        (hsamp.mono fun cm hcm => by rw [hcalls]; simp [hcm]) erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbr
      obtain ⟨rfl, rfl⟩ := hbr
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg0).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg1).1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec (dropPlain eg2).1
      subst hr hm5 hh
      have hbeta := chSampleExtGF_val okb
      have hm : pcsBetasGF G fuel input (.cons c crest) (.cons w wrest) bits =
          { ok := (pcsBetasGF G fuel (chSampleExtGF G fuel
              (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
              crest wrest bits).ok
            vals := .cons (chSampleExtGF G fuel
              (pcsCheckWitnessG G (snocCap input c) w bits).state).val
              (pcsBetasGF G fuel (chSampleExtGF G fuel
                (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
                crest wrest bits).vals
            state := (pcsBetasGF G fuel (chSampleExtGF G fuel
              (pcsCheckWitnessG G (snocCap input c) w bits).state).state.input
              crest wrest bits).state } := by
        simp [pcsBetasGF, okw, okb]
      rw [hm]
      refine ⟨ext1.trans (ext2.trans (ext3.trans (ext4.trans (Heap.Extends.snoc _ _)))), okr, hl60',
        ⟨_, _, rfl, ?_, hinp.mono (Heap.Extends.snoc _ _)⟩, fun hfuel e he => ?_⟩
      · unfold RepExtList at hvals ⊢
        rw [extNodeEnum_eq] at hvals ⊢
        refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
        · rw [hbeta]
          simp only [Refine.extV, natV, castF_glValBytes']
        · rw [hbeta]
          exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩
      · have hpwEq : (pcsCheckWitnessGWithLog G (snocCap input c) w bits).1 =
            pcsCheckWitnessG G (snocCap input c) w bits :=
          (pcsCheckWitnessGWithLog_tracksV6 (snocCap input c) w bits).val_eq G
        have hsbEq :
            (chSampleExtGWithLog G (pcsCheckWitnessG G (snocCap input c) w bits).state).1 =
              chSampleExtGF G fuel (pcsCheckWitnessG G (snocCap input c) w bits).state :=
          ((chSampleExtGWithLog_tracksV6 _).val_eq G).trans
            (chSampleExtGF_eq_pureG_of_le hfuel (by omega))
        simp only [pcsBetasGWithLog, mem_logBind_snd, hpwEq, okw, hsbEq, okb, Nat.one_ne_zero,
          beq_iff_eq, ↓reduceIte, mem_logMap_snd] at he
        rw [hlog]
        rcases he with he | he | he
        · simp [hlgw e he]
        · simp [hlgb hfuel e he]
        · simp [hlgr hfuel e he]

/-! ## Section 7: `Pcs::sample_query_indices` (`FriTranscript.lean`) -/

/-- Oracle-parameterized refinement of `Pcs::sample_query_indices` against
`CompressWrapPureG.sampleQueryIndicesG G`, with query-log inclusion in
`sampleQueryIndicesGWithLog G`. -/
theorem sample_query_indices_refinesG {G : ByteOracleFn} {fuel : Nat}
    (callees : SmallCalleesG G fuel) (lg : Nat) (hlg : Canon lg) :
    ∀ (n : Nat) {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      Canon n → ChRep h st ip op →
      ObsFnV6 W G "Pcs::sample_query_indices" [ip, op, natV n, natV lg] h r h' cs log →
      Heap.Extends h h' ∧ RepBitListList h' (sampleQueryIndicesG G st n lg) r ∧
        (∀ e ∈ (sampleQueryIndicesGWithLog G st n lg).2, e ∈ log)
  | 0, st, ip, op, r, h, h', cs, log, _, _, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_query_indices».obsG
        obsFnV6_v6_false_sampleQueryIndices ev with
      ⟨-, hr, hh, -, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hne, -, -, -, -, -, -, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.snoc _ _, list_nil_snoc _ _ h,
        fun _ he => by simp [sampleQueryIndicesGWithLog] at he⟩
    · exact absurd (by simp) hne
  | n + 1, st, ip, op, r, h, h', cs, log, hn, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_query_indices».obsG
        obsFnV6_v6_false_sampleQueryIndices ev with
      ⟨h0, -, -, -, -⟩ |
      ⟨m1, cs1, lg1, xb, i2, o2, v, m2, cs2, lg2, vn, -, eb, hr, hh, hsub, ev1, -, hlog⟩
    · exact absurd ((cast_eq_zero_iff hn).1 (Value.field.inj h0)) (by omega)
    · obtain ⟨ext1, ⟨bp, i', o', he, hbits, hst⟩, hlgb⟩ := callees.ch_sample_bits hs hlg eb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hvn : vn = natV n := by
        rw [(Except.ok.inj hsub).symm]
        simp
      subst hvn
      obtain ⟨ext2, hrec, hlgr⟩ := sample_query_indices_refinesG callees lg hlg n
        ((canon_iff _).2 (lt_of_le_of_lt (Nat.le_succ n) ((canon_iff _).1 hn))) hst ev1
      subst hr hh
      rw [sampleQueryIndicesG_succ]
      refine ⟨ext1.trans (ext2.trans (Heap.Extends.snoc _ _)),
        list_cons_snoc repBitList_mono (repBitList_mono ext2 (repBits_of_transcript hbits)) hrec,
        fun e he => ?_⟩
      have hsbEq : (chSampleBitsGWithLog G st lg).1 = chSampleBitsG G st lg :=
        (chSampleBitsGWithLog_tracksV6 st lg).val_eq G
      simp only [sampleQueryIndicesGWithLog, mem_logBind_snd, hsbEq, mem_logMap_snd] at he
      rw [hlog]
      rcases he with he | he
      · exact List.mem_append_left _ (hlgb e he)
      · exact List.mem_append_right _ (hlgr e he)

/-! ## Section 8: `Mmcs::mmcs_verify_multi` Adapter and `Pcs::verify_commit_multi` -/

/-- Oracle-parameterized `Refine.Pcs.mmcs_verify_multi_pcs`: adapts `callees.mmcs_verify_multi` to
the PCS representations, yielding acceptance and query-log inclusion in
`mmcsVerifyMultiGWithLog G`. -/
theorem mmcs_verify_multi_pcsG {G : ByteOracleFn} {fuel : Nat} (callees : SmallCalleesG G fuel)
    {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {idx : BitListList} {proof : DigestBytesList} {logMax : Nat}
    {vc vr vl vi vp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hc : RepMerkleCap h cap vc) (hr : RepU64List3 h rows vr) (hl : RepNatList h lhs vl)
    (hi : RepBitListList h idx vi) (hp : RepMerkleCap h proof vp) (hlm : Canon logMax)
    (ok : Refine.Mmcs.LeavesOk idx rows) (lens : Refine.Mmcs.ListsCanon rows idx proof)
    (ob : ObsFnV6 W G "Mmcs::mmcs_verify_multi" [vc, vr, vl, vi, vp, natV logMax] h r h' cs log) :
    Heap.Extends h h' ∧ (r = .field 1 → mmcsVerifyMultiG G cap rows lhs idx proof logMax = 1) ∧
      (∀ e ∈ (mmcsVerifyMultiGWithLog G cap rows lhs idx proof logMax).2, e ∈ log) := by
  obtain ⟨ext, hres, hlg⟩ := callees.mmcs_verify_multi (cap_mmcs hc) (rows3_mmcs hr) hl
    (bitss_mmcs hi) (cap_mmcs hp) hlm ok lens ob
  refine ⟨ext, fun h1 => ?_, hlg⟩
  rw [hres] at h1
  have hle := mmcsVerifyMultiG_le G cap rows lhs idx proof logMax
  exact natCast_inj (by unfold Canon Refine.p; show _ < 18446744069414584321; omega)
    (by unfold Canon Refine.p; show 1 < 18446744069414584321; omega)
    (by simpa [natV] using h1)

/-- Oracle-parameterized `Refine.Pcs.MmcsVerifyMultiLeaf` (without `FieldArgsBounded`). -/
def MmcsVerifyMultiLeafG (G : ByteOracleFn) : Prop :=
  ∀ {cap : DigestBytesList} {rows : U64List3} {lhs : NatList} {idx : BitListList}
    {proof : DigestBytesList} {logMax : Nat} {vc vr vl vi vp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
    RepMerkleCap h cap vc → RepU64List3 h rows vr → RepNatList h lhs vl →
    RepBitListList h idx vi → RepMerkleCap h proof vp → Canon logMax →
    ObsFnV6 W G "Mmcs::mmcs_verify_multi" [vc, vr, vl, vi, vp, natV logMax] h r h' cs log →
    Heap.Extends h h' ∧ (r = .field 1 → mmcsVerifyMultiG G cap rows lhs idx proof logMax = 1) ∧
      (∀ e ∈ (mmcsVerifyMultiGWithLog G cap rows lhs idx proof logMax).2, e ∈ log)

private theorem verify_commit_multi_coreG {G : ByteOracleFn}
    (Inv : CommitPhaseMultiStepList → U64List3 → BitListList → Prop)
    (hmm : ∀ {st : CommitPhaseMultiStep} {srest : CommitPhaseMultiStepList}
      {c : DigestBytesList} {allRows : U64List3} {indices : BitListList} {lh : Nat}
      {vc vr vl vi vp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
      Inv (.cons st srest) allRows indices →
      (peelRoundRows allRows).ok = 1 →
      bitListListLen indices < Refine.p →
      RepMerkleCap h c vc →
      RepU64List3 h (peelRoundRows allRows).roundRows vr →
      RepNatList h (.cons lh .nil) vl →
      RepBitListList h (dropIndexBits indices 1) vi →
      RepMerkleCap h st.openingProof vp →
      Canon lh →
      ObsFnV6 W G "Mmcs::mmcs_verify_multi" [vc, vr, vl, vi, vp, natV lh] h r h' cs log →
      Heap.Extends h h' ∧
        (r = .field 1 →
          mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows (.cons lh .nil)
            (dropIndexBits indices 1) st.openingProof lh = 1) ∧
        (∀ e ∈ (mmcsVerifyMultiGWithLog G c (peelRoundRows allRows).roundRows (.cons lh .nil)
            (dropIndexBits indices 1) st.openingProof lh).2, e ∈ log))
    (hstep : ∀ {st : CommitPhaseMultiStep} {srest : CommitPhaseMultiStepList}
      {allRows : U64List3} {indices : BitListList},
      Inv (.cons st srest) allRows indices →
      (peelRoundRows allRows).ok = 1 →
      Inv srest (peelRoundRows allRows).remRows (dropIndexBits indices 1)) :
    ∀ (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
      {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
      RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
      RepBitListList h indices v4 → Canon logCur → comms.toL.length = steps.toL.length →
      steps.toL.length ≤ logCur → (∀ st ∈ steps.toL, extGlListListLen st.siblingValues < Refine.p) →
      bitListListLen indices < Refine.p → Inv steps allRows indices →
      ObsFnV6 W G "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs log →
      Heap.Extends h h' ∧
        verifyCommitMultiG G steps comms allRows indices logCur 1 = 1 ∧
        (∀ st ∈ steps.toL, st.logArity = 1) ∧
        (∀ e ∈ (verifyCommitMultiGWithLog G steps comms allRows indices logCur 1).2, e ∈ log)
  | steps, comms, allRows, indices, logCur, v1, v2, v3, v4, r, h, h', cs, log,
      hs, hc, hr3, hi, hlc, hcl, hsl, hsibs, hil, hinv, ev => by
    have extAll := obsFnG_v6_heap_extends ev
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::verify_commit_multi».obsG
        obsFnV6_v6_false_verifyCommitMulti ev with
      ⟨_, _, _, _, _, _, ldS, -, -, -, -⟩ |
      ⟨xsr, xc, xcr, xla, xsibs, xproof, vla, m1, cs1, lg1, vl1, vl2, m2, cs2, lg2, m3, cs3, lg3,
        vnext, m4, cs4, lg4, vlh, m5, cs5, lg5, xrr, xrem, vok, m6, cs6, lg6, mly, mml,
        cs7, lg7, ldS, ldC, etf, hv1, el1, el2, heq, ed, hsub, ep, hly, hml, em, hm1, erec,
        -, hlog⟩
    · rcases repList_load hs ldS with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      · cases steps with
        | nil =>
          cases comms with
          | nil =>
            exact ⟨extAll, by simp [verifyCommitMultiG], by simp [CommitPhaseMultiStepList.toL],
              fun _ he => by simp [verifyCommitMultiGWithLog] at he⟩
          | cons _ _ => simp [CommitPhaseMultiStepList.toL, MerkleCapList.toL] at hcl
        | cons _ _ => simp [CommitPhaseMultiStepList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hs ldS with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hst, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases steps with
      | nil => simp [CommitPhaseMultiStepList.toL] at hx
      | cons st srest =>
      simp only [CommitPhaseMultiStepList.toL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have ha := construct_args he
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨a, pp, hv', hla, hsib, hprf⟩ := hst
      have hargs := construct_args hv'
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      rcases repList_load hc ldC with ⟨-, he⟩ | ⟨y, ys', hw, q', hy, he', hcap, hcrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases comms with
      | nil => simp [MerkleCapList.toL] at hy
      | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have ha' := construct_args he'
      simp only [List.cons.injEq, and_true] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, rfl⟩ := u8_to_field (dropPlain etf).1.erase
      have hla1 : st.logArity = 1 :=
        natCast_inj hla ((canon_iff 1).2 (by decide)) (by simpa using Value.field.inj hv1)
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepExtList) (dropInst lenExtsName el1).1
        (by rw [← extListNode']; exact hsib)
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepBitList) (dropInst lenBitsName el2).1
        (by rw [← bitsListNode]; exact hi)
      have hsibl : extGlListListLen st.siblingValues = bitListListLen indices := by
        rw [← extssL_length, ← bitssL_length]
        apply cast_len_inj _ _ (Value.field.inj heq)
        · rw [extssL_length]; exact hsibs st (by simp [CommitPhaseMultiStepList.toL])
        · rw [bitssL_length]; exact hil
      rw [field_one_eq] at ed
      obtain ⟨ext3, hnext⟩ := drop_index_bits_obs indices ((canon_iff 1).2 (by decide)) hi
        (dropPlain ed).1
      have hc1 : 1 ≤ logCur := by simp [CommitPhaseMultiStepList.toL] at hsl; omega
      have hvlh : vlh = natV (logCur - 1) := by
        rw [(Except.ok.inj hsub).symm]
        simp [Nat.cast_sub hc1]
      subst hvlh
      have hcan : Canon (logCur - 1) :=
        (canon_iff _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((canon_iff _).1 hlc))
      obtain ⟨okp, ext4, rr, rm, hrr, hround, hremr⟩ :=
        peel_round_rows_obs allRows (repU64List3_mono ext3 hr3) (dropPlain ep).1
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst hml hly
      have hlhs0 := list_cons_snoc (e := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
        repNat_mono (x := logCur - 1) (hv := natV (logCur - 1)) ⟨rfl, hcan⟩
        (list_nil_snoc _ RepNat m5)
      have e5 := (Heap.Extends.snoc m5 (.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [] : SourceValue F)).trans
        (Heap.Extends.snoc _ (.construct
          MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Cons"
          [natV (logCur - 1), .ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
            m5.length] : SourceValue F))
      obtain ⟨ext6, hmv, hlgm⟩ := hmm hinv okp hil
        (repMerkleCap_mono (ext3.trans (ext4.trans e5)) hcap)
        (repU64List3_mono e5 hround)
        (show RepNatList _ (.cons (logCur - 1) .nil) _ by
          unfold RepNatList; rw [fieldNodeEnum_eq]; exact hlhs0)
        (repBitListList_mono (ext4.trans e5) hnext)
        (repMerkleCap_mono (ext3.trans (ext4.trans e5)) hprf) hcan em
      have hmok := hmv hm1
      obtain ⟨_, hrec, harity, hlgr⟩ := verify_commit_multi_coreG Inv hmm hstep srest
        (repCommitStepList_mono (ext3.trans (ext4.trans (e5.trans ext6))) hrest)
        (repMerkleCapList_mono (ext3.trans (ext4.trans (e5.trans ext6))) hcrest)
        (repU64List3_mono (e5.trans ext6) hremr)
        (repBitListList_mono (ext4.trans (e5.trans ext6)) hnext) hcan
        (by simpa [CommitPhaseMultiStepList.toL, MerkleCapList.toL] using hcl)
        (by simp [CommitPhaseMultiStepList.toL] at hsl; omega)
        (fun s hs => hsibs s (by simp [CommitPhaseMultiStepList.toL, hs]))
        (by rw [dropIndexBits_len]; exact hil) (hstep hinv okp) erec
      refine ⟨extAll, ?_, ?_, fun e he => ?_⟩
      · simp [verifyCommitMultiG, hla1, hsibl, okp, hmok, hrec, Nat.not_lt.2 hc1]
      · intro s hs
        simp only [CommitPhaseMultiStepList.toL, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hla1
        · exact harity s hs
      · have hmmEq :
            (mmcsVerifyMultiGWithLog G c (peelRoundRows allRows).roundRows
              (.cons (logCur - 1) .nil) (dropIndexBits indices 1) st.openingProof
              (logCur - 1)).1 = 1 :=
          ((mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G).trans hmok
        simp only [verifyCommitMultiGWithLog, hla1, hsibl, okp, Nat.not_lt.2 hc1,
          Nat.one_ne_zero, beq_iff_eq, bne_self_eq_false, Bool.false_eq_true,
          Nat.lt_irrefl, ↓reduceIte] at he
        rcases List.mem_append.mp he with he | he
        · rw [hlog]; simp [hlgm e he]
        · simp only [hmmEq, Nat.one_ne_zero, ↓reduceIte] at he
          rw [hlog]; simp [hlgr e he]

/-- Oracle-parameterized `Refine.Pcs.verify_commit_multi_obs`: lifts `Pcs::verify_commit_multi`
given any `MmcsVerifyMultiLeafG G`, together with query-log inclusion in
`verifyCommitMultiGWithLog G`. -/
theorem verify_commit_multi_obsG {G : ByteOracleFn} (hmm : MmcsVerifyMultiLeafG G)
    (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hs : RepCommitStepList h steps v1) (hc : RepMerkleCapList h comms v2)
    (hr3 : RepU64List3 h allRows v3) (hi : RepBitListList h indices v4) (hlc : Canon logCur)
    (hcl : comms.toL.length = steps.toL.length) (hsl : steps.toL.length ≤ logCur)
    (hsibs : ∀ st ∈ steps.toL, extGlListListLen st.siblingValues < Refine.p)
    (hil : bitListListLen indices < Refine.p)
    (ev : ObsFnV6 W G "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs log) :
    Heap.Extends h h' ∧
      verifyCommitMultiG G steps comms allRows indices logCur 1 = 1 ∧
      (∀ st ∈ steps.toL, st.logArity = 1) ∧
      (∀ e ∈ (verifyCommitMultiGWithLog G steps comms allRows indices logCur 1).2, e ∈ log) :=
  verify_commit_multi_coreG (fun _ _ _ => True)
    (fun _ _ _ hcap hrr hlhs hidx hprf hcan em => hmm hcap hrr hlhs hidx hprf hcan em)
    (fun _ _ => trivial)
    steps hs hc hr3 hi hlc hcl hsl hsibs hil trivial ev

/-- Oracle-parameterized `Refine.Pcs.verify_commit_multi_ok`: lifts `Pcs::verify_commit_multi`
against `CompressWrapPureG.verifyCommitMultiG G` (at arity bound `1`), discharging the per-step
MMCS checks via `mmcs_verify_multi_pcsG`, together with query-log inclusion in
`verifyCommitMultiGWithLog G`. (Because `comms.toL.length = steps.toL.length`, the `r = .field 1`
hypothesis of `Refine.Pcs.verify_commit_multi_ok` is unnecessary.) -/
theorem verify_commit_multi_refinesG {G : ByteOracleFn} {fuel : Nat}
    (callees : SmallCalleesG G fuel)
    (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hs : RepCommitStepList h steps v1) (hc : RepMerkleCapList h comms v2)
    (hr3 : RepU64List3 h allRows v3) (hi : RepBitListList h indices v4) (hlc : Canon logCur)
    (hcl : comms.toL.length = steps.toL.length) (hsl : steps.toL.length ≤ logCur)
    (hsibs : ∀ st ∈ steps.toL, extGlListListLen st.siblingValues < Refine.p)
    (hil : bitListListLen indices < Refine.p) (hsh : IndicesShape 32 indices)
    (hrn : RowsNarrow allRows) (hrc : u64List3Len allRows < Refine.p)
    (hdg : ∀ st ∈ steps.toL, Canon (digestBytesListLen st.openingProof))
    (ev : ObsFnV6 W G "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs log) :
    Heap.Extends h h' ∧
      verifyCommitMultiG G steps comms allRows indices logCur 1 = 1 ∧
      (∀ st ∈ steps.toL, st.logArity = 1) ∧
      (∀ e ∈ (verifyCommitMultiGWithLog G steps comms allRows indices logCur 1).2, e ∈ log) :=
  verify_commit_multi_coreG
    (fun ss ar idx =>
      IndicesShape 32 idx ∧ RowsNarrow ar ∧ u64List3Len ar < Refine.p ∧
        ∀ st ∈ ss.toL, Canon (digestBytesListLen st.openingProof))
    (fun ⟨hsh', hrn', hrc', hdg'⟩ okp hil' hcap hrr hlhs hidx hprf hcan em => by
      have hshN := dropIndexBits_shape 1 32 _ hsh'
      obtain ⟨hpl1, -⟩ := peel_len _ okp
      obtain ⟨hpn1, -⟩ := peel_narrow _ hrn'
      exact mmcs_verify_multi_pcsG callees hcap hrr hlhs hidx hprf hcan
        (leavesOk_of (le_refl 32) hshN hpn1)
        ⟨by rw [hpl1]; exact hrc', by rw [dropIndexBits_len]; exact hil',
          hdg' _ (by simp [CommitPhaseMultiStepList.toL])⟩ em)
    (fun ⟨hsh', hrn', hrc', hdg'⟩ okp =>
      ⟨dropIndexBits_shape 1 32 _ hsh', (peel_narrow _ hrn').2,
        by rw [(peel_len _ okp).2]; exact hrc',
        fun s hs => hdg' s (by simp [CommitPhaseMultiStepList.toL, hs])⟩)
    steps hs hc hr3 hi hlc hcl hsl hsibs hil ⟨hsh, hrn, hrc, hdg⟩ ev

/-! ## Section 9: Oracle-Free Companion Entry Points (`OpenRow.lean`, `FriTranscript.lean`) -/

/-- `ObsFnV6` lift of the oracle-free helper `Pcs::ext_row_onto` (emitting `log = []`). -/
theorem ext_row_onto_refinesG {G : ByteOracleFn} (row : ExtGlList) {tail : ByteList}
    {vr vt r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hr : RepExtList h row vr) (ht : RepBytes h tail vt)
    (ev : ObsFnV6 W G "Pcs::ext_row_onto" [vr, vt] h r h' cs log) :
    Heap.Extends h h' ∧ RepBytes h' (extRowOnto row tail) r ∧ log = [] := by
  obtain ⟨ob, hlog⟩ := dropPlain ev
  obtain ⟨ext, hrep⟩ := ext_row_onto_obs row hr ht ob
  exact ⟨ext, hrep, hlog⟩

/-- `ObsFnV6` lift of the oracle-free helper `Pcs::build_height_infos` (emitting `log = []`). -/
theorem build_height_infos_refinesG {G : ByteOracleFn} (hs : NatList) {lb : Nat} {zeta : ExtGl}
    {vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hr : RepNatList h hs vh) (hz : Refine.ExtOk zeta) (hhs : ∀ x ∈ hs.toL, lb ≤ x ∧ x ≤ 32)
    (ev : ObsFnV6 W G "Pcs::build_height_infos" [vh, natV lb, Refine.extV zeta] h r h' cs log) :
    Heap.Extends h h' ∧ RepHeightInfoList h' (buildHeightInfos hs lb zeta) r ∧ log = [] := by
  obtain ⟨ob, hlog⟩ := dropPlain ev
  obtain ⟨ext, hrep⟩ := build_height_infos_obs hs hr hz hhs ob
  exact ⟨ext, hrep, hlog⟩

/-- `ObsFnV6` lift of the oracle-free helper `Pcs::obs_log_arities` (emitting `log = []`). -/
theorem obs_log_arities_refinesG {G : ByteOracleFn} (comms : MerkleCapList) {inp : ByteList}
    {ip cp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hc : RepMerkleCapList h comms cp) (hi : RepBytes h inp ip)
    (ev : ObsFnV6 W G "Pcs::obs_log_arities" [ip, cp] h r h' cs log) :
    Heap.Extends h h' ∧ RepBytes h' (obsOnes inp comms) r ∧ log = [] := by
  obtain ⟨ob, hlog⟩ := dropPlain ev
  obtain ⟨ext, hrep⟩ := obs_log_arities_obs comms hc hi ob
  exact ⟨ext, hrep, hlog⟩

/-! ## Section 10: Axiom Audits -/

/-- info: 'RefineG.PcsSmall.sample_ext_n_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_ext_n_refinesG

/-- info: 'RefineG.PcsSmall.pcs_check_witness_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_check_witness_refinesG

/-- info: 'RefineG.PcsSmall.pcs_betas_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_betas_refinesG

/-- info: 'RefineG.PcsSmall.verify_commit_multi_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_commit_multi_refinesG

end RefineG.PcsSmall
