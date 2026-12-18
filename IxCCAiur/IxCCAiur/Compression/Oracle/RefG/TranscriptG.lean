import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.DerivedObsGCore
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Refine.Transcript.Sample
import IxCCAiur.Compression.Refine.Transcript.Bits
import IxCCAiur.Compression.Refine.Transcript.BatchFs
import IxCCAiur.Compression.Refine.Transcript.FiatShamir
import IxCCAiur.Compression.Refine.Transcript.PinnedFs

/-! # Oracle-parametric transcript refinements (`RefineG.Transcript`)

Lifts the five hash-calling modules of `Refine.Transcript` (`Sample`, `Bits`, `FiatShamir`,
`BatchFs`, `PinnedFs`) from concrete `ObsFn W` / `EvalFn W` to oracle-parameterized `ObsFnV6 W G`
against an arbitrary byte oracle `G : CompressWrapPureG.ByteOracleFn`, targeting
`CompressWrapPureG.*G G` (strict fuel `64`) and `Refine.LenientG.*GF G fuel` (lenient fuel `fuel`),
while recording oracle-query log inclusion `∀ e ∈ (CallsLogBase.<fn>GWithLog G ...).2, e ∈ log`
(plus exact `*_log_eq` equalities in the strict / `fuel ≤ 64` cases).

Because `Refine.Lenient.SampleBound` quantifies over concrete `ObsFn W "Transcript::ch_sample_ext"`
and `Refine.Lenient.chSampleExtF` (hardcoded to `keyedDigest`), this module provides its exact
oracle-parametric counterpart `SampleBoundG G fuel cs` over `ObsFnV6 W G "Transcript::ch_sample_ext"`
and `Refine.LenientG.chSampleExtGF G fuel`, together with `SampleBoundG.mono`, `sampleBoundG_of_le`,
`sampleBoundG_of_length`, `sampleBoundG_of_strict`, `sampleBoundG_of_fields`, and
`sampleBoundG_of_claimed`.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false

namespace RefineG.Transcript

open Aiur (Value SourceValue Heap loadValue ROM RepresentsArgs)
open Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Oracle.ObsFnGBridge (V6Entry v6IsOracle ObsFnV6 ch_sample8_refinesG ClosedSafe
  closedSafe_of_checkClosedSafeKeys obsFnG_v6_toObsFn_of_closedSafe
  obsFnG_v6_toObsFn_of_closedSafe_plain)
open Refine (Canon natV u64V U64Ok RepBytes RepU64List repU64List_mono FieldArgsBounded callBound)
open Refine.ProofDes (headersL messagesL)
open Refine.StarkVerifier (RepExt RepExtList RepDigestList RepHeaders RepMessages RepRound
  HeaderOk MessagesOk repBytes_nil_snoc b8_onto_refines snoc_b8_refines snoc_cap_refines
  accs_onto_refines concat_refines count_onto_refines cap_onto_refines limbs_onto_refines
  seed_tag_onto_refines headers_onto_refines messages_onto_refines length_refines
  val_natCast_canon u64BytesOfNat_u32 repDigestList_mono repHeaders_mono repMessages_mono
  repExtList_mono repRound_mono proj_u64V)
open Refine.Goldilocks (gl_to_bytes_refines)
open Refine.Transcript (ChRep RepWordState RepExtSample RepBitList fieldNode_eq repList_nil_snoc
  gl_lt_p_bytes bit_decomposition_refines cons8_refines take_bits_refines ext_vals_refines
  len_header toL_length_headers batchPreamble BatchInputOk rawBytes len_rawBytes raw_onto
  ShardInputOk len_snocCap_le PinsInputOk pins_onto_refines roundOntoLeaf_closed)
open Refine.Lenient (SampleCall sampleCall_target_inj)
open Refine.LenientG (chSampleGlGF chSampleExtGF batchFiatShamirGF shardFiatShamirGF
  pinnedFiatShamirGF chSampleGlGF_ok01 chSampleGlGF_mono chSampleExtGF_mono chSampleExtGF_of_ok
  chSampleGlGF_64 chSampleExtGF_64 batchFiatShamirGF_64 shardFiatShamirGF_64 pinnedFiatShamirGF_64)

/-! ## Section 1: Static Oracle-Freeness for Hash-Free Transcript Callees -/

private def transcriptSafeNames : List String :=
  [ "Fields::is_zero", "Goldilocks::gl_lt_p", "Goldilocks::gl_to_bytes", "Goldilocks::gl_val",
    "Lists::concat", "Lists::length", "Pcs::ext_row_onto", "Pcs::points_onto", "Pcs::round_onto",
    "StarkVerifier::accs_onto", "StarkVerifier::active_onto", "StarkVerifier::b8_onto",
    "StarkVerifier::cap_onto", "StarkVerifier::claims_onto", "StarkVerifier::claims_onto_each",
    "StarkVerifier::cons8", "StarkVerifier::count_onto", "StarkVerifier::digest_onto",
    "StarkVerifier::header_onto", "StarkVerifier::headers_onto", "StarkVerifier::limbs_onto",
    "StarkVerifier::log_degrees_onto", "StarkVerifier::messages_onto",
    "StarkVerifier::messages_onto_each", "StarkVerifier::seed_tag_onto", "StarkVerifier::snoc_b8",
    "StarkVerifier::snoc_cap", "StarkVerifier::take_bits", "Transcript::pins_onto",
    "UInt8::bit_decomposition", "UInt8::from_field", "UInt8::from_fields", "UInt8::range_pair",
    "UInt8::raw_bit_decomposition", "UInt8::to_field" ]

private theorem transcript_closedSafe :
    ClosedSafe MultiStarkSource.Aggregate.source.program (· ∈ transcriptSafeNames) :=
  closedSafe_of_checkClosedSafeKeys (by decide +kernel)

private theorem concat_field_eq : «Lists::concat<Field>» =
    (Instance.mk "Lists::concat" [.field]).symbol := by
  decide +kernel

private theorem dropPlain {G : ByteOracleFn} {name : String} (hmem : name ∈ transcriptSafeNames)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_closedSafe_plain transcript_closedSafe hmem ob

private theorem dropInst {G : ByteOracleFn} {sym callee : String} {ts : List Ty}
    (hsym : sym = (Instance.mk callee ts).symbol) (hmem : callee ∈ transcriptSafeNames)
    (hno : v6IsOracle sym = false) (hplain : callee.toList.head? ≠ some '$')
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G sym args h r h' cs log) :
    ObsFn W sym args h r h' cs ∧ log = [] := by
  refine obsFnG_v6_toObsFn_of_closedSafe transcript_closedSafe hno ?_ ob
  intro k hk
  rw [hsym, Instance.ofSymbol_symbol ⟨callee, ts⟩ (fun _ => hplain)] at hk
  cases hk
  exact hmem

private theorem dropConcatField {G : ByteOracleFn}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G «Lists::concat<Field>» args h r h' cs log) :
    ObsFn W «Lists::concat<Field>» args h r h' cs ∧ log = [] :=
  dropInst concat_field_eq (by decide) (by decide +kernel) (by decide) ob

private theorem dropLenHeader {G : ByteOracleFn}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G «Lists::length<ProofDeserialize::ShardHeader>» args h r h' cs log) :
    ObsFn W «Lists::length<ProofDeserialize::ShardHeader>» args h r h' cs ∧ log = [] :=
  dropInst len_header (by decide) (by decide +kernel) (by decide) ob

private theorem raw_ontoG {G : ByteOracleFn} {o : SampleExtOut} {m0 m1 m2 m3 : Heap F}
    {v1 v2 r : SourceValue F} {cs1 cs2 cs3 : List (Call F)} {lg1 lg2 lg3 : List V6Entry}
    (w0 : U64Ok o.r0) (w1 : U64Ok o.r1) (w2 : U64Ok o.r2)
    (e2 : ObsFnV6 W G "StarkVerifier::b8_onto"
      [u64V o.r2, .ptr (.enum «Lists::Node<Field>») m0.length]
      (m0 ++ [.construct «Lists::Node<Field>» "Nil" []]) v2 m1 cs1 lg1)
    (e1 : ObsFnV6 W G "StarkVerifier::b8_onto" [u64V o.r1, v2] m1 v1 m2 cs2 lg2)
    (e0 : ObsFnV6 W G "StarkVerifier::b8_onto" [u64V o.r0, v1] m2 r m3 cs3 lg3) :
    Heap.Extends (m0 ++ [.construct «Lists::Node<Field>» "Nil" []]) m3 ∧
      RepBytes m3 (rawBytes o) r ∧ lg1 = [] ∧ lg2 = [] ∧ lg3 = [] := by
  obtain ⟨e2', rfl⟩ := dropPlain (by decide) e2
  obtain ⟨e1', rfl⟩ := dropPlain (by decide) e1
  obtain ⟨e0', rfl⟩ := dropPlain (by decide) e0
  obtain ⟨ext, rep⟩ := raw_onto w0 w1 w2 e2' e1' e0'
  exact ⟨ext, rep, rfl, rfl, rfl⟩

private theorem ext_vals_refinesG {G : ByteOracleFn} {o : SampleExtOut} {m0 m1 m2 m3 : Heap F}
    {c0 c1 c2 : SourceValue F} {cs0 cs1 cs2 : List (Call F)} {lg0 lg1 lg2 : List V6Entry}
    (hv : glLtPBytes o.r0 = 1 ∧ glLtPBytes o.r1 = 1 ∧ glLtPBytes o.r2 = 1 ∧
      o.val = ⟨glValBytes o.r0, glValBytes o.r1, glValBytes o.r2⟩)
    (w0 : U64Ok o.r0) (w1 : U64Ok o.r1) (w2 : U64Ok o.r2)
    (g0 : ObsFnV6 W G "Goldilocks::gl_val" [u64V o.r0] m0 c0 m1 cs0 lg0)
    (g1 : ObsFnV6 W G "Goldilocks::gl_val" [u64V o.r1] m1 c1 m2 cs1 lg1)
    (g2 : ObsFnV6 W G "Goldilocks::gl_val" [u64V o.r2] m2 c2 m3 cs2 lg2) :
    m3 = m0 ∧ RepExt m3 o.val (.tuple [c0, c1, c2]) ∧ lg0 = [] ∧ lg1 = [] ∧ lg2 = [] := by
  obtain ⟨g0', rfl⟩ := dropPlain (by decide) g0
  obtain ⟨g1', rfl⟩ := dropPlain (by decide) g1
  obtain ⟨g2', rfl⟩ := dropPlain (by decide) g2
  obtain ⟨heq, rep⟩ := ext_vals_refines hv w0 w1 w2 g0' g1' g2'
  exact ⟨heq, rep, rfl, rfl, rfl⟩

private theorem repBytes_nil_of_load {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<Field>» "Nil" [])) : bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

private theorem repBytes_cons_of_load {h : Heap F} {bs : ByteList} {v b rest : SourceValue F}
    (hb : RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<Field>» "Cons" [b, rest])) :
    ∃ x xs, bs = .cons x xs := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil cell => simp [loadValue, cell] at ld
  | cons _ _ _ => exact ⟨_, _, rfl⟩

private theorem chRep_det {h : Heap F} {s₁ s₂ : ChallengerState} {ip op : SourceValue F}
    (c₁ : ChRep h s₁ ip op) (c₂ : ChRep h s₂ ip op) : s₁ = s₂ :=
  Oracle.ObsFnGBridge.chRep_inj c₁ c₂

private theorem sampleCall_det {s₁ s₂ : ChallengerState} {c : Call F}
    (h₁ : SampleCall s₁ c) (h₂ : SampleCall s₂ c) : s₁ = s₂ := by
  obtain ⟨-, ip₁, op₁, ha₁, hc₁⟩ := h₁
  obtain ⟨-, ip₂, op₂, ha₂, hc₂⟩ := h₂
  rw [ha₁] at ha₂
  injection ha₂ with hip htl
  injection htl with hop _
  subst hip hop
  exact chRep_det hc₁ hc₂

private theorem v6IsOracle_ch_sample_field :
    v6IsOracle "Transcript::ch_sample_field" = false := rfl
private theorem v6IsOracle_ch_sample_ext :
    v6IsOracle "Transcript::ch_sample_ext" = false := rfl
private theorem v6IsOracle_ch_sample_bits :
    v6IsOracle "Transcript::ch_sample_bits" = false := rfl
private theorem v6IsOracle_shard_fiat_shamir :
    v6IsOracle "Transcript::shard_fiat_shamir" = false := rfl
private theorem v6IsOracle_batch_fiat_shamir :
    v6IsOracle "Transcript::batch_fiat_shamir" = false := rfl
private theorem v6IsOracle_pinned_fiat_shamir :
    v6IsOracle "Transcript::pinned_fiat_shamir" = false := rfl

/-! ## Section 2: Pure Mirror and Query-Log Lemmas for Arbitrary `G` -/

/-- Sampling 8 bytes from a state whose output buffer is empty, or whose input buffer has length
`32`, leaves an input buffer of length `32`. -/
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

/-- An accepted base sample is the value of its raw word, which is strictly below `p`. -/
theorem chSampleGlFuelG_val {G : ByteOracleFn} : ∀ (fuel : Nat) (st : ChallengerState),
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
      exact chSampleGlFuelG_val fuel _ hok

/-- An accepted base sample preserves the `32`-byte input invariant. -/
theorem chSampleGlFuelG_len {G : ByteOracleFn} : ∀ (fuel : Nat) (st : ChallengerState),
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
      exact chSampleGlFuelG_len fuel _ (.inr (chSample8G_len hs)) hok

/-- `chSampleExtGF` reports `ok ∈ {0, 1}`. -/
theorem chSampleExtGF_ok01 (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) :
    (chSampleExtGF G fuel st).ok = 0 ∨ (chSampleExtGF G fuel st).ok = 1 := by
  unfold chSampleExtGF
  dsimp only
  split_ifs <;> simp

/-- An accepted `chSampleExtGF` decomposes into three accepted `chSampleGlGF` draws. -/
theorem chSampleExtGF_ok {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    (chSampleGlGF G fuel st).ok = 1 ∧ (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).ok = 1 ∧
      (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).ok = 1 ∧
      chSampleExtGF G fuel st =
        { ok := 1
          r0 := (chSampleGlGF G fuel st).raw
          r1 := (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).raw
          r2 := (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).raw
          val := ⟨(chSampleGlGF G fuel st).val,
            (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).val,
            (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).val⟩
          state :=
            (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).state } := by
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

/-- An accepted `chSampleExtGF` preserves the `32`-byte input invariant. -/
theorem chSampleExtGF_len_of {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    byteListLen (chSampleExtGF G fuel st).state.input = 32 := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtGF_ok hok
  rw [he]
  have l0 := chSampleGlFuelG_len fuel st hs k0
  have l1 := chSampleGlFuelG_len fuel _ (.inr l0) k1
  exact chSampleGlFuelG_len fuel _ (.inr l1) k2

/-- An accepted `chSampleExtGF` from an empty output buffer leaves a `32`-byte input buffer. -/
theorem chSampleExtGF_len {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hs : st.output = .nil) (hok : (chSampleExtGF G fuel st).ok = 1) :
    byteListLen (chSampleExtGF G fuel st).state.input = 32 :=
  chSampleExtGF_len_of (.inl hs) hok

/-- The coordinates of an accepted `chSampleExtGF` are the values of its canonical raw words. -/
theorem chSampleExtGF_vals {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    glLtPBytes (chSampleExtGF G fuel st).r0 = 1 ∧ glLtPBytes (chSampleExtGF G fuel st).r1 = 1 ∧
      glLtPBytes (chSampleExtGF G fuel st).r2 = 1 ∧
      (chSampleExtGF G fuel st).val = ⟨glValBytes (chSampleExtGF G fuel st).r0,
        glValBytes (chSampleExtGF G fuel st).r1, glValBytes (chSampleExtGF G fuel st).r2⟩ := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtGF_ok hok
  rw [he]
  obtain ⟨a0, b0⟩ := chSampleGlFuelG_val fuel st k0
  obtain ⟨a1, b1⟩ := chSampleGlFuelG_val fuel _ k1
  obtain ⟨a2, b2⟩ := chSampleGlFuelG_val fuel _ k2
  exact ⟨a0, a1, a2, by simp only [chSampleGlGF] at b0 b1 b2 ⊢; rw [b0, b1, b2]⟩

theorem chSampleExtG_len_of {G : ByteOracleFn} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (chSampleExtG G st).ok = 1) :
    byteListLen (chSampleExtG G st).state.input = 32 :=
  chSampleExtGF_len_of (fuel := 64) hs hok

theorem chSampleExtG_len {G : ByteOracleFn} {st : ChallengerState}
    (hs : st.output = .nil) (hok : (chSampleExtG G st).ok = 1) :
    byteListLen (chSampleExtG G st).state.input = 32 :=
  chSampleExtGF_len (fuel := 64) hs hok

theorem chSampleExtG_vals {G : ByteOracleFn} {st : ChallengerState}
    (hok : (chSampleExtG G st).ok = 1) :
    glLtPBytes (chSampleExtG G st).r0 = 1 ∧ glLtPBytes (chSampleExtG G st).r1 = 1 ∧
      glLtPBytes (chSampleExtG G st).r2 = 1 ∧
      (chSampleExtG G st).val = ⟨glValBytes (chSampleExtG G st).r0,
        glValBytes (chSampleExtG G st).r1, glValBytes (chSampleExtG G st).r2⟩ :=
  chSampleExtGF_vals (fuel := 64) hok

theorem chSampleGlGF_eq_of_ok {G : ByteOracleFn} {k₁ k₂ : Nat} {st : ChallengerState}
    (h₁ : (chSampleGlGF G k₁ st).ok ≠ 0) (h₂ : (chSampleGlGF G k₂ st).ok ≠ 0) :
    chSampleGlGF G k₁ st = chSampleGlGF G k₂ st := by
  rcases Nat.le_total k₁ k₂ with h | h
  · exact (chSampleGlGF_mono h h₁).symm
  · exact chSampleGlGF_mono h h₂

theorem chSampleExtGF_eq_of_ok {G : ByteOracleFn} {k₁ k₂ : Nat} {st : ChallengerState}
    (h₁ : (chSampleExtGF G k₁ st).ok ≠ 0) (h₂ : (chSampleExtGF G k₂ st).ok ≠ 0) :
    chSampleExtGF G k₁ st = chSampleExtGF G k₂ st := by
  rcases Nat.le_total k₁ k₂ with h | h
  · exact (chSampleExtGF_mono h h₁).symm
  · exact chSampleExtGF_mono h h₂

/-- Once `chSampleGlFuelG G k st` accepts, increasing the fuel leaves its logged query trace
unchanged. -/
theorem chSampleGlFuelGWithLog_log_eq_of_le {G : ByteOracleFn} :
    ∀ {k k' : Nat} {st : ChallengerState}, k ≤ k' → (chSampleGlFuelG G k st).ok = 1 →
      (chSampleGlFuelGWithLog G k' st).2 = (chSampleGlFuelGWithLog G k st).2
  | 0, _, _, _, hok => by simp [chSampleGlFuelG] at hok
  | k + 1, k', st, hle, hok => by
    obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    unfold chSampleGlFuelG at hok
    unfold chSampleGlFuelGWithLog
    dsimp only at hok ⊢
    simp only [logBind, (chSample8GWithLog_tracksV6 st).val_eq G]
    by_cases hb : (glLtPBytes (chSample8G G st).word == 1) = true
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      rw [chSampleGlFuelGWithLog_log_eq_of_le (k := k) (by omega) hok]

/-- Whenever `chSampleGlFuelG G fuel st` accepts, the query trace at **any** fuel `m` is contained
in the query trace at `fuel` (stopping early at `m` emits only a prefix, and going past `fuel` emits
nothing further). -/
theorem chSampleGlFuelGWithLog_log_sub {G : ByteOracleFn} :
    ∀ {m fuel : Nat} {st : ChallengerState}, (chSampleGlFuelG G fuel st).ok = 1 →
      ∀ e ∈ (chSampleGlFuelGWithLog G m st).2, e ∈ (chSampleGlFuelGWithLog G fuel st).2
  | 0, _, _, _, _, he => by simp [chSampleGlFuelGWithLog] at he
  | _, 0, _, hok, _, _ => by simp [chSampleGlFuelG] at hok
  | m + 1, fuel + 1, st, hok, e, he => by
    unfold chSampleGlFuelG at hok
    unfold chSampleGlFuelGWithLog at he ⊢
    simp only [mem_logBind_snd, (chSample8GWithLog_tracksV6 st).val_eq G] at he ⊢
    rcases he with he | he
    · exact Or.inl he
    · right
      dsimp only at hok
      by_cases hb : (glLtPBytes (chSample8G G st).word == 1) = true
      · simpa only [hb, ↓reduceIte] using he
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok he ⊢
        exact chSampleGlFuelGWithLog_log_sub hok e he

/-- Any two accepting `chSampleGlFuelG` runs emit the exact same trace. -/
theorem chSampleGlFuelGWithLog_log_eq_of_ok {G : ByteOracleFn} {k₁ k₂ : Nat} {st : ChallengerState}
    (h₁ : (chSampleGlFuelG G k₁ st).ok = 1) (h₂ : (chSampleGlFuelG G k₂ st).ok = 1) :
    (chSampleGlFuelGWithLog G k₁ st).2 = (chSampleGlFuelGWithLog G k₂ st).2 := by
  rcases Nat.le_total k₁ k₂ with h | h
  · exact (chSampleGlFuelGWithLog_log_eq_of_le h h₁).symm
  · exact chSampleGlFuelGWithLog_log_eq_of_le h h₂

private theorem shardFsGF_ok {G : ByteOracleFn} {fuel : Nat} {input : ByteList} {shard : Nat}
    {s2 q : DigestBytesList} {accs : ExtGlList}
    (hok : (shardFiatShamirGF G fuel input shard s2 q accs).ok = 1) :
    (chSampleExtGF G fuel ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
        (accsOnto accs .nil), .nil⟩).ok = 1 ∧
      (chSampleExtGF G fuel ⟨snocCap (chSampleExtGF G fuel ⟨byteListAppend (snocCap (snocU64 input
        (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩).ok = 1 := by
  unfold shardFiatShamirGF at hok
  dsimp only at hok
  generalize hsa : chSampleExtGF G fuel ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard))
    s2) (accsOnto accs .nil), .nil⟩ = sa at hok
  generalize hsz : chSampleExtGF G fuel ⟨snocCap sa.state.input q, .nil⟩ = sz at hok
  have oa : sa.ok = 0 ∨ sa.ok = 1 := by rw [← hsa]; exact chSampleExtGF_ok01 G fuel _
  have oz : sz.ok = 0 ∨ sz.ok = 1 := by rw [← hsz]; exact chSampleExtGF_ok01 G fuel _
  rcases oa with ha | ha <;> rcases oz with hz | hz <;> simp [ha, hz] at hok ⊢

private theorem batchFsGF_ok {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
    (hok : (batchFiatShamirGF G fuel tl prep hs ms).ok = 1) :
    (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).ok = 1 ∧
      (chSampleExtGF G fuel ⟨byteListAppend (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms,
        .nil⟩).state.input (rawBytes (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩)),
        .nil⟩).ok = 1 := by
  simp only [batchPreamble, rawBytes]
  unfold batchFiatShamirGF at hok
  dsimp only at hok
  generalize hsl : chSampleExtGF G fuel ⟨v6SeedTagOnto (u64ListOnto tl (capOnto prep (countOnto
    (shardHeaderListLen hs) (headersOnto hs (messagesOnto ms .nil))))), .nil⟩ = sl at hok
  generalize hsf : chSampleExtGF G fuel ⟨byteListAppend sl.state.input (u64BytesOnto sl.r0
    (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil))), .nil⟩ = sf at hok
  have ol : sl.ok = 0 ∨ sl.ok = 1 := by rw [← hsl]; exact chSampleExtGF_ok01 G fuel _
  have of : sf.ok = 0 ∨ sf.ok = 1 := by rw [← hsf]; exact chSampleExtGF_ok01 G fuel _
  rcases ol with hl | hl <;> rcases of with hf | hf <;> simp [hl, hf] at hok ⊢

private theorem pinnedFsGF_ok {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    (hok : (pinnedFiatShamirGF G fuel tl prep hs ms pinned).ok = 1) :
    let sz := chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩
    let pins := roundOnto pinned .nil
    let st : ChallengerState := match pins with
      | .nil => sz.state
      | .cons _ _ => { input := byteListAppend sz.state.input pins, output := .nil }
    let sl := chSampleExtGF G fuel st
    let sf := chSampleExtGF G fuel ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩
    sz.ok = 1 ∧ sl.ok = 1 ∧ sf.ok = 1 := by
  have toOne : ∀ {s : SampleExtOut}, s.ok = 0 ∨ s.ok = 1 → (s.ok == 0) = false → s.ok = 1 := by
    rintro s (h | h) hf
    · simp [h] at hf
    · exact h
  let bad : BatchChOut := ⟨0, extZero, extZero, extZero, .nil⟩
  have hif : ∀ {c : Bool} {x : BatchChOut},
      (if c = true then bad else x).ok = 1 → c = false ∧ x.ok = 1 := by
    intro c x hx
    cases c
    · exact ⟨rfl, hx⟩
    · simp [bad] at hx
  dsimp only
  set sz := chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩
  set st : ChallengerState := match roundOnto pinned .nil with
    | .nil => sz.state
    | .cons _ _ => ⟨byteListAppend sz.state.input (roundOnto pinned .nil), .nil⟩
  set sl := chSampleExtGF G fuel st
  set sf := chSampleExtGF G fuel ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩
  have hok' : (if (sz.ok == 0) = true then bad
      else if (sl.ok == 0) = true then bad
      else if (sf.ok == 0) = true then bad
      else ⟨1, sz.val, sl.val, sf.val, byteListAppend sf.state.input (rawBytes sf)⟩).ok = 1 := hok
  obtain ⟨c1, hok'⟩ := hif hok'
  obtain ⟨c2, hok'⟩ := hif hok'
  obtain ⟨c3, -⟩ := hif hok'
  exact ⟨toOne (chSampleExtGF_ok01 G fuel _) c1,
    toOne (chSampleExtGF_ok01 G fuel _) c2,
    toOne (chSampleExtGF_ok01 G fuel _) c3⟩

/-! ## Section 3: `Transcript::ch_sample_field` and `SampleBoundG` -/

/-- **`Transcript::ch_sample_field(input, output)`** against `chSampleGlFuelG G fuel`, returning
exact oracle-trace equality `log = (chSampleGlFuelGWithLog G fuel st).2`. -/
theorem ch_sample_field_fuel_refinesG_eq {G : ByteOracleFn} : ∀ (fuel : Nat)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry},
    ChRep h st ip op → (chSampleGlFuelG G fuel st).ok = 1 →
    ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log →
    Heap.Extends h h' ∧
      RepWordState h' (chSampleGlFuelG G fuel st).raw (chSampleGlFuelG G fuel st).state r ∧
      log = (chSampleGlFuelGWithLog G fuel st).2
  | 0, _, _, _, _, _, _, _, _, _, hok, _ => by simp [chSampleGlFuelG] at hok
  | fuel + 1, st, ip, op, r, h, h', cs, log, hs, hok, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obsG
        v6IsOracle_ch_sample_field ob with
      ⟨m, cs1, lg1, raw, i1, o1, m', cs2, lg2, ev8, evp, hr, hh, -, hlog⟩ |
      ⟨m, cs1, lg1, raw, i1, o1, v, m', cs2, lg2, cs3, lg3, ev8, evp, hv, evr, -, hlog⟩
    · obtain ⟨ext, ⟨hw, i', o', he, hc⟩, -, rfl⟩ := ch_sample8_refinesG hs ev8
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨evp', rfl⟩ := dropPlain (by decide) evp
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp'.erase
      have hlt := hacc.mp rfl
      have hc' : chSampleGlFuelG G (fuel + 1) st =
          { ok := 1, raw := (chSample8G G st).word, val := glValBytes (chSample8G G st).word,
            state := (chSample8G G st).state } := by
        simp only [chSampleGlFuelG, hlt, beq_self_eq_true, ↓reduceIte]
      have hl' : (chSampleGlFuelGWithLog G (fuel + 1) st).2 = (chSample8GWithLog G st).2 := by
        simp only [chSampleGlFuelGWithLog, logBind, (chSample8GWithLog_tracksV6 st).val_eq G,
          hlt, beq_self_eq_true, ↓reduceIte, logPure, List.append_nil]
      subst hr hh hlog
      rw [hc', hl', List.append_nil]
      exact ⟨ext, ⟨hw, i1, o1, rfl, hc⟩, rfl⟩
    · obtain ⟨ext, ⟨hw, i', o', he, hc⟩, -, rfl⟩ := ch_sample8_refinesG hs ev8
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨evp', rfl⟩ := dropPlain (by decide) evp
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp'.erase
      have hge : glLtPBytes (chSample8G G st).word ≠ 1 := fun e => hv (hacc.mpr e)
      have hb : (glLtPBytes (chSample8G G st).word == 1) = false := beq_false_of_ne hge
      have hc' : chSampleGlFuelG G (fuel + 1) st =
          chSampleGlFuelG G fuel (chSample8G G st).state := by
        conv_lhs => unfold chSampleGlFuelG
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hl' : (chSampleGlFuelGWithLog G (fuel + 1) st).2 =
          (chSample8GWithLog G st).2 ++
            (chSampleGlFuelGWithLog G fuel (chSample8G G st).state).2 := by
        conv_lhs => unfold chSampleGlFuelGWithLog
        simp only [logBind, (chSample8GWithLog_tracksV6 st).val_eq G, hb, Bool.false_eq_true,
          ↓reduceIte]
      rw [hc'] at hok ⊢
      obtain ⟨ext1, hrest, hlog3⟩ := ch_sample_field_fuel_refinesG_eq fuel hc hok evr
      rw [hlog, List.nil_append, hlog3, hl']
      exact ⟨ext.trans ext1, hrest, rfl⟩

/-- **`Transcript::ch_sample_field(input, output)`** refines `chSampleGlFuelG G fuel` when
`(chSampleGlFuelG G fuel st).ok = 1`, recording `(chSampleGlFuelGWithLog G fuel st).2`. -/
theorem ch_sample_field_fuel_refinesG {G : ByteOracleFn} (fuel : Nat)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleGlFuelG G fuel st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧
      RepWordState h' (chSampleGlFuelG G fuel st).raw (chSampleGlFuelG G fuel st).state r ∧
      ∀ e ∈ (chSampleGlFuelGWithLog G fuel st).2, e ∈ log := by
  obtain ⟨ext, rep, hlog⟩ := ch_sample_field_fuel_refinesG_eq fuel hs side ob
  exact ⟨ext, rep, fun _ he => hlog ▸ he⟩

/-- Exact trace equality for `Transcript::ch_sample_field` at arbitrary fuel `fuel`. -/
theorem ch_sample_field_fuel_log_eq {G : ByteOracleFn} (fuel : Nat)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleGlFuelG G fuel st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    log = (chSampleGlFuelGWithLog G fuel st).2 :=
  (ch_sample_field_fuel_refinesG_eq fuel hs side ob).2.2

/-- **`Transcript::ch_sample_field(input, output)`** refines `chSampleGlG G` (`fuel = 64`) when
`(chSampleGlG G st).ok = 1`, recording `(chSampleGlGWithLog G st).2`. -/
theorem ch_sample_field_refinesG {G : ByteOracleFn}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleGlG G st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧
      RepWordState h' (chSampleGlG G st).raw (chSampleGlG G st).state r ∧
      ∀ e ∈ (chSampleGlGWithLog G st).2, e ∈ log :=
  ch_sample_field_fuel_refinesG 64 hs side ob

/-- Exact trace equality for `Transcript::ch_sample_field` at strict fuel `64`. -/
theorem ch_sample_field_log_eq {G : ByteOracleFn}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleGlG G st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    log = (chSampleGlGWithLog G st).2 :=
  ch_sample_field_fuel_log_eq 64 hs side ob

/-! ### Unconditional rejection-run analysis and `SampleBoundG` -/

/-- The challenger state after `j` drawn words against oracle `G`. -/
def drawnG (G : ByteOracleFn) (st : ChallengerState) : Nat → ChallengerState
  | 0 => st
  | j + 1 => drawnG G (chSample8G G st).state j

/-- The next word drawn from `st` against oracle `G` is rejected (not below `p`). -/
def RejectsG (G : ByteOracleFn) (st : ChallengerState) : Prop :=
  glLtPBytes (chSample8G G st).word ≠ 1

theorem drawnG_add (G : ByteOracleFn) (st : ChallengerState) :
    ∀ a b : Nat, drawnG G st (a + b) = drawnG G (drawnG G st a) b
  | 0, _ => by simp [drawnG]
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact drawnG_add G (chSample8G G st).state a b

theorem chSampleGlGF_drawnG (G : ByteOracleFn) : ∀ (k n : Nat) (st : ChallengerState),
    (∀ j, j < k → RejectsG G (drawnG G st j)) →
    chSampleGlGF G (k + n) st = chSampleGlGF G n (drawnG G st k)
  | 0, _, _, _ => by simp [drawnG]
  | k + 1, n, st, hrej => by
    have h0 : RejectsG G st := hrej 0 (by omega)
    have hs : chSampleGlGF G ((k + n) + 1) st = chSampleGlGF G (k + n) (chSample8G G st).state := by
      simp only [chSampleGlGF]
      conv_lhs => unfold chSampleGlFuelG
      simp only [show (glLtPBytes (chSample8G G st).word == 1) = false from beq_false_of_ne h0,
        Bool.false_eq_true, ↓reduceIte]
    rw [show k + 1 + n = (k + n) + 1 by omega, hs]
    exact chSampleGlGF_drawnG G k n (chSample8G G st).state
      (fun j hj => by simpa [drawnG] using hrej (j + 1) (by omega))

theorem chSampleGlGF_acceptsG {G : ByteOracleFn} {k : Nat} {st : ChallengerState}
    (hrej : ∀ j, j < k → RejectsG G (drawnG G st j)) (hacc : ¬RejectsG G (drawnG G st k)) :
    (chSampleGlGF G (k + 1) st).ok = 1 := by
  rw [chSampleGlGF_drawnG G k 1 st hrej]
  unfold chSampleGlGF chSampleGlFuelG
  simp only [RejectsG, not_not] at hacc
  simp [hacc]

theorem drawnG_injective {G : ByteOracleFn} {k : Nat} {st : ChallengerState}
    (hrej : ∀ j, j < k → RejectsG G (drawnG G st j)) (hacc : ¬RejectsG G (drawnG G st k))
    {a b : Nat} (ha : a ≤ k) (hb : b ≤ k) (heq : drawnG G st a = drawnG G st b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    have e : drawnG G st k = drawnG G st (a + (k - b)) := by
      have h1 : drawnG G st k = drawnG G (drawnG G st b) (k - b) := by
        rw [← drawnG_add]; congr 1; omega
      rw [h1, ← heq, ← drawnG_add]
    exact hrej (a + (k - b)) (by omega) (by simpa [RejectsG, ← e] using hacc)
  · exact hab
  · exfalso
    have e : drawnG G st k = drawnG G st (b + (k - a)) := by
      have h1 : drawnG G st k = drawnG G (drawnG G st a) (k - a) := by
        rw [← drawnG_add]; congr 1; omega
      rw [h1, heq, ← drawnG_add]
    exact hrej (b + (k - a)) (by omega) (by simpa [RejectsG, ← e] using hacc)

/-- Oracle-parametric twin of `Refine.Lenient.ch_sample_field_run`. -/
theorem ch_sample_field_runG {G : ByteOracleFn} (n : Nat) :
    ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      cs.length ≤ n → ChRep h st ip op →
      ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log →
      ∃ k, (∀ j, j < k → RejectsG G (drawnG G st j)) ∧ ¬RejectsG G (drawnG G st k) ∧
        (∀ j, 1 ≤ j → j ≤ k → ∃ c ∈ cs, SampleCall (drawnG G st j) c) ∧
        Heap.Extends h h' ∧
        RepWordState h' (chSampleGlGF G (k + 1) st).raw (chSampleGlGF G (k + 1) st).state r ∧
        log = (chSampleGlFuelGWithLog G (k + 1) st).2 := by
  induction n with
  | zero =>
    intro st ip op r h h' cs log hcs _ ob
    rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obsG
        v6IsOracle_ch_sample_field ob with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcalls, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcalls, _⟩ <;>
    · subst hcalls; simp at hcs
  | succ n ih =>
    intro st ip op r h h' cs log hcs hs ob
    rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obsG
        v6IsOracle_ch_sample_field ob with
      ⟨m, cs1, lg1, raw, i1, o1, m', cs2, lg2, ev8, evp, hr, hh, -, hlog⟩ |
      ⟨m, cs1, lg1, raw, i1, o1, v, m', cs2, lg2, cs3, lg3, ev8, evp, hv, evr, hcalls, hlog⟩
    · obtain ⟨ext, ⟨hw, i', o', he, hc⟩, -, rfl⟩ := ch_sample8_refinesG hs ev8
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨evp', rfl⟩ := dropPlain (by decide) evp
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp'.erase
      have hlt := hacc.mp rfl
      have hc' : chSampleGlGF G (0 + 1) st =
          { ok := 1, raw := (chSample8G G st).word, val := glValBytes (chSample8G G st).word,
            state := (chSample8G G st).state } := by
        simp only [chSampleGlGF, chSampleGlFuelG, hlt, beq_self_eq_true, ↓reduceIte]
      have hl' : (chSampleGlFuelGWithLog G (0 + 1) st).2 = (chSample8GWithLog G st).2 := by
        simp only [chSampleGlFuelGWithLog, logBind, (chSample8GWithLog_tracksV6 st).val_eq G,
          hlt, beq_self_eq_true, ↓reduceIte, logPure, List.append_nil]
      subst hr hh hlog
      refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), ?_, fun j h1 h2 => by omega, ext, ?_,
        ?_⟩
      · simp only [RejectsG, drawnG, ne_eq, not_not]; exact hlt
      · rw [hc']; exact ⟨hw, i1, o1, rfl, hc⟩
      · rw [hl', List.append_nil]
    · obtain ⟨ext, ⟨hw, i', o', he, hc⟩, -, rfl⟩ := ch_sample8_refinesG hs ev8
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨evp', rfl⟩ := dropPlain (by decide) evp
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp'.erase
      have hge : RejectsG G st := fun e => hv (hacc.mpr e)
      have hb : (glLtPBytes (chSample8G G st).word == 1) = false := beq_false_of_ne hge
      have hlen : cs3.length ≤ n := by
        rw [hcalls] at hcs
        simp only [List.length_cons, List.length_append] at hcs
        omega
      obtain ⟨k, hrej, hacc', hcs3, ext1, rep, hlog3⟩ := ih hlen hc evr
      have hstep : chSampleGlGF G (k + 1 + 1) st =
          chSampleGlGF G (k + 1) (chSample8G G st).state := by
        conv_lhs => unfold chSampleGlGF chSampleGlFuelG
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
      have hl' : (chSampleGlFuelGWithLog G (k + 1 + 1) st).2 =
          (chSample8GWithLog G st).2 ++
            (chSampleGlFuelGWithLog G (k + 1) (chSample8G G st).state).2 := by
        conv_lhs => unfold chSampleGlFuelGWithLog
        simp only [logBind, (chSample8GWithLog_tracksV6 st).val_eq G, hb, Bool.false_eq_true,
          ↓reduceIte]
      refine ⟨k + 1, ?_, hacc', ?_, ext.trans ext1, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hge
        | succ j => exact hrej j (by omega)
      · intro j h1 h2
        rcases Nat.lt_or_ge j 2 with hj | hj
        · obtain rfl : j = 1 := by omega
          refine ⟨⟨"Transcript::ch_sample_field", [i1, o1], _⟩, ?_, rfl, i1, o1, rfl, hc⟩
          rw [hcalls]; simp
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          obtain ⟨c, hc3, hsc⟩ := hcs3 j' (by omega) (by omega)
          refine ⟨c, ?_, hsc⟩
          rw [hcalls]; simp [hc3]
      · rw [hstep]; exact rep
      · rw [hlog, List.nil_append, hlog3, hl']

private theorem rejectionsG_le_calls {G : ByteOracleFn} {k : Nat} {st : ChallengerState}
    {calls : List (Call F)} (hrej : ∀ j, j < k → RejectsG G (drawnG G st j))
    (hacc : ¬RejectsG G (drawnG G st k))
    (hcalls : ∀ j, 1 ≤ j → j ≤ k → ∃ c ∈ calls, SampleCall (drawnG G st j) c) :
    k ≤ calls.length := by
  have hT : ∀ j : Fin k, ∃ c ∈ calls, SampleCall (drawnG G st (j.val + 1)) c :=
    fun j => hcalls (j.val + 1) (by omega) (by omega)
  choose f hf using hT
  have inj : Function.Injective f := by
    intro a b hab
    have h1 := (hf a).2
    rw [hab] at h1
    exact Fin.ext (by
      have := drawnG_injective hrej hacc (by omega) (by omega) (sampleCall_det h1 (hf b).2)
      omega)
  have sub : (List.finRange k).map f ⊆ calls := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
    exact (hf j).1
  simpa using ((List.nodup_finRange k).map inj |>.subperm sub).length_le

private theorem rejectionsG_lt_claims {G : ByteOracleFn} {N : Nat} {names : String → Prop}
    {rom : ROM F} {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {st : ChallengerState} {k : Nat} {calls : List (Call F)}
    (hrej : ∀ j, j < k → RejectsG G (drawnG G st j)) (hacc : ¬RejectsG G (drawnG G st k))
    (hcalls : ∀ j, j ≤ k → ∃ c ∈ calls, SampleCall (drawnG G st j) c)
    (claims : CallsClaimed names rom claimed calls) : k + 1 ≤ N := by
  obtain ⟨tbl, hlen, hin⟩ := table _ hname
  have hT : ∀ j : Fin (k + 1), ∃ t : List (Value F), ∃ c ∈ calls,
      SampleCall (drawnG G st j) c ∧ claimed "Transcript::ch_sample_field" t ∧
        RepresentsArgs rom c.heap c.args t := by
    intro j
    obtain ⟨c, hc, hsc⟩ := hcalls j (Nat.le_of_lt_succ j.isLt)
    obtain ⟨t, hcl, hrep⟩ := claims c hc (hsc.1 ▸ hname)
    exact ⟨t, c, hc, hsc, hsc.1 ▸ hcl, hrep⟩
  choose f hf using hT
  have inj : Function.Injective f := by
    intro a b hab
    obtain ⟨ca, -, sa, -, ra⟩ := hf a
    obtain ⟨cb, -, sb, -, rb⟩ := hf b
    rw [hab] at ra
    exact Fin.ext (drawnG_injective hrej hacc (Nat.le_of_lt_succ a.isLt)
      (Nat.le_of_lt_succ b.isLt) (sampleCall_target_inj valid sa ra sb rb))
  have sub : (List.finRange (k + 1)).map f ⊆ tbl := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨-, -, -, hcl, -⟩ := hf j
    exact hin _ hcl
  have hle := ((List.nodup_finRange (k + 1)).map inj |>.subperm sub).length_le
  simp only [List.length_map, List.length_finRange] at hle
  omega

/-- **`Transcript::ch_sample_field` refines `chSampleGlGF G fuel`** at every fuel past its
rejection count (oracle-parametric twin of `Refine.Lenient.ch_sample_field_refinesF`), with exact
fuel-`fuel` trace equality and unconditional containment of `(chSampleGlGWithLog G st).2`. -/
theorem ch_sample_field_refinesGF {G : ByteOracleFn}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    ∃ k, (∀ j, j < k → RejectsG G (drawnG G st j)) ∧ ¬RejectsG G (drawnG G st k) ∧
      ∀ fuel, k + 1 ≤ fuel →
        Heap.Extends h h' ∧ (chSampleGlGF G fuel st).ok = 1 ∧
          RepWordState h' (chSampleGlGF G fuel st).raw (chSampleGlGF G fuel st).state r ∧
          log = (chSampleGlFuelGWithLog G fuel st).2 ∧
          ∀ e ∈ (chSampleGlGWithLog G st).2, e ∈ log := by
  obtain ⟨k, hrej, hacc, -, ext, rep, hlog⟩ := ch_sample_field_runG cs.length le_rfl hs ob
  have hok := chSampleGlGF_acceptsG hrej hacc
  refine ⟨k, hrej, hacc, fun fuel hf => ?_⟩
  rw [chSampleGlGF_mono hf (by rw [hok]; exact Nat.one_ne_zero),
    chSampleGlFuelGWithLog_log_eq_of_le hf hok]
  refine ⟨ext, hok, rep, hlog, fun e he => ?_⟩
  rw [hlog]
  exact chSampleGlFuelGWithLog_log_sub hok e he

/-- Oracle-parametric twin of `Refine.Lenient.ch_sample_field_of_len`. -/
theorem ch_sample_field_of_lenG {G : ByteOracleFn} {fuel : Nat}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs calls : List (Call F)} {log : List V6Entry}
    (hsub : ∀ c ∈ cs, c ∈ calls) (hfuel : calls.length + 1 ≤ fuel)
    (hs : ChRep h st ip op)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧ (chSampleGlGF G fuel st).ok = 1 ∧
      RepWordState h' (chSampleGlGF G fuel st).raw (chSampleGlGF G fuel st).state r ∧
      log = (chSampleGlFuelGWithLog G fuel st).2 ∧
      ∀ e ∈ (chSampleGlGWithLog G st).2, e ∈ log := by
  obtain ⟨k, hrej, hacc, hcs, ext, rep, hlog⟩ := ch_sample_field_runG cs.length le_rfl hs ob
  have hk : k ≤ calls.length := rejectionsG_le_calls hrej hacc fun j h1 h2 => by
    obtain ⟨c, hc, hsc⟩ := hcs j h1 h2
    exact ⟨c, hsub c hc, hsc⟩
  have hok := chSampleGlGF_acceptsG hrej hacc
  rw [chSampleGlGF_mono (by omega : k + 1 ≤ fuel) (by rw [hok]; exact Nat.one_ne_zero),
    chSampleGlFuelGWithLog_log_eq_of_le (by omega : k + 1 ≤ fuel) hok]
  refine ⟨ext, hok, rep, hlog, fun e he => ?_⟩
  rw [hlog]
  exact chSampleGlFuelGWithLog_log_sub hok e he

/-- Oracle-parametric twin of `Refine.Lenient.ch_sample_field_claimed`. -/
theorem ch_sample_field_claimedG {G : ByteOracleFn} {N : Nat} {names : String → Prop}
    {rom : ROM F} {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (claims : CallsClaimed names rom claimed (⟨"Transcript::ch_sample_field", [ip, op], h⟩ :: cs))
    (hs : ChRep h st ip op)
    (ob : ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧ (chSampleGlGF G N st).ok = 1 ∧
      RepWordState h' (chSampleGlGF G N st).raw (chSampleGlGF G N st).state r ∧
      log = (chSampleGlFuelGWithLog G N st).2 ∧
      ∀ e ∈ (chSampleGlGWithLog G st).2, e ∈ log := by
  obtain ⟨k, hrej, hacc, hcs, ext, rep, hlog⟩ := ch_sample_field_runG cs.length le_rfl hs ob
  have hcalls : ∀ j, j ≤ k → ∃ c ∈ (⟨"Transcript::ch_sample_field", [ip, op], h⟩ :: cs : List _),
      SampleCall (drawnG G st j) c := by
    intro j hj
    cases j with
    | zero => exact ⟨_, List.mem_cons_self, rfl, ip, op, rfl, hs⟩
    | succ j =>
      obtain ⟨c, hc, hsc⟩ := hcs (j + 1) (by omega) hj
      exact ⟨c, List.mem_cons_of_mem _ hc, hsc⟩
  have hN := rejectionsG_lt_claims valid hname table hrej hacc hcalls claims
  have hok := chSampleGlGF_acceptsG hrej hacc
  rw [chSampleGlGF_mono hN (by rw [hok]; exact Nat.one_ne_zero),
    chSampleGlFuelGWithLog_log_eq_of_le hN hok]
  refine ⟨ext, hok, rep, hlog, fun e he => ?_⟩
  rw [hlog]
  exact chSampleGlFuelGWithLog_log_sub hok e he

/-- Every `Transcript::ch_sample_ext` sub-derivation under `ObsFnV6 W G` whose recorded calls lie
in `cs` is refined by the lenient extension sampler `chSampleExtGF G fuel` (which accepts). -/
def SampleBoundG (G : ByteOracleFn) (fuel : Nat) (cs : List (Call F)) : Prop :=
  ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs' : List (Call F)} {log' : List V6Entry},
    (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
    ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs' log' →
    (chSampleExtGF G fuel st).ok = 1 ∧ Heap.Extends h h' ∧
      RepExtSample h' (chSampleExtGF G fuel st) r

theorem SampleBoundG.mono {G : ByteOracleFn} {fuel : Nat} {cs₁ cs₂ : List (Call F)}
    (hsub : ∀ c ∈ cs₁, c ∈ cs₂) (hb : SampleBoundG G fuel cs₂) : SampleBoundG G fuel cs₁ :=
  fun hsub' => hb (fun c hc => hsub c (hsub' c hc))

theorem sampleBoundG_of_le {G : ByteOracleFn} {k k' : Nat} {cs : List (Call F)}
    (hle : k ≤ k') (hb : SampleBoundG G k cs) : SampleBoundG G k' cs := by
  intro st ip op r h h' cs' log' hsub hs ob
  obtain ⟨hok, ext, rep⟩ := hb hsub hs ob
  rw [chSampleExtGF_mono hle (by rw [hok]; exact Nat.one_ne_zero)]
  exact ⟨hok, ext, rep⟩

/-! ## Section 4: `Transcript::ch_sample_ext` -/

private theorem ch_sample_ext_fuel_core {G : ByteOracleFn} (fuel : Nat)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleExtGF G fuel st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧ RepExtSample h' (chSampleExtGF G fuel st) r ∧
      (∀ e ∈ (chSampleExtGWithLog G st).2, e ∈ log) ∧
      (fuel ≤ 64 → log = (chSampleExtGWithLog G st).2) := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtGF_ok side
  obtain ⟨m0, cs0, lg0, c0, i0, o0, m1, cs1, lg1, c1, i1, o1, m2, cs2, lg2, c2, i2, o2,
    e0, e1, e2, hr, hh, -, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obsG v6IsOracle_ch_sample_ext ob
  set s0 := chSampleGlGF G fuel st
  set s1 := chSampleGlGF G fuel s0.state
  set s2 := chSampleGlGF G fuel s1.state
  obtain ⟨x0, ⟨w0, i0', o0', he0, hc0⟩, hlg0⟩ := ch_sample_field_fuel_refinesG_eq fuel hs k0 e0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl, rfl⟩ := he0
  obtain ⟨x1, ⟨w1, i1', o1', he1, hc1⟩, hlg1⟩ := ch_sample_field_fuel_refinesG_eq fuel hc0 k1 e1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl⟩ := he1
  obtain ⟨x2, ⟨w2, i2', o2', he2, hc2⟩, hlg2⟩ := ch_sample_field_fuel_refinesG_eq fuel hc1 k2 e2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl⟩ := he2
  subst hr hh hlog hlg0 hlg1 hlg2
  have hsub : ∀ e ∈ (chSampleExtGWithLog G st).2,
      e ∈ (chSampleGlFuelGWithLog G fuel st).2 ++
        ((chSampleGlFuelGWithLog G fuel s0.state).2 ++
          (chSampleGlFuelGWithLog G fuel s1.state).2) := by
    intro e hmem
    unfold chSampleExtGWithLog at hmem
    simp only [mem_logBind_snd, (chSampleGlGWithLog_tracksV6 _).val_eq G] at hmem
    rcases hmem with hmem | hmem
    · exact List.mem_append_left _ (chSampleGlFuelGWithLog_log_sub k0 e hmem)
    · apply List.mem_append_right
      rcases eq0 : (chSampleGlG G st).ok with _ | _
      · simp [eq0] at hmem
      · simp only [eq0, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, mem_logBind_snd,
          (chSampleGlGWithLog_tracksV6 _).val_eq G] at hmem
        have hs0eq : chSampleGlG G st = s0 :=
          chSampleGlGF_eq_of_ok (by rw [chSampleGlGF_64, eq0]; exact Nat.succ_ne_zero _)
            (by rw [show chSampleGlGF G fuel st = s0 from rfl, k0]; exact Nat.one_ne_zero)
        rw [hs0eq] at hmem
        rcases hmem with hmem | hmem
        · exact List.mem_append_left _ (chSampleGlFuelGWithLog_log_sub k1 e hmem)
        · apply List.mem_append_right
          rcases eq1 : (chSampleGlG G s0.state).ok with _ | _
          · simp [eq1] at hmem
          · simp only [eq1, Nat.succ_ne_zero, ↓reduceIte, mem_logMap_snd] at hmem
            have hs1eq : chSampleGlG G s0.state = s1 :=
              chSampleGlGF_eq_of_ok (by rw [chSampleGlGF_64, eq1]; exact Nat.succ_ne_zero _)
                (by rw [show chSampleGlGF G fuel s0.state = s1 from rfl, k1]; exact Nat.one_ne_zero)
            rw [hs1eq] at hmem
            exact chSampleGlFuelGWithLog_log_sub k2 e hmem
  have heqLog : fuel ≤ 64 →
      (chSampleGlFuelGWithLog G fuel st).2 ++
        ((chSampleGlFuelGWithLog G fuel s0.state).2 ++
          (chSampleGlFuelGWithLog G fuel s1.state).2) =
        (chSampleExtGWithLog G st).2 := by
    intro hle
    have hs0eq : chSampleGlG G st = s0 :=
      chSampleGlGF_64 G ▸ chSampleGlGF_mono hle (by change s0.ok ≠ 0; omega)
    have hs1eq : chSampleGlG G s0.state = s1 :=
      chSampleGlGF_64 G ▸ chSampleGlGF_mono hle (by change s1.ok ≠ 0; omega)
    have hl0 := chSampleGlFuelGWithLog_log_eq_of_le hle k0
    have hl1 := chSampleGlFuelGWithLog_log_eq_of_le hle k1
    have hl2 := chSampleGlFuelGWithLog_log_eq_of_le hle k2
    unfold chSampleExtGWithLog
    simp only [logBind, logMap, (chSampleGlGWithLog_tracksV6 _).val_eq G, hs0eq, k0,
      Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hs1eq, k1]
    simp only [chSampleGlGWithLog, hl0, hl1, hl2]
  rw [he]
  exact ⟨x0.trans (x1.trans x2), ⟨w0, w1, w2, i2, o2, rfl, hc2⟩, hsub, heqLog⟩

/-- **`Transcript::ch_sample_ext(input, output)`** refines `chSampleExtGF G fuel` whenever
`(chSampleExtGF G fuel st).ok = 1`, and its log contains `(chSampleExtGWithLog G st).2` for every
`fuel : Nat`. -/
theorem ch_sample_ext_fuel_refinesG {G : ByteOracleFn} (fuel : Nat)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleExtGF G fuel st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧ RepExtSample h' (chSampleExtGF G fuel st) r ∧
      ∀ e ∈ (chSampleExtGWithLog G st).2, e ∈ log := by
  obtain ⟨ext, rep, hsub, -⟩ := ch_sample_ext_fuel_core fuel hs side ob
  exact ⟨ext, rep, hsub⟩

/-- **`Transcript::ch_sample_ext(input, output)`** refines `chSampleExtG G` (`fuel = 64`) when
`(chSampleExtG G st).ok = 1`, recording `(chSampleExtGWithLog G st).2`. -/
theorem ch_sample_ext_refinesG {G : ByteOracleFn}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleExtG G st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧ RepExtSample h' (chSampleExtG G st) r ∧
      ∀ e ∈ (chSampleExtGWithLog G st).2, e ∈ log :=
  ch_sample_ext_fuel_refinesG 64 hs side ob

/-- Exact trace equality for `Transcript::ch_sample_ext` at strict fuel `64`. -/
theorem ch_sample_ext_log_eq {G : ByteOracleFn}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (side : (chSampleExtG G st).ok = 1)
    (ob : ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log) :
    log = (chSampleExtGWithLog G st).2 :=
  (ch_sample_ext_fuel_core 64 hs side ob).2.2.2 le_rfl

/-- **`Transcript::ch_sample_ext` refines `chSampleExtGF G fuel`** under `SampleBoundG G fuel cs`,
and its log contains `(chSampleExtGWithLog G st).2` (for every `fuel : Nat`). -/
theorem ch_sample_ext_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (hsamp : SampleBoundG G fuel cs)
    (ob : ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log) :
    Heap.Extends h h' ∧ (chSampleExtGF G fuel st).ok = 1 ∧
      RepExtSample h' (chSampleExtGF G fuel st) r ∧
      ∀ e ∈ (chSampleExtGWithLog G st).2, e ∈ log := by
  obtain ⟨hok, ext, rep⟩ := hsamp (fun _ hc => hc) hs ob
  exact ⟨ext, hok, rep, (ch_sample_ext_fuel_core fuel hs hok ob).2.2.1⟩

/-- Exact trace equality for `Transcript::ch_sample_ext` under `SampleBoundG G fuel cs` when
`fuel ≤ 64`. -/
theorem ch_sample_ext_refinesGF_log_eq {G : ByteOracleFn} {fuel : Nat}
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (hsamp : SampleBoundG G fuel cs) (hle : fuel ≤ 64)
    (ob : ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs log) :
    log = (chSampleExtGWithLog G st).2 := by
  obtain ⟨hok, -, -⟩ := hsamp (fun _ hc => hc) hs ob
  exact (ch_sample_ext_fuel_core fuel hs hok ob).2.2.2 hle

/-- **Unconditional `SampleBoundG` instantiation**: `SampleBoundG G (cs.length + 1) cs`. -/
theorem sampleBoundG_of_length (G : ByteOracleFn) (cs : List (Call F)) :
    SampleBoundG G (cs.length + 1) cs := by
  intro st ip op r h h' cs' log' hsub hs ob
  obtain ⟨m0, cs0, lg0, c0, i0, o0, m1, cs1, lg1, c1, i1, o1, m2, cs2, lg2, c2, i2, o2,
    e0, e1, e2, hr, hh, hcalls, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obsG v6IsOracle_ch_sample_ext ob
  subst hcalls
  obtain ⟨x0, k0, ⟨hw0, i0', o0', he0, hc0⟩, -, -⟩ := ch_sample_field_of_lenG
    (fun c hc => hsub c (by simp [hc])) le_rfl hs e0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl, rfl⟩ := he0
  obtain ⟨x1, k1, ⟨hw1, i1', o1', he1, hc1⟩, -, -⟩ := ch_sample_field_of_lenG
    (fun c hc => hsub c (by simp [hc])) le_rfl hc0 e1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl⟩ := he1
  obtain ⟨x2, k2, ⟨hw2, i2', o2', he2, hc2⟩, -, -⟩ := ch_sample_field_of_lenG
    (fun c hc => hsub c (by simp [hc])) le_rfl hc1 e2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl⟩ := he2
  subst hr hh
  rw [chSampleExtGF_of_ok k0 k1 k2]
  exact ⟨rfl, x0.trans (x1.trans x2), hw0, hw1, hw2, i2, o2, rfl, hc2⟩

/-- **Strict fuel-64 `SampleBoundG` instantiation**. -/
theorem sampleBoundG_of_strict {G : ByteOracleFn} {cs : List (Call F)}
    (h64 : ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
      {cs' : List (Call F)} {log' : List V6Entry},
      (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
      ObsFnV6 W G "Transcript::ch_sample_ext" [ip, op] h r h' cs' log' →
      (chSampleExtG G st).ok = 1) :
    SampleBoundG G 64 cs := by
  intro st ip op r h h' cs' log' hsub hs ob
  have hok := h64 hsub hs ob
  obtain ⟨ext, rep, -⟩ := ch_sample_ext_refinesG hs hok ob
  rw [chSampleExtGF_64]
  exact ⟨hok, ext, rep⟩

/-- **Per-field `SampleBoundG` instantiation**: if every recorded `ch_sample_field` call in `cs`
accepts at fuel `fuel`, then `SampleBoundG G fuel cs` holds. -/
theorem sampleBoundG_of_fields {G : ByteOracleFn} {fuel : Nat} {cs : List (Call F)}
    (hgood : ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
      {cs' : List (Call F)} {log' : List V6Entry},
      (⟨"Transcript::ch_sample_field", [ip, op], h⟩ : Call F) ∈ cs →
      (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
      ObsFnV6 W G "Transcript::ch_sample_field" [ip, op] h r h' cs' log' →
      (chSampleGlGF G fuel st).ok = 1) :
    SampleBoundG G fuel cs := by
  intro st ip op r h h' cs' log' hsub hs ob
  obtain ⟨m0, cs0, lg0, c0, i0, o0, m1, cs1, lg1, c1, i1, o1, m2, cs2, lg2, c2, i2, o2,
    e0, e1, e2, hr, hh, hcalls, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obsG v6IsOracle_ch_sample_ext ob
  subst hcalls
  have k0 := hgood (hsub _ (by simp)) (fun c hc => hsub c (by simp [hc])) hs e0
  obtain ⟨x0, ⟨hw0, i0', o0', he0, hc0⟩, -⟩ := ch_sample_field_fuel_refinesG_eq fuel hs k0 e0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl, rfl⟩ := he0
  have k1 := hgood (hsub _ (by simp)) (fun c hc => hsub c (by simp [hc])) hc0 e1
  obtain ⟨x1, ⟨hw1, i1', o1', he1, hc1⟩, -⟩ := ch_sample_field_fuel_refinesG_eq fuel hc0 k1 e1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl⟩ := he1
  have k2 := hgood (hsub _ (by simp)) (fun c hc => hsub c (by simp [hc])) hc1 e2
  obtain ⟨x2, ⟨hw2, i2', o2', he2, hc2⟩, -⟩ := ch_sample_field_fuel_refinesG_eq fuel hc1 k2 e2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl⟩ := he2
  subst hr hh
  rw [chSampleExtGF_of_ok k0 k1 k2]
  exact ⟨rfl, x0.trans (x1.trans x2), hw0, hw1, hw2, i2, o2, rfl, hc2⟩

/-- **Claim-table `SampleBoundG` instantiation** at uniform fuel `N`. -/
theorem sampleBoundG_of_claimed {G : ByteOracleFn} {N : Nat} {names : String → Prop}
    {rom : ROM F} {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {cs : List (Call F)} (claims : CallsClaimed names rom claimed cs) :
    SampleBoundG G N cs :=
  sampleBoundG_of_fields fun hmem hsub hs ob =>
    (ch_sample_field_claimedG valid hname table
      (claims.mono fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact hmem; exact hsub c hc)
      hs ob).2.1

/-! ## Section 5: `Transcript::ch_sample_bits` -/

private theorem ch_sample_bits_core {G : ByteOracleFn} {st : ChallengerState} {n : Nat}
    {ip op r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (hn : Canon n)
    (ob : ObsFnV6 W G "Transcript::ch_sample_bits" [ip, op, natV n] h r h' cs log) :
    Heap.Extends h h' ∧ (∃ bp i' o', r = .tuple [bp, i', o'] ∧
      RepBitList h' (chSampleBitsG G st n).bits bp ∧
      ChRep h' (chSampleBitsG G st n).state i' o') ∧
      log = (chSampleBitsGWithLog G st n).2 := by
  obtain ⟨m0, cs0, g0, xb, i1, o1, vg, m1, cs1, g1, d0, l1, m2, cs2, g2, q0, m3, cs3, g3, d1, l2,
    m4, cs4, g4, q1, m5, cs5, g5, d2, l3, m6, cs6, g6, q2, m7, cs7, g7, d3, m8, cs8, g8, q3, m9,
    vt, m10, cs9, g9, e8, p0, b0, p1, b1, p2, b2, p3, b3, hm9, c3, c2, c1, c0, hr, et, hh, -,
    hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_bits».obsG v6IsOracle_ch_sample_bits ob
  obtain ⟨x0, ⟨hw, i', o', he, hc⟩, -, rfl⟩ := ch_sample8_refinesG hs e8
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨q0', q1', q2', q3', -⟩ := proj_u64V (chSample8G G st).word
  rw [q0'] at p0; rw [q1'] at p1; rw [q2'] at p2; rw [q3'] at p3
  cases p0; cases p1; cases p2; cases p3
  obtain ⟨w0, w1, w2, w3, -⟩ := hw
  obtain ⟨b0', rfl⟩ := dropPlain (by decide) b0
  obtain ⟨b1', rfl⟩ := dropPlain (by decide) b1
  obtain ⟨b2', rfl⟩ := dropPlain (by decide) b2
  obtain ⟨b3', rfl⟩ := dropPlain (by decide) b3
  obtain ⟨c3', rfl⟩ := dropPlain (by decide) c3
  obtain ⟨c2', rfl⟩ := dropPlain (by decide) c2
  obtain ⟨c1', rfl⟩ := dropPlain (by decide) c1
  obtain ⟨c0', rfl⟩ := dropPlain (by decide) c0
  obtain ⟨et', rfl⟩ := dropPlain (by decide) et
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w0 b0'.erase
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w1 b1'.erase
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w2 b2'.erase
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w3 b3'.erase
  subst hm9
  rw [fieldNode_eq] at c3'
  obtain ⟨y3, r3⟩ := cons8_refines (bs := .nil) (repList_nil_snoc _) c3'
  obtain ⟨y2, r2⟩ := cons8_refines r3 c2'
  obtain ⟨y1, r1⟩ := cons8_refines r2 c1'
  obtain ⟨y0, r0⟩ := cons8_refines r1 c0'
  obtain ⟨yt, rt⟩ := take_bits_refines n hn r0 et'
  subst hr hh
  have xtail := (Heap.Extends.snoc _ _).trans (y3.trans (y2.trans (y1.trans (y0.trans yt))))
  refine ⟨x0.trans xtail, ⟨_, _, _, rfl, rt, hc.mono xtail⟩, ?_⟩
  simpa [chSampleBitsGWithLog, logMap] using hlog

/-- **`Transcript::ch_sample_bits(input, output, n)`** refines `chSampleBitsG G`, recording
`(chSampleBitsGWithLog G st n).2`. -/
theorem ch_sample_bits_refinesG {G : ByteOracleFn} {st : ChallengerState} {n : Nat}
    {ip op r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (hn : Canon n)
    (ob : ObsFnV6 W G "Transcript::ch_sample_bits" [ip, op, natV n] h r h' cs log) :
    Heap.Extends h h' ∧ (∃ bp i' o', r = .tuple [bp, i', o'] ∧
      RepBitList h' (chSampleBitsG G st n).bits bp ∧
      ChRep h' (chSampleBitsG G st n).state i' o') ∧
      ∀ e ∈ (chSampleBitsGWithLog G st n).2, e ∈ log := by
  obtain ⟨ext, rep, hlog⟩ := ch_sample_bits_core hs hn ob
  exact ⟨ext, rep, fun _ he => hlog ▸ he⟩

/-- Exact trace equality for `Transcript::ch_sample_bits`. -/
theorem ch_sample_bits_log_eq {G : ByteOracleFn} {st : ChallengerState} {n : Nat}
    {ip op r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hs : ChRep h st ip op) (hn : Canon n)
    (ob : ObsFnV6 W G "Transcript::ch_sample_bits" [ip, op, natV n] h r h' cs log) :
    log = (chSampleBitsGWithLog G st n).2 :=
  (ch_sample_bits_core hs hn ob).2.2

/-! ## Section 6: `Transcript::shard_fiat_shamir` -/

private theorem shard_fiat_shamir_core {G : ByteOracleFn} {fuel : Nat} {input : ByteList}
    {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    {ip sp qp ap r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs)
    (hsrc : SampleBoundG G fuel cs ∨ (shardFiatShamirGF G fuel input shard s2 q accs).ok = 1)
    (ob : ObsFnV6 W G "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs log) :
    Heap.Extends h h' ∧ (shardFiatShamirGF G fuel input shard s2 q accs).ok = 1 ∧
      byteListLen (shardFiatShamirGF G fuel input shard s2 q accs).postZetaInput = 32 ∧
      (∃ av zv iv, r = .tuple [av, zv, iv] ∧
        RepExt h' (shardFiatShamirGF G fuel input shard s2 q accs).alpha av ∧
        RepExt h' (shardFiatShamirGF G fuel input shard s2 q accs).zeta zv ∧
        RepBytes h' (shardFiatShamirGF G fuel input shard s2 q accs).postZetaInput iv) ∧
      (∀ e ∈ (shardFiatShamirGWithLog G input shard s2 q accs).2, e ∈ log) ∧
      (fuel ≤ 64 → log = (shardFiatShamirGWithLog G input shard s2 q accs).2) := by
  obtain ⟨i1, m2, c1, lg1, sb, m1, c2, lg2, i2, m3, c3, lg3, i3, m5, c4, lg4, ab, m4, c5, lg5, mg,
    m6, c6, lg6, ma, a0, a1, a2, iA, oA, i4, m7, c7, lg7, m8, c8, lg8, mo, z0, z1, z2, zi, oz,
    f0, f1, f2, m9, c9, lg9, m10, c10, lg10, m11, c11, lg11, g0, g1, g2, m12, c12, lg12, m13, c13,
    lg13, m14, c14, lg14, egb, esb, esc, hmg, eac, ecc, hma, ex1, esq, hmo, ex2, hr, gv0, gv1, gv2,
    gz0, gz1, gz2, hh, hcalls, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::shard_fiat_shamir».obsG
      v6IsOracle_shard_fiat_shamir ob
  obtain ⟨egb', rfl⟩ := dropPlain (by decide) egb
  obtain ⟨esb', rfl⟩ := dropPlain (by decide) esb
  obtain ⟨esc', rfl⟩ := dropPlain (by decide) esc
  obtain ⟨eac', rfl⟩ := dropPlain (by decide) eac
  obtain ⟨ecc', rfl⟩ := dropConcatField ecc
  obtain ⟨esq', rfl⟩ := dropPlain (by decide) esq
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_refines egb'.erase
  have hc : Canon shard := by show _ < 18446744069414584321; omega
  rw [val_natCast_canon hc, u64BytesOfNat_u32 hshard] at esb'
  have hw : U64Ok (u64BytesOfU32 shard) := by simp only [U64Ok, u64BytesOfU32]; omega
  obtain ⟨x1, r1⟩ := snoc_b8_refines hw hi esb'
  obtain ⟨x2, r2⟩ := snoc_cap_refines (repDigestList_mono x1 hs2) r1 esc'
  subst hmg
  have x3 := Heap.Extends.snoc m3 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨x4, r4⟩ := accs_onto_refines accs
    (repExtList_mono ((x1.trans x2).trans x3) ha) (repBytes_nil_snoc m3) eac'
  obtain ⟨x5, r5⟩ := concat_refines ((r2.mono x3).mono x4) r4 ecc'
  subst hma
  have x6 := Heap.Extends.snoc m5 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  set inp3 := byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2) (accsOnto accs .nil)
  have ch1 : ChRep (m5 ++ [.construct «Lists::Node<Field>» "Nil" []]) ⟨inp3, .nil⟩ i3
      (.ptr (.enum «Lists::Node<Field>») m5.length) :=
    ⟨r5.mono x6, repBytes_nil_snoc m5, hlen⟩
  have ka : (chSampleExtGF G fuel ⟨inp3, .nil⟩).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hcm => by rw [hcalls]; simp [hcm]) ch1 ex1).1
    · exact (shardFsGF_ok hside).1
  obtain ⟨x7, ⟨w0, w1, w2, iA', oA', he1, hcA⟩, hsub1, heq1⟩ :=
    ch_sample_ext_fuel_core fuel ch1 ka ex1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he1
  set sa := chSampleExtGF G fuel ⟨inp3, .nil⟩
  obtain ⟨x8, r8⟩ := snoc_cap_refines
    (repDigestList_mono ((((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7) hq)
    hcA.1 esq'
  subst hmo
  have x9 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hl32 : byteListLen sa.state.input = 32 := chSampleExtGF_len rfl ka
  have ch2 : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨snocCap sa.state.input q, .nil⟩ i4 (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨r8.mono x9, repBytes_nil_snoc m7, ?_⟩
    have := len_snocCap_le sa.state.input q
    dsimp only; omega
  have kz : (chSampleExtGF G fuel ⟨snocCap sa.state.input q, .nil⟩).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hcm => by rw [hcalls]; simp [hcm]) ch2 ex2).1
    · exact (shardFsGF_ok hside).2
  obtain ⟨x10, ⟨v0, v1, v2, zi', oz', he2, hcZ⟩, hsub2, heq2⟩ :=
    ch_sample_ext_fuel_core fuel ch2 kz ex2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he2
  obtain ⟨rfl, hA, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals ka) w0 w1 w2 gv0 gv1 gv2
  obtain ⟨rfl, hZ, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals kz) v0 v1 v2 gz0 gz1 gz2
  subst hr hh
  have hlZ32 := chSampleExtGF_len rfl kz
  have hlogEq : log = lg6 ++ lg8 := by simpa only [List.nil_append, List.append_nil] using hlog
  have hlogSub : ∀ e ∈ (shardFiatShamirGWithLog G input shard s2 q accs).2, e ∈ log := by
    intro e hmem
    rw [hlogEq]
    unfold shardFiatShamirGWithLog at hmem
    simp only [show byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
      (accsOnto accs .nil) = inp3 from rfl, mem_logBind_snd,
      (chSampleExtGWithLog_tracksV6 _).val_eq G] at hmem
    rcases hmem with hmem | hmem
    · exact List.mem_append_left _ (hsub1 e hmem)
    · apply List.mem_append_right
      rcases eqa : (chSampleExtG G ⟨inp3, .nil⟩).ok with _ | _
      · simp [eqa] at hmem
      · simp only [eqa, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, mem_logMap_snd] at hmem
        have hsaeq : chSampleExtG G ⟨inp3, .nil⟩ = sa :=
          chSampleExtGF_eq_of_ok (by rw [chSampleExtGF_64, eqa]; exact Nat.succ_ne_zero _)
            (by change sa.ok ≠ 0; omega)
        rw [hsaeq] at hmem
        exact hsub2 e hmem
  have hlogExact : fuel ≤ 64 → log = (shardFiatShamirGWithLog G input shard s2 q accs).2 := by
    intro hle
    have hsaeq : chSampleExtG G ⟨inp3, .nil⟩ = sa :=
      chSampleExtGF_64 G ▸ chSampleExtGF_mono hle (by change sa.ok ≠ 0; omega)
    rw [hlogEq, heq1 hle, heq2 hle]
    unfold shardFiatShamirGWithLog
    simp only [show byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
      (accsOnto accs .nil) = inp3 from rfl, logBind, logMap,
      (chSampleExtGWithLog_tracksV6 _).val_eq G, hsaeq, ka, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
  have hfs : shardFiatShamirGF G fuel input shard s2 q accs =
      { ok := 1
        alpha := sa.val
        zeta := (chSampleExtGF G fuel ⟨snocCap sa.state.input q, .nil⟩).val
        postZetaInput := (chSampleExtGF G fuel ⟨snocCap sa.state.input q, .nil⟩).state.input } := by
    unfold shardFiatShamirGF
    simp only [show byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
      (accsOnto accs .nil) = inp3 from rfl, show chSampleExtGF G fuel ⟨inp3, .nil⟩ = sa from rfl,
      ka, kz, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
  rw [hfs]
  have xall := (((((((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7).trans
    x8).trans x9).trans x10)
  exact ⟨xall, rfl, hlZ32, ⟨_, _, _, rfl, ⟨hA.1, hA.2⟩, hZ, hcZ.1⟩, hlogSub, hlogExact⟩

/-- **`Transcript::shard_fiat_shamir`** refines `shardFiatShamirG G` (`fuel = 64`) when
`(shardFiatShamirG G input shard s2 q accs).ok = 1`. -/
theorem shard_fiat_shamir_refinesG {G : ByteOracleFn} {input : ByteList} {shard : Nat}
    {s2 q : DigestBytesList} {accs : ExtGlList} {ip sp qp ap r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs)
    (side : (shardFiatShamirG G input shard s2 q accs).ok = 1)
    (ob : ObsFnV6 W G "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs log) :
    Heap.Extends h h' ∧ (∃ av zv iv, r = .tuple [av, zv, iv] ∧
      RepExt h' (shardFiatShamirG G input shard s2 q accs).alpha av ∧
      RepExt h' (shardFiatShamirG G input shard s2 q accs).zeta zv ∧
      RepBytes h' (shardFiatShamirG G input shard s2 q accs).postZetaInput iv) ∧
      ∀ e ∈ (shardFiatShamirGWithLog G input shard s2 q accs).2, e ∈ log := by
  have side' : (shardFiatShamirGF G 64 input shard s2 q accs).ok = 1 := by
    rwa [shardFiatShamirGF_64]
  obtain ⟨ext, -, -, rep, hsub, -⟩ :=
    shard_fiat_shamir_core (fuel := 64) hi hshard hs2 hq ha hlen (.inr side') ob
  rw [shardFiatShamirGF_64] at rep
  exact ⟨ext, rep, hsub⟩

/-- Exact trace equality for `Transcript::shard_fiat_shamir` at strict fuel `64`. -/
theorem shard_fiat_shamir_log_eq {G : ByteOracleFn} {input : ByteList} {shard : Nat}
    {s2 q : DigestBytesList} {accs : ExtGlList} {ip sp qp ap r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs)
    (side : (shardFiatShamirG G input shard s2 q accs).ok = 1)
    (ob : ObsFnV6 W G "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs log) :
    log = (shardFiatShamirGWithLog G input shard s2 q accs).2 :=
  (shard_fiat_shamir_core (fuel := 64) hi hshard hs2 hq ha hlen
    (.inr (by rwa [shardFiatShamirGF_64])) ob).2.2.2.2.2 le_rfl

/-- **`Transcript::shard_fiat_shamir`** refines `shardFiatShamirGF G fuel` under
`SampleBoundG G fuel cs`, with `byteListLen postZetaInput = 32` and log inclusion of
`(shardFiatShamirGWithLog G ...).2` for every `fuel : Nat`. -/
theorem shard_fiat_shamir_refinesGF {G : ByteOracleFn} {fuel : Nat} {input : ByteList}
    {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    {ip sp qp ap r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs) (hsamp : SampleBoundG G fuel cs)
    (ob : ObsFnV6 W G "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs log) :
    Heap.Extends h h' ∧ (shardFiatShamirGF G fuel input shard s2 q accs).ok = 1 ∧
      byteListLen (shardFiatShamirGF G fuel input shard s2 q accs).postZetaInput = 32 ∧
      (∃ av zv iv, r = .tuple [av, zv, iv] ∧
        RepExt h' (shardFiatShamirGF G fuel input shard s2 q accs).alpha av ∧
        RepExt h' (shardFiatShamirGF G fuel input shard s2 q accs).zeta zv ∧
        RepBytes h' (shardFiatShamirGF G fuel input shard s2 q accs).postZetaInput iv) ∧
      ∀ e ∈ (shardFiatShamirGWithLog G input shard s2 q accs).2, e ∈ log := by
  obtain ⟨ext, hok, h32, rep, hsub, -⟩ :=
    shard_fiat_shamir_core hi hshard hs2 hq ha hlen (.inl hsamp) ob
  exact ⟨ext, hok, h32, rep, hsub⟩

/-- Exact trace equality for `Transcript::shard_fiat_shamir` under `SampleBoundG G fuel cs` when
`fuel ≤ 64`. -/
theorem shard_fiat_shamir_refinesGF_log_eq {G : ByteOracleFn} {fuel : Nat} {input : ByteList}
    {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    {ip sp qp ap r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs) (hsamp : SampleBoundG G fuel cs) (hle : fuel ≤ 64)
    (ob : ObsFnV6 W G "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs log) :
    log = (shardFiatShamirGWithLog G input shard s2 q accs).2 :=
  (shard_fiat_shamir_core hi hshard hs2 hq ha hlen (.inl hsamp) ob).2.2.2.2.2 hle

/-! ## Section 7: `Transcript::batch_fiat_shamir` -/

private theorem batch_fiat_shamir_core {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
    {tv cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms)
    (hsrc : SampleBoundG G fuel cs ∨ (batchFiatShamirGF G fuel tl prep hs ms).ok = 1)
    (ob : ObsFnV6 W G "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs log) :
    Heap.Extends h h' ∧ (batchFiatShamirGF G fuel tl prep hs ms).ok = 1 ∧
      byteListLen (batchFiatShamirGF G fuel tl prep hs ms).input = 56 ∧
      (∃ lv fv iv, r = .tuple [lv, fv, iv] ∧
        RepExt h' (batchFiatShamirGF G fuel tl prep hs ms).lch lv ∧
        RepExt h' (batchFiatShamirGF G fuel tl prep hs ms).fch fv ∧
        RepBytes h' (batchFiatShamirGF G fuel tl prep hs ms).input iv) ∧
      (∀ e ∈ (batchFiatShamirGWithLog G tl prep hs ms).2, e ∈ log) ∧
      (fuel ≤ 64 → log = (batchFiatShamirGWithLog G tl prep hs ms).2) := by
  obtain ⟨i0, m1, c1, lc1, m0, i1, m2, c2, lc2, i2, m4, c4, lc4, ln, m3, c3, lc3, i3, m5, c5, lc5,
    i4, m6, c6, lc6, i5, m7, c7, lc7, m9, c9, lc9, m8, l0, l1, l2, iL, oL, i6, m14, c14, lc14,
    bL0, m13, c13, lc13, bL1, m12, c12, lc12, bL2, m11, c11, lc11, m10, m16, c16, lc16, m15,
    f0, f1, f2, iF, oF, i7, m21, c21, lc21, bF0, m20, c20, lc20, bF1, m19, c19, lc19, bF2, m18,
    c18, lc18, m17, g0v, g1v, g2v, n1, d1, ld1, n2, d2, ld2, n3, d3, ld3, g3v, g4v, g5v, n4, d4,
    ld4, n5, d5, ld5, n6, d6, ld6,
    hm0, emo, eho, elh, eco, eca, eli, est, hm1, ex1, hm2, eb2, eb1, eb0, ec1, hm3, ex2, hm4, ef2,
    ef1, ef0, ec2, hr, gl0, gl1, gl2, gf0, gf1, gf2, hh, hcalls, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::batch_fiat_shamir».obsG
      v6IsOracle_batch_fiat_shamir ob
  obtain ⟨emo', rfl⟩ := dropPlain (by decide) emo
  obtain ⟨eho', rfl⟩ := dropPlain (by decide) eho
  obtain ⟨elh', rfl⟩ := dropLenHeader elh
  obtain ⟨eco', rfl⟩ := dropPlain (by decide) eco
  obtain ⟨eca', rfl⟩ := dropPlain (by decide) eca
  obtain ⟨eli', rfl⟩ := dropPlain (by decide) eli
  obtain ⟨est', rfl⟩ := dropPlain (by decide) est
  obtain ⟨ec1', rfl⟩ := dropConcatField ec1
  obtain ⟨ec2', rfl⟩ := dropConcatField ec2
  subst hm0
  have y0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y1, R0⟩ := messages_onto_refines (repMessages_mono y0 hM) hMok (repBytes_nil_snoc h) emo'
  obtain ⟨y2, R1⟩ := headers_onto_refines hs (repHeaders_mono (y0.trans y1) hH) hHok R0 eho'
  rw [len_header] at elh'
  obtain ⟨rfl, rfl⟩ := length_refines (headersL hs) (repHeaders_mono ((y0.trans y1).trans y2) hH)
    elh'
  obtain ⟨y3, R2⟩ := count_onto_refines hHn R1 eco'
  obtain ⟨y4, R3⟩ := cap_onto_refines
    (repDigestList_mono (((y0.trans y1).trans y2).trans y3) hcap) R2 eca'
  obtain ⟨y5, R4⟩ := limbs_onto_refines tl
    (repU64List_mono ((((y0.trans y1).trans y2).trans y3).trans y4) htl) R3 eli'
  obtain ⟨y6, R5⟩ := seed_tag_onto_refines R4 est'
  subst hm1
  have y7 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have ch1 : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨batchPreamble tl prep hs ms, .nil⟩ i5 (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨?_, repBytes_nil_snoc m7, hlen⟩
    have e : batchPreamble tl prep hs ms = v6SeedTagOnto (u64ListOnto tl (capOnto prep
        (countOnto (headersL hs).length (headersOnto hs (messagesOnto ms .nil))))) := by
      rw [batchPreamble, toL_length_headers]
    rw [e]
    exact R5.mono y7
  have ksl : (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hc => by rw [hcalls]; simp [hc]) ch1 ex1).1
    · exact (batchFsGF_ok hside).1
  obtain ⟨y8, ⟨w0, w1, w2, iL', oL', he1, hcL⟩, hsub1, heq1⟩ :=
    ch_sample_ext_fuel_core fuel ch1 ksl ex1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he1
  set sl := chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩
  subst hm2
  obtain ⟨y9, RB, rfl, rfl, rfl⟩ := raw_ontoG w0 w1 w2 eb2 eb1 eb0
  have y9' := Heap.Extends.snoc m9 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y10, R6⟩ := concat_refines ((hcL.1.mono y9').mono y9) RB ec1'
  subst hm3
  have y11 := Heap.Extends.snoc m14 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hl32 := chSampleExtGF_len rfl ksl
  have ch2 : ChRep (m14 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩ i6
      (.ptr (.enum «Lists::Node<Field>») m14.length) := by
    refine ⟨R6.mono y11, repBytes_nil_snoc m14, ?_⟩
    dsimp only
    rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hl32]
    norm_num
  have ksf : (chSampleExtGF G fuel ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hc => by rw [hcalls]; simp [hc]) ch2 ex2).1
    · exact (batchFsGF_ok hside).2
  obtain ⟨y12, ⟨v0, v1, v2, iF', oF', he2, hcF⟩, hsub2, heq2⟩ :=
    ch_sample_ext_fuel_core fuel ch2 ksf ex2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he2
  subst hm4
  obtain ⟨y13, RF, rfl, rfl, rfl⟩ := raw_ontoG v0 v1 v2 ef2 ef1 ef0
  have y13' := Heap.Extends.snoc m16 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y14, R7⟩ := concat_refines ((hcF.1.mono y13').mono y13) RF ec2'
  obtain ⟨rfl, hL, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals ksl) w0 w1 w2 gl0 gl1 gl2
  obtain ⟨rfl, hF, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals ksf) v0 v1 v2 gf0 gf1 gf2
  subst hr hh
  have hl32' := chSampleExtGF_len rfl ksf
  have hlogEq : log = lc9 ++ lc16 := by simpa only [List.nil_append, List.append_nil] using hlog
  have hlogSub : ∀ e ∈ (batchFiatShamirGWithLog G tl prep hs ms).2, e ∈ log := by
    intro e hmem
    rw [hlogEq]
    unfold batchFiatShamirGWithLog at hmem
    simp only [show v6SeedTagOnto (u64ListOnto tl (capOnto prep (countOnto (shardHeaderListLen hs)
      (headersOnto hs (messagesOnto ms .nil))))) = batchPreamble tl prep hs ms from rfl,
      mem_logBind_snd, (chSampleExtGWithLog_tracksV6 _).val_eq G] at hmem
    rcases hmem with hmem | hmem
    · exact List.mem_append_left _ (hsub1 e hmem)
    · apply List.mem_append_right
      rcases eql : (chSampleExtG G ⟨batchPreamble tl prep hs ms, .nil⟩).ok with _ | _
      · simp [eql] at hmem
      · simp only [eql, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, mem_logMap_snd] at hmem
        have hsleq : chSampleExtG G ⟨batchPreamble tl prep hs ms, .nil⟩ = sl :=
          chSampleExtGF_eq_of_ok (by rw [chSampleExtGF_64, eql]; exact Nat.succ_ne_zero _)
            (by change sl.ok ≠ 0; omega)
        rw [hsleq] at hmem
        exact hsub2 e hmem
  have hlogExact : fuel ≤ 64 → log = (batchFiatShamirGWithLog G tl prep hs ms).2 := by
    intro hle
    have hsleq : chSampleExtG G ⟨batchPreamble tl prep hs ms, .nil⟩ = sl :=
      chSampleExtGF_64 G ▸ chSampleExtGF_mono hle (by change sl.ok ≠ 0; omega)
    rw [hlogEq, heq1 hle, heq2 hle]
    unfold batchFiatShamirGWithLog
    simp only [show v6SeedTagOnto (u64ListOnto tl (capOnto prep (countOnto (shardHeaderListLen hs)
      (headersOnto hs (messagesOnto ms .nil))))) = batchPreamble tl prep hs ms from rfl,
      logBind, logMap, (chSampleExtGWithLog_tracksV6 _).val_eq G, hsleq, ksl, Nat.one_ne_zero,
      beq_iff_eq, ↓reduceIte]
  have hfs : batchFiatShamirGF G fuel tl prep hs ms =
      { ok := 1
        lch := sl.val
        fch := (chSampleExtGF G fuel ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩).val
        input := byteListAppend
          (chSampleExtGF G fuel ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩).state.input
          (rawBytes (chSampleExtGF G fuel ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩)) } := by
    unfold batchFiatShamirGF
    simp only [batchPreamble, rawBytes, sl] at ksl ksf ⊢
    simp [ksl, ksf]
  rw [hfs]
  have xall := y0.trans (y1.trans (y2.trans (y3.trans (y4.trans (y5.trans (y6.trans (y7.trans
    (y8.trans (y9'.trans (y9.trans (y10.trans (y11.trans (y12.trans (y13'.trans
    (y13.trans y14)))))))))))))))
  refine ⟨xall, rfl, ?_, ⟨_, _, _, rfl, ⟨hL.1, hL.2⟩, ⟨hF.1, hF.2⟩, R7⟩, hlogSub, hlogExact⟩
  dsimp only
  rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hl32']

/-- **`Transcript::batch_fiat_shamir`** refines `batchFiatShamirG G` (`fuel = 64`) when
`(batchFiatShamirG G tl prep hs ms).ok = 1`. -/
theorem batch_fiat_shamir_refinesG {G : ByteOracleFn} {tl : U64List} {prep : DigestBytesList}
    {hs : ShardHeaderList} {ms : BatchMessageList} {tv cv hv mv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms)
    (side : (batchFiatShamirG G tl prep hs ms).ok = 1)
    (ob : ObsFnV6 W G "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs log) :
    Heap.Extends h h' ∧ (∃ lv fv iv, r = .tuple [lv, fv, iv] ∧
      RepExt h' (batchFiatShamirG G tl prep hs ms).lch lv ∧
      RepExt h' (batchFiatShamirG G tl prep hs ms).fch fv ∧
      RepBytes h' (batchFiatShamirG G tl prep hs ms).input iv) ∧
      ∀ e ∈ (batchFiatShamirGWithLog G tl prep hs ms).2, e ∈ log := by
  have side' : (batchFiatShamirGF G 64 tl prep hs ms).ok = 1 := by rwa [batchFiatShamirGF_64]
  obtain ⟨ext, -, -, rep, hsub, -⟩ :=
    batch_fiat_shamir_core (fuel := 64) htl hcap hH hM hHok hHn hMok hlen (.inr side') ob
  rw [batchFiatShamirGF_64] at rep
  exact ⟨ext, rep, hsub⟩

/-- Exact trace equality for `Transcript::batch_fiat_shamir` at strict fuel `64`. -/
theorem batch_fiat_shamir_log_eq {G : ByteOracleFn} {tl : U64List} {prep : DigestBytesList}
    {hs : ShardHeaderList} {ms : BatchMessageList} {tv cv hv mv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms)
    (side : (batchFiatShamirG G tl prep hs ms).ok = 1)
    (ob : ObsFnV6 W G "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs log) :
    log = (batchFiatShamirGWithLog G tl prep hs ms).2 :=
  (batch_fiat_shamir_core (fuel := 64) htl hcap hH hM hHok hHn hMok hlen
    (.inr (by rwa [batchFiatShamirGF_64])) ob).2.2.2.2.2 le_rfl

/-- **`Transcript::batch_fiat_shamir`** refines `batchFiatShamirGF G fuel` under
`SampleBoundG G fuel cs`, with `byteListLen input = 56` and log inclusion of
`(batchFiatShamirGWithLog G ...).2` for every `fuel : Nat`. -/
theorem batch_fiat_shamir_refinesGF {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
    {tv cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms) (hsamp : SampleBoundG G fuel cs)
    (ob : ObsFnV6 W G "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs log) :
    Heap.Extends h h' ∧ (batchFiatShamirGF G fuel tl prep hs ms).ok = 1 ∧
      byteListLen (batchFiatShamirGF G fuel tl prep hs ms).input = 56 ∧
      (∃ lv fv iv, r = .tuple [lv, fv, iv] ∧
        RepExt h' (batchFiatShamirGF G fuel tl prep hs ms).lch lv ∧
        RepExt h' (batchFiatShamirGF G fuel tl prep hs ms).fch fv ∧
        RepBytes h' (batchFiatShamirGF G fuel tl prep hs ms).input iv) ∧
      ∀ e ∈ (batchFiatShamirGWithLog G tl prep hs ms).2, e ∈ log := by
  obtain ⟨ext, hok, h56, rep, hsub, -⟩ :=
    batch_fiat_shamir_core htl hcap hH hM hHok hHn hMok hlen (.inl hsamp) ob
  exact ⟨ext, hok, h56, rep, hsub⟩

/-- Exact trace equality for `Transcript::batch_fiat_shamir` under `SampleBoundG G fuel cs` when
`fuel ≤ 64`. -/
theorem batch_fiat_shamir_refinesGF_log_eq {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList}
    {tv cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms) (hsamp : SampleBoundG G fuel cs) (hle : fuel ≤ 64)
    (ob : ObsFnV6 W G "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs log) :
    log = (batchFiatShamirGWithLog G tl prep hs ms).2 :=
  (batch_fiat_shamir_core htl hcap hH hM hHok hHn hMok hlen (.inl hsamp) ob).2.2.2.2.2 hle

/-! ## Section 8: `Transcript::pinned_fiat_shamir` -/

private theorem pinnedLog_sub_and_eq {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {lgZ lgL lgF : List V6Entry}
    (ksz : (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).ok = 1)
    (ksl : (chSampleExtGF G fuel
      (match roundOnto pinned .nil with
        | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
        | .cons _ _ =>
          { input := byteListAppend
              (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
              (roundOnto pinned .nil)
            output := .nil })).ok = 1)
    (hsubZ : ∀ e ∈ (chSampleExtGWithLog G ⟨batchPreamble tl prep hs ms, .nil⟩).2, e ∈ lgZ)
    (hsubL : ∀ e ∈ (chSampleExtGWithLog G
      (match roundOnto pinned .nil with
        | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
        | .cons _ _ =>
          { input := byteListAppend
              (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
              (roundOnto pinned .nil)
            output := .nil })).2, e ∈ lgL)
    (hsubF : ∀ e ∈ (chSampleExtGWithLog G
      { input := byteListAppend
          (chSampleExtGF G fuel
            (match roundOnto pinned .nil with
              | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
              | .cons _ _ =>
                { input := byteListAppend
                    (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
                    (roundOnto pinned .nil)
                  output := .nil })).state.input
          (rawBytes (chSampleExtGF G fuel
            (match roundOnto pinned .nil with
              | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
              | .cons _ _ =>
                { input := byteListAppend
                    (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
                    (roundOnto pinned .nil)
                  output := .nil })))
        output := .nil }).2, e ∈ lgF)
    (heqZ : fuel ≤ 64 → lgZ = (chSampleExtGWithLog G ⟨batchPreamble tl prep hs ms, .nil⟩).2)
    (heqL : fuel ≤ 64 → lgL = (chSampleExtGWithLog G
      (match roundOnto pinned .nil with
        | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
        | .cons _ _ =>
          { input := byteListAppend
              (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
              (roundOnto pinned .nil)
            output := .nil })).2)
    (heqF : fuel ≤ 64 → lgF = (chSampleExtGWithLog G
      { input := byteListAppend
          (chSampleExtGF G fuel
            (match roundOnto pinned .nil with
              | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
              | .cons _ _ =>
                { input := byteListAppend
                    (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
                    (roundOnto pinned .nil)
                  output := .nil })).state.input
          (rawBytes (chSampleExtGF G fuel
            (match roundOnto pinned .nil with
              | .nil => (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state
              | .cons _ _ =>
                { input := byteListAppend
                    (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
                    (roundOnto pinned .nil)
                  output := .nil })))
        output := .nil }).2) :
    (∀ e ∈ (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2, e ∈ lgZ ++ (lgL ++ lgF)) ∧
      (fuel ≤ 64 → lgZ ++ (lgL ++ lgF) =
        (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2) := by
  set sz := chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩
  set st : ChallengerState := match roundOnto pinned .nil with
    | .nil => sz.state
    | .cons _ _ => { input := byteListAppend sz.state.input (roundOnto pinned .nil), output := .nil }
  set sl := chSampleExtGF G fuel st
  let bad : BatchChOut := ⟨0, extZero, extZero, extZero, .nil⟩
  have finishSub : ∀ (st' : ChallengerState), st' = st →
      ∀ e ∈ (logBind (chSampleExtGWithLog G st') fun sL =>
        if sL.ok = 0 then logPure bad
        else
          logMap (fun sf =>
            if sf.ok = 0 then bad
            else ⟨1, sz.val, sL.val, sf.val, byteListAppend sf.state.input (rawBytes sf)⟩)
            (chSampleExtGWithLog G ⟨byteListAppend sL.state.input (rawBytes sL), .nil⟩)).2,
      e ∈ lgL ++ lgF := by
    rintro _ rfl e hmem
    simp only [mem_logBind_snd, (chSampleExtGWithLog_tracksV6 _).val_eq G] at hmem
    rcases hmem with hmem | hmem
    · exact List.mem_append_left _ (hsubL e hmem)
    · apply List.mem_append_right
      rcases eql : (chSampleExtG G st).ok with _ | _
      · simp [eql] at hmem
      · simp only [eql, Nat.succ_ne_zero, ↓reduceIte, mem_logMap_snd] at hmem
        have hsleq : chSampleExtG G st = sl :=
          chSampleExtGF_eq_of_ok (by rw [chSampleExtGF_64, eql]; exact Nat.succ_ne_zero _)
            (by change sl.ok ≠ 0; omega)
        rw [hsleq] at hmem
        exact hsubF e hmem
  constructor
  · intro e hmem
    unfold pinnedFiatShamirGWithLog at hmem
    simp only [show v6SeedTagOnto (u64ListOnto tl (capOnto prep (countOnto (shardHeaderListLen hs)
      (headersOnto hs (messagesOnto ms .nil))))) = batchPreamble tl prep hs ms from rfl,
      mem_logBind_snd, (chSampleExtGWithLog_tracksV6 _).val_eq G] at hmem
    rcases hmem with hmem | hmem
    · exact List.mem_append_left _ (hsubZ e hmem)
    · apply List.mem_append_right
      rcases eqz : (chSampleExtG G ⟨batchPreamble tl prep hs ms, .nil⟩).ok with _ | _
      · simp [eqz] at hmem
      · simp only [eqz, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte] at hmem
        have hszeq : chSampleExtG G ⟨batchPreamble tl prep hs ms, .nil⟩ = sz :=
          chSampleExtGF_eq_of_ok (by rw [chSampleExtGF_64, eqz]; exact Nat.succ_ne_zero _)
            (by change sz.ok ≠ 0; omega)
        rw [hszeq] at hmem
        exact finishSub _ (by cases hp : roundOnto pinned .nil <;> simp [st, hp]) e hmem
  · intro hle
    have hszeq : chSampleExtG G ⟨batchPreamble tl prep hs ms, .nil⟩ = sz :=
      chSampleExtGF_64 G ▸ chSampleExtGF_mono hle (by change sz.ok ≠ 0; omega)
    have hsleq : chSampleExtG G st = sl :=
      chSampleExtGF_64 G ▸ chSampleExtGF_mono hle (by change sl.ok ≠ 0; omega)
    rw [heqZ hle, heqL hle, heqF hle]
    unfold pinnedFiatShamirGWithLog
    simp only [show v6SeedTagOnto (u64ListOnto tl (capOnto prep (countOnto (shardHeaderListLen hs)
      (headersOnto hs (messagesOnto ms .nil))))) = batchPreamble tl prep hs ms from rfl,
      logBind, (chSampleExtGWithLog_tracksV6 _).val_eq G, hszeq, ksz, Nat.one_ne_zero,
      beq_iff_eq, ↓reduceIte]
    have hfin : ∀ (st' : ChallengerState), st' = st →
        (chSampleExtGWithLog G st).2 ++
          (chSampleExtGWithLog G ⟨byteListAppend sl.state.input (rawBytes sl), .nil⟩).2 =
        (chSampleExtGWithLog G st').2 ++
          (if (chSampleExtG G st').ok = 0 then logPure bad
           else logMap (fun sf =>
             if sf.ok = 0 then bad
             else ⟨1, sz.val, (chSampleExtG G st').val, sf.val,
               byteListAppend sf.state.input (rawBytes sf)⟩)
             (chSampleExtGWithLog G ⟨byteListAppend (chSampleExtG G st').state.input
               (rawBytes (chSampleExtG G st')), .nil⟩)).2 := by
      rintro _ rfl
      rw [hsleq]
      simp only [ksl, Nat.one_ne_zero, ↓reduceIte, logMap]
    exact congrArg _ (hfin _ (by cases hp : roundOnto pinned .nil <;> simp [st, hp]))

private theorem pinned_fiat_shamir_core {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hP : RepRound h pinned pv)
    (hHok : ∀ hd ∈ headersL hs, HeaderOk hd) (hHn : (headersL hs).length < 2 ^ 32)
    (hMok : MessagesOk ms) (hlen : BatchInputOk tl prep hs ms) (hplen : PinsInputOk pinned)
    (hb : FieldArgsBounded cs callBound)
    (hsrc : SampleBoundG G fuel cs ∨ (pinnedFiatShamirGF G fuel tl prep hs ms pinned).ok = 1)
    (ob : ObsFnV6 W G "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs log) :
    Heap.Extends h h' ∧ (pinnedFiatShamirGF G fuel tl prep hs ms pinned).ok = 1 ∧
      byteListLen (pinnedFiatShamirGF G fuel tl prep hs ms pinned).input = 56 ∧
      (∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).z0 zv ∧
        RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).lch lv ∧
        RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).fch fv ∧
        RepBytes h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).input iv) ∧
      (∀ e ∈ (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2, e ∈ log) ∧
      (fuel ≤ 64 → log = (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2) := by
  obtain ⟨i0, m1, c1, lc1, m0, i1, m2, c2, lc2, i2, m4, c4, lc4, ln, m3, c3, lc3, i3, m5, c5, lc5,
    i4, m6, c6, lc6, i5, m7, c7, lc7, m9, c9, lc9, m8, z0v, z1v, z2v, iZ, oZ, vpins, m10, c10,
    lc10, m10n, m11, c11, lc11, iSt, oSt, m12, c12, lc12, l0, l1, l2, iL, oL, i6, m17, c17, lc17,
    bL0, m16, c16, lc16, bL1, m15, c15, lc15, bL2, m14, c14, lc14, m13, m19, c19, lc19, m18,
    f0, f1, f2, iF, oF, i7, m24, c24, lc24, bF0, m23, c23, lc23, bF1, m22, c22, lc22, bF2, m21,
    c21, lc21, m20, gz0v, gz1v, gz2v, nz1, dz1, ldz1, nz2, dz2, ldz2, nz3, dz3, ldz3,
    gl0v, gl1v, gl2v, nl1, dl1, ldl1, nl2, dl2, ldl2, nl3, dl3, ldl3,
    gf0v, gf1v, gf2v, nf1, df1, ldf1, nf2, df2, ldf2, nf3, df3, ldf3,
    hm0, emo, eho, elh, eco, eca, eli, est, hm8, exZ, hm10n, epins, seg, exL, hm13, eb2, eb1, eb0,
    ec1, hm18, exF, hm20, ef2, ef1, ef0, ec2, hr, gz0, gz1, gz2, gl0, gl1, gl2, gf0, gf1, gf2, hh,
    hcalls, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::pinned_fiat_shamir».obsG
      v6IsOracle_pinned_fiat_shamir ob
  obtain ⟨emo', rfl⟩ := dropPlain (by decide) emo
  obtain ⟨eho', rfl⟩ := dropPlain (by decide) eho
  obtain ⟨elh', rfl⟩ := dropLenHeader elh
  obtain ⟨eco', rfl⟩ := dropPlain (by decide) eco
  obtain ⟨eca', rfl⟩ := dropPlain (by decide) eca
  obtain ⟨eli', rfl⟩ := dropPlain (by decide) eli
  obtain ⟨est', rfl⟩ := dropPlain (by decide) est
  obtain ⟨epins', rfl⟩ := dropPlain (by decide) epins
  obtain ⟨ec1', rfl⟩ := dropConcatField ec1
  obtain ⟨ec2', rfl⟩ := dropConcatField ec2
  subst hm0
  have y0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y1, R0⟩ := messages_onto_refines (repMessages_mono y0 hM) hMok (repBytes_nil_snoc h) emo'
  obtain ⟨y2, R1⟩ := headers_onto_refines hs (repHeaders_mono (y0.trans y1) hH) hHok R0 eho'
  rw [len_header] at elh'
  obtain ⟨rfl, rfl⟩ := length_refines (headersL hs) (repHeaders_mono ((y0.trans y1).trans y2) hH)
    elh'
  obtain ⟨y3, R2⟩ := count_onto_refines hHn R1 eco'
  obtain ⟨y4, R3⟩ := cap_onto_refines
    (repDigestList_mono (((y0.trans y1).trans y2).trans y3) hcap) R2 eca'
  obtain ⟨y5, R4⟩ := limbs_onto_refines tl
    (repU64List_mono ((((y0.trans y1).trans y2).trans y3).trans y4) htl) R3 eli'
  obtain ⟨y6, R5⟩ := seed_tag_onto_refines R4 est'
  subst hm8
  have y7 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have chZ : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨batchPreamble tl prep hs ms, .nil⟩ i5 (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨?_, repBytes_nil_snoc m7, hlen⟩
    have e : batchPreamble tl prep hs ms = v6SeedTagOnto (u64ListOnto tl (capOnto prep
        (countOnto (headersL hs).length (headersOnto hs (messagesOnto ms .nil))))) := by
      rw [batchPreamble, toL_length_headers]
    rw [e]
    exact R5.mono y7
  have ksz : (chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hc => by rw [hcalls]; simp [hc]) chZ exZ).1
    · exact (pinnedFsGF_ok hside).1
  obtain ⟨y8, ⟨uz0, uz1, uz2, iZ', oZ', heZ, hcZ⟩, hsubZ, heqZ⟩ :=
    ch_sample_ext_fuel_core fuel chZ ksz exZ
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heZ
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heZ
  have xTo9 : Heap.Extends h m9 :=
    y0.trans (y1.trans (y2.trans (y3.trans (y4.trans (y5.trans (y6.trans (y7.trans y8)))))))
  subst hm10n
  have y9n := Heap.Extends.snoc m9 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y10, Rpins⟩ := pins_onto_refines roundOntoLeaf_closed
    (repRound_mono (xTo9.trans y9n) hP) (repBytes_nil_snoc m9) epins'
    (hb.mono fun c hc => by rw [hcalls]; simp [hc])
  have hlZ32 := chSampleExtGF_len rfl ksz
  set sz := chSampleExtGF G fuel ⟨batchPreamble tl prep hs ms, .nil⟩
  set st : ChallengerState := match roundOnto pinned .nil with
    | .nil => sz.state
    | .cons _ _ => { input := byteListAppend sz.state.input (roundOnto pinned .nil), output := .nil }
  have hst : Heap.Extends m10 m11 ∧ ChRep m11 st iSt oSt ∧
      (st.output = .nil ∨ byteListLen st.input = 32) ∧ lc11 = [] := by
    cases seg with
    | Nil ld hres hm11 _ hlg =>
      have hnil := repBytes_nil_of_load Rpins ld
      subst hm11 hlg
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have hstEq : st = sz.state := by simp [st, hnil]
      rw [hstEq]
      refine ⟨Heap.Extends.refl _, ?_, .inr hlZ32, rfl⟩
      exact ⟨(hcZ.1.mono y9n).mono y10, (hcZ.2.1.mono y9n).mono y10, hcZ.2.2⟩
    | Cons _ _ vf mcat cscat lcat _ ld hres ecat hm11' hm11 _ hlg =>
      obtain ⟨bx, bxs, hcons⟩ := repBytes_cons_of_load Rpins ld
      subst hm11 hm11' hlg
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      obtain ⟨ecat', rfl⟩ := dropConcatField ecat
      obtain ⟨ycat, Rcat⟩ := concat_refines ((hcZ.1.mono y9n).mono y10) Rpins ecat'
      have ycatn := Heap.Extends.snoc mcat (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
      have hstEq : st = ⟨byteListAppend sz.state.input (roundOnto pinned .nil), .nil⟩ := by
        simp [st, hcons]
      rw [hstEq]
      refine ⟨ycat.trans ycatn, ⟨Rcat.mono ycatn, repBytes_nil_snoc mcat, ?_⟩, .inl rfl, rfl⟩
      dsimp only
      rw [CompressWrapSpec.byteListLen_append, hlZ32]
      exact hplen
  obtain ⟨y11, chL, hstOut, rfl⟩ := hst
  have ksl : (chSampleExtGF G fuel st).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hc => by rw [hcalls]; simp [hc]) chL exL).1
    · exact (pinnedFsGF_ok hside).2.1
  obtain ⟨y12, ⟨w0, w1, w2, iL', oL', heL, hcL⟩, hsubL, heqL⟩ :=
    ch_sample_ext_fuel_core fuel chL ksl exL
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heL
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heL
  subst hm13
  obtain ⟨y13, RB, rfl, rfl, rfl⟩ := raw_ontoG w0 w1 w2 eb2 eb1 eb0
  have y13' := Heap.Extends.snoc m12 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y14, R6⟩ := concat_refines ((hcL.1.mono y13').mono y13) RB ec1'
  subst hm18
  have y15 := Heap.Extends.snoc m17 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hlL32 : byteListLen (chSampleExtGF G fuel st).state.input = 32 :=
    chSampleExtGF_len_of hstOut ksl
  have chF : ChRep (m17 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend (chSampleExtGF G fuel st).state.input (rawBytes (chSampleExtGF G fuel st)),
        .nil⟩ i6 (.ptr (.enum «Lists::Node<Field>») m17.length) := by
    refine ⟨R6.mono y15, repBytes_nil_snoc m17, ?_⟩
    dsimp only
    rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hlL32]
    norm_num
  have ksf : (chSampleExtGF G fuel ⟨byteListAppend (chSampleExtGF G fuel st).state.input
      (rawBytes (chSampleExtGF G fuel st)), .nil⟩).ok = 1 := by
    rcases hsrc with hsamp | hside
    · exact (hsamp (fun c hc => by rw [hcalls]; simp [hc]) chF exF).1
    · exact (pinnedFsGF_ok hside).2.2
  obtain ⟨y16, ⟨v0, v1, v2, iF', oF', heF, hcF⟩, hsubF, heqF⟩ :=
    ch_sample_ext_fuel_core fuel chF ksf exF
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heF
  subst hm20
  obtain ⟨y17, RF, rfl, rfl, rfl⟩ := raw_ontoG v0 v1 v2 ef2 ef1 ef0
  have y17' := Heap.Extends.snoc m19 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y18, R7⟩ := concat_refines ((hcF.1.mono y17').mono y17) RF ec2'
  obtain ⟨rfl, hZ, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals ksz) uz0 uz1 uz2 gz0 gz1 gz2
  obtain ⟨rfl, hL, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals ksl) w0 w1 w2 gl0 gl1 gl2
  obtain ⟨rfl, hF, rfl, rfl, rfl⟩ := ext_vals_refinesG (chSampleExtGF_vals ksf) v0 v1 v2 gf0 gf1 gf2
  subst hr hh
  have hlF32 := chSampleExtGF_len rfl ksf
  have hlogEq : log = lc9 ++ (lc12 ++ lc19) := by
    simpa only [List.nil_append, List.append_nil] using hlog
  obtain ⟨hlogSub, hlogExact⟩ :
      (∀ e ∈ (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2, e ∈ log) ∧
      (fuel ≤ 64 → log = (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2) := by
    rw [hlogEq]
    exact pinnedLog_sub_and_eq ksz ksl hsubZ hsubL hsubF heqZ heqL heqF
  have hfs : pinnedFiatShamirGF G fuel tl prep hs ms pinned =
      { ok := 1
        z0 := sz.val
        lch := (chSampleExtGF G fuel st).val
        fch := (chSampleExtGF G fuel ⟨byteListAppend (chSampleExtGF G fuel st).state.input
          (rawBytes (chSampleExtGF G fuel st)), .nil⟩).val
        input := byteListAppend (chSampleExtGF G fuel ⟨byteListAppend
          (chSampleExtGF G fuel st).state.input (rawBytes (chSampleExtGF G fuel st)), .nil⟩).state.input
          (rawBytes (chSampleExtGF G fuel ⟨byteListAppend (chSampleExtGF G fuel st).state.input
            (rawBytes (chSampleExtGF G fuel st)), .nil⟩)) } := by
    unfold pinnedFiatShamirGF
    simp only [batchPreamble, rawBytes, sz, st] at ksz ksl ksf ⊢
    cases hp : roundOnto pinned .nil <;> simp only [hp] at ksl ksf ⊢ <;> simp [ksz, ksl, ksf]
  rw [hfs]
  have xall := xTo9.trans (y9n.trans (y10.trans (y11.trans (y12.trans (y13'.trans
    (y13.trans (y14.trans (y15.trans (y16.trans (y17'.trans (y17.trans y18)))))))))))
  refine ⟨xall, rfl, ?_, ⟨_, _, _, _, rfl, ⟨hZ.1, hZ.2⟩, ⟨hL.1, hL.2⟩, ⟨hF.1, hF.2⟩, R7⟩,
    hlogSub, hlogExact⟩
  dsimp only
  rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hlF32]

/-- **`Transcript::pinned_fiat_shamir`** refines `pinnedFiatShamirG G` (`fuel = 64`) when
`(pinnedFiatShamirG G tl prep hs ms pinned).ok = 1`. -/
theorem pinned_fiat_shamir_refinesG {G : ByteOracleFn} {tl : U64List} {prep : DigestBytesList}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hP : RepRound h pinned pv)
    (hHok : ∀ hd ∈ headersL hs, HeaderOk hd) (hHn : (headersL hs).length < 2 ^ 32)
    (hMok : MessagesOk ms) (hlen : BatchInputOk tl prep hs ms) (hplen : PinsInputOk pinned)
    (hb : FieldArgsBounded cs callBound)
    (side : (pinnedFiatShamirG G tl prep hs ms pinned).ok = 1)
    (ob : ObsFnV6 W G "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs log) :
    Heap.Extends h h' ∧ (∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
      RepExt h' (pinnedFiatShamirG G tl prep hs ms pinned).z0 zv ∧
      RepExt h' (pinnedFiatShamirG G tl prep hs ms pinned).lch lv ∧
      RepExt h' (pinnedFiatShamirG G tl prep hs ms pinned).fch fv ∧
      RepBytes h' (pinnedFiatShamirG G tl prep hs ms pinned).input iv) ∧
      ∀ e ∈ (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2, e ∈ log := by
  have side' : (pinnedFiatShamirGF G 64 tl prep hs ms pinned).ok = 1 := by
    rwa [pinnedFiatShamirGF_64]
  obtain ⟨ext, -, -, rep, hsub, -⟩ :=
    pinned_fiat_shamir_core (fuel := 64) htl hcap hH hM hP hHok hHn hMok hlen hplen hb
      (.inr side') ob
  rw [pinnedFiatShamirGF_64] at rep
  exact ⟨ext, rep, hsub⟩

/-- Exact trace equality for `Transcript::pinned_fiat_shamir` at strict fuel `64`. -/
theorem pinned_fiat_shamir_log_eq {G : ByteOracleFn} {tl : U64List} {prep : DigestBytesList}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hP : RepRound h pinned pv)
    (hHok : ∀ hd ∈ headersL hs, HeaderOk hd) (hHn : (headersL hs).length < 2 ^ 32)
    (hMok : MessagesOk ms) (hlen : BatchInputOk tl prep hs ms) (hplen : PinsInputOk pinned)
    (hb : FieldArgsBounded cs callBound)
    (side : (pinnedFiatShamirG G tl prep hs ms pinned).ok = 1)
    (ob : ObsFnV6 W G "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs log) :
    log = (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2 :=
  (pinned_fiat_shamir_core (fuel := 64) htl hcap hH hM hP hHok hHn hMok hlen hplen hb
    (.inr (by rwa [pinnedFiatShamirGF_64])) ob).2.2.2.2.2 le_rfl

/-- **`Transcript::pinned_fiat_shamir`** refines `pinnedFiatShamirGF G fuel` under
`SampleBoundG G fuel cs`, with `byteListLen input = 56` and log inclusion of
`(pinnedFiatShamirGWithLog G ...).2` for every `fuel : Nat`. -/
theorem pinned_fiat_shamir_refinesGF {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hP : RepRound h pinned pv)
    (hHok : ∀ hd ∈ headersL hs, HeaderOk hd) (hHn : (headersL hs).length < 2 ^ 32)
    (hMok : MessagesOk ms) (hlen : BatchInputOk tl prep hs ms) (hplen : PinsInputOk pinned)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBoundG G fuel cs)
    (ob : ObsFnV6 W G "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs log) :
    Heap.Extends h h' ∧ (pinnedFiatShamirGF G fuel tl prep hs ms pinned).ok = 1 ∧
      byteListLen (pinnedFiatShamirGF G fuel tl prep hs ms pinned).input = 56 ∧
      (∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).z0 zv ∧
        RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).lch lv ∧
        RepExt h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).fch fv ∧
        RepBytes h' (pinnedFiatShamirGF G fuel tl prep hs ms pinned).input iv) ∧
      ∀ e ∈ (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2, e ∈ log := by
  obtain ⟨ext, hok, h56, rep, hsub, -⟩ :=
    pinned_fiat_shamir_core htl hcap hH hM hP hHok hHn hMok hlen hplen hb (.inl hsamp) ob
  exact ⟨ext, hok, h56, rep, hsub⟩

/-- Exact trace equality for `Transcript::pinned_fiat_shamir` under `SampleBoundG G fuel cs` when
`fuel ≤ 64`. -/
theorem pinned_fiat_shamir_refinesGF_log_eq {G : ByteOracleFn} {fuel : Nat} {tl : U64List}
    {prep : DigestBytesList} {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hP : RepRound h pinned pv)
    (hHok : ∀ hd ∈ headersL hs, HeaderOk hd) (hHn : (headersL hs).length < 2 ^ 32)
    (hMok : MessagesOk ms) (hlen : BatchInputOk tl prep hs ms) (hplen : PinsInputOk pinned)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBoundG G fuel cs) (hle : fuel ≤ 64)
    (ob : ObsFnV6 W G "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs log) :
    log = (pinnedFiatShamirGWithLog G tl prep hs ms pinned).2 :=
  (pinned_fiat_shamir_core htl hcap hH hM hP hHok hHn hMok hlen hplen hb (.inl hsamp) ob).2.2.2.2.2
    hle

/-! ## Section 9: Axiom Audits -/

/-- info: 'RefineG.Transcript.ch_sample_ext_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ch_sample_ext_refinesG

/-- info: 'RefineG.Transcript.ch_sample_bits_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ch_sample_bits_refinesG

/-- info: 'RefineG.Transcript.shard_fiat_shamir_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shard_fiat_shamir_refinesG

/-- info: 'RefineG.Transcript.pinned_fiat_shamir_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_fiat_shamir_refinesGF

end RefineG.Transcript
