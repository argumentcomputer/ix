import IxCCAiur.Compression.Refine.Pcs.FriTranscript
import Ix.Cert.MultiStarkSource.Blake3KeyedLoop
import IxCCAiur.Compression.Refine.Pcs.FriFlat

/-! # The proof-of-work checks of `Pcs` against the mirror (`Refine.Pcs`)

`Pcs::pcs_check_witness(input, witness, bits)` requires the witness word to be a canonical
Goldilocks element (`gl_lt_p`). With `bits = 0` the witness must be the zero word and nothing is
absorbed; otherwise the witness is absorbed, `bits` bits are sampled and they must all be zero
(`bits_to_num = 0`). The mirror's `pcsCheckWitness` makes the same checks.

The sampled bits are bits (`0`/`1`) and at most `32` of them (`chSampleBits_bits_lt`), so their
value is below the field order and its being zero as a field element is its being zero
(`bitsToNum_lt`). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open CompressWrapSpec (u64BytesToNat)
open Refine.Transcript (ChRep)

/-! ## Sampled bits -/

theorem bitsToNum_lt : ∀ bs : BitList, (∀ b ∈ bitsL bs, b < 2) →
    bitsToNum bs < 2 ^ bitListLen bs
  | .nil, _ => by simp [bitsToNum, bitListLen]
  | .cons b rest, hb => by
    have h0 : b < 2 := hb b (by simp [bitsL])
    have ih := bitsToNum_lt rest (fun x hx => hb x (by simp [bitsL, hx]))
    simp only [bitsToNum, bitListLen]
    rw [Nat.add_comm 1, pow_succ]
    omega

theorem byteBitsOnto_bits (x : Nat) (tail : BitList) (ht : ∀ b ∈ bitsL tail, b < 2) :
    ∀ b ∈ bitsL (byteBitsOnto x tail), b < 2 := by
  intro b hb
  simp only [byteBitsOnto, bitsL, List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb
  all_goals first | omega | exact ht b hb

theorem byteBitsOnto_len (x : Nat) (tail : BitList) :
    bitListLen (byteBitsOnto x tail) = 8 + bitListLen tail := by
  simp only [byteBitsOnto, bitListLen]; omega

theorem takeBits_sub : ∀ (n : Nat) (bs : BitList), ∀ b ∈ bitsL (takeBits bs n), b ∈ bitsL bs
  | 0, _ => by simp [takeBits, bitsL]
  | n + 1, .nil => by simp [takeBits, bitsL]
  | n + 1, .cons x rest => by
    intro b hb
    simp only [takeBits, bitsL, List.mem_cons] at hb ⊢
    rcases hb with rfl | hb
    · exact .inl rfl
    · exact .inr (takeBits_sub n rest b hb)

theorem takeBits_len : ∀ (n : Nat) (bs : BitList), bitListLen (takeBits bs n) ≤ n
  | 0, _ => by simp [takeBits, bitListLen]
  | n + 1, .nil => by simp [takeBits, bitListLen]
  | n + 1, .cons x rest => by
    simp only [takeBits, bitListLen]
    have := takeBits_len n rest
    omega

/-- The bits the challenger samples are below `2`, and at most `n` of them. -/
theorem chSampleBits_bits (st : ChallengerState) (n : Nat) :
    (∀ b ∈ bitsL (chSampleBits st n).bits, b < 2) ∧ bitListLen (chSampleBits st n).bits ≤ n := by
  refine ⟨fun b hb => ?_, takeBits_len _ _⟩
  have := takeBits_sub _ _ b hb
  exact byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _
    (byteBitsOnto_bits _ _ (by simp [bitsL])))) b this

theorem chSampleBits_lt (st : ChallengerState) {n : Nat} (hn : n ≤ 32) :
    bitsToNum (chSampleBits st n).bits < p := by
  obtain ⟨h2, hl⟩ := chSampleBits_bits st n
  have := bitsToNum_lt _ h2
  have : 2 ^ bitListLen (chSampleBits st n).bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  show _ < 18446744069414584321
  omega

/-! ## The witness word -/

theorem u64BytesToNat_zero {w : U64Bytes} (hw : U64Ok w) (h0 : u64BytesToNat w = 0) :
    u64BytesEq w u64Zero = 1 := by
  obtain ⟨h0', h1, h2, h3, h4, h5, h6, h7⟩ := hw
  rcases w with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [u64BytesToNat] at h0
  simp only [u64BytesEq, u64Zero]
  have : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  rfl

/-- **`UInt64::is_zero(w)`** on a word: `1` exactly when its value is zero. -/
theorem u64_is_zero_word {w : U64Bytes} (hw : U64Ok w) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "UInt64::is_zero" [u64V w] h r h' cs) :
    h' = h ∧ (r = .field 1 → u64BytesToNat w = 0) := by
  rw [Refine.ProofDes.u64V_eq_u64v hw] at ev
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u64_isZero_k ev
  refine ⟨rfl, fun h1 => ?_⟩
  by_contra hne
  have hlt := Refine.ProofDes.u64BytesToNat_lt hw
  have : UInt64.ofNat (u64BytesToNat w) ≠ 0 := by
    intro e
    apply hne
    have := congrArg UInt64.toNat e
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at this
  simp [this] at h1

/-! ## `Pcs::pcs_check_witness` -/

/-- **`Pcs::pcs_check_witness(input, witness, bits)`** is the mirror's `pcsCheckWitness`, which
accepts, for `bits ≤ 32`. -/
theorem pcs_check_witness_obs {input : ByteList} {w : U64Bytes} {bits : Nat}
    {vi r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hi : RepBytes h input vi) (hw : U64Ok w) (hb : bits ≤ 32)
    (hl : byteListLen input + 8 < 2 ^ 64)
    (ev : ObsFn W "Pcs::pcs_check_witness" [vi, u64V w, natV bits] h r h' cs) :
    Heap.Extends h h' ∧ (pcsCheckWitness input w bits).ok = 1 ∧
      ∃ vi' vo', r = .tuple [vi', vo'] ∧
        RepBytes h' (pcsCheckWitness input w bits).state.input vi' ∧
        RepBytes h' (pcsCheckWitness input w bits).state.output vo' ∧
        byteListLen (pcsCheckWitness input w bits).state.input < 2 ^ 64 := by
  have hbc : Canon bits := (canon_iff _).2 (by rw [glPrime_val]; omega)
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::pcs_check_witness».obs ev with
    ⟨vlt, m1, cs1, viz, m2, cs2, m3, glt, hlt, hb0, eiz, hiz, hr, hm3, hh, -⟩ |
    ⟨vlt, m1, cs1, m4, cs4, vsn, m2, cs2, m3, xpb, xi1, xo1, vnum, m5, cs5, glt, hlt, hb0, esn,
      hm3, eb, enm, hnum, hr, hh, -⟩
  · -- no bits: the witness is the zero word
    have e0 : bits = 0 := (cast_eq_zero_iff hbc).1 (Value.field.inj hb0)
    subst e0
    obtain ⟨rfl, hlt'⟩ := Refine.ProofDes.gl_lt_p_word hw glt
    obtain ⟨-, hglt⟩ := hlt' hlt
    obtain ⟨rfl, hiz'⟩ := u64_is_zero_word hw eiz
    have hz := u64BytesToNat_zero hw (hiz' hiz)
    subst hr hm3 hh
    have hm : pcsCheckWitness input w 0 =
        { ok := 1, state := { input := input, output := .nil } } := by
      simp [pcsCheckWitness, hglt, hz]
    rw [hm]
    exact ⟨Heap.Extends.snoc _ _, rfl, _, _, rfl, hi.mono (Heap.Extends.snoc _ _),
      Refine.StarkVerifier.repBytes_nil_snoc _, lt_of_le_of_lt (Nat.le_add_right _ 8) hl⟩
  · -- absorb the witness and sample the bits
    have hb0' : bits ≠ 0 := by
      rintro rfl
      exact hb0 (by simp)
    obtain ⟨rfl, hlt'⟩ := Refine.ProofDes.gl_lt_p_word hw glt
    obtain ⟨-, hglt⟩ := hlt' hlt
    obtain ⟨ext1, hsn⟩ := Refine.StarkVerifier.snoc_b8_refines hw hi esn
    subst hm3
    have hlen : byteListLen (snocU64 input w) < 2 ^ 64 := by
      simp only [snocU64, CompressWrapSpec.byteListLen_append, CompressWrapSpec.byteListLen_u64BytesOnto,
        byteListLen]
      omega
    have hch : ChRep (m2 ++ [(.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []
        : SourceValue F)])
        { input := snocU64 input w, output := .nil } vsn
        (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») m2.length) :=
      ⟨hsn.mono (Heap.Extends.snoc _ _), Refine.StarkVerifier.repBytes_nil_snoc _, hlen⟩
    obtain ⟨ext2, bp, i', o', he, hbits, hst⟩ :=
      Refine.Transcript.ch_sample_bits_refines hch hbc eb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := bits_to_num_refines (repBits_of_transcript hbits) enm.erase
    have hz : bitsToNum (chSampleBits { input := snocU64 input w, output := .nil } bits).bits = 0 :=
      natCast_inj (chSampleBits_lt _ hb) ((canon_iff 0).2 (by decide))
        (by simpa using Value.field.inj hnum)
    subst hr hh
    obtain ⟨hsi, hso, hsl⟩ := hst
    have hm : pcsCheckWitness input w bits =
        { ok := 1, state := (chSampleBits { input := snocU64 input w, output := .nil } bits).state } := by
      simp [pcsCheckWitness, hglt, hb0', hz]
    rw [hm]
    exact ⟨ext1.trans ((Heap.Extends.snoc _ _).trans ext2), rfl, _, _, rfl, hsi, hso, hsl⟩

theorem pcsCheckWitness_leaf : PcsCheckWitnessLeaf :=
  fun hi hw hb hl ev _ => pcs_check_witness_obs hi hw hb hl ev

end Refine.Pcs
