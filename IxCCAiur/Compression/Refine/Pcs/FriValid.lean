import IxCCAiur.Compression.Refine.Pcs.FriPow
import IxCCAiur.Compression.Refine.Mmcs.Rep

/-! # The query indices are bit lists (`Refine.Pcs`)

The deployed verifier never checks that a query index holds bits: they are sampled. The sampler
returns bits (`0`/`1`, `chSampleBits_bits`) and at most as many as asked, so every index the PCS
samples (`sampleQueryIndices st n g`) is a list of at most `g` bits (`ValidBits`), and so is every
index after its low bits are dropped (`dropIndexBits`). With `g ≤ 32` (the PCS asserts
`log_gmax < 33`) every index is shorter than `64`: the index half of the MMCS verifier's
`LeavesOk` side condition (`indicesOk_mmcs`). -/

set_option autoImplicit false

namespace Refine.Pcs

open StarkWire CompressWrapPure

/-- Every index of `idx` is a list of at most `g` bits. -/
def IndicesShape (g : Nat) (idx : BitListList) : Prop :=
  ∀ bs ∈ bitssL idx, CompressWrapSpec.ValidBits bs ∧ bitListLen bs ≤ g

theorem validBits_of : ∀ bs : BitList, (∀ b ∈ bitsL bs, b < 2) → CompressWrapSpec.ValidBits bs
  | .nil, _ => trivial
  | .cons b rest, hb => by
    have h0 : b < 2 := hb b (by simp [bitsL])
    exact ⟨by omega, validBits_of rest fun x hx => hb x (by simp [bitsL, hx])⟩

/-- **The sampled query indices are bit lists** of at most `g` bits. -/
theorem sampleQueryIndices_shape : ∀ (n : Nat) (st : ChallengerState) (g : Nat),
    IndicesShape g (sampleQueryIndices st n g)
  | 0, st, g => by
    intro bs hbs
    simp [sampleQueryIndices, bitssL] at hbs
  | n + 1, st, g => by
    intro bs hbs
    rw [sampleQueryIndices_succ] at hbs
    simp only [bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · obtain ⟨h2, hl⟩ := chSampleBits_bits st g
      exact ⟨validBits_of _ h2, hl⟩
    · exact sampleQueryIndices_shape n _ g bs hbs

theorem bitListDrop_shape : ∀ (n : Nat) (bs : BitList), CompressWrapSpec.ValidBits bs →
    CompressWrapSpec.ValidBits (bitListDrop n bs) ∧ bitListLen (bitListDrop n bs) ≤ bitListLen bs
  | 0, bs, hv => by simp [bitListDrop, hv]
  | n + 1, .nil, _ => by simp only [bitListDrop]; exact ⟨trivial, le_refl _⟩
  | n + 1, .cons b rest, hv => by
    obtain ⟨h1, h2⟩ := bitListDrop_shape n rest hv.2
    simp only [bitListDrop, bitListLen]
    exact ⟨h1, by omega⟩

/-- **Dropping low bits keeps the indices bit lists** of at most `g` bits. -/
theorem dropIndexBits_shape (n g : Nat) : ∀ idx : BitListList, IndicesShape g idx →
    IndicesShape g (dropIndexBits idx n)
  | .nil, _ => by intro bs hbs; simp [dropIndexBits, bitssL] at hbs
  | .cons bs0 rest, hs => by
    intro bs hbs
    simp only [dropIndexBits, bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · obtain ⟨hv, hl⟩ := hs bs0 (by simp [bitssL])
      obtain ⟨h1, h2⟩ := bitListDrop_shape n bs0 hv
      exact ⟨h1, le_trans h2 hl⟩
    · exact dropIndexBits_shape n g rest (fun b hb => hs b (by simp [bitssL, hb])) bs hbs

theorem bitssL_eq_mmcs : ∀ idx : BitListList, bitssL idx = Refine.Mmcs.bitssL idx
  | .nil => rfl
  | .cons b rest => by simp [bitssL, Refine.Mmcs.bitssL, bitssL_eq_mmcs rest]

/-- **The index half of the MMCS verifier's `LeavesOk`**, for indices of at most `32` bits. -/
theorem indicesOk_mmcs {g : Nat} (hg : g ≤ 32) {idx : BitListList} (hs : IndicesShape g idx) :
    ∀ bits ∈ Refine.Mmcs.bitssL idx, CompressWrapSpec.ValidBits bits ∧ bitListLen bits < 64 := by
  intro bits hb
  rw [← bitssL_eq_mmcs] at hb
  obtain ⟨hv, hl⟩ := hs bits hb
  exact ⟨hv, by omega⟩

end Refine.Pcs
