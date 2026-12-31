import IxCK.Address.Core
import Aiur.AST
import Aiur.Library.U32.Goldilocks

set_option autoImplicit false

/-! # Packed claim digest (`IxVM.Refinement.Digest`)

Neutral definition of the 16-word Goldilocks packed B2M16 digest argument shared between
`Ix.IxVM.Refinement.Statement`, `Ix.Cert.IxVMBridge.ClaimsBytes`, and `IxVM-C` /
compression proof modules without pulling in the Aiur-authored `IxVM-A` program tree. -/

namespace IxVM.Refinement

/-- `verify_claim`'s public input: the claim digest as sixteen field elements. -/
abbrev Digest := Fin 16 → Aiur.Library.U32.Goldilocks.F

/-- **A digest as `verify_claim`'s public input**: sixteen words, word `i` the
little-endian value of bytes `4i … 4i+3` (`B2M16::pack_digest` of the
digest's words; `IxVM.ClaimHarness.packedDigestKey` on the host). Each word
is below `2^32`, so packing is injective on 64-byte digests. -/
def packDigest (a : Address) : Digest := fun i =>
  let byte (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((byte (4 * i.val) + 256 * byte (4 * i.val + 1) + 65536 * byte (4 * i.val + 2) +
    16777216 * byte (4 * i.val + 3) : Nat) : Aiur.Library.U32.Goldilocks.F)

/-- Packing a `64 B` `B2M16` `Address` into 16 Goldilocks field elements is injective: each
32-bit word is strictly below `2^32 < p = 2^64 - 2^32 + 1`. -/
theorem packDigest_inj {a b : Address}
    (ha64 : a.hash.size = 64) (hb64 : b.hash.size = 64)
    (h : packDigest a = packDigest b) : a = b := by
  have hdata : a.hash.data = b.hash.data := by
    apply Array.ext
    · change a.hash.size = b.hash.size; rw [ha64, hb64]
    · intro k hk1 hk2
      have hk64 : k < 64 := by change k < a.hash.size at hk1; omega
      set wi : Fin 16 := ⟨k / 4, by omega⟩
      have hwi := congrFun h wi
      unfold packDigest at hwi
      have hba : ∀ j < 64, (a.hash.data.getD j 0).toNat < 256 := fun j _ => UInt8.toNat_lt _
      have hbb : ∀ j < 64, (b.hash.data.getD j 0).toNat < 256 := fun j _ => UInt8.toNat_lt _
      have hwi_val : wi.val = k / 4 := rfl
      have h0a := hba (4 * wi.val) (by omega)
      have h1a := hba (4 * wi.val + 1) (by omega)
      have h2a := hba (4 * wi.val + 2) (by omega)
      have h3a := hba (4 * wi.val + 3) (by omega)
      have h0b := hbb (4 * wi.val) (by omega)
      have h1b := hbb (4 * wi.val + 1) (by omega)
      have h2b := hbb (4 * wi.val + 2) (by omega)
      have h3b := hbb (4 * wi.val + 3) (by omega)
      have hltA : (a.hash.data.getD (4 * wi.val) 0).toNat +
          256 * (a.hash.data.getD (4 * wi.val + 1) 0).toNat +
          65536 * (a.hash.data.getD (4 * wi.val + 2) 0).toNat +
          16777216 * (a.hash.data.getD (4 * wi.val + 3) 0).toNat <
          Aiur.Library.U32.Goldilocks.modulus := by
        unfold Aiur.Library.U32.Goldilocks.modulus; omega
      have hltB : (b.hash.data.getD (4 * wi.val) 0).toNat +
          256 * (b.hash.data.getD (4 * wi.val + 1) 0).toNat +
          65536 * (b.hash.data.getD (4 * wi.val + 2) 0).toNat +
          16777216 * (b.hash.data.getD (4 * wi.val + 3) 0).toNat <
          Aiur.Library.U32.Goldilocks.modulus := by
        unfold Aiur.Library.U32.Goldilocks.modulus; omega
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hwi
      rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hmod
      have hbyte : (a.hash.data.getD k 0).toNat = (b.hash.data.getD k 0).toNat := by
        have hrem : k = 4 * wi.val ∨ k = 4 * wi.val + 1 ∨
            k = 4 * wi.val + 2 ∨ k = 4 * wi.val + 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · rw [h0]; omega
        · rw [h1]; omega
        · rw [h2]; omega
        · rw [h3]; omega
      have hgetA : a.hash.data.getD k 0 = a.hash.data[k] := by
        unfold Array.getD; simp only [hk1, ↓reduceDIte]; rfl
      have hgetB : b.hash.data.getD k 0 = b.hash.data[k] := by
        unfold Array.getD; simp only [hk2, ↓reduceDIte]; rfl
      rw [hgetA, hgetB] at hbyte
      exact UInt8.toNat_inj.mp hbyte
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha; cases hb
  simp only at hdata
  subst hdata
  rfl

/-- Source tuple for a packed digest. Public claim arguments have type `Digest` (16 words).
Legacy verifiers use this same tuple representation at their own arity. -/
def digestValue {n : Nat} (d : Fin n → Aiur.Library.U32.Goldilocks.F) :
    Aiur.SourceValue Aiur.Library.U32.Goldilocks.F :=
  .tuple (List.ofFn fun i => .field (d i))

end IxVM.Refinement
