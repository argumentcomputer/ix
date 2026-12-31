import IxCK.Address.Core
import Aiur.AST
import Aiur.Library.U32.Goldilocks

set_option autoImplicit false

/-! # Packed claim digests (`IxVM.Refinement.Digest` / `Digest16` / `Digest8`)

Neutral definitions of the Goldilocks packed digest arguments shared between
`Ix.IxVM.Refinement.Statement`, `Ix.Cert.IxVMBridge.ClaimsBytes`, and `IxVM-C` /
compression proof modules without pulling in the Aiur-authored `IxVM-A` program tree:

* **Active 512-bit `B2M16` digest (`Digest` / `Digest16`, `packDigest`, `digestValue`):**
  16 little-endian `u32` Goldilocks field elements covering all 64 bytes of an `Address`,
  used by `IxVM::verify_claim` and the pure `v7` verifier/aggregator stack.
  `packDigest_injective` proves unconditional injectivity on all 64-byte `Address` values.
* **Frozen legacy 256-bit digest (`Digest8`, `packDigest8`, `digest8Value`):**
  8 little-endian `u32` Goldilocks field elements covering bytes `0..31`, retained frozen
  for retired `v6` outer-compression circuits (`CompressWrap`, `FixedHop`, KZG, and
  `MultiStark.aggregateProgram`). -/

namespace IxVM.Refinement

/-! ## Frozen legacy 8-word (`v6`) digest surface -/

/-- Legacy 8-word (`v6`) packed digest as eight Goldilocks field elements (bytes `0..31`),
frozen for retired `v6` outer-compression circuits. -/
abbrev Digest8 := Fin 8 → Aiur.Library.U32.Goldilocks.F

/-- Legacy 8-word little-endian packing of bytes `0..31` of `a.hash` into Goldilocks field
elements, each strictly below `2^32`. -/
def packDigest8 (a : Address) : Digest8 := fun i =>
  let byte (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((byte (4 * i.val) + 256 * byte (4 * i.val + 1) + 65536 * byte (4 * i.val + 2) +
    16777216 * byte (4 * i.val + 3) : Nat) : Aiur.Library.U32.Goldilocks.F)

/-- The source value of a legacy `[Field; 8]` digest argument. -/
def digest8Value (d : Digest8) : Aiur.SourceValue Aiur.Library.U32.Goldilocks.F :=
  .tuple (List.ofFn fun i => .field (d i))

theorem packDigest8_val_eq (a : Address) (i : Fin 8) :
    ZMod.val (packDigest8 a i) =
      (a.hash.data.getD (4 * i.val) 0).toNat +
      256 * (a.hash.data.getD (4 * i.val + 1) 0).toNat +
      65536 * (a.hash.data.getD (4 * i.val + 2) 0).toNat +
      16777216 * (a.hash.data.getD (4 * i.val + 3) 0).toNat := by
  unfold packDigest8
  have h0 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val) 0)
  have h1 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 1) 0)
  have h2 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 2) 0)
  have h3 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 3) 0)
  have hlt : (a.hash.data.getD (4 * i.val) 0).toNat +
      256 * (a.hash.data.getD (4 * i.val + 1) 0).toNat +
      65536 * (a.hash.data.getD (4 * i.val + 2) 0).toNat +
      16777216 * (a.hash.data.getD (4 * i.val + 3) 0).toNat <
      Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem packDigest8_val_lt (a : Address) (i : Fin 8) :
    ZMod.val (packDigest8 a i) < 2 ^ 32 := by
  rw [packDigest8_val_eq]
  have h0 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val) 0)
  have h1 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 1) 0)
  have h2 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 2) 0)
  have h3 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 3) 0)
  omega

theorem digest8Value_inj {d₁ d₂ : Digest8}
    (h : digest8Value d₁ = digest8Value d₂) : d₁ = d₂ := by
  unfold digest8Value at h
  injection h with hlist
  funext i
  have hget := congrArg (fun l => l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  injection hget

theorem packDigest8_injective {a b : Address}
    (ha : a.hash.size = 32) (hb : b.hash.size = 32)
    (h : packDigest8 a = packDigest8 b) : a = b := by
  have hdata : a.hash.data = b.hash.data := by
    apply Array.ext
    · change a.hash.size = b.hash.size; rw [ha, hb]
    · intro k hk1 hk2
      have hk32 : k < 32 := by change k < a.hash.size at hk1; omega
      let wi : Fin 8 := ⟨k / 4, by omega⟩
      have hval : ZMod.val (packDigest8 a wi) = ZMod.val (packDigest8 b wi) :=
        congrArg (fun f => ZMod.val (f wi)) h
      rw [packDigest8_val_eq, packDigest8_val_eq] at hval
      have h0a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val) 0)
      have h1a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val + 1) 0)
      have h2a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val + 2) 0)
      have h3a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val + 3) 0)
      have h0b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val) 0)
      have h1b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val + 1) 0)
      have h2b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val + 2) 0)
      have h3b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val + 3) 0)
      have hbyte : (a.hash.data.getD k 0).toNat = (b.hash.data.getD k 0).toNat := by
        have hrem : k = 4 * wi.val ∨ k = 4 * wi.val + 1 ∨
            k = 4 * wi.val + 2 ∨ k = 4 * wi.val + 3 := by
          dsimp only [wi]; omega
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
  cases a with | mk ha' =>
  cases b with | mk hb' =>
  cases ha'; cases hb'
  simp only at hdata
  subst hdata
  rfl

/-! ## Active 16-word (512-bit `B2M16`) digest surface -/

/-- Full 512-bit `B2M16` packed digest as sixteen Goldilocks field elements (all 64 bytes). -/
abbrev Digest16 := Fin 16 → Aiur.Library.U32.Goldilocks.F

/-- `verify_claim`'s public input: the full 512-bit `B2M16` claim digest as sixteen field elements. -/
abbrev Digest := Digest16

/-- **A 64-byte `B2M16` digest as `verify_claim`'s public input**: sixteen words, word `i` the
little-endian value of bytes `4i … 4i+3` (`B2M16::pack_digest` in-circuit;
`IxVM.ClaimHarness.packedDigestKey` and `MultiStark.digestGs` on the host). Each word is
strictly below `2^32 < p`, so packing is unconditionally injective on 64-byte digests
(`packDigest_injective`). -/
def packDigest (a : Address) : Digest16 := fun i =>
  let byte (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((byte (4 * i.val) + 256 * byte (4 * i.val + 1) + 65536 * byte (4 * i.val + 2) +
    16777216 * byte (4 * i.val + 3) : Nat) : Aiur.Library.U32.Goldilocks.F)

/-- The source value of a `[Field; 16]` digest argument. -/
def digestValue (d : Digest16) : Aiur.SourceValue Aiur.Library.U32.Goldilocks.F :=
  .tuple (List.ofFn fun i => .field (d i))

theorem packDigest_val_eq (a : Address) (i : Fin 16) :
    ZMod.val (packDigest a i) =
      (a.hash.data.getD (4 * i.val) 0).toNat +
      256 * (a.hash.data.getD (4 * i.val + 1) 0).toNat +
      65536 * (a.hash.data.getD (4 * i.val + 2) 0).toNat +
      16777216 * (a.hash.data.getD (4 * i.val + 3) 0).toNat := by
  unfold packDigest
  have h0 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val) 0)
  have h1 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 1) 0)
  have h2 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 2) 0)
  have h3 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 3) 0)
  have hlt : (a.hash.data.getD (4 * i.val) 0).toNat +
      256 * (a.hash.data.getD (4 * i.val + 1) 0).toNat +
      65536 * (a.hash.data.getD (4 * i.val + 2) 0).toNat +
      16777216 * (a.hash.data.getD (4 * i.val + 3) 0).toNat <
      Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem packDigest_val_lt (a : Address) (i : Fin 16) :
    ZMod.val (packDigest a i) < 2 ^ 32 := by
  rw [packDigest_val_eq]
  have h0 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val) 0)
  have h1 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 1) 0)
  have h2 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 2) 0)
  have h3 := UInt8.toNat_lt (a.hash.data.getD (4 * i.val + 3) 0)
  omega

theorem digestValue_inj {d₁ d₂ : Digest16}
    (h : digestValue d₁ = digestValue d₂) : d₁ = d₂ := by
  unfold digestValue at h
  injection h with hlist
  funext i
  have hget := congrArg (fun l => l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  injection hget

theorem packDigest_prefix_eq_packDigest8 (a : Address) (i : Fin 8) :
    packDigest a ⟨i.val, by omega⟩ = packDigest8 a i := rfl

/-- Unconditional injectivity of 16-word `packDigest` on 64-byte `B2M16` `Address` values:
every 32-bit little-endian word is strictly below `2^32 < p = 2^64 - 2^32 + 1`, so all
64 bytes are uniquely recovered from `packDigest a`. -/
theorem packDigest_injective {a b : Address}
    (ha : a.hash.size = 64) (hb : b.hash.size = 64)
    (h : packDigest a = packDigest b) : a = b := by
  have hdata : a.hash.data = b.hash.data := by
    apply Array.ext
    · change a.hash.size = b.hash.size; rw [ha, hb]
    · intro k hk1 hk2
      have hk64 : k < 64 := by change k < a.hash.size at hk1; omega
      let wi : Fin 16 := ⟨k / 4, by omega⟩
      have hval : ZMod.val (packDigest a wi) = ZMod.val (packDigest b wi) :=
        congrArg (fun f => ZMod.val (f wi)) h
      rw [packDigest_val_eq, packDigest_val_eq] at hval
      have h0a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val) 0)
      have h1a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val + 1) 0)
      have h2a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val + 2) 0)
      have h3a := UInt8.toNat_lt (a.hash.data.getD (4 * wi.val + 3) 0)
      have h0b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val) 0)
      have h1b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val + 1) 0)
      have h2b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val + 2) 0)
      have h3b := UInt8.toNat_lt (b.hash.data.getD (4 * wi.val + 3) 0)
      have hbyte : (a.hash.data.getD k 0).toNat = (b.hash.data.getD k 0).toNat := by
        have hrem : k = 4 * wi.val ∨ k = 4 * wi.val + 1 ∨
            k = 4 * wi.val + 2 ∨ k = 4 * wi.val + 3 := by
          dsimp only [wi]; omega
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
  cases a with | mk ha' =>
  cases b with | mk hb' =>
  cases ha'; cases hb'
  simp only at hdata
  subst hdata
  rfl

/-- info: 'IxVM.Refinement.packDigest_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packDigest_injective

/-- Alias for `packDigest_injective`. -/
theorem packDigest_inj {a b : Address}
    (ha : a.hash.size = 64) (hb : b.hash.size = 64)
    (h : packDigest a = packDigest b) : a = b :=
  packDigest_injective ha hb h

end IxVM.Refinement
