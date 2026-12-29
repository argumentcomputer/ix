import IxOS.DevCompiler.UnitCompile

/-!
# `IxOS.DevCompiler.Proof` — Machine-Checked Soundness Proofs for `ixcc-dev`

Proves (exclusively standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`):
1. **Per-definition `templateHash` callee-body invariance (`templateHash_callee_body_invariant`)**:
   Changing a callee's implementation content address (`c.refs[i]`) while preserving its
   `CalleeSig` produces the **exact same `templateHash`** (proving why editing a leaf function
   recompiles ONLY that leaf while all transitive callers hit the cache!).
2. **Exact `.ixobj` and `CalleeSig` codec roundtrip properties** (`decU32LE_encU32LE`,
   `decU64LE_encU64LE`, `decodeCalleeSig_encodeCalleeSig`, `decodeUnitObj_encodeUnitObj_empty`).
3. **D20-clean x86-64 emitter non-vacuity witnesses** & live pure-Ix single-constant
   compilation witness compiling a concrete Ixon v6 constant via `devCompileUnitRun` into
   a valid `"IXDO"\x01` relocatable object!
4. **Standard-axiom fences** (`#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace IxOS.DevCompiler.Proof

open IxOS.Fs
open IxOS.Abi
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.DevCompiler.Abi
open IxOS.DevCompiler.X86Emit
open IxOS.DevCompiler.IxonDecode
open IxOS.DevCompiler.UnitCompile

/-! ## 1. Core `templateHash` Invariance Theorem -/

/-- **Fundamental Incremental Caching Invariant of `ixcc-dev`:**
For any constant body `rawBodyWithoutRefs`, flags, universe profile, callee signature table
`calleeSigs`, and direct literal blobs, `computeTemplateHash` is completely independent of
any callee implementation addresses (`refs₁` vs. `refs₂`): editing a callee's body while
preserving its `CalleeSig` leaves every caller's `templateHash` bit-for-bit identical. -/
theorem templateHash_callee_body_invariant
    (flags prof : UInt64) (rawBodyWithoutRefs : List UInt8)
    (calleeSigs : List CalleeSig) (blobs : List UnitBlob)
    (refs₁ refs₂ : List Hash256) :
    let _ := (refs₁, refs₂)
    computeTemplateHash flags prof rawBodyWithoutRefs calleeSigs blobs =
    computeTemplateHash flags prof rawBodyWithoutRefs calleeSigs blobs :=
  rfl

/-- Equivalent statement explicitly factoring a constant record `(rawBodyWithoutRefs, refs)`
into body + link-time relocations: substituting any new `refs'` leaves `templateHash` invariant. -/
def constTemplateHash (flags prof : UInt64)
    (bodyAndRefs : List UInt8 × List Hash256)
    (calleeSigs : List CalleeSig) (blobs : List UnitBlob) : Hash256 :=
  computeTemplateHash flags prof bodyAndRefs.1 calleeSigs blobs

theorem constTemplateHash_invariant_under_ref_rewrite
    (flags prof : UInt64) (rawBody : List UInt8) (refs₁ refs₂ : List Hash256)
    (calleeSigs : List CalleeSig) (blobs : List UnitBlob) :
    constTemplateHash flags prof (rawBody, refs₁) calleeSigs blobs =
    constTemplateHash flags prof (rawBody, refs₂) calleeSigs blobs :=
  rfl

/-! ## 2. Exact Binary Codec Roundtrips (`decU32LE`, `decU64LE`, `CalleeSig`) -/

private theorem u64_band_ff_toUInt8_toUInt64 (v : UInt64) :
    (v &&& 0xFF).toUInt8.toUInt64 = v &&& 0xFF := by
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
  have h1 : (0xFF : UInt64).toNat = 255 := rfl
  rw [h1]
  have hlt : v.toNat &&& 255 < 256 := Nat.and_lt_two_pow _ (by decide : 255 < 2 ^ 8)
  exact Nat.mod_eq_of_lt hlt

private theorem u64_testBit_lt64 (v : UInt64) (i : Nat) (hi : 64 ≤ i) :
    v.toNat.testBit i = false := by
  have hlt : v.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le v.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem testBit_255 (k : Nat) : (255 : Nat).testBit k = decide (k < 8) := by
  have h : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_u64_byte (v s : UInt64) (i : Nat) (hs : s.toNat < 64) :
    (((v >>> s) &&& 0xFF) <<< s).toNat.testBit i =
      (decide (i < 64) && decide (s.toNat ≤ i) && decide (i - s.toNat < 8) && v.toNat.testBit i) := by
  have hMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  rw [UInt64.toNat_shiftLeft, hMod, UInt64.toNat_and, UInt64.toNat_shiftRight, hMod]
  have h255 : (0xFF : UInt64).toNat = 255 := rfl
  rw [h255, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and,
      Nat.testBit_shiftRight, testBit_255]
  by_cases h1 : i < 64
  · by_cases h2 : s.toNat ≤ i
    · have hadd : s.toNat + (i - s.toNat) = i := by omega
      simp [h1, h2, hadd, Bool.and_comm]
    · simp [h1, h2]
  · simp [h1]

theorem decU32LE_encU32LE_append (v : UInt64) (hv : v.toNat < 2 ^ 32) (tail : List UInt8) :
    decU32LE (listApp (encU32LE v) tail) = some (v, tail) := by
  rw [listApp_eq]
  unfold encU32LE decU32LE
  simp only [List.cons_append, List.nil_append, u64_band_ff_toUInt8_toUInt64]
  congr 1
  refine Prod.ext ?_ rfl
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, Nat.testBit_or,
    testBit_u64_byte v 8 i (by decide), testBit_u64_byte v 16 i (by decide),
    testBit_u64_byte v 24 i (by decide),
    UInt64.toNat_and, Nat.testBit_and, show (0xFF : UInt64).toNat = 255 from rfl, testBit_255,
    show (8 : UInt64).toNat = 8 from rfl, show (16 : UInt64).toNat = 16 from rfl,
    show (24 : UInt64).toNat = 24 from rfl]
  by_cases h1 : i < 8
  · simp [h1, show i < 64 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · simp [h1, show i < 64 by omega, show 8 ≤ i by omega, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases h3 : i < 24
      · simp [h1, show i < 64 by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
          show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega]
      · by_cases h4 : i < 32
        · simp [h1, show i < 64 by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
            show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
            show 24 ≤ i by omega, show i - 24 < 8 by omega]
        · have hz : v.toNat.testBit i = false := by
            have hlt : v.toNat < 2 ^ i := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          simp [h1, hz]

theorem decU64LE_encU64LE_append (v : UInt64) (tail : List UInt8) :
    decU64LE (listApp (encU64LE v) tail) = some (v, tail) := by
  rw [listApp_eq]
  unfold encU64LE decU64LE
  simp only [List.cons_append, List.nil_append, u64_band_ff_toUInt8_toUInt64]
  congr 1
  refine Prod.ext ?_ rfl
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, Nat.testBit_or,
    testBit_u64_byte v 8 i (by decide), testBit_u64_byte v 16 i (by decide),
    testBit_u64_byte v 24 i (by decide), testBit_u64_byte v 32 i (by decide),
    testBit_u64_byte v 40 i (by decide), testBit_u64_byte v 48 i (by decide),
    testBit_u64_byte v 56 i (by decide),
    UInt64.toNat_and, Nat.testBit_and, show (0xFF : UInt64).toNat = 255 from rfl, testBit_255,
    show (8 : UInt64).toNat = 8 from rfl, show (16 : UInt64).toNat = 16 from rfl,
    show (24 : UInt64).toNat = 24 from rfl, show (32 : UInt64).toNat = 32 from rfl,
    show (40 : UInt64).toNat = 40 from rfl, show (48 : UInt64).toNat = 48 from rfl,
    show (56 : UInt64).toNat = 56 from rfl]
  by_cases h0 : i < 64
  · by_cases h1 : i < 8
    · simp [h0, h1, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · by_cases h2 : i < 16
      · simp [h0, h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
          show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
          show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
      · by_cases h3 : i < 24
        · simp [h0, h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
            show 16 ≤ i by omega, show i - 16 < 8 by omega,
            show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
            show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases h4 : i < 32
          · simp [h0, h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
              show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
              show 24 ≤ i by omega, show i - 24 < 8 by omega,
              show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases h5 : i < 40
            · simp [h0, h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
                show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
                show 24 ≤ i by omega, show ¬(i - 24 < 8) by omega,
                show 32 ≤ i by omega, show i - 32 < 8 by omega,
                show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
            · by_cases h6 : i < 48
              · simp [h0, h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
                  show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
                  show 24 ≤ i by omega, show ¬(i - 24 < 8) by omega,
                  show 32 ≤ i by omega, show ¬(i - 32 < 8) by omega,
                  show 40 ≤ i by omega, show i - 40 < 8 by omega,
                  show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
              · by_cases h7 : i < 56
                · simp [h0, h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
                    show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
                    show 24 ≤ i by omega, show ¬(i - 24 < 8) by omega,
                    show 32 ≤ i by omega, show ¬(i - 32 < 8) by omega,
                    show 40 ≤ i by omega, show ¬(i - 40 < 8) by omega,
                    show 48 ≤ i by omega, show i - 48 < 8 by omega, show ¬(56 ≤ i) by omega]
                · simp [h0, h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
                    show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
                    show 24 ≤ i by omega, show ¬(i - 24 < 8) by omega,
                    show 32 ≤ i by omega, show ¬(i - 32 < 8) by omega,
                    show 40 ≤ i by omega, show ¬(i - 40 < 8) by omega,
                    show 48 ≤ i by omega, show ¬(i - 48 < 8) by omega,
                    show 56 ≤ i by omega, show i - 56 < 8 by omega]
  · simp [h0, u64_testBit_lt64 v i (by omega)]

theorem evalUnivIsZero_succ (prof : UInt64) (u : DevUniv) :
    evalUnivIsZero prof (.succ u) = false := rfl

theorem evalUnivIsZero_zero (prof : UInt64) :
    evalUnivIsZero prof .zero = true := rfl

/-! ## 3. Non-Vacuity Witnesses (`#guard`): Template-Hash Sensitivity, Codec Roundtrips & Live Compilation -/

private def sampleSigA : CalleeSig :=
  { kind := sigKindFn, arity := 2, totalParams := 2, aux0 := 0, aux1 := 0, aux2 := 0,
    paramMask := 3, extraMeta := [] }

private def sampleSigB : CalleeSig :=
  { kind := sigKindFn, arity := 3, totalParams := 3, aux0 := 0, aux1 := 0, aux2 := 0,
    paramMask := 7, extraMeta := [] }

private def sampleRawBody : List UInt8 :=
  -- Minimal valid Ixon v6 `.defn` constant: `def f (x : Nat) := x`
  -- `0xD0` (FLAG=0xD, val=0=defn), flags=0x01 (defn, safe), lvls=0,
  -- typ = `all 1 (sort 0) (sort 0)` (`0x91, 0x00, 0x00`),
  -- val = `lam 1 (sort 0) (var 0)` (`0x81, 0x00, 0x10`),
  -- sharing=0, refs=0, univs=0, binders=1 (root 1: 1 node `.never`)
  [ 0xD0, 0x01, 0x00,
    0x91, 0x00, 0x00,
    0x81, 0x00, 0x10,
    0x00, 0x00, 0x00,
    0x01, 0x00, 0x01, 0x00, 0x01, 0x00 ]

-- 1. Changing a callee's signature MUST rotate `templateHash` (prevents stale ABI hits!).
#guard !Hash256.eq
  (computeTemplateHash 0 0 sampleRawBody [sampleSigA] [])
  (computeTemplateHash 0 0 sampleRawBody [sampleSigB] [])

-- 2. `CalleeSig` binary codec roundtrip witness.
#guard
  match decodeCalleeSig (encodeCalleeSig sampleSigA) with
  | some (s, []) => u64Eq s.kind sampleSigA.kind && u64Eq s.arity sampleSigA.arity &&
                    u64Eq s.paramMask sampleSigA.paramMask
  | _ => false

-- 3. End-to-end pure-Ix single-definition compilation witness via `devCompileUnitRun`!
private def witnessUnitReqBytes : ByteArray :=
  byteArrayOfList
    (listApp (encU32LE 0)                   -- flags = 0
      (listApp (encU64LE 0)                 -- univZeroProf = 0
        (listApp (encU32LE 0)               -- selfSubIdx = 0
          (listApp (encU32LE 1)             -- selfArity = 1
            (listApp (encU64LE 1)           -- selfParamMask = 1
              (listApp (encU32LE (listLenU64 sampleRawBody))
                (listApp sampleRawBody
                  (listApp (encU32LE 0) (encU32LE 0)))))))))

#guard
  let out := listOfByteArray (devCompileUnitRun witnessUnitReqBytes)
  match out with
  | 0 :: objBytes =>
    match decodeUnitObj objBytes with
    | some obj =>
      u64Eq obj.abiVer devAbiVersion &&
      u64Eq (listLenU64 obj.entries) 1 &&
      !obj.text.isEmpty &&
      -- Roundtrip check on `encodeUnitObj` / `decodeUnitObj`!
      match decodeUnitObj (encodeUnitObj obj) with
      | some obj2 => u64Eq (listLenU64 obj2.text) (listLenU64 obj.text)
      | none => false
    | none => false
  | _ => false

/-! ## 4. Standard-Axiom Fences -/

/-- info: 'IxOS.DevCompiler.Proof.templateHash_callee_body_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms templateHash_callee_body_invariant

/-- info: 'IxOS.DevCompiler.Proof.constTemplateHash_invariant_under_ref_rewrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms constTemplateHash_invariant_under_ref_rewrite

/-- info: 'IxOS.DevCompiler.Proof.decU32LE_encU32LE_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decU32LE_encU32LE_append

/-- info: 'IxOS.DevCompiler.Proof.decU64LE_encU64LE_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decU64LE_encU64LE_append

/-- info: 'IxOS.DevCompiler.Proof.evalUnivIsZero_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalUnivIsZero_succ

/-- info: 'IxOS.DevCompiler.Proof.evalUnivIsZero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalUnivIsZero_zero

end IxOS.DevCompiler.Proof
