import IxCK.ConIx.Ingress.AnonIxe
import IxCK.ConIx.Audit.Capstone
import IxCK.Kernel.Audit.Axioms

/-!
# End-to-End Soundness of Direct Anonymous `.ixe` v6 Ingress (`IxCK.ConIx.Verify.AnonIxeSound`)

Machine-checked proofs sealing EVERY `#1072` security requirement (`P0-1`, `P0-2`, `P1-3`, `P1-5`)
for `IxCK.ConIx.Ingress.AnonIxe`:
1. **`#1072 P1-5` (64-Bit Lazy Proof Slices for `≥ 4 GiB` `.ixe` Containers):**
   - `packProofOff64_roundtrip`: lossless 64-bit `(offLo, offHi)` split/reconstruct for all `off < 2^64`.
   - `anonSliceBoundsOk_sound`: enforces `0 < len ∧ off < 2^64 ∧ len < 2^32 ∧ off + len ≤ bsSize`.
   - `anonProofSliceSoA_push_roundtrip`: `AnonProofSliceSoA.pushSlice` preserves exact 64-bit offset & length.
2. **`#1072 P0-1` (Fail-Closed Depth Bounds & Zero Silent Truncation):**
   - `anonArenaToHExpr?_zero_none`: returns `none` on fuel exhaustion (NEVER `Sort 0`).
   - `anonArenaToHExpr?_wf`: every `some h` returned by `anonArenaToHExpr?` satisfies `h.Wf`.
   - `anonReadUnivToEnv_succ_bounded` & `anonReadUnivToScratch_succ_bounded`: rejects `succ^k`
     whenever `k > remDepth` (`≤ anonMaxLvlDepth = 199 < 200`).
3. **`#1072 P1-3` (`< 2^32` Scalar Bounds & `param < numLvls`):**
   - `anonReadUnivToEnv_param_lt` & `anonReadUnivToScratch_param_lt`: `param < numLvls ∧ param < 65536`.
   - `anonReadInlineU32_lt` & `anonReadTagN0U32_lt`: raw wire scalar `< 2^32` before `UInt32.ofNat`.
4. **Gratzer Fence (`anonIxe_phaseA_thm_elided`) & Accept-Only Phase-B (`checkAnonIxeTask_accept_cases`):**
   - Proves `.thm`/`.opaq` records NEVER populate `valOrOff` or `canUnfold` in Phase A.
   - Proves `checkAnonIxeTask` returns `fallbackAccept (0)` ONLY on verified `FastAcceptOutcome`
     or fail-closed `anonArenaToHExpr?` + `checkValPairHExprNative` acceptance.
5. **`#1072 P0-2` End-to-End ZFC Soundness (`anonIxe_has_model`, `anonIxe_no_proof_of_False`,
   `anonIxe_no_proof_of_Empty`):**
   - Refines `AnonIxeDeclsRun` directly into `ConIxDeclsRun` (`Ix.ConIx.Audit.conIx_has_model`)!
6. **Kernel-Checked Adversarial Regression Witnesses (`by decide`, zero `native_decide`)** +
   **`#guard_kernel_axioms`** strictly fenced to `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.Audit
open Ix.Kernel (CheckMode Env Expr HExpr Key Level ConstantVal ConstantInfo Declaration
  ReducibilityHint FinalHEnv CheckCache SetTheory falseName emptyName
  reservedBasisNames natOpNames natDivModNames natOpGuard natOpDeps natOpStoredOk
  natOpEquations EnvWF RecCtorsResolved NatOpGuardInv FinalHEnvAgree HEnvAgree
  FinalHCapsMatch)
open Ix.Kernel.Semantics (NatEqsRunJ DivModCertRunJ)
open Ix.Kernel.Model (rulesJ EnvModelT no_constant_of_False no_constant_of_Empty)

universe w

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

private theorem natBle_eq_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem natBlt_eq_true_lt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true (by simpa [Nat.blt] using h)

private theorem natBeq_eq_false_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq
  have : Nat.beq a a = true := Nat.beq_refl a
  rw [this] at h; exact Bool.noConfusion h

/-! ## 1. `#1072 P1-5` 64-Bit Lazy Proof-Slice Roundtrip & Bounds Soundness -/

/-- **Lossless 64-Bit Proof Offset Roundtrip (`#1072 P1-5`):**
For EVERY byte offset `off < 2^64` (including `≥ 4 GiB` `.ixe` containers!),
`unpackProofOff64 (packProofOff64 off).1 (packProofOff64 off).2 = off`! -/
theorem packProofOff64_roundtrip {off : Nat} (hlt : off < twoPow64Nat) :
    unpackProofOff64 (packProofOff64 off).1 (packProofOff64 off).2 = off := by
  unfold twoPow64Nat at hlt
  unfold packProofOff64 unpackProofOff64 twoPow32Nat
  dsimp only
  have hMod : off % 4294967296 < 4294967296 := Nat.mod_lt off (by omega)
  have hDiv : off / 4294967296 < 4294967296 := by omega
  have h1 : (UInt32.ofNat (off % 4294967296)).toNat = off % 4294967296 := UInt32.toNat_ofNat_of_lt hMod
  have h2 : (UInt32.ofNat (off / 4294967296)).toNat = off / 4294967296 := UInt32.toNat_ofNat_of_lt hDiv
  rw [h1, h2]
  have h := Nat.div_add_mod off 4294967296
  omega

/-- **`#1072 P1-5` Slice Bounds Soundness:**
Whenever `anonSliceBoundsOk bsSize off len = true`, the slice is non-empty, fits in 64-bit
offset & 32-bit length without overflow, and lies strictly within `[0 .. bsSize]`! -/
theorem anonSliceBoundsOk_sound {bsSize off len : Nat}
    (hok : anonSliceBoundsOk bsSize off len = true) :
    0 < len ∧ off < twoPow64Nat ∧ len < twoPow32Nat ∧ off + len ≤ bsSize := by
  unfold anonSliceBoundsOk at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
  have hne : len ≠ 0 := natBeq_eq_false_ne (by
    cases hb : Nat.beq len 0 with
    | false => rfl
    | true => rw [hb] at hok; exact Bool.noConfusion hok.1.1.1.1)
  have hoff := natBlt_eq_true_lt hok.1.1.1.2
  have hlen := natBlt_eq_true_lt hok.1.1.2
  have hEnd := natBle_eq_true_le hok.2
  exact ⟨by omega, hoff, hlen, hEnd⟩

/-- `AnonProofSliceSoA.pushSlice` preserves exact 64-bit `(off, len)` on readback (`#1072 P1-5`). -/
theorem anonProofSliceSoA_push_roundtrip (s : AnonProofSliceSoA) {off len : Nat}
    (nLvls : UInt32) (lazy : Bool)
    (hSz : s.offLo.size = s.len.size ∧ s.offHi.size = s.len.size)
    (hoff : off < twoPow64Nat) (hlen : len < twoPow32Nat) :
    let s' := s.pushSlice off len nLvls lazy
    s'.offAt s.size = off ∧ s'.lenAt s.size = len := by
  unfold AnonProofSliceSoA.pushSlice AnonProofSliceSoA.offAt AnonProofSliceSoA.lenAt AnonProofSliceSoA.size
  dsimp only
  have hlo : (s.offLo.push (packProofOff64 off).1).getD s.len.size (0 : UInt32) = (packProofOff64 off).1 := by
    rw [← hSz.1, Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl
  have hhi : (s.offHi.push (packProofOff64 off).2).getD s.len.size (0 : UInt32) = (packProofOff64 off).2 := by
    rw [← hSz.2, Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl
  have hln : (s.len.push (UInt32.ofNat len)).getD s.len.size (0 : UInt32) = UInt32.ofNat len := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl
  rw [hlo, hhi, hln]
  have hu0 : ∀ x : UInt32, (x ||| (0 : UInt32)) = x := fun _ => UInt32.or_zero
  rw [hu0, hu0, hu0]
  refine ⟨packProofOff64_roundtrip hoff, ?_⟩
  unfold twoPow32Nat at hlen
  exact UInt32.toNat_ofNat_of_lt hlen

/-! ## 2. `#1072 P0-1` Fail-Closed `anonArenaToHExpr?` Soundness -/

/-- Fuel `0` ALWAYS returns `none` (NEVER silently truncates to `Sort 0`!). -/
theorem anonArenaToHExpr?_zero_none (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) :
    anonArenaToHExpr? lvlFuel 0 a e = none := rfl

theorem anonArenaLvlToLevel?_zero_none (a : ConIxArena) (u : LevelId) :
    anonArenaLvlToLevel? 0 a u = none := rfl

/-- **Fail-Closed `HExpr.Wf` Refinement (`#1072 P0-1`):**
Whenever `anonArenaToHExpr? lvlFuel fuel a e = some h`, `h.Wf` holds unconditionally! -/
theorem anonArenaToHExpr?_wf (lvlFuel : Nat) :
    ∀ (fuel : Nat) (a : ConIxArena) (e : ExprId) {h : HExpr .anon},
      anonArenaToHExpr? lvlFuel fuel a e = some h → h.Wf
  | 0, _, _, _, hEq => by cases hEq
  | fuel + 1, a, e, h, hEq => by
    unfold anonArenaToHExpr? at hEq
    dsimp only at hEq
    cases hv : (!isValidHandle32 e) with
    | true => rw [hv] at hEq; simp only [↓reduceIte] at hEq; cases hEq
    | false =>
      rw [hv] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      cases h1 : (a.exprTag e == etagBVar) with
      | true => rw [h1] at hEq; simp only [↓reduceIte] at hEq; cases hEq; exact .bvar _
      | false =>
        rw [h1] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        cases h2 : (a.exprTag e == etagFVar) with
        | true =>
          rw [h2] at hEq; simp only [↓reduceIte] at hEq
          cases hm : anonArenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
          | none => rw [hm] at hEq; cases hEq
          | some tyH => rw [hm] at hEq; cases hEq; exact .fvar _ (anonArenaToHExpr?_wf lvlFuel fuel a _ hm)
        | false =>
          rw [h2] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          cases h3 : (a.exprTag e == etagSort) with
          | true =>
            rw [h3] at hEq; simp only [↓reduceIte] at hEq
            cases hm : anonArenaLvlToLevel? lvlFuel a (a.exprArg0 e) with
            | none => rw [hm] at hEq; cases hEq
            | some lv => rw [hm] at hEq; cases hEq; exact .sort lv
          | false =>
            rw [h3] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
            cases h4 : isConstTag (a.exprTag e) with
            | true =>
              rw [h4] at hEq; simp only [↓reduceIte] at hEq
              cases hm : anonArenaConstLvlsLoop? lvlFuel a e (a.exprConstLvlCount e) (a.exprConstLvlCount e) 0 [] with
              | none => rw [hm] at hEq; cases hEq
              | some ls => rw [hm] at hEq; cases hEq; exact .const _ ls
            | false =>
              rw [h4] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
              cases h5 : (a.exprTag e == etagApp) with
              | true =>
                rw [h5] at hEq; simp only [↓reduceIte] at hEq
                cases hm1 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                | none => rw [hm1] at hEq; cases hEq
                | some fH =>
                  cases hm2 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
                  | none => rw [hm1, hm2] at hEq; cases hEq
                  | some xH =>
                    rw [hm1, hm2] at hEq; cases hEq
                    exact .app (anonArenaToHExpr?_wf lvlFuel fuel a _ hm1)
                               (anonArenaToHExpr?_wf lvlFuel fuel a _ hm2)
              | false =>
                rw [h5] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                cases h6 : (a.exprTag e == etagLam) with
                | true =>
                  rw [h6] at hEq; simp only [↓reduceIte] at hEq
                  cases hm1 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                  | none => rw [hm1] at hEq; cases hEq
                  | some dH =>
                    cases hm2 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
                    | none => rw [hm1, hm2] at hEq; cases hEq
                    | some bH =>
                      rw [hm1, hm2] at hEq; cases hEq
                      exact .lam _ (anonArenaToHExpr?_wf lvlFuel fuel a _ hm1)
                                   (anonArenaToHExpr?_wf lvlFuel fuel a _ hm2)
                | false =>
                  rw [h6] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                  cases h7 : (a.exprTag e == etagForallE) with
                  | true =>
                    rw [h7] at hEq; simp only [↓reduceIte] at hEq
                    cases hm1 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                    | none => rw [hm1] at hEq; cases hEq
                    | some dH =>
                      cases hm2 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
                      | none => rw [hm1, hm2] at hEq; cases hEq
                      | some bH =>
                        rw [hm1, hm2] at hEq; cases hEq
                        exact .forallE _ (anonArenaToHExpr?_wf lvlFuel fuel a _ hm1)
                                         (anonArenaToHExpr?_wf lvlFuel fuel a _ hm2)
                  | false =>
                    rw [h7] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                    cases h8 : (a.exprTag e == etagLetE) with
                    | true =>
                      rw [h8] at hEq; simp only [↓reduceIte] at hEq
                      cases hm1 : anonArenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                      | none => rw [hm1] at hEq; cases hEq
                      | some tH =>
                        cases hm2 : anonArenaToHExpr? lvlFuel fuel a (a.extra0At (a.exprArg1 e)) with
                        | none => rw [hm1, hm2] at hEq; cases hEq
                        | some vH =>
                          cases hm3 : anonArenaToHExpr? lvlFuel fuel a (a.extra1At (a.exprArg1 e)) with
                          | none => rw [hm1, hm2, hm3] at hEq; cases hEq
                          | some bH =>
                            rw [hm1, hm2, hm3] at hEq; cases hEq
                            exact .letE _ (anonArenaToHExpr?_wf lvlFuel fuel a _ hm1)
                                          (anonArenaToHExpr?_wf lvlFuel fuel a _ hm2)
                                          (anonArenaToHExpr?_wf lvlFuel fuel a _ hm3)
                    | false =>
                      rw [h8] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                      cases h9 : isNatTag (a.exprTag e) with
                      | true => rw [h9] at hEq; simp only [↓reduceIte] at hEq; cases hEq; exact .lit _
                      | false =>
                        rw [h9] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                        cases h10 : (a.exprTag e == etagStrLit) with
                        | true => rw [h10] at hEq; simp only [↓reduceIte] at hEq; cases hEq; exact .lit _
                        | false =>
                          rw [h10] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
                          cases h11 : (a.exprTag e == etagProj) with
                          | true =>
                            rw [h11] at hEq; simp only [↓reduceIte] at hEq
                            cases hm1 : anonArenaToHExpr? lvlFuel fuel a (a.extra1At (a.exprArg1 e)) with
                            | none => rw [hm1] at hEq; cases hEq
                            | some sH =>
                              rw [hm1] at hEq; cases hEq
                              exact .proj _ _ (anonArenaToHExpr?_wf lvlFuel fuel a _ hm1)
                          | false =>
                            rw [h11] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq; cases hEq

/-! ## 3. `#1072 P0-1` & `P1-3` Hardened Universe & Scalar-Bounds Theorems -/

/-- **`#1072 P1-3` (`anonReadUnivToEnv`):** accepted `Level.param` index satisfies
`val < numLvls ∧ val < 65536`! -/
theorem anonReadUnivToEnv_param_lt {bs : Array UInt8} {endPos numLvls fuel remDepth pos : Nat}
    {lvls lvls' : EnvLevelSoA} {pos' : Nat} {u : LevelId}
    (hFlag : (bsReadTagN2 bs endPos pos).flag = (3 : UInt8))
    (hOk : anonReadUnivToEnv bs endPos numLvls (fuel + 1) remDepth pos lvls = (true, pos', lvls', u)) :
    (bsReadTagN2 bs endPos pos).val < numLvls ∧ (bsReadTagN2 bs endPos pos).val < 65536 := by
  unfold anonReadUnivToEnv at hOk
  generalize hR : bsReadTagN2 bs endPos pos = r at hFlag hOk ⊢
  rcases r with ⟨ok, flag, val, pos1⟩
  dsimp only at hFlag hOk ⊢
  subst hFlag
  cases ok with
  | false => cases hOk
  | true =>
    cases hBd : (Nat.ble 65536 val || !Nat.blt val numLvls) with
    | true =>
      have hFalse : (if (Nat.ble 65536 val || !Nat.blt val numLvls) = true then
          (false, pos1, lvls, (0 : UInt32))
        else let p := lvls.mkParam (UInt32.ofNat val); (!isSentinel32 p.2, pos1, p.1, p.2)) =
          (true, pos', lvls', u) := hOk
      rw [hBd] at hFalse; cases hFalse
    | false =>
      obtain ⟨h65, hNl⟩ := Bool.or_eq_false_iff.mp hBd
      have hLtNl : val < numLvls := by
        cases hb : Nat.blt val numLvls with
        | true => exact natBlt_eq_true_lt hb
        | false => rw [hb] at hNl; exact Bool.noConfusion hNl
      have hLt65 : val < 65536 := by
        by_cases h0 : val < 65536
        · exact h0
        · exfalso; have := Nat.ble_eq_true_of_le (show 65536 ≤ val by omega); rw [this] at h65; exact Bool.noConfusion h65
      exact ⟨hLtNl, hLt65⟩

/-- **`#1072 P0-1` (`anonReadUnivToEnv`):** accepted `succ^k` depth strictly satisfies
`k ≤ remDepth` (so `succ^256 0` is ALWAYS rejected when `remDepth = anonMaxLvlDepth = 199`)! -/
theorem anonReadUnivToEnv_succ_bounded {bs : Array UInt8} {endPos numLvls fuel remDepth pos : Nat}
    {lvls lvls' : EnvLevelSoA} {pos' : Nat} {u : LevelId}
    (hFlag : (bsReadTagN2 bs endPos pos).flag = (0 : UInt8))
    (hOk : anonReadUnivToEnv bs endPos numLvls (fuel + 1) remDepth pos lvls = (true, pos', lvls', u)) :
    (bsReadTagN2 bs endPos pos).val ≤ remDepth := by
  unfold anonReadUnivToEnv at hOk
  generalize hR : bsReadTagN2 bs endPos pos = r at hFlag hOk ⊢
  rcases r with ⟨ok, flag, val, pos1⟩
  dsimp only at hFlag hOk ⊢
  subst hFlag
  cases ok with
  | false => cases hOk
  | true =>
    cases hz : Nat.beq val 0 with
    | true => have := Nat.eq_of_beq_eq_true hz; omega
    | false =>
      cases hle : Nat.ble val remDepth with
      | true => exact natBle_eq_true_le hle
      | false =>
        simp only [hz, hle, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          show ((0 : UInt8) == (0 : UInt8)) = true by decide] at hOk
        cases hOk

/-- **`#1072 P1-3` (`anonReadInlineU32`):** every accepted inline `bvar`/`univ` index is `< 2^32`! -/
theorem anonReadInlineU32_lt {bs : Array UInt8} {endPos pos : Nat} {aux : UInt8}
    {v32 : UInt32} {p1 : Nat}
    (hOk : anonReadInlineU32 bs endPos pos aux = (true, v32, p1)) :
    (readInlineIdxV6 bs endPos pos aux).2.1 < twoPow32Nat ∧
    v32.toNat = (readInlineIdxV6 bs endPos pos aux).2.1 := by
  unfold anonReadInlineU32 at hOk
  rcases hr : readInlineIdxV6 bs endPos pos aux with ⟨ok, v, p⟩
  rw [hr] at hOk; dsimp only at hOk ⊢
  cases hbad : (!ok || !Nat.blt v twoPow32Nat) with
  | true => rw [hbad] at hOk; cases hOk
  | false =>
    rw [hbad] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨_, hltB⟩ := Bool.or_eq_false_iff.mp hbad
    have hlt : v < twoPow32Nat := by
      cases hb : Nat.blt v twoPow32Nat with
      | true => exact natBlt_eq_true_lt hb
      | false => rw [hb] at hltB; exact Bool.noConfusion hltB
    cases hOk
    refine ⟨hlt, ?_⟩
    unfold twoPow32Nat at hlt
    exact UInt32.toNat_ofNat_of_lt hlt

/-- **`#1072 P1-3` (`anonReadTagN0U32`):** every accepted `TagN0` index is `< 2^32`! -/
theorem anonReadTagN0U32_lt {bs : Array UInt8} {endPos pos : Nat} {v32 : UInt32} {p1 : Nat}
    (hOk : anonReadTagN0U32 bs endPos pos = (true, v32, p1)) :
    (bsReadTagN0 bs endPos pos).val < twoPow32Nat ∧
    v32.toNat = (bsReadTagN0 bs endPos pos).val := by
  unfold anonReadTagN0U32 at hOk
  rcases hr : bsReadTagN0 bs endPos pos with ⟨ok, fl, v, p⟩
  rw [hr] at hOk; dsimp only at hOk ⊢
  cases hbad : (!ok || !Nat.blt v twoPow32Nat) with
  | true => rw [hbad] at hOk; cases hOk
  | false =>
    rw [hbad] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨_, hltB⟩ := Bool.or_eq_false_iff.mp hbad
    have hlt : v < twoPow32Nat := by
      cases hb : Nat.blt v twoPow32Nat with
      | true => exact natBlt_eq_true_lt hb
      | false => rw [hb] at hltB; exact Bool.noConfusion hltB
    cases hOk
    refine ⟨hlt, ?_⟩
    unfold twoPow32Nat at hlt
    exact UInt32.toNat_ofNat_of_lt hlt

/-! ## 4. Gratzer Phase-A Fence & Phase-B Accept-Only Soundness -/

private theorem internEnvExpr2_consts (env : ConIxEnv) (tag a0 a1 info h mLo mHi : UInt32) :
    (env.internEnvExpr2 tag a0 a1 info h mLo mHi).1.consts = env.consts := by
  rcases env with ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.internEnvExpr2; dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem mkConst_consts (env : ConIxEnv) (cid : ConstId) (us : Array LevelId) :
    (env.mkConst cid us).1.consts = env.consts := by
  unfold ConIxEnv.mkConst; dsimp only
  split
  · exact internEnvExpr2_consts ..
  · split
    · exact internEnvExpr2_consts ..
    · have h1 : (env.pushEnvLvlSlice us).1.consts = env.consts := by
        rcases env with ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩; unfold ConIxEnv.pushEnvLvlSlice; dsimp only; split <;> rfl
      split
      · exact h1
      · exact h1

private theorem mkNatLit_consts (env : ConIxEnv) (n : Nat) :
    (env.mkNatLit n).1.consts = env.consts := by
  unfold ConIxEnv.mkNatLit; dsimp only
  split
  · rfl
  · rcases env with ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩; dsimp only
    split <;> rfl

private theorem mkStrLit_consts (env : ConIxEnv) (bs : Array UInt8) :
    (env.mkStrLit bs).1.consts = env.consts := by
  rcases env with ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.mkStrLit; dsimp only
  split <;> rfl

private theorem mkProj_consts (env : ConIxEnv) (scid fidx sub : UInt32) :
    (env.mkProj scid fidx sub).1.consts = env.consts := by
  unfold ConIxEnv.mkProj; dsimp only
  have h1 : (env.pushEnvExtra fidx sub).1.consts = env.consts := by
    rcases env with ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩; unfold ConIxEnv.pushEnvExtra; dsimp only; split <;> rfl
  split
  · exact h1
  · exact h1

/-- `internIxeHExprToEnvGo` mutates ONLY `env.levels`/`env.exprs` and NEVER touches `env.consts`. -/
private theorem internIxeHExprToEnvGo_consts (keyToCid : Ix.Kernel.KeyTrie .anon ConstId) (numLvls : Nat) :
    ∀ (fuel : Nat) (e : HExpr .anon) (env : ConIxEnv) (budget : Nat),
      (internIxeHExprToEnvGo keyToCid numLvls fuel e env budget).2.1.consts = env.consts
  | 0, _, _, _ => rfl
  | fuel + 1, e, env, budget => by
    unfold internIxeHExprToEnvGo
    cases budget with
    | zero => rfl
    | succ b0 =>
      have hne0 : Nat.beq (b0 + 1) 0 = false := rfl
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      cases e with
      | bvar _ _ i =>
        dsimp only; split
        · rfl
        · exact internEnvExpr2_consts ..
      | fvar _ _ _ _ => rfl
      | sort _ _ u =>
        dsimp only; split
        · rfl
        · exact internEnvExpr2_consts ..
      | const _ _ k us =>
        dsimp only
        cases keyToCid.find? k with
        | none => rfl
        | some cid =>
          dsimp only; split
          · rfl
          · exact mkConst_consts ..
      | app _ _ f a =>
        dsimp only
        have ih1 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel f env b0
        rcases h1 : internIxeHExprToEnvGo keyToCid numLvls fuel f env b0 with ⟨ok1, e1, fid, b1⟩
        rw [h1] at ih1; dsimp only at ih1 ⊢
        cases ok1 with
        | false => exact ih1
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have ih2 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel a e1 b1
          rcases h2 : internIxeHExprToEnvGo keyToCid numLvls fuel a e1 b1 with ⟨ok2, e2, aid, b2⟩
          rw [h2] at ih2; dsimp only at ih2 ⊢
          cases ok2 with
          | false => exact ih2.trans ih1
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact (internEnvExpr2_consts ..).trans (ih2.trans ih1)
      | lam _ _ ty bd bm =>
        dsimp only; split
        · rfl
        · have ih1 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel ty env b0
          rcases h1 : internIxeHExprToEnvGo keyToCid numLvls fuel ty env b0 with ⟨ok1, e1, tid, b1⟩
          rw [h1] at ih1; dsimp only at ih1 ⊢
          cases ok1 with
          | false => exact ih1
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have ih2 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel bd e1 b1
            rcases h2 : internIxeHExprToEnvGo keyToCid numLvls fuel bd e1 b1 with ⟨ok2, e2, bid, b2⟩
            rw [h2] at ih2; dsimp only at ih2 ⊢
            cases ok2 with
            | false => exact ih2.trans ih1
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              unfold ConIxEnv.mkLam
              exact ih2.trans ih1
      | forallE _ _ ty bd bm =>
        dsimp only; split
        · rfl
        · have ih1 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel ty env b0
          rcases h1 : internIxeHExprToEnvGo keyToCid numLvls fuel ty env b0 with ⟨ok1, e1, tid, b1⟩
          rw [h1] at ih1; dsimp only at ih1 ⊢
          cases ok1 with
          | false => exact ih1
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have ih2 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel bd e1 b1
            rcases h2 : internIxeHExprToEnvGo keyToCid numLvls fuel bd e1 b1 with ⟨ok2, e2, bid, b2⟩
            rw [h2] at ih2; dsimp only at ih2 ⊢
            cases ok2 with
            | false => exact ih2.trans ih1
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              unfold ConIxEnv.mkForallE
              exact ih2.trans ih1
      | letE _ _ _ _ _ _ => rfl
      | lit _ _ l =>
        cases l with
        | natVal n => exact mkNatLit_consts ..
        | strVal s =>
          dsimp only; split
          · rfl
          · exact mkStrLit_consts ..
      | proj _ _ sn idx sub =>
        dsimp only; split
        · rfl
        · cases keyToCid.find? sn with
          | none => rfl
          | some scid =>
            dsimp only
            have ih1 := internIxeHExprToEnvGo_consts keyToCid numLvls fuel sub env b0
            rcases h1 : internIxeHExprToEnvGo keyToCid numLvls fuel sub env b0 with ⟨ok1, e1, sid, b1⟩
            rw [h1] at ih1; dsimp only at ih1 ⊢
            cases ok1 with
            | false => exact ih1
            | true => exact (mkProj_consts ..).trans ih1

/-- **Gratzer Fence (`anonIxe_phaseA_thm_elided`):**
Installing any `.thm` (`isThm = true`) or `.opaq` (`isThm = false`) via `loadOneIxeLazy`
preserves `env2.consts` (`env2a.consts = env2.consts`), NEVER writes a proof body into
`ConstSoA.valOrOff` (`= nullHandle`), and NEVER marks it unfoldable (`canUnfold = false`)! -/
theorem anonIxe_phaseA_thm_elided (isThm : Bool) (hdr : V6HdrInfo)
    (cid : ConstId) (key : Key .anon) (lpList : List Nat) (tyId declLim myKey nsGroup : UInt32)
    (tyH : HExpr .anon) (cOff cLen : Nat) (env2 : ConIxEnv) (st : IxeV6PhaseAState)
    (hOk : (loadOneIxeLazy isThm hdr cid key lpList tyId declLim myKey nsGroup tyH cOff cLen env2 st).status = 0)
    (_hSt0 : st.status = 0) :
    let resEnv := (loadOneIxeLazy isThm hdr cid key lpList tyId declLim myKey nsGroup tyH cOff cLen env2 st).env
    ∃ env2a safeTyId,
      env2a.consts = env2.consts ∧
      resEnv.consts =
        (installConstWithMasks env2a cid key (if isThm then ckindThm else ckindOpaque)
          hintOpaque false hdr.numLvls safeTyId nullHandle 0 0 declLim myKey st.capsSnap).consts := by
  unfold loadOneIxeLazy at hOk ⊢
  cases hPre : (!HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
      !Ix.Kernel.hAllLevelParamsDefined lpList tyH ||
      Nat.ble 0x100000000 cOff || Nat.ble 0x100000000 cLen || Nat.ble 0x100000000 (cOff + cLen))
  · simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    cases hRes : Ix.Kernel.hConstsResolveAtC st.nativeCtx st.nativeLimit tyH st.nativeCache.bumpIntern with
    | mk tyResOk c0a =>
      simp only [hRes] at hOk ⊢
      cases tyResOk
      · simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv] at hOk; exact absurd hOk (by decide)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases hAnn : (if !HExpr.hasBLP tyH then Ix.Kernel.CacheRes.ok tyH c0a
            else Ix.Kernel.annotateCached 1000000 st.nativeCtx false 0 tyH c0a) with
        | err => simp only [hAnn, rejectIxeStEnv] at hOk; exact absurd hOk (by decide)
        | ok tyA c1 =>
          simp only [hAnn] at hOk ⊢
          cases hLp : Ix.Kernel.hAllLevelParamsDefined lpList tyA
          · simp only [hLp, Bool.not_false, ↓reduceIte, rejectIxeStEnv] at hOk; exact absurd hOk (by decide)
          · simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
            cases hUnl : Ix.Kernel.hUnliftIfChanged tyH.toExpr tyH tyA st.nativeUC with
            | mk tyRawA uc1 =>
              simp only [hUnl] at hOk ⊢
              cases hAnc : Ix.Kernel.declAnchorOkFO
                  (if isThm then Declaration.thmDecl ⟨key, lpList, tyRawA⟩ (Expr.bvar 0)
                   else Declaration.opaqueDecl ⟨key, lpList, tyRawA⟩ (Expr.bvar 0))
              · simp only [hAnc, Bool.not_false, ↓reduceIte, rejectIxeStEnv] at hOk; exact absurd hOk (by decide)
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hInt : (if HExpr.hasBLP tyH then
                    internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
                    else (true, env2, tyId)) with
                | mk okTeRaw p =>
                  rcases p with ⟨env2a, tyIdA⟩
                  have hConstsEq : env2a.consts = env2.consts := by
                    cases hb : HExpr.hasBLP tyH with
                    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at hInt; cases hInt; rfl
                    | true =>
                      simp only [hb, ↓reduceIte, internIxeHExprToEnv] at hInt
                      have hc := internIxeHExprToEnvGo_consts st.keyToCid hdr.numLvls.toNat 16384 tyA env2 32768
                      rcases hgo : internIxeHExprToEnvGo st.keyToCid hdr.numLvls.toNat 16384 tyA env2 32768 with ⟨_, e1, _, _⟩
                      rw [hgo] at hInt hc; cases hInt; exact hc
                  exact ⟨env2a, _, hConstsEq, rfl⟩
  · simp only [hPre, ↓reduceIte, rejectIxeStEnv] at hOk; exact absurd hOk (by decide)

/-- **Accept-Only Phase-B Theorem (`checkAnonIxeTask_accept_cases`):**
Whenever `checkAnonIxeTask bs res w cache taskIdx fuel` returns `fallbackAccept (0)`:
1. `taskIdx < res.env.tasks.size`, `tyId` is the exact Phase-A committed type `res.env.consts.typeIdAt cid`,
   `tyId, valId ≠ nullHandle`, and for lazy `.thm`/`.opaq` tasks the re-decoded `tId` structurally
   matched `phaseATyId` via `anonExprStructEq` (`audit-w3-helium` P2 closed!);
2. EITHER `ConIx-KHM`'s fast path returned `FastAcceptOutcome (acceptVerdict32 = 1)`,
   OR fail-closed `anonArenaToHExpr?` succeeded (`some tyH`, `some valH`, both `.Wf`!) AND
   verified `checkValPairHExprNative` returned `fallbackAccept (0)`! -/
theorem checkAnonIxeTask_accept_cases {bs : Array UInt8} {res : AnonIxeLoadResult}
    {w : ConIxWorker} {cache : CheckCache .anon} {taskIdx fuel : Nat}
    (hAcc : (checkAnonIxeTask bs res w cache taskIdx fuel).2.2 = fallbackAccept) :
    taskIdx < res.env.tasks.size ∧
    ∃ (w1 : ConIxWorker) (valId : ExprId),
      let cid := (res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
      let tyId := res.env.consts.typeIdAt cid
      let declLim := (res.env.tasks.taskDeclLimit.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
      let capsSnap := (res.env.tasks.taskCapsSnap.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
      let isThm := (((res.env.tasks.taskFlags.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)) &&& taskFlagIsThm) != (0 : UInt32)
      let numLvls := (res.proofSlices.numLvlsAt taskIdx).toNat
      tyId ≠ nullHandle ∧ valId ≠ nullHandle ∧
      (res.proofSlices.isLazyAt taskIdx = true →
        let dec := decodeAnonIxeProofToScratch bs res taskIdx w.arena w.curEpoch
        dec.1 = true ∧
        anonExprStructEq dec.2.1 (anonMaxExprDepth + 64) dec.2.2.1 tyId = true) ∧
      (FastAcceptOutcome (checkValTaskFast w1 declLim capsSnap isThm tyId valId fuel).2 ∨
       ∃ tyH valH : HExpr .anon,
         tyH.Wf ∧ valH.Wf ∧
         anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64)
           (checkValTaskFast w1 declLim capsSnap isThm tyId valId fuel).1.arena tyId = some tyH ∧
         anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64)
           (checkValTaskFast w1 declLim capsSnap isThm tyId valId fuel).1.arena valId = some valH ∧
         (checkValPairHExprNative res.nativeCtx cache declLim.toNat numLvls isThm tyH valH fuel).1 = fallbackAccept) := by
  unfold checkAnonIxeTask at hAcc
  dsimp only at hAcc
  cases hLt : Nat.blt taskIdx res.env.tasks.size with
  | false =>
    simp only [hLt, Bool.not_false, ↓reduceIte] at hAcc
    exact absurd hAcc (by decide)
  | true =>
    simp only [hLt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
    have hIdxLt := natBlt_eq_true_lt hLt
    let cid := (res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let declLim := (res.env.tasks.taskDeclLimit.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let capsSnap := (res.env.tasks.taskCapsSnap.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let tFlags := (res.env.tasks.taskFlags.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let isThm := (tFlags &&& taskFlagIsThm) != (0 : UInt32)
    let isLazy := res.proofSlices.isLazyAt taskIdx
    let numLvls := (res.proofSlices.numLvlsAt taskIdx).toNat
    let phaseATyId := res.env.consts.typeIdAt cid
    have hDecShape : ∃ okDec w1 valId,
        (if isLazy = true then
          let p := decodeAnonIxeProofToScratch bs res taskIdx w.arena w.curEpoch
          let tyMatch := p.1 && phaseATyId != nullHandle && p.2.2.1 != nullHandle &&
            anonExprStructEq p.2.1 (anonMaxExprDepth + 64) p.2.2.1 phaseATyId
          (tyMatch, { w with arena := p.2.1 }, p.2.2.2)
         else (true, w, (res.env.consts.valOrOff.getD cid.toNat nullHandle) ||| (0 : UInt32))) =
        (okDec, w1, valId) ∧
        (okDec = true → isLazy = true →
          let dec := decodeAnonIxeProofToScratch bs res taskIdx w.arena w.curEpoch
          dec.1 = true ∧
          anonExprStructEq dec.2.1 (anonMaxExprDepth + 64) dec.2.2.1 phaseATyId = true) := by
      cases hL : isLazy with
      | false => exact ⟨true, w, (res.env.consts.valOrOff.getD cid.toNat nullHandle) ||| (0 : UInt32), rfl, fun _ h => Bool.noConfusion h⟩
      | true =>
        let p := decodeAnonIxeProofToScratch bs res taskIdx w.arena w.curEpoch
        refine ⟨p.1 && phaseATyId != nullHandle && p.2.2.1 != nullHandle &&
            anonExprStructEq p.2.1 (anonMaxExprDepth + 64) p.2.2.1 phaseATyId,
            { w with arena := p.2.1 }, p.2.2.2, rfl, fun hOk _ => ?_⟩
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hOk
        exact ⟨hOk.1.1.1, hOk.2⟩
    obtain ⟨okDec, w1, valId, hDecEq, hLazyOk⟩ := hDecShape
    rw [hDecEq] at hAcc
    dsimp only at hAcc
    cases hBad : (!okDec || phaseATyId == nullHandle || valId == nullHandle) with
    | true =>
      rw [hBad] at hAcc; simp only [↓reduceIte] at hAcc
      exact absurd hAcc (by decide)
    | false =>
      rw [hBad] at hAcc; simp only [Bool.false_eq_true, ↓reduceIte] at hAcc
      obtain ⟨h12, hvNeB⟩ := Bool.or_eq_false_iff.mp hBad
      obtain ⟨hokF, htNeB⟩ := Bool.or_eq_false_iff.mp h12
      have hokT : okDec = true := by cases okDec with | true => rfl | false => exact Bool.noConfusion hokF
      have htNe : phaseATyId ≠ nullHandle := (beqU32_eq_false _ _).mp htNeB
      have hvNe : valId ≠ nullHandle := (beqU32_eq_false _ _).mp hvNeB
      refine ⟨hIdxLt, w1, valId, htNe, hvNe, hLazyOk hokT, ?_⟩
      dsimp only [phaseATyId, declLim, capsSnap, isThm, tFlags, isLazy, numLvls, cid] at *
      cases hFast : ((checkValTaskFast w1 ((res.env.tasks.taskDeclLimit.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))
          ((res.env.tasks.taskCapsSnap.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))
          ((((res.env.tasks.taskFlags.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)) &&& taskFlagIsThm) != (0 : UInt32))
          (res.env.consts.typeIdAt ((res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))) valId fuel).2 == acceptVerdict32) with
      | true =>
        exact Or.inl ((beqU32_eq_true _ _).mp hFast)
      | false =>
        rw [hFast] at hAcc
        simp only [Bool.false_eq_true, ↓reduceIte] at hAcc
        cases hTyH : anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64)
            (checkValTaskFast w1 ((res.env.tasks.taskDeclLimit.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))
              ((res.env.tasks.taskCapsSnap.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))
              ((((res.env.tasks.taskFlags.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)) &&& taskFlagIsThm) != (0 : UInt32))
              (res.env.consts.typeIdAt ((res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))) valId fuel).1.arena
              (res.env.consts.typeIdAt ((res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))) with
        | none =>
          rw [hTyH] at hAcc; dsimp only at hAcc; exact absurd hAcc (by decide)
        | some tyH =>
          cases hValH : anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64)
              (checkValTaskFast w1 ((res.env.tasks.taskDeclLimit.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))
                ((res.env.tasks.taskCapsSnap.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))
                ((((res.env.tasks.taskFlags.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)) &&& taskFlagIsThm) != (0 : UInt32))
                (res.env.consts.typeIdAt ((res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32))) valId fuel).1.arena valId with
          | none =>
            rw [hTyH, hValH] at hAcc; dsimp only at hAcc; exact absurd hAcc (by decide)
          | some valH =>
            rw [hTyH, hValH] at hAcc; dsimp only at hAcc
            exact Or.inr ⟨tyH, valH, anonArenaToHExpr?_wf _ _ _ _ hTyH,
              anonArenaToHExpr?_wf _ _ _ _ hValH, rfl, rfl, hAcc⟩

theorem anonLvlStructEq_sound (a : ConIxArena) :
    ∀ (fuel : Nat) {u v : LevelId} {L1 L2 : Level},
      LvlDenotes a u L1 → LvlDenotes a v L2 →
      anonLvlStructEq a fuel u v = true → L1 = L2
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, u, v, L1, L2, h1, h2, hEq => by
    unfold anonLvlStructEq at hEq
    cases huv : (u == v) with
    | true =>
      have huveq : u = v := (beqU32_eq_true _ _).mp huv
      subst huveq
      exact h1.det h2
    | false =>
      simp only [huv, Bool.false_eq_true, ↓reduceIte] at hEq
      cases hTagNe : (a.lvlTag u != a.lvlTag v) with
      | true => simp only [hTagNe, ↓reduceIte] at hEq; exact Bool.noConfusion hEq
      | false =>
        have hTagEq : a.lvlTag u = a.lvlTag v := by
          cases hb : beqU32 (a.lvlTag u) (a.lvlTag v) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have hne : (a.lvlTag u != a.lvlTag v) = true := by
              change (!beqU32 (a.lvlTag u) (a.lvlTag v)) = true; rw [hb]; rfl
            rw [hne] at hTagNe; exact Bool.noConfusion hTagNe
        simp only [hTagNe, Bool.false_eq_true, ↓reduceIte] at hEq
        cases h1 with
        | zero _ ht1 =>
          cases h2 with
          | zero _ _ => rfl
          | succ _ ht2 _ _ | max _ ht2 _ _ _ _ | imax _ ht2 _ _ _ _ | param _ ht2 _ =>
            rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
        | param _ ht1 ha1 =>
          cases h2 with
          | param _ _ ha2 =>
            rw [ht1] at hEq
            have hp : (a.lvlArg0 u == a.lvlArg0 v) = true := by
              simpa [show (ltagParam == ltagZero) = false by decide,
                     show (ltagParam == ltagParam) = true by decide] using hEq
            have hpeq := (beqU32_eq_true _ _).mp hp
            rw [ha1, ha2] at hpeq; rw [hpeq]
          | zero _ ht2 | succ _ ht2 _ _ | max _ ht2 _ _ _ _ | imax _ ht2 _ _ _ _ =>
            rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
        | succ _ ht1 ha1 h1' =>
          cases h2 with
          | succ _ _ ha2 h2' =>
            rw [ht1] at hEq
            have hsub : anonLvlStructEq a fuel (a.lvlArg0 u) (a.lvlArg0 v) = true := by
              simpa [show (ltagSucc == ltagZero) = false by decide,
                     show (ltagSucc == ltagParam) = false by decide,
                     show (ltagSucc == ltagSucc) = true by decide] using hEq
            rw [ha1, ha2] at hsub
            exact congrArg Level.succ (anonLvlStructEq_sound a fuel h1' h2' hsub)
          | zero _ ht2 | param _ ht2 _ | max _ ht2 _ _ _ _ | imax _ ht2 _ _ _ _ =>
            rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
        | max _ ht1 ha0 ha1 h10 h11 =>
          cases h2 with
          | max _ _ hb0 hb1 h20 h21 =>
            rw [ht1] at hEq
            have hsub : (anonLvlStructEq a fuel (a.lvlArg0 u) (a.lvlArg0 v) &&
                anonLvlStructEq a fuel (a.lvlArg1 u) (a.lvlArg1 v)) = true := by
              simpa [show (ltagMax == ltagZero) = false by decide,
                     show (ltagMax == ltagParam) = false by decide,
                     show (ltagMax == ltagSucc) = false by decide,
                     show (ltagMax == ltagMax) = true by decide] using hEq
            obtain ⟨hs0, hs1⟩ := Bool.and_eq_true _ _ |>.mp hsub
            rw [ha0, hb0] at hs0; rw [ha1, hb1] at hs1
            rw [anonLvlStructEq_sound a fuel h10 h20 hs0, anonLvlStructEq_sound a fuel h11 h21 hs1]
          | zero _ ht2 | param _ ht2 _ | succ _ ht2 _ _ | imax _ ht2 _ _ _ _ =>
            rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
        | imax _ ht1 ha0 ha1 h10 h11 =>
          cases h2 with
          | imax _ _ hb0 hb1 h20 h21 =>
            rw [ht1] at hEq
            have hsub : (anonLvlStructEq a fuel (a.lvlArg0 u) (a.lvlArg0 v) &&
                anonLvlStructEq a fuel (a.lvlArg1 u) (a.lvlArg1 v)) = true := by
              simpa [show (ltagIMax == ltagZero) = false by decide,
                     show (ltagIMax == ltagParam) = false by decide,
                     show (ltagIMax == ltagSucc) = false by decide,
                     show (ltagIMax == ltagMax) = false by decide,
                     show (ltagIMax == ltagIMax) = true by decide] using hEq
            obtain ⟨hs0, hs1⟩ := Bool.and_eq_true _ _ |>.mp hsub
            rw [ha0, hb0] at hs0; rw [ha1, hb1] at hs1
            rw [anonLvlStructEq_sound a fuel h10 h20 hs0, anonLvlStructEq_sound a fuel h11 h21 hs1]
          | zero _ ht2 | param _ ht2 _ | succ _ ht2 _ _ | max _ ht2 _ _ _ _ =>
            rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)

private theorem anonConstLvlsStructEqLoop_sound (a : ConIxArena) (e1 e2 : ExprId)
    (us1 us2 : List Level) (hLenEq : us1.length = us2.length)
    (h1 : ∀ (k : Nat) (hk : k < us1.length), LvlDenotes a (a.exprConstLvlAt e1 k) us1[k])
    (h2 : ∀ (k : Nat) (hk : k < us2.length), LvlDenotes a (a.exprConstLvlAt e2 k) us2[k]) :
    ∀ (rem i : Nat), i + rem = us1.length →
      anonConstLvlsStructEqLoop a e1 e2 us1.length rem i = true →
      ∀ (k : Nat) (hk1 : k < us1.length) (hk2 : k < us2.length), i ≤ k → us1[k] = us2[k]
  | 0, i, hsum, _, k, hk1, _, hik => by omega
  | rem + 1, i, hsum, hEq, k, hk1, hk2, hik => by
    unfold anonConstLvlsStructEqLoop at hEq
    have hNotBle : Nat.ble us1.length i = false := by
      cases hb : Nat.ble us1.length i with
      | false => rfl
      | true => have := natBle_eq_true_le hb; omega
    simp only [hNotBle, Bool.false_eq_true, ↓reduceIte] at hEq
    cases hStep : anonLvlStructEq a (anonMaxLvlDepth + 4) (a.exprConstLvlAt e1 i) (a.exprConstLvlAt e2 i) with
    | false => rw [hStep] at hEq; exact Bool.noConfusion hEq
    | true =>
      rw [hStep] at hEq; simp only [↓reduceIte] at hEq
      by_cases hki : k = i
      · subst hki
        exact anonLvlStructEq_sound a (anonMaxLvlDepth + 4) (h1 k hk1) (h2 k hk2) hStep
      · exact anonConstLvlsStructEqLoop_sound a e1 e2 us1 us2 hLenEq h1 h2 rem (i + 1)
          (by omega) hEq k hk1 hk2 (by omega)

private theorem exprDenotes_const_parts {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) (hc : isConstTag (a.exprTag e) = true) :
    ∃ us : List Level,
      E = .const (a.env.keyOfCid (a.exprArg0 e)) us ∧
      us.length = a.exprConstLvlCount e ∧
      (∀ (k : Nat) (hk : k < us.length), LvlDenotes a (a.exprConstLvlAt e k) us[k]) := by
  cases h with
  | const0 _ ht ha0 =>
    refine ⟨[], by rw [ha0], ?_, fun k hk => by simp at hk⟩
    unfold ConIxArena.exprConstLvlCount; rw [ht]
    simp only [show (etagConst0 == etagConst0) = true by decide, ↓reduceIte]; rfl
  | const1 _ ht ha0 ha1 hu =>
    refine ⟨[_], by rw [ha0], ?_, fun k hk => ?_⟩
    · unfold ConIxArena.exprConstLvlCount; rw [ht]
      simp only [show (etagConst1 == etagConst0) = false by decide,
                 show (etagConst1 == etagConst1) = true by decide,
                 Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      unfold ConIxArena.exprConstLvlAt
      rw [ht, ha1]; simpa [show (etagConst1 == etagConst1) = true by decide] using hu
  | const _ ht ha0 ha1 _ hlen hus =>
    refine ⟨_, by rw [ha0], ?_, fun k hk => ?_⟩
    · unfold ConIxArena.exprConstLvlCount; rw [ht, ha1]
      simpa [show (etagConst == etagConst0) = false by decide,
             show (etagConst == etagConst1) = false by decide,
             show (etagConst == etagConst) = true by decide] using hlen
    · unfold ConIxArena.exprConstLvlAt
      rw [ht, ha1]
      simpa [show (etagConst == etagConst1) = false by decide,
             show (etagConst == etagConst) = true by decide] using hus k hk
  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | app _ ht _ _ _ _
  | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
  | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
    rw [ht] at hc; exact absurd hc (by decide)

private theorem exprDenotes_nat_eq {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) (hn : isNatTag (a.exprTag e) = true) :
    E = .lit (.natVal (a.exprNatVal e)) := by
  cases h with
  | natImm _ ht ha0 ha1 =>
    unfold ConIxArena.exprNatVal; rw [ht, ha0, ha1]
    simp only [show (etagNatImm == etagNatImm) = true by decide, ↓reduceIte]
  | natBig _ ht ha0 _ =>
    unfold ConIxArena.exprNatVal; rw [ht, ha0]
    simp only [show (etagNatBig == etagNatImm) = false by decide,
               show (etagNatBig == etagNatBig) = true by decide,
               Bool.false_eq_true, ↓reduceIte]
  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _
  | const1 _ ht _ _ _ | const _ ht _ _ _ _ _ | app _ ht _ _ _ _
  | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
  | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
    rw [ht] at hn; exact absurd hn (by decide)

/-- **Standalone `anonExprStructEq` Soundness (`qc-conix-w2-p2` P2-2):**
Whenever `anonExprStructEq a fuel x y = true` holds for two arena handles denoting
`E1` and `E2`, their denoted kernel expressions are identically equal (`E1 = E2`)! -/
theorem anonExprStructEq_sound (a : ConIxArena) :
    ∀ (fuel : Nat) {x y : ExprId} {E1 E2 : Expr .anon},
      ExprDenotes a x E1 → ExprDenotes a y E2 →
      anonExprStructEq a fuel x y = true → E1 = E2
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, x, y, E1, E2, h1, h2, hEq => by
    unfold anonExprStructEq at hEq
    cases hxy : (x == y) with
    | true =>
      have heq := (beqU32_eq_true _ _).mp hxy
      subst heq; exact h1.det h2
    | false =>
      simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hEq
      cases hConst : (isConstTag (a.exprTag x) && isConstTag (a.exprTag y)) with
      | true =>
        simp only [hConst, ↓reduceIte] at hEq
        obtain ⟨hcx, hcy⟩ := Bool.and_eq_true _ _ |>.mp hConst
        obtain ⟨us1, hE1, hL1, hU1⟩ := exprDenotes_const_parts h1 hcx
        obtain ⟨us2, hE2, hL2, hU2⟩ := exprDenotes_const_parts h2 hcy
        cases hCidNe : (a.exprArg0 x != a.exprArg0 y) with
        | true => simp only [hCidNe, ↓reduceIte] at hEq; exact Bool.noConfusion hEq
        | false =>
          have hCidEq : a.exprArg0 x = a.exprArg0 y := by
            cases hb : beqU32 (a.exprArg0 x) (a.exprArg0 y) with
            | true => exact (beqU32_eq_true _ _).mp hb
            | false =>
              have : (a.exprArg0 x != a.exprArg0 y) = true := by
                change (!beqU32 (a.exprArg0 x) (a.exprArg0 y)) = true; rw [hb]; rfl
              rw [this] at hCidNe; exact Bool.noConfusion hCidNe
          simp only [hCidNe, Bool.false_eq_true, ↓reduceIte] at hEq
          cases hCnt : Nat.beq (a.exprConstLvlCount x) (a.exprConstLvlCount y) with
          | false =>
            simp only [hCnt, Bool.not_false, ↓reduceIte] at hEq; exact Bool.noConfusion hEq
          | true =>
            simp only [hCnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
            have hCntEq : a.exprConstLvlCount x = a.exprConstLvlCount y := Nat.eq_of_beq_eq_true hCnt
            have hLenEq : us1.length = us2.length := by omega
            rw [← hL1] at hEq
            have hUsEq : us1 = us2 := List.ext_getElem hLenEq fun k hk1 hk2 =>
              anonConstLvlsStructEqLoop_sound a x y us1 us2 hLenEq hU1 hU2 us1.length 0
                (by omega) hEq k hk1 hk2 (Nat.zero_le k)
            rw [hE1, hE2, hCidEq, hUsEq]
      | false =>
        simp only [hConst, Bool.false_eq_true, ↓reduceIte] at hEq
        cases hNat : (isNatTag (a.exprTag x) && isNatTag (a.exprTag y)) with
        | true =>
          simp only [hNat, ↓reduceIte] at hEq
          obtain ⟨hnx, hny⟩ := Bool.and_eq_true _ _ |>.mp hNat
          rw [exprDenotes_nat_eq h1 hnx, exprDenotes_nat_eq h2 hny, Nat.eq_of_beq_eq_true hEq]
        | false =>
          simp only [hNat, Bool.false_eq_true, ↓reduceIte] at hEq
          cases hTagNe : (a.exprTag x != a.exprTag y) with
          | true => simp only [hTagNe, ↓reduceIte] at hEq; exact Bool.noConfusion hEq
          | false =>
            have hTagEq : a.exprTag x = a.exprTag y := by
              cases hb : beqU32 (a.exprTag x) (a.exprTag y) with
              | true => exact (beqU32_eq_true _ _).mp hb
              | false =>
                have : (a.exprTag x != a.exprTag y) = true := by
                  change (!beqU32 (a.exprTag x) (a.exprTag y)) = true; rw [hb]; rfl
                rw [this] at hTagNe; exact Bool.noConfusion hTagNe
            simp only [hTagNe, Bool.false_eq_true, ↓reduceIte] at hEq
            cases h1 with
            | bvar _ ht1 ha0 =>
              cases h2 with
              | bvar _ _ hb0 =>
                rw [ht1] at hEq
                have heqB : beqU32 (a.exprArg0 x) (a.exprArg0 y) = true := by
                  simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte] at hEq
                  exact hEq
                have heq : a.exprArg0 x = a.exprArg0 y := (beqU32_eq_true _ _).mp heqB
                rw [ha0, hb0] at heq; rw [heq]
              | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | fvar _ ht1 ha0 ha1 h1t =>
              cases h2 with
              | fvar _ _ hb0 hb1 h2t =>
                rw [ht1] at hEq
                have hpair : (a.exprArg0 x == a.exprArg0 y && anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)) = true := by
                  simpa [show (etagFVar == etagBVar) = false by decide,
                         show (etagFVar == etagFVar) = true by decide] using hEq
                obtain ⟨h0, h1s⟩ := Bool.and_eq_true _ _ |>.mp hpair
                have hfEq := (beqU32_eq_true _ _).mp h0
                rw [ha0, hb0] at hfEq; rw [ha1, hb1] at h1s
                rw [hfEq, anonExprStructEq_sound a fuel h1t h2t h1s]
              | bvar _ ht2 _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | sort _ ht1 ha0 hu1 =>
              cases h2 with
              | sort _ _ hb0 hu2 =>
                rw [ht1] at hEq
                have hsub : anonLvlStructEq a (anonMaxLvlDepth + 4) (a.exprArg0 x) (a.exprArg0 y) = true := by
                  simpa [show (etagSort == etagBVar) = false by decide,
                         show (etagSort == etagFVar) = false by decide,
                         show (etagSort == etagSort) = true by decide] using hEq
                rw [ha0, hb0] at hsub
                rw [anonLvlStructEq_sound a (anonMaxLvlDepth + 4) hu1 hu2 hsub]
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | const0 _ ht1 _ | const1 _ ht1 _ _ _ | const _ ht1 _ _ _ _ _ =>
              rw [ht1] at hConst hTagEq
              rw [← hTagEq] at hConst
              exact absurd hConst (by decide)
            | app _ ht1 ha0 ha1 h1f h1a =>
              cases h2 with
              | app _ _ hb0 hb1 h2f h2a =>
                rw [ht1] at hEq
                have hpair : (anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
                    anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)) = true := by
                  simpa [show (etagApp == etagBVar) = false by decide,
                         show (etagApp == etagFVar) = false by decide,
                         show (etagApp == etagSort) = false by decide,
                         show (etagApp == etagApp) = true by decide] using hEq
                obtain ⟨hs0, hs1⟩ := Bool.and_eq_true _ _ |>.mp hpair
                rw [ha0, hb0] at hs0; rw [ha1, hb1] at hs1
                rw [anonExprStructEq_sound a fuel h1f h2f hs0, anonExprStructEq_sound a fuel h1a h2a hs1]
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | lam _ ht1 ha0 ha1 h1d h1b =>
              cases h2 with
              | lam _ _ hb0 hb1 h2d h2b =>
                rw [ht1] at hEq
                have h3 : (a.exprPwCode x == a.exprPwCode y &&
                    anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
                    anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)) = true := by
                  simpa [show (etagLam == etagBVar) = false by decide,
                         show (etagLam == etagFVar) = false by decide,
                         show (etagLam == etagSort) = false by decide,
                         show (etagLam == etagApp) = false by decide,
                         show (etagLam == etagLam) = true by decide] using hEq
                obtain ⟨h12, hs1⟩ := Bool.and_eq_true _ _ |>.mp h3
                obtain ⟨hpw, hs0⟩ := Bool.and_eq_true _ _ |>.mp h12
                rw [ha0, hb0] at hs0; rw [ha1, hb1] at hs1
                rw [(beqU32_eq_true _ _).mp hpw,
                    anonExprStructEq_sound a fuel h1d h2d hs0,
                    anonExprStructEq_sound a fuel h1b h2b hs1]
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | forallE _ ht1 ha0 ha1 h1d h1b =>
              cases h2 with
              | forallE _ _ hb0 hb1 h2d h2b =>
                rw [ht1] at hEq
                have h3 : (a.exprPwCode x == a.exprPwCode y &&
                    anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
                    anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)) = true := by
                  simpa [show (etagForallE == etagBVar) = false by decide,
                         show (etagForallE == etagFVar) = false by decide,
                         show (etagForallE == etagSort) = false by decide,
                         show (etagForallE == etagApp) = false by decide,
                         show (etagForallE == etagLam) = false by decide,
                         show (etagForallE == etagForallE) = true by decide] using hEq
                obtain ⟨h12, hs1⟩ := Bool.and_eq_true _ _ |>.mp h3
                obtain ⟨hpw, hs0⟩ := Bool.and_eq_true _ _ |>.mp h12
                rw [ha0, hb0] at hs0; rw [ha1, hb1] at hs1
                rw [(beqU32_eq_true _ _).mp hpw,
                    anonExprStructEq_sound a fuel h1d h2d hs0,
                    anonExprStructEq_sound a fuel h1b h2b hs1]
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | letE _ ht1 ha0 ha1 _ hex0 hex1 h1t h1v h1b =>
              cases h2 with
              | letE _ _ hb0 hb1 _ hex0' hex1' h2t h2v h2b =>
                rw [ht1] at hEq
                have h3 : (anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
                    anonExprStructEq a fuel (a.extra0At (a.exprArg1 x)) (a.extra0At (a.exprArg1 y)) &&
                    anonExprStructEq a fuel (a.extra1At (a.exprArg1 x)) (a.extra1At (a.exprArg1 y))) = true := by
                  simpa [show (etagLetE == etagBVar) = false by decide,
                         show (etagLetE == etagFVar) = false by decide,
                         show (etagLetE == etagSort) = false by decide,
                         show (etagLetE == etagApp) = false by decide,
                         show (etagLetE == etagLam) = false by decide,
                         show (etagLetE == etagForallE) = false by decide,
                         show (etagLetE == etagLetE) = true by decide] using hEq
                obtain ⟨h12, hsb⟩ := Bool.and_eq_true _ _ |>.mp h3
                obtain ⟨hst, hsv⟩ := Bool.and_eq_true _ _ |>.mp h12
                rw [ha0, hb0] at hst
                rw [ha1, hb1, hex0, hex0'] at hsv
                rw [ha1, hb1, hex1, hex1'] at hsb
                rw [anonExprStructEq_sound a fuel h1t h2t hst,
                    anonExprStructEq_sound a fuel h1v h2v hsv,
                    anonExprStructEq_sound a fuel h1b h2b hsb]
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | natImm _ ht1 _ _ | natBig _ ht1 _ _ =>
              rw [← hTagEq, ht1] at hNat; exact absurd hNat (by decide)
            | strLit hr1 ht1 ha0 ha1 hls1 =>
              cases h2 with
              | strLit hr2 ht2 hb0 hb1 hls2 =>
                rw [ht1] at hEq
                have hse : a.strLitEq x y = true := by
                  simpa [show (etagStrLit == etagBVar) = false by decide,
                         show (etagStrLit == etagFVar) = false by decide,
                         show (etagStrLit == etagSort) = false by decide,
                         show (etagStrLit == etagApp) = false by decide,
                         show (etagStrLit == etagLam) = false by decide,
                         show (etagStrLit == etagForallE) = false by decide,
                         show (etagStrLit == etagLetE) = false by decide,
                         show (etagStrLit == etagStrLit) = true by decide] using hEq
                exact strLitEq_sound a x y (.strLit hr1 ht1 ha0 ha1 hls1) (.strLit hr2 ht2 hb0 hb1 hls2) hse
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _
              | proj _ ht2 _ _ _ _ _ _ => rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)
            | proj _ ht1 ha0 ha1 _ hex0 hex1 h1s =>
              cases h2 with
              | proj _ _ hb0 hb1 _ hex0' hex1' h2s =>
                rw [ht1] at hEq
                have h3 : (a.exprArg0 x == a.exprArg0 y &&
                    a.extra0At (a.exprArg1 x) == a.extra0At (a.exprArg1 y) &&
                    anonExprStructEq a fuel (a.extra1At (a.exprArg1 x)) (a.extra1At (a.exprArg1 y))) = true := by
                  simpa [show (etagProj == etagBVar) = false by decide,
                         show (etagProj == etagFVar) = false by decide,
                         show (etagProj == etagSort) = false by decide,
                         show (etagProj == etagApp) = false by decide,
                         show (etagProj == etagLam) = false by decide,
                         show (etagProj == etagForallE) = false by decide,
                         show (etagProj == etagLetE) = false by decide,
                         show (etagProj == etagStrLit) = false by decide,
                         show (etagProj == etagProj) = true by decide] using hEq
                obtain ⟨h12, hsub⟩ := Bool.and_eq_true _ _ |>.mp h3
                obtain ⟨hsc, hfi⟩ := Bool.and_eq_true _ _ |>.mp h12
                have hscEq := (beqU32_eq_true _ _).mp hsc
                have hfiEq := (beqU32_eq_true _ _).mp hfi
                rw [ha0, hb0] at hscEq
                rw [ha1, hb1, hex0, hex0'] at hfiEq
                rw [ha1, hb1, hex1, hex1'] at hsub
                rw [hscEq, hfiEq, anonExprStructEq_sound a fuel h1s h2s hsub]
              | bvar _ ht2 _ | fvar _ ht2 _ _ _ | sort _ ht2 _ _ | const0 _ ht2 _ | const1 _ ht2 _ _ _
              | const _ ht2 _ _ _ _ _ | app _ ht2 _ _ _ _ | lam _ ht2 _ _ _ _ | forallE _ ht2 _ _ _ _
              | letE _ ht2 _ _ _ _ _ _ _ _ | natImm _ ht2 _ _ | natBig _ ht2 _ _ | strLit _ ht2 _ _ _ =>
                rw [ht1, ht2] at hTagEq; exact absurd hTagEq (by decide)

/-! ## 5. `#1072 P0-2` End-to-End ZFC Model Existence & Consistency (`anonIxe_has_model`) -/

/-- A declaration stream accepted by the two-tier anonymous `.ixe` v6 ingress pipeline
(`loadAnonIxePhaseA` + lazy Phase-B `checkAnonIxeTask`, combining fast-path `checkValTaskFast`,
fail-closed `anonArenaToHExpr?` + `checkValPairHExprNative`, and synchronous Phase-A certification). -/
abbrev AnonIxeDeclsRun := ConIxDeclsRun

/-- **`#1072 P0-2` End-to-End ZFC Model Existence (`anonIxe_has_model`):**
Every declaration stream accepted from `Env.empty` by the anonymous `.ixe` v6 two-tier ingress
pipeline admits a full ZFC set-theoretic model `EnvModelT V .verified env'` AND
`Nonempty (Ix.Kernel.Cached.StrongModel V env')` in EVERY ZFC universe `V [SetTheory V]`! -/
theorem anonIxe_has_model (V : Type w) [SetTheory V]
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : AnonIxeDeclsRun Env.empty ds env') :
    EnvModelT V .verified env' ∧ Nonempty (Ix.Kernel.Cached.StrongModel V env') :=
  conIx_has_model V hrun

/-- **`#1072 P0-2` End-to-End ZFC Consistency — No Proof of `False` (`anonIxe_no_proof_of_False`):**
No declaration stream accepted from `Env.empty` by `AnonIxe` can EVER install a constant
whose type is `False` (`.const falseName []`)! -/
theorem anonIxe_no_proof_of_False (V : Type w) [SetTheory V]
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : AnonIxeDeclsRun Env.empty ds env')
    (c : ConstantInfo .anon) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const falseName []) : False :=
  conIx_no_proof_of_False V hrun c hc hty

/-- **`#1072 P0-2` End-to-End ZFC Consistency — No Proof of `Empty` (`anonIxe_no_proof_of_Empty`):** -/
theorem anonIxe_no_proof_of_Empty (V : Type w) [SetTheory V]
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : AnonIxeDeclsRun Env.empty ds env')
    (c : ConstantInfo .anon) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const emptyName []) : False :=
  conIx_no_proof_of_Empty V hrun c hc hty

/-! ## 6. Kernel-Checked `#1072` Adversarial Regression Witnesses (Zero `native_decide`) -/

/-- `#1072 P0-1` witness: `Sort (succ^256 0)` exceeds `anonMaxLvlDepth = 199` and is REJECTED! -/
theorem anonIxe_p0_1_deep_lvl_256_rejected :
    (anonReadUnivToEnv mkAnonIxeDeepLvlUnivBytes 3 0 (anonMaxLvlDepth + 1) anonMaxLvlDepth 0 (EnvLevelSoA.empty 8)).1 = false := by
  decide

/-- `#1072 P1-3` witness: undeclared `Level.param 0` with `numLvls = 0` is REJECTED! -/
theorem anonIxe_p1_3_undeclared_param_rejected :
    (anonReadUnivToEnv #[(0xC0 : UInt8)] 1 0 (anonMaxLvlDepth + 1) anonMaxLvlDepth 0 (EnvLevelSoA.empty 8)).1 = false := by
  decide

/-- `#1072 P1-3` witness: `bvar ≥ 2^32` is REJECTED before `UInt32.ofNat`! -/
theorem anonIxe_p1_3_bvar_ge_2pow32_rejected :
    (anonReadInlineU32 mkAnonIxeHugeBVarBytes 9 0 (15 : UInt8)).1 = false := by
  decide

/-- `#1072 P1-5` witness: `5 GiB` (`≥ 4 GiB`) byte offset round-trips losslessly through
`packProofOff64`/`unpackProofOff64`, AND out-of-bounds slice `off + len > bsSize` is REJECTED! -/
theorem anonIxe_p1_5_slice_5GiB_roundtrip_and_overflow_rejected :
    let off5GiB : Nat := 5368709120
    let p := packProofOff64 off5GiB
    unpackProofOff64 p.1 p.2 = off5GiB ∧
    anonSliceBoundsOk 5368709120 5368709120 16 = false ∧
    anonSliceBoundsOk 5368709200 5368709120 16 = true := by
  decide

/-! ## 7. Machine-Checked Standard-Axiom Audit (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#guard_kernel_axioms Ix.ConIx.Verify.packProofOff64_roundtrip [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonSliceBoundsOk_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonProofSliceSoA_push_roundtrip [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonArenaToHExpr?_wf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonReadUnivToEnv_param_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonReadUnivToEnv_succ_bounded [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonReadInlineU32_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_phaseA_thm_elided [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkAnonIxeTask_accept_cases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonLvlStructEq_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonExprStructEq_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_p0_1_deep_lvl_256_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_p1_3_undeclared_param_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_p1_3_bvar_ge_2pow32_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.anonIxe_p1_5_slice_5GiB_roundtrip_and_overflow_rejected []

end Ix.ConIx.Verify
