import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.PartitionGlue
import Ix.DynamicLink.Codec

/-! # Validators `10`/`11` (`eval_root`), Axioms-Tree Non-Installation, and Run-Hashed `no-False`

Provides wire refinement, authenticated non-empty `eval_root` verification, axioms-tree
non-installation, and run-hashed `ByteArray` `no-False` theorems directly on
`IxCCAiur.IxVM.verify p d0..d15 = 1`:

1. **Validators `10` & `11` (`eval_root`) Wire Refinement & Semantic Soundness:**
   - `wireCheck_v10_11_refines_deEvalAssumedClaim` & `wireCheckEnv_v10_11_refines_deEvalAssumedClaim`:
     any `ByteListOk` `Check` or `CheckEnv` claim buffer under validator `10` or `11` decodes under
     `Ix.DynamicLink.deEvalAssumedClaim` to the exact `EvalAssumedClaim` including `evalAssumptions`.
   - `CheckEvalAssumedSemantic`, `CheckEnvEvalAssumedSemantic`,
     `verify_check_v10_11_selfContained_semantic`, and `verify_checkEnv_v10_11_selfContained_semantic`:
     self-contained semantic soundness for validators `10` and `11`, proving that `eval_root` is
     Merkle-authenticated in `p.trees` with non-empty leaves (`AuthATreeIn p pEval.addr evalLeaves ∧
     evalLeaves ≠ []`) and no unchecked user axiom is installed.
2. **Axioms-Tree Non-Installation for Self-Contained Claims:**
   - `AxiomPolicyInLoaded`, `axiomInfo_policy_of_constOrigin`, and
     `verify_{check,checkEnv,eval}_axiomsTree_sound`.
3. **`Circuit` Theorem-Placeholder Blindness:** `unfoldConstHeadFinal_thmInfo`,
   `unfoldDefinitionFinal_thmInfo`, and `coreFinal_thmPlaceholder_irrel`.
4. **Run-Hashed `ByteArray` Collision & Channel-7 Model-Advice Framework:**
   - `ClaimBytesCollision`, `RoleTableBytesCollision`, `BlockProjImageIn`, `ConstBytesCollision`,
     `GenuineRoleTableCollisionAt`, `ModelAdviceRemapsAddr`, and
     `verify_{check,checkEnv}_no_False_runHashed*`, `verify_binding_and_check_composed_runHashed`.
5. **Constructive Positive Control:** `consumer_no_False_hyps_satisfiable`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.AxiomsTreeSemantics

open Ix.Kernel Ix.Kernel.Model
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Soundness (KernelModelBundle)
open IxCCAiur.IxVM.WireLift
open IxCCAiur.IxVM.VerifySemantics
open Ixon.Verify.Codec

universe w

/-! ## Section 1: Validators `10` & `11` (`eval_root`) Wire Refinement & Semantic Soundness (`§3.5` / `A2-F9` / `B1c-8`) -/

/-- Exact partition of `ClaimVerify.isCheckValidator` (`{3, 4, 10, 11}`). -/
theorem isCheckValidator_iff (v : Nat) :
    isCheckValidator v = true ↔ v = 3 ∨ v = 4 ∨ v = 10 ∨ v = 11 := by
  unfold isCheckValidator
  simp only [Bool.or_eq_true, Nat.beq_eq, or_assoc]

/-- Exact partition of `ClaimVerify.validatorAllowsNativePrims` (`{4, 11}`). -/
theorem validatorAllowsNativePrims_iff (v : Nat) :
    validatorAllowsNativePrims v = true ↔ v = 4 ∨ v = 11 := by
  unfold validatorAllowsNativePrims
  simp only [Bool.or_eq_true, Nat.beq_eq]

/-- Validated-binding validators `3` and `10` both forbid native `Int`/`BitVec`/`String` ops. -/
theorem validatorAllowsNativePrims_3_10 :
    validatorAllowsNativePrims 3 = false ∧ validatorAllowsNativePrims 10 = false :=
  ⟨rfl, rfl⟩

/-- Assumed-binding validators `4` and `11` both permit native `Int`/`BitVec`/`String` ops. -/
theorem validatorAllowsNativePrims_4_11 :
    validatorAllowsNativePrims 4 = true ∧ validatorAllowsNativePrims 11 = true :=
  ⟨rfl, rfl⟩

private theorem skipBytesNAux_add (m n : Nat) :
    ∀ s : ByteList,
      skipBytesNAux (m + n) s =
        match skipBytesNAux m s with
        | { ok := true, rest } => skipBytesNAux n rest
        | { ok := false, rest := _ } => { ok := false, rest := .nil } := by
  induction m with
  | zero =>
    intro s
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    intro s
    cases s with
    | nil =>
      rw [Nat.succ_add]
      rfl
    | cons _ rest =>
      rw [Nat.succ_add]
      exact ih rest

private theorem skipBytesN_add (m n : Nat) (s : ByteList) :
    skipBytesN (m + n) s =
      match skipBytesN m s with
      | { ok := true, rest } =>
        match skipBytesN n rest with
        | { ok := true, rest := rest2 } => { ok := true, rest := rest2 }
        | { ok := false, rest := _ } => { ok := false, rest := s }
      | { ok := false, rest := _ } => { ok := false, rest := s } := by
  unfold skipBytesN
  rw [skipBytesNAux_add m n s]
  cases hm : skipBytesNAux m s with
  | mk okm restm =>
    cases okm with
    | false => rfl
    | true =>
      dsimp only
      cases hn : skipBytesNAux n restm with
      | mk okn restn =>
        cases okn <;> rfl

private theorem popWordLE_spec (s : ByteList) :
    (∃ b0 b1 b2 b3 rest,
      s = .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) ∧
      popWordLE s = { ok := true, word := packWordLE b0 b1 b2 b3, rest := rest } ∧
      skipBytesN 4 s = { ok := true, rest := rest }) ∨
    ((popWordLE s).ok = false ∧ (popWordLE s).rest = s ∧ (skipBytesN 4 s).ok = false) := by
  cases s with
  | nil => exact Or.inr ⟨rfl, rfl, rfl⟩
  | cons b0 s1 =>
    cases s1 with
    | nil => exact Or.inr ⟨rfl, rfl, rfl⟩
    | cons b1 s2 =>
      cases s2 with
      | nil => exact Or.inr ⟨rfl, rfl, rfl⟩
      | cons b2 s3 =>
        cases s3 with
        | nil => exact Or.inr ⟨rfl, rfl, rfl⟩
        | cons b3 rest => exact Or.inl ⟨b0, b1, b2, b3, rest, rfl, rfl, rfl⟩

private theorem popWordLE_chain_false {s : ByteList}
    (h : (popWordLE s).ok = false ∧ (popWordLE s).rest = s) :
    (parseAddrWords s).ok = false := by
  unfold parseAddrWords
  dsimp only
  rw [h.2, h.2, h.2, h.2, h.2, h.2, h.2, h.1]

private theorem skipBytesN_add_true {m n : Nat} {s rest : ByteList}
    (h : skipBytesN m s = { ok := true, rest := rest }) :
    (skipBytesN (m + n) s).ok = (skipBytesN n rest).ok ∧
    ((skipBytesN n rest).ok = true → skipBytesN (m + n) s = skipBytesN n rest) := by
  rw [skipBytesN_add m n s, h]
  dsimp only
  cases hn : skipBytesN n rest with
  | mk ok2 rest2 =>
    cases ok2 with
    | false => exact ⟨rfl, fun h' => nomatch h'⟩
    | true => exact ⟨rfl, fun _ => rfl⟩

private theorem skipBytesN_add_true_eq {m n : Nat} {s rest rest2 : ByteList}
    (h : skipBytesN m s = { ok := true, rest := rest })
    (h2 : skipBytesN n rest = { ok := true, rest := rest2 }) :
    skipBytesN (m + n) s = { ok := true, rest := rest2 } := by
  rw [skipBytesN_add m n s, h]
  dsimp only
  rw [h2]

private theorem skipBytesN_add_false {m n : Nat} {s : ByteList}
    (h : (skipBytesN m s).ok = false) :
    (skipBytesN (m + n) s).ok = false := by
  rw [skipBytesN_add m n s]
  cases hsk : skipBytesN m s with
  | mk ok rest =>
    rw [hsk] at h; dsimp only at h; rw [h]

/-- `parseAddrWords s` and `skipAddrBytes s` succeed on the exact same buffers and leave the
exact same remaining tail `rest`. -/
theorem parseAddrWords_ok_iff_skipAddrBytes (s : ByteList) :
    ((parseAddrWords s).ok = true ↔ (skipAddrBytes s).ok = true) ∧
    ((parseAddrWords s).ok = true → (parseAddrWords s).rest = (skipAddrBytes s).rest) := by
  unfold skipAddrBytes
  rcases popWordLE_spec s with ⟨_, _, _, _, r1, _, hp0, hsk0⟩ | hf0
  · rcases popWordLE_spec r1 with ⟨_, _, _, _, r2, _, hp1, hsk1⟩ | hf1
    · rcases popWordLE_spec r2 with ⟨_, _, _, _, r3, _, hp2, hsk2⟩ | hf2
      · rcases popWordLE_spec r3 with ⟨_, _, _, _, r4, _, hp3, hsk3⟩ | hf3
        · rcases popWordLE_spec r4 with ⟨_, _, _, _, r5, _, hp4, hsk4⟩ | hf4
          · rcases popWordLE_spec r5 with ⟨_, _, _, _, r6, _, hp5, hsk5⟩ | hf5
            · rcases popWordLE_spec r6 with ⟨_, _, _, _, r7, _, hp6, hsk6⟩ | hf6
              · rcases popWordLE_spec r7 with ⟨_, _, _, _, r8, _, hp7, hsk7⟩ | hf7
                · have hpa : (parseAddrWords s).ok = true ∧ (parseAddrWords s).rest = r8 := by
                    unfold parseAddrWords
                    dsimp only
                    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
                    exact ⟨rfl, rfl⟩
                  have hsk32 : skipBytesN 32 s = { ok := true, rest := r8 } :=
                    skipBytesN_add_true_eq (m := 4) (n := 28) hsk0 <|
                    skipBytesN_add_true_eq (m := 4) (n := 24) hsk1 <|
                    skipBytesN_add_true_eq (m := 4) (n := 20) hsk2 <|
                    skipBytesN_add_true_eq (m := 4) (n := 16) hsk3 <|
                    skipBytesN_add_true_eq (m := 4) (n := 12) hsk4 <|
                    skipBytesN_add_true_eq (m := 4) (n := 8) hsk5 <|
                    skipBytesN_add_true_eq (m := 4) (n := 4) hsk6 hsk7
                  rw [hpa.1, hpa.2, hsk32]
                  exact ⟨Iff.rfl, fun _ => rfl⟩
                · have hpaF : (parseAddrWords s).ok = false := by
                    unfold parseAddrWords; dsimp only
                    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6]; dsimp only
                    rw [hf7.1]
                  have hskF : (skipBytesN 32 s).ok = false := by
                    rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
                        show (28 : Nat) = 4 + 24 from rfl, (skipBytesN_add_true hsk1).1,
                        show (24 : Nat) = 4 + 20 from rfl, (skipBytesN_add_true hsk2).1,
                        show (20 : Nat) = 4 + 16 from rfl, (skipBytesN_add_true hsk3).1,
                        show (16 : Nat) = 4 + 12 from rfl, (skipBytesN_add_true hsk4).1,
                        show (12 : Nat) = 4 + 8 from rfl, (skipBytesN_add_true hsk5).1,
                        show (8 : Nat) = 4 + 4 from rfl, (skipBytesN_add_true hsk6).1]
                    exact hf7.2.2
                  rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
              · have hpaF : (parseAddrWords s).ok = false := by
                  unfold parseAddrWords; dsimp only
                  rw [hp0, hp1, hp2, hp3, hp4, hp5]; dsimp only
                  rw [hf6.2.1, hf6.1]
                have hskF : (skipBytesN 32 s).ok = false := by
                  rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
                      show (28 : Nat) = 4 + 24 from rfl, (skipBytesN_add_true hsk1).1,
                      show (24 : Nat) = 4 + 20 from rfl, (skipBytesN_add_true hsk2).1,
                      show (20 : Nat) = 4 + 16 from rfl, (skipBytesN_add_true hsk3).1,
                      show (16 : Nat) = 4 + 12 from rfl, (skipBytesN_add_true hsk4).1,
                      show (12 : Nat) = 4 + 8 from rfl, (skipBytesN_add_true hsk5).1,
                      show (8 : Nat) = 4 + 4 from rfl]
                  exact skipBytesN_add_false hf6.2.2
                rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
            · have hpaF : (parseAddrWords s).ok = false := by
                unfold parseAddrWords; dsimp only
                rw [hp0, hp1, hp2, hp3, hp4]; dsimp only
                rw [hf5.2.1, hf5.2.1, hf5.1]
              have hskF : (skipBytesN 32 s).ok = false := by
                rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
                    show (28 : Nat) = 4 + 24 from rfl, (skipBytesN_add_true hsk1).1,
                    show (24 : Nat) = 4 + 20 from rfl, (skipBytesN_add_true hsk2).1,
                    show (20 : Nat) = 4 + 16 from rfl, (skipBytesN_add_true hsk3).1,
                    show (16 : Nat) = 4 + 12 from rfl, (skipBytesN_add_true hsk4).1,
                    show (12 : Nat) = 4 + 8 from rfl]
                exact skipBytesN_add_false hf5.2.2
              rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
          · have hpaF : (parseAddrWords s).ok = false := by
              unfold parseAddrWords; dsimp only
              rw [hp0, hp1, hp2, hp3]; dsimp only
              rw [hf4.2.1, hf4.2.1, hf4.2.1, hf4.1]
            have hskF : (skipBytesN 32 s).ok = false := by
              rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
                  show (28 : Nat) = 4 + 24 from rfl, (skipBytesN_add_true hsk1).1,
                  show (24 : Nat) = 4 + 20 from rfl, (skipBytesN_add_true hsk2).1,
                  show (20 : Nat) = 4 + 16 from rfl, (skipBytesN_add_true hsk3).1,
                  show (16 : Nat) = 4 + 12 from rfl]
              exact skipBytesN_add_false hf4.2.2
            rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
        · have hpaF : (parseAddrWords s).ok = false := by
            unfold parseAddrWords; dsimp only
            rw [hp0, hp1, hp2]; dsimp only
            rw [hf3.2.1, hf3.2.1, hf3.2.1, hf3.2.1, hf3.1]
          have hskF : (skipBytesN 32 s).ok = false := by
            rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
                show (28 : Nat) = 4 + 24 from rfl, (skipBytesN_add_true hsk1).1,
                show (24 : Nat) = 4 + 20 from rfl, (skipBytesN_add_true hsk2).1,
                show (20 : Nat) = 4 + 16 from rfl]
            exact skipBytesN_add_false hf3.2.2
          rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
      · have hpaF : (parseAddrWords s).ok = false := by
          unfold parseAddrWords; dsimp only
          rw [hp0, hp1]; dsimp only
          rw [hf2.2.1, hf2.2.1, hf2.2.1, hf2.2.1, hf2.2.1, hf2.1]
        have hskF : (skipBytesN 32 s).ok = false := by
          rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
              show (28 : Nat) = 4 + 24 from rfl, (skipBytesN_add_true hsk1).1,
              show (24 : Nat) = 4 + 20 from rfl]
          exact skipBytesN_add_false hf2.2.2
        rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
    · have hpaF : (parseAddrWords s).ok = false := by
        unfold parseAddrWords; dsimp only
        rw [hp0]; dsimp only
        rw [hf1.2.1, hf1.2.1, hf1.2.1, hf1.2.1, hf1.2.1, hf1.2.1, hf1.1]
      have hskF : (skipBytesN 32 s).ok = false := by
        rw [show (32 : Nat) = 4 + 28 from rfl, (skipBytesN_add_true hsk0).1,
            show (28 : Nat) = 4 + 24 from rfl]
        exact skipBytesN_add_false hf1.2.2
      rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩
  · have hpaF := popWordLE_chain_false ⟨hf0.1, hf0.2.1⟩
    have hskF : (skipBytesN 32 s).ok = false := by
      rw [show (32 : Nat) = 4 + 28 from rfl]
      exact skipBytesN_add_false hf0.2.2
    rw [hpaF, hskF]; exact ⟨Iff.rfl, fun h => nomatch h⟩

/-- `parseAddr64 s` and `skipAddr64Bytes s` succeed on the exact same buffers and leave the
exact same remaining tail `rest`. -/
theorem parseAddr64_ok_iff_skipAddr64Bytes (s : ByteList) :
    ((parseAddr64 s).ok = true ↔ (skipAddr64Bytes s).ok = true) ∧
    ((parseAddr64 s).ok = true → (parseAddr64 s).rest = (skipAddr64Bytes s).rest) := by
  unfold skipAddr64Bytes parseAddr64
  dsimp only
  obtain ⟨hLoIff, hLoRest⟩ := parseAddrWords_ok_iff_skipAddrBytes s
  cases hLo : (parseAddrWords s).ok with
  | false =>
    have hSkLoF : (skipBytesN 32 s).ok = false := by
      cases h : (skipBytesN 32 s).ok with
      | false => rfl
      | true => exact absurd (hLoIff.mpr h) (by rw [hLo]; decide)
    have hSk64F : (skipBytesN 64 s).ok = false := by
      rw [show (64 : Nat) = 32 + 32 from rfl]
      exact skipBytesN_add_false hSkLoF
    simp only [hSk64F]
    exact ⟨trivial, fun h => nomatch h⟩
  | true =>
    have hSkLoT : skipBytesN 32 s = { ok := true, rest := (parseAddrWords s).rest } := by
      have hSkOk : (skipBytesN 32 s).ok = true := hLoIff.mp hLo
      have hSkR : (skipBytesN 32 s).rest = (parseAddrWords s).rest := (hLoRest hLo).symm
      cases hsk : skipBytesN 32 s with
      | mk ok rest =>
        rw [hsk] at hSkOk hSkR; dsimp only at hSkOk hSkR; rw [hSkOk, hSkR]
    obtain ⟨hHiIff, hHiRest⟩ := parseAddrWords_ok_iff_skipAddrBytes (parseAddrWords s).rest
    have hAdd := skipBytesN_add_true (m := 32) (n := 32) hSkLoT
    cases hHi : (parseAddrWords (parseAddrWords s).rest).ok with
    | false =>
      have hSkHiF : (skipBytesN 32 (parseAddrWords s).rest).ok = false := by
        cases h : (skipBytesN 32 (parseAddrWords s).rest).ok with
        | false => rfl
        | true => exact absurd (hHiIff.mpr h) (by rw [hHi]; decide)
      have hSk64F : (skipBytesN 64 s).ok = false := by
        rw [show (64 : Nat) = 32 + 32 from rfl, hAdd.1, hSkHiF]
      simp only [hSk64F]
      exact ⟨trivial, fun h => nomatch h⟩
    | true =>
      have hSkHiT : (skipBytesN 32 (parseAddrWords s).rest).ok = true := hHiIff.mp hHi
      have hSk64Eq : skipBytesN 64 s = skipBytesN 32 (parseAddrWords s).rest :=
        hAdd.2 hSkHiT
      have hSk64T : (skipBytesN 64 s).ok = true := by rw [hSk64Eq]; exact hSkHiT
      simp only [hSk64T]
      refine ⟨trivial, fun _ => ?_⟩
      rw [hSk64Eq]
      exact hHiRest hHi

/-- For validators `3` and `4`, `checkTrailingRest` requires immediate EOF (`rest = .nil`). -/
theorem checkTrailingRest_3_4 {v : Nat} {rest : ByteList} (hv : v = 3 ∨ v = 4) :
    checkTrailingRest v rest = true ↔ rest = .nil := by
  have hne : (Nat.beq v 10 || Nat.beq v 11) = false := by
    rcases hv with rfl | rfl <;> rfl
  unfold checkTrailingRest
  rw [hne]
  cases rest with
  | nil => simp
  | cons _ _ => simp

/-- For validators `10` and `11`, `checkTrailingRest` holds iff `rest` is an exact 32-byte
`eval_root` address followed immediately by EOF. -/
theorem checkTrailingRest_10_11 {v : Nat} {rest : ByteList} (hv : v = 10 ∨ v = 11) :
    checkTrailingRest v rest = true ↔
      (parseAddr64 rest).ok = true ∧ (parseAddr64 rest).rest = .nil := by
  have hye : (Nat.beq v 10 || Nat.beq v 11) = true := by
    rcases hv with rfl | rfl <;> rfl
  unfold checkTrailingRest
  rw [hye]
  dsimp only
  obtain ⟨hiff, hrestEq⟩ := parseAddr64_ok_iff_skipAddr64Bytes rest
  constructor
  · intro h
    cases hok : (skipAddr64Bytes rest).ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      have hpaOk : (parseAddr64 rest).ok = true := hiff.mpr hok
      cases hrem : (skipAddr64Bytes rest).rest with
      | cons _ _ => rw [hrem] at h; exact nomatch h
      | nil => exact ⟨hpaOk, (hrestEq hpaOk).trans hrem⟩
  · rintro ⟨hpaOk, hpaRest⟩
    have hskOk : (skipAddr64Bytes rest).ok = true := hiff.mp hpaOk
    have hskRest : (skipAddr64Bytes rest).rest = .nil := (hrestEq hpaOk).symm.trans hpaRest
    rw [hskOk, hskRest]

/-! ### Direct Wire Refinement to `Ix.DynamicLink.deEvalAssumedClaim` -/

private theorem getm_bind_reads_assoc {α β : Type} {getm : Ixon.GetM α} {next : α → Ixon.GetM β}
    {before mid rest : ByteArray} {a : α}
    (hr : Reads getm mid a) :
    (getm >>= next) { idx := before.size, bytes := before ++ (mid ++ rest) } =
      next a { idx := (before ++ mid).size, bytes := (before ++ mid) ++ rest } := by
  rw [← ByteArray.append_assoc]
  change EStateM.bind getm next _ = _
  rw [EStateM.bind, hr before rest]
  simp only [ByteArray.size_append, ByteArray.append_assoc]

private theorem reads_map_getm {α β : Type} (f : α → β) {getm : Ixon.GetM α} {bs : ByteArray} {v : α}
    (hr : Reads getm bs v) :
    Reads (f <$> getm) bs (f v) := by
  intro before after
  change EStateM.map f getm _ = _
  unfold EStateM.map
  rw [hr before after]

private theorem getm_pure_bind {α β : Type} (a : α) (f : α → Ixon.GetM β) :
    ((Pure.pure a : Ixon.GetM α) >>= f) = f a := rfl

private theorem getm_get_bind {α : Type} (f : Ixon.GetState → Ixon.GetM α) (s : Ixon.GetState) :
    ((get : Ixon.GetM Ixon.GetState) >>= f) s = f s s := rfl

private theorem getTagN4_checkOrCheckEnv_reads (b : Nat) (v : UInt64)
    (hb : (b = 228 ∧ v = Ix.Claim.VARIANT_CHECK_CLAIM) ∨
          (b = 229 ∧ v = Ix.Claim.VARIANT_CHECK_ENV_CLAIM)) :
    Reads (Ixon.getTagN 4) (byteArrayOfByteList (.cons b .nil)) ⟨Ix.Claim.FLAG_CLAIM, v⟩ := by
  have hbOk : ByteListOk (.cons b .nil) := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, trivial⟩
  have hpr : PrefixReadsN (Ixon.getTagN 4) 1 (.cons b .nil) .nil ⟨Ix.Claim.FLAG_CLAIM, v⟩ := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (parseTagN4_reads hbOk rfl rfl).2.2.2.2
  obtain ⟨c, hsp, _, _, hr⟩ := hpr
  rw [byteListAppend_nil_right] at hsp
  subst hsp
  exact hr

private theorem finishClaimHeader_spec_aux {kind : ClaimKind} {s : ByteList} {hdr : ClaimHeader}
    (hok : ByteListOk s) (hf : finishClaimHeader kind s = hdr) (ht : hdr.ok = true) :
    hdr.kind = kind ∧ hdr.validator < 256 ∧ ByteListOk hdr.rest ∧
    s = .cons 4 (.cons hdr.validator hdr.rest) := by
  cases s with
  | nil => simp [finishClaimHeader] at hf; subst hf; cases ht
  | cons fmt rest0 =>
    cases rest0 with
    | nil => simp [finishClaimHeader] at hf; subst hf; cases ht
    | cons val rest =>
      unfold finishClaimHeader at hf
      cases h4 : Nat.beq fmt 4 with
      | false => rw [h4] at hf; subst hf; cases ht
      | true =>
        rw [h4] at hf
        have hfmt : fmt = 4 := Nat.eq_of_beq_eq_true h4
        subst hfmt
        cases kind with
        | unknown | retired => dsimp only at hf; subst hf; cases ht
        | eval | check | checkEnv | reveal | contains | binding =>
          dsimp only at hf; subst hf
          exact ⟨rfl, hok.2.1, hok.2.2, rfl⟩

private theorem parseClaimHeader_check_or_checkEnv_bytes {bs : ByteList} {hdr : ClaimHeader}
    (hok : ByteListOk bs) (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .check ∨ hdr.kind = .checkEnv) :
    ByteListOk hdr.rest ∧
    hdr.validator < 256 ∧
    bs = .cons (match hdr.kind with | .check => 228 | _ => 229) (.cons 4 (.cons hdr.validator hdr.rest)) := by
  cases bs with
  | nil => simp [parseClaimHeader] at hhdr; subst hhdr; cases hhdrOk
  | cons b rest0 =>
    unfold parseClaimHeader at hhdr
    dsimp only at hhdr
    cases h227 : Nat.beq b 227 with
    | true =>
      rw [h227] at hhdr; dsimp only at hhdr
      obtain ⟨hkeq, _⟩ := finishClaimHeader_spec_aux hok.2 hhdr hhdrOk
      rw [hkeq] at hkind; rcases hkind with h | h <;> cases h
    | false =>
      rw [h227] at hhdr; dsimp only at hhdr
      cases h228 : Nat.beq b 228 with
      | true =>
        rw [h228] at hhdr; dsimp only at hhdr
        have hb : b = 228 := Nat.eq_of_beq_eq_true h228; subst hb
        obtain ⟨hkeq, hvLt, hrOk, hs⟩ := finishClaimHeader_spec_aux hok.2 hhdr hhdrOk
        rw [hkeq, hs]
        exact ⟨hrOk, hvLt, rfl⟩
      | false =>
        rw [h228] at hhdr; dsimp only at hhdr
        cases h229 : Nat.beq b 229 with
        | true =>
          rw [h229] at hhdr; dsimp only at hhdr
          have hb : b = 229 := Nat.eq_of_beq_eq_true h229; subst hb
          obtain ⟨hkeq, hvLt, hrOk, hs⟩ := finishClaimHeader_spec_aux hok.2 hhdr hhdrOk
          rw [hkeq, hs]
          exact ⟨hrOk, hvLt, rfl⟩
        | false =>
          rw [h229] at hhdr; dsimp only at hhdr
          cases h230 : Nat.beq b 230 with
          | true =>
            rw [h230] at hhdr; dsimp only at hhdr
            obtain ⟨hkeq, _⟩ := finishClaimHeader_spec_aux hok.2 hhdr hhdrOk
            rw [hkeq] at hkind; rcases hkind with h | h <;> cases h
          | false =>
            rw [h230] at hhdr; dsimp only at hhdr
            cases h231 : Nat.beq b 231 with
            | true =>
              rw [h231] at hhdr; dsimp only at hhdr
              obtain ⟨hkeq, _⟩ := finishClaimHeader_spec_aux hok.2 hhdr hhdrOk
              rw [hkeq] at hkind; rcases hkind with h | h <;> cases h
            | false =>
              rw [h231] at hhdr; dsimp only at hhdr
              cases h232 : Nat.beq b 232 with
              | false => rw [h232] at hhdr; subst hhdr; cases hhdrOk
              | true =>
                rw [h232] at hhdr; dsimp only at hhdr
                cases rest0 with
                | nil => subst hhdr; cases hhdrOk
                | cons lo r1 =>
                  dsimp only at hhdr
                  cases h1 : Nat.beq lo 1 with
                  | true =>
                    rw [h1] at hhdr; dsimp only at hhdr
                    obtain ⟨hkeq, _⟩ := finishClaimHeader_spec_aux hok.2.2 hhdr hhdrOk
                    rw [hkeq] at hkind; rcases hkind with h | h <;> cases h
                  | false =>
                    rw [h1] at hhdr; dsimp only at hhdr
                    cases h2 : Nat.beq lo 2 with
                    | false => rw [h2] at hhdr; subst hhdr; cases hhdrOk
                    | true =>
                      rw [h2] at hhdr; dsimp only at hhdr
                      obtain ⟨hkeq, _⟩ := finishClaimHeader_spec_aux hok.2.2 hhdr hhdrOk
                      rw [hkeq] at hkind; rcases hkind with h | h <;> cases h

private theorem parseClaimContext_split {s : ByteList} {pCtx : ParseClaimContext}
    (hok : ByteListOk s) (hCtx : parseClaimContext s = pCtx) (hCtxOk : pCtx.ok = true) :
    ByteListOk pCtx.rest ∧
    ∃ (cSpec cBind cAx : ByteList),
      s = byteListAppend cSpec (byteListAppend cBind (byteListAppend cAx pCtx.rest)) ∧
      Reads (Ixon.Serialize.get : Ixon.GetM Address) (byteArrayOfByteList cSpec)
        (addressOfAddr64 specDigest64) ∧
      Reads (Ixon.Serialize.get : Ixon.GetM Address) (byteArrayOfByteList cBind)
        (addressOfAddr64 pCtx.bindingAddr) ∧
      Reads Ix.Claim.getOptAddr (byteArrayOfByteList cAx)
        (if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none) := by
  unfold parseClaimContext at hCtx
  dsimp only at hCtx
  generalize hpSpecDef : parseAddr64 s = pSpec at hCtx
  cases hpSpecOk : (pSpec.ok && addr64Eq pSpec.addr specDigest64) with
  | false => simp only [hpSpecOk] at hCtx; subst hCtx; cases hCtxOk
  | true =>
    simp only [hpSpecOk] at hCtx
    obtain ⟨hS1, hS2⟩ := (Bool.and_eq_true _ _).mp hpSpecOk
    have hSpecEq : pSpec.addr = specDigest64 := (addr64Eq_iff _ _).mp hS2
    generalize hpBindDef : parseAddr64 pSpec.rest = pBind at hCtx
    cases hpBindOk : pBind.ok with
    | false => simp only [hpBindOk] at hCtx; subst hCtx; cases hCtxOk
    | true =>
      simp only [hpBindOk] at hCtx
      generalize hpAxDef : parseOptAddr64 pBind.rest = pAx at hCtx
      cases hpAxOk : pAx.ok with
      | false => simp only [hpAxOk] at hCtx; subst hCtx; cases hCtxOk
      | true =>
        simp only [hpAxOk] at hCtx; subst hCtx
        obtain ⟨_, hSRest, _, _, _, cSpec, hspSpec, _, _, hrSpec⟩ := parseAddr64_reads hok hpSpecDef hS1
        obtain ⟨_, hBRest, _, _, _, cBind, hspBind, _, _, hrBind⟩ := parseAddr64_reads hSRest hpBindDef hpBindOk
        obtain ⟨_, hAxRest, cAx, hspAx, _, _, hrAx⟩ := parseOptAddr64_reads hBRest hpAxDef hpAxOk
        rw [hSpecEq] at hrSpec
        refine ⟨hAxRest, cSpec, cBind, cAx, ?_, hrSpec, hrBind, hrAx⟩
        rw [hspSpec, hspBind, hspAx]

private theorem wireCheckOrCheckEnv_v10_11_refines_deEvalAssumedClaim
    {bs : ByteList} {hdr : ClaimHeader}
    {pCtx : ParseClaimContext} {pBody : ParseAddr64}
    {pAsm : ParseOptAddr64} {pEval : ParseAddr64}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .check ∨ hdr.kind = .checkEnv)
    (hval : hdr.validator = 10 ∨ hdr.validator = 11)
    (hCtx : parseClaimContext hdr.rest = pCtx) (hCtxOk : pCtx.ok = true)
    (hBody : parseAddr64 pCtx.rest = pBody) (hBodyOk : pBody.ok = true)
    (hAsm : parseOptAddr64 pBody.rest = pAsm) (hAsmOk : pAsm.ok = true)
    (hEval : parseAddr64 pAsm.rest = pEval) (hEvalOk : pEval.ok = true)
    (hEnd : pEval.rest = .nil) :
    Ix.DynamicLink.deEvalAssumedClaim (byteArrayOfByteList bs) =
      .ok {
        ctx := {
          spec := addressOfAddr64 specDigest64
          binding := addressOfAddr64 pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 11
          literalClass := false
        }
        kind := match hdr.kind with
          | .check => .check (addressOfAddr64 pBody.addr)
          | _ => .checkEnv (addressOfAddr64 pBody.addr)
        assumptions := if pAsm.hasAddr then some (addressOfAddr64 pAsm.addr) else none
        evalAssumptions := addressOfAddr64 pEval.addr
      } := by
  obtain ⟨hRestOk, _, hbsEq⟩ := parseClaimHeader_check_or_checkEnv_bytes hok hhdr hhdrOk hkind
  obtain ⟨hCtxRestOk, cSpec, cBind, cAx, hspCtx, hrSpec, hrBind, hrAx⟩ :=
    parseClaimContext_split hRestOk hCtx hCtxOk
  obtain ⟨_, hBodyRestOk, _, _, _, cBody, hspBody, _, _, hrBody⟩ :=
    parseAddr64_reads hCtxRestOk hBody hBodyOk
  obtain ⟨_, hAsmRestOk, cAsm, hspAsm, _, _, hrAsm⟩ :=
    parseOptAddr64_reads hBodyRestOk hAsm hAsmOk
  obtain ⟨_, _, _, _, _, cEval, hspEval, _, _, hrEval⟩ :=
    parseAddr64_reads hAsmRestOk hEval hEvalOk
  rw [hEnd, byteListAppend_nil_right] at hspEval
  set tagByte : Nat := match hdr.kind with | .check => 228 | _ => 229
  set tagVal : UInt64 := match hdr.kind with
    | .check => Ix.Claim.VARIANT_CHECK_CLAIM
    | _ => Ix.Claim.VARIANT_CHECK_ENV_CLAIM
  have hrTag : Reads (Ixon.getTagN 4) (byteArrayOfByteList (.cons tagByte .nil))
      ⟨Ix.Claim.FLAG_CLAIM, tagVal⟩ := by
    dsimp only [tagByte, tagVal]
    rcases hkind with hk | hk
    · rw [hk]; exact getTagN4_checkOrCheckEnv_reads 228 Ix.Claim.VARIANT_CHECK_CLAIM (Or.inl ⟨rfl, rfl⟩)
    · rw [hk]; exact getTagN4_checkOrCheckEnv_reads 229 Ix.Claim.VARIANT_CHECK_ENV_CLAIM (Or.inr ⟨rfl, rfl⟩)
  have hrFmt : Reads Ixon.getU8 (byteArrayOfByteList (.cons 4 .nil)) (4 : UInt8) := by
    rw [byteArrayOfByteList_singleton]; exact getU8_reads (4 : UInt8)
  have hrVal : Reads Ixon.getU8 (byteArrayOfByteList (.cons hdr.validator .nil))
      (UInt8.ofNat hdr.validator) := by
    rw [byteArrayOfByteList_singleton]; exact getU8_reads (UInt8.ofNat hdr.validator)
  have hbsSplit :
      byteArrayOfByteList bs =
        ByteArray.empty ++
        (byteArrayOfByteList (.cons tagByte .nil) ++
        (byteArrayOfByteList (.cons 4 .nil) ++
        (byteArrayOfByteList (.cons hdr.validator .nil) ++
        (byteArrayOfByteList cSpec ++
        (byteArrayOfByteList cBind ++
        (byteArrayOfByteList cAx ++
        (byteArrayOfByteList cBody ++
        (byteArrayOfByteList cAsm ++
        (byteArrayOfByteList cEval ++ ByteArray.empty))))))))) := by
    rw [ByteArray.empty_append, ByteArray.append_empty, hbsEq,
        show ByteList.cons tagByte (.cons 4 (.cons hdr.validator hdr.rest)) =
          byteListAppend (.cons tagByte .nil)
            (byteListAppend (.cons 4 .nil)
              (byteListAppend (.cons hdr.validator .nil) hdr.rest)) from rfl,
        hspCtx, hspBody, hspAsm, hspEval]
    simp only [byteArrayOfByteList_append]
  have hrun :
      Ix.DynamicLink.getEvalAssumedClaim { idx := 0, bytes := byteArrayOfByteList bs } =
        .ok
          { ctx := {
              spec := addressOfAddr64 specDigest64
              binding := addressOfAddr64 pCtx.bindingAddr
              axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
              bindingAssumed := Nat.beq hdr.validator 11
              literalClass := false
            }
            kind := match hdr.kind with
              | .check => .check (addressOfAddr64 pBody.addr)
              | _ => .checkEnv (addressOfAddr64 pBody.addr)
            assumptions := if pAsm.hasAddr then some (addressOfAddr64 pAsm.addr) else none
            evalAssumptions := addressOfAddr64 pEval.addr }
          { idx := (byteArrayOfByteList bs).size, bytes := byteArrayOfByteList bs } := by
    have hidx0 : (0 : Nat) = ByteArray.empty.size := rfl
    have hrunAux :
        Ix.DynamicLink.getEvalAssumedClaim
          { idx := ByteArray.empty.size
            bytes :=
              ByteArray.empty ++
              (byteArrayOfByteList (.cons tagByte .nil) ++
              (byteArrayOfByteList (.cons 4 .nil) ++
              (byteArrayOfByteList (.cons hdr.validator .nil) ++
              (byteArrayOfByteList cSpec ++
              (byteArrayOfByteList cBind ++
              (byteArrayOfByteList cAx ++
              (byteArrayOfByteList cBody ++
              (byteArrayOfByteList cAsm ++
              (byteArrayOfByteList cEval ++ ByteArray.empty))))))))) } =
        .ok
          { ctx := {
              spec := addressOfAddr64 specDigest64
              binding := addressOfAddr64 pCtx.bindingAddr
              axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
              bindingAssumed := Nat.beq hdr.validator 11
              literalClass := false
            }
            kind := match hdr.kind with
              | .check => .check (addressOfAddr64 pBody.addr)
              | _ => .checkEnv (addressOfAddr64 pBody.addr)
            assumptions := if pAsm.hasAddr then some (addressOfAddr64 pAsm.addr) else none
            evalAssumptions := addressOfAddr64 pEval.addr }
          { idx :=
              (((((((((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
                byteArrayOfByteList (.cons 4 .nil)) ++
                byteArrayOfByteList (.cons hdr.validator .nil)) ++
                byteArrayOfByteList cSpec) ++
                byteArrayOfByteList cBind) ++
                byteArrayOfByteList cAx) ++
                byteArrayOfByteList cBody) ++
                byteArrayOfByteList cAsm) ++
                byteArrayOfByteList cEval).size
            bytes :=
              (((((((((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
                byteArrayOfByteList (.cons 4 .nil)) ++
                byteArrayOfByteList (.cons hdr.validator .nil)) ++
                byteArrayOfByteList cSpec) ++
                byteArrayOfByteList cBind) ++
                byteArrayOfByteList cAx) ++
                byteArrayOfByteList cBody) ++
                byteArrayOfByteList cAsm) ++
                byteArrayOfByteList cEval) ++ ByteArray.empty } := by
      unfold Ix.DynamicLink.getEvalAssumedClaim
      rw [getm_bind_reads_assoc hrTag]
      have hTagGuard :
          (Ix.Claim.FLAG_CLAIM == Ix.Claim.FLAG_CLAIM &&
            (tagVal == Ix.Claim.VARIANT_CHECK_CLAIM || tagVal == Ix.Claim.VARIANT_CHECK_ENV_CLAIM)) = true := by
        dsimp only [tagVal]
        rcases hkind with hk | hk <;> simp [hk, Ix.Claim.FLAG_CLAIM,
          Ix.Claim.VARIANT_CHECK_CLAIM, Ix.Claim.VARIANT_CHECK_ENV_CLAIM]
      simp only [hTagGuard, ↓reduceIte]
      rw [getm_bind_reads_assoc hrFmt]
      have hFmtGuard : ((4 : UInt8) == Ixon.Env.OBJECT_FORMAT) = true := rfl
      simp only [hFmtGuard, ↓reduceIte]
      rw [getm_bind_reads_assoc hrVal]
      have hTail : ∀ (bA : Bool), bA = Nat.beq hdr.validator 11 →
          (do
            let spec ← (Ixon.Serialize.get : Ixon.GetM Address)
            let binding ← (Ixon.Serialize.get : Ixon.GetM Address)
            let axioms ← Ix.Claim.getOptAddr
            let kind ←
              if tagVal == Ix.Claim.VARIANT_CHECK_CLAIM then
                Ix.DynamicLink.EvalAssumedKind.check <$> (Ixon.Serialize.get : Ixon.GetM Address)
              else
                Ix.DynamicLink.EvalAssumedKind.checkEnv <$> (Ixon.Serialize.get : Ixon.GetM Address)
            let assumptions ← Ix.Claim.getOptAddr
            let evalAssumptions ← (Ixon.Serialize.get : Ixon.GetM Address)
            let st ← (get : Ixon.GetM Ixon.GetState)
            unless st.idx == st.bytes.size do
              throw s!"getEvalAssumedClaim: trailing bytes ({st.bytes.size - st.idx})"
            let ctx : Ix.ClaimContext := { spec, binding, axioms, bindingAssumed := bA }
            pure ({ ctx, kind, assumptions, evalAssumptions } : Ix.DynamicLink.EvalAssumedClaim))
            { idx :=
                (((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
                  byteArrayOfByteList (.cons 4 .nil)) ++
                  byteArrayOfByteList (.cons hdr.validator .nil)).size
              bytes :=
                (((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
                  byteArrayOfByteList (.cons 4 .nil)) ++
                  byteArrayOfByteList (.cons hdr.validator .nil)) ++
                (byteArrayOfByteList cSpec ++
                (byteArrayOfByteList cBind ++
                (byteArrayOfByteList cAx ++
                (byteArrayOfByteList cBody ++
                (byteArrayOfByteList cAsm ++
                (byteArrayOfByteList cEval ++ ByteArray.empty)))))) } =
          .ok
            { ctx := {
                spec := addressOfAddr64 specDigest64
                binding := addressOfAddr64 pCtx.bindingAddr
                axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
                bindingAssumed := Nat.beq hdr.validator 11
                literalClass := false
              }
              kind := match hdr.kind with
                | .check => .check (addressOfAddr64 pBody.addr)
                | _ => .checkEnv (addressOfAddr64 pBody.addr)
              assumptions := if pAsm.hasAddr then some (addressOfAddr64 pAsm.addr) else none
              evalAssumptions := addressOfAddr64 pEval.addr }
            { idx :=
                (((((((((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
                  byteArrayOfByteList (.cons 4 .nil)) ++
                  byteArrayOfByteList (.cons hdr.validator .nil)) ++
                  byteArrayOfByteList cSpec) ++
                  byteArrayOfByteList cBind) ++
                  byteArrayOfByteList cAx) ++
                  byteArrayOfByteList cBody) ++
                  byteArrayOfByteList cAsm) ++
                  byteArrayOfByteList cEval).size
              bytes :=
                (((((((((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
                  byteArrayOfByteList (.cons 4 .nil)) ++
                  byteArrayOfByteList (.cons hdr.validator .nil)) ++
                  byteArrayOfByteList cSpec) ++
                  byteArrayOfByteList cBind) ++
                  byteArrayOfByteList cAx) ++
                  byteArrayOfByteList cBody) ++
                  byteArrayOfByteList cAsm) ++
                  byteArrayOfByteList cEval) ++ ByteArray.empty } := by
        intro bA hbA
        subst hbA
        rw [getm_bind_reads_assoc hrSpec]
        rw [getm_bind_reads_assoc hrBind]
        rw [getm_bind_reads_assoc hrAx]
        rcases hkind with hk | hk
        · have hIsChk : (tagVal == Ix.Claim.VARIANT_CHECK_CLAIM) = true := by
            dsimp only [tagVal]; rw [hk]; rfl
          simp only [hIsChk, ↓reduceIte, hk]
          rw [getm_bind_reads_assoc (reads_map_getm Ix.DynamicLink.EvalAssumedKind.check hrBody)]
          rw [getm_bind_reads_assoc hrAsm]
          rw [getm_bind_reads_assoc hrEval]
          rw [getm_get_bind]
          simp only [ByteArray.append_empty, beq_self_eq_true, ↓reduceIte]
          rfl
        · have hNotChk : (tagVal == Ix.Claim.VARIANT_CHECK_CLAIM) = false := by
            dsimp only [tagVal]; rw [hk]; decide
          simp only [hNotChk, Bool.false_eq_true, ↓reduceIte, hk]
          rw [getm_bind_reads_assoc (reads_map_getm Ix.DynamicLink.EvalAssumedKind.checkEnv hrBody)]
          rw [getm_bind_reads_assoc hrAsm]
          rw [getm_bind_reads_assoc hrEval]
          rw [getm_get_bind]
          simp only [ByteArray.append_empty, beq_self_eq_true, ↓reduceIte]
          rfl
      rcases hval with hv | hv
      · have h10 : (UInt8.ofNat hdr.validator == Ix.DynamicLink.VALIDATOR_EVAL_ASSUMED) = true := by
          rw [hv]; decide
        simp only [h10, ↓reduceIte]
        rw [getm_pure_bind]
        exact hTail false (by rw [hv]; rfl)
      · have h10f : (UInt8.ofNat hdr.validator == Ix.DynamicLink.VALIDATOR_EVAL_ASSUMED) = false := by
          rw [hv]; decide
        have h11 : (UInt8.ofNat hdr.validator == Ix.DynamicLink.VALIDATOR_BINDING_EVAL_ASSUMED) = true := by
          rw [hv]; decide
        simp only [h10f, h11, Bool.false_eq_true, ↓reduceIte]
        rw [getm_pure_bind]
        exact hTail true (by rw [hv]; rfl)
    have hAssocEq :
        (((((((((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
          byteArrayOfByteList (.cons 4 .nil)) ++
          byteArrayOfByteList (.cons hdr.validator .nil)) ++
          byteArrayOfByteList cSpec) ++
          byteArrayOfByteList cBind) ++
          byteArrayOfByteList cAx) ++
          byteArrayOfByteList cBody) ++
          byteArrayOfByteList cAsm) ++
          byteArrayOfByteList cEval) ++ ByteArray.empty = byteArrayOfByteList bs := by
      rw [hbsSplit]
      simp only [ByteArray.append_assoc]
    have hSizeEq :
        (((((((((ByteArray.empty ++ byteArrayOfByteList (.cons tagByte .nil)) ++
          byteArrayOfByteList (.cons 4 .nil)) ++
          byteArrayOfByteList (.cons hdr.validator .nil)) ++
          byteArrayOfByteList cSpec) ++
          byteArrayOfByteList cBind) ++
          byteArrayOfByteList cAx) ++
          byteArrayOfByteList cBody) ++
          byteArrayOfByteList cAsm) ++
          byteArrayOfByteList cEval).size = (byteArrayOfByteList bs).size := by
      rw [← hAssocEq, ByteArray.append_empty]
    conv_lhs => rw [hidx0, hbsSplit]
    rw [hrunAux, hAssocEq, hSizeEq]
  unfold Ix.DynamicLink.deEvalAssumedClaim Ixon.runGet EStateM.run
  rw [hrun]

/-- **Forward wire refinement for Validator `10`/`11` `Check` claims:**
every valid `ByteListOk` `Check` claim buffer under validator `10` or `11` passing
`checkTrailingRest` decodes under `Ix.DynamicLink.deEvalAssumedClaim` to the exact
`EvalAssumedClaim` with trailing 32-byte `evalAssumptions` (`eval_root`). -/
theorem wireCheck_v10_11_refines_deEvalAssumedClaim
    {bs : ByteList} {hdr : ClaimHeader}
    {pCtx : ParseClaimContext} {pTarget : ParseAddr64}
    {pAsm : ParseOptAddr64} {pEval : ParseAddr64}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .check) (hval : hdr.validator = 10 ∨ hdr.validator = 11)
    (hCtx : parseClaimContext hdr.rest = pCtx) (hCtxOk : pCtx.ok = true)
    (hTarget : parseAddr64 pCtx.rest = pTarget) (hTargetOk : pTarget.ok = true)
    (hAsm : parseOptAddr64 pTarget.rest = pAsm) (hAsmOk : pAsm.ok = true)
    (hEval : parseAddr64 pAsm.rest = pEval) (hEvalOk : pEval.ok = true)
    (hEnd : pEval.rest = .nil) :
    Ix.DynamicLink.deEvalAssumedClaim (byteArrayOfByteList bs) =
      .ok {
        ctx := {
          spec := addressOfAddr64 specDigest64
          binding := addressOfAddr64 pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 11
          literalClass := false
        }
        kind := .check (addressOfAddr64 pTarget.addr)
        assumptions := if pAsm.hasAddr then some (addressOfAddr64 pAsm.addr) else none
        evalAssumptions := addressOfAddr64 pEval.addr
      } := by
  have h := wireCheckOrCheckEnv_v10_11_refines_deEvalAssumedClaim
    hok hhdr hhdrOk (Or.inl hkind) hval hCtx hCtxOk hTarget hTargetOk hAsm hAsmOk hEval hEvalOk hEnd
  rw [hkind] at h
  exact h

/-- **Forward wire refinement for Validator `10`/`11` `CheckEnv` claims:**
every valid `ByteListOk` `CheckEnv` claim buffer under validator `10` or `11` passing
`checkTrailingRest` decodes under `Ix.DynamicLink.deEvalAssumedClaim` to the exact
`EvalAssumedClaim` with trailing 32-byte `evalAssumptions` (`eval_root`). -/
theorem wireCheckEnv_v10_11_refines_deEvalAssumedClaim
    {bs : ByteList} {hdr : ClaimHeader}
    {pCtx : ParseClaimContext} {pRoot : ParseAddr64}
    {pAsm : ParseOptAddr64} {pEval : ParseAddr64}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .checkEnv) (hval : hdr.validator = 10 ∨ hdr.validator = 11)
    (hCtx : parseClaimContext hdr.rest = pCtx) (hCtxOk : pCtx.ok = true)
    (hRoot : parseAddr64 pCtx.rest = pRoot) (hRootOk : pRoot.ok = true)
    (hAsm : parseOptAddr64 pRoot.rest = pAsm) (hAsmOk : pAsm.ok = true)
    (hEval : parseAddr64 pAsm.rest = pEval) (hEvalOk : pEval.ok = true)
    (hEnd : pEval.rest = .nil) :
    Ix.DynamicLink.deEvalAssumedClaim (byteArrayOfByteList bs) =
      .ok {
        ctx := {
          spec := addressOfAddr64 specDigest64
          binding := addressOfAddr64 pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 11
          literalClass := false
        }
        kind := .checkEnv (addressOfAddr64 pRoot.addr)
        assumptions := if pAsm.hasAddr then some (addressOfAddr64 pAsm.addr) else none
        evalAssumptions := addressOfAddr64 pEval.addr
      } := by
  have h := wireCheckOrCheckEnv_v10_11_refines_deEvalAssumedClaim
    hok hhdr hhdrOk (Or.inr hkind) hval hCtx hCtxOk hRoot hRootOk hAsm hAsmOk hEval hEvalOk hEnd
  rw [hkind] at h
  exact h

/-! ## Section 2: Axioms-Tree Leaves Non-Installation & Strength Theorems (`§3.5`) -/

/-- Exact kernel axiom policy satisfied by EVERY `.axiomInfo cv ∈ env.consts` produced by
`IxCCAiur.IxVM.verify` on any self-contained claim (`Check`, `CheckEnv`, `Eval`, `Binding`),
including validators `10`/`11` and claims carrying arbitrary non-empty `axioms` trees:
every `.axiomInfo` is either `propext`, `Classical.choice`, a pinned `Quot` basis constant, an
auxiliary inductive constant, or a kernel-checked `.opaqueDecl` definition — NEVER an unchecked
user axiom from `axLeaves`. -/
def AxiomPolicyInLoaded (rt : WRoleTable) (st : LoadedEnv) (cv : ConstantVal .anon) : Prop :=
  cv.name = propextName ∨
  cv.name = choiceName ∨
  PinnedBasis (.axiomInfo cv) ∨
  cv.name.isAux = true ∨
  ∃ (cv₀ : ConstantVal .anon) (val : Ix.Kernel.Expr .anon),
    DeclFromLoaded rt st (.opaqueDecl cv₀ val) ∧
    cv.name = cv₀.name ∧
    cv.levelParams = cv₀.levelParams ∧
    Rules.Annot 0 cv₀.type cv.type

/-- **Axioms-tree non-installation lemma (`§3.5`):** every `.axiomInfo cv` with
`ConstOriginInLoaded rt st (.axiomInfo cv)` satisfies `AxiomPolicyInLoaded rt st cv` — proving
that `IxCCAiur.IxVM.verify` NEVER installs any unchecked user axiom from `pCtx.axiomsAddr`. -/
theorem axiomInfo_policy_of_constOrigin {rt : WRoleTable} {st : LoadedEnv} {cv : ConstantVal .anon}
    (h : ConstOriginInLoaded rt st (.axiomInfo cv)) :
    AxiomPolicyInLoaded rt st cv := by
  obtain ⟨d, hdFrom, hStored⟩ := h
  cases d with
  | defnDecl _ _ _ =>
    obtain ⟨_, _, hEq, _, _⟩ := hStored
    exact nomatch hEq
  | thmDecl _ _ =>
    obtain ⟨_, _, hEq, _, _⟩ := hStored
    exact nomatch hEq
  | opaqueDecl cv₀ val =>
    obtain ⟨type', hEq, hAnn⟩ := hStored
    cases hEq
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨cv₀, val, hdFrom, rfl, rfl, hAnn⟩)))
  | axiomDecl cv₀ =>
    obtain ⟨type', hEq, _, hStd⟩ := hStored
    cases hEq
    rcases hStd with hP | hC
    · exact Or.inl hP
    · exact Or.inr (Or.inl hC)
  | basisDecl kind =>
    exact Or.inr (Or.inr (Or.inl ⟨kind, hStored⟩))
  | quotDecl _ _ =>
    exact Or.inr (Or.inr (Or.inl ⟨.quotK, hStored⟩))
  | indDecl block _ =>
    rcases hStored with hPin | hAux | ⟨_, _, _, hKinds⟩
    · exact Or.inr (Or.inr (Or.inl hPin))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hAux)))
    · rcases hKinds with ⟨_, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> exact nomatch hEq

/-- Full non-vacuous semantic conclusion for an accepted self-contained Validator `10`/`11`
`Check` claim (`Ix.DynamicLink.EvalAssumedClaim`): decodes via `deEvalAssumedClaim`,
Merkle-authenticates a non-empty `eval_root` tree in `p.trees`, authenticates the role table and
optional `axioms` tree, and proves the checked kernel environment satisfies `AxiomPolicyInLoaded`
and `SeedStoredInEnv`. -/
def CheckEvalAssumedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pTarget : ParseAddr64)
    (pAsm : ParseOptAddr64) (pEval : ParseAddr64) (evalLeaves : List Addr64)
    (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .check ∧
    (hdr.validator = 10 ∨ hdr.validator = 11) ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddr64 pCtx.rest = pTarget ∧
    pTarget.ok = true ∧
    parseOptAddr64 pTarget.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    parseAddr64 pAsm.rest = pEval ∧
    pEval.ok = true ∧
    pEval.rest = .nil ∧
    AuthATreeIn p pEval.addr evalLeaves ∧
    evalLeaves ≠ [] ∧
    (ByteListOk p.claim →
      Ix.DynamicLink.deEvalAssumedClaim (byteArrayOfByteList p.claim) =
        .ok {
          ctx := {
            spec := addressOfAddr64 specDigest64
            binding := addressOfAddr64 pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 11
            literalClass := false
          }
          kind := .check (addressOfAddr64 pTarget.addr)
          assumptions := none
          evalAssumptions := addressOfAddr64 pEval.addr
        }) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    addrIsInertRole rt pTarget.addr = false ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) ∧
    SeedStoredInEnv rt p env pTarget.addr ∧
    LoadedEnvInv p.index st ∧
    BlobTrieAuthIn p st.blobs ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted self-contained Validator `10`/`11`
`CheckEnv` claim (`Ix.DynamicLink.EvalAssumedClaim`) with Merkle-authenticated non-empty
`eval_root` in `p.trees`. -/
def CheckEnvEvalAssumedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pRoot : ParseAddr64)
    (pAsm : ParseOptAddr64) (pEval : ParseAddr64) (evalLeaves : List Addr64)
    (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .checkEnv ∧
    (hdr.validator = 10 ∨ hdr.validator = 11) ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddr64 pCtx.rest = pRoot ∧
    pRoot.ok = true ∧
    parseOptAddr64 pRoot.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    parseAddr64 pAsm.rest = pEval ∧
    pEval.ok = true ∧
    pEval.rest = .nil ∧
    AuthATreeIn p pEval.addr evalLeaves ∧
    evalLeaves ≠ [] ∧
    (ByteListOk p.claim →
      Ix.DynamicLink.deEvalAssumedClaim (byteArrayOfByteList p.claim) =
        .ok {
          ctx := {
            spec := addressOfAddr64 specDigest64
            binding := addressOfAddr64 pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 11
            literalClass := false
          }
          kind := .checkEnv (addressOfAddr64 pRoot.addr)
          assumptions := none
          evalAssumptions := addressOfAddr64 pEval.addr
        }) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthATreeIn p pRoot.addr seeds ∧
    seeds ≠ [] ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) ∧
    (∀ a ∈ seeds, addrIsInertRole rt a = false ∧ SeedStoredInEnv rt p env a) ∧
    LoadedEnvInv p.index st ∧
    BlobTrieAuthIn p st.blobs ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Self-contained Validator `10`/`11` `Check` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d15 = 1`, including Merkle-authenticated non-empty `eval_root`. -/
theorem verify_check_v10_11_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11)
    (hSC : ClaimBytesSelfContained p.claim) :
    CheckEvalAssumedSemantic V p (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨hHash, hdr, pCtx, pTarget, pAsm, rt, st, env, hhdr, hhdrOk, hk, _,
    hpCtx, hpCtxOk, hpTarget, hpTargetOk, hpAsm, hpAsmOk, hpAsmNone, hTrail, _,
    hRT, hAx, hNotInert, hModT, hBundle, hMod, hCons, hSeed, hInv, hBlobs, hOrig⟩ :=
    verify_check_selfContained_semantic V h hKind hNoAsm
  have hValHdr : hdr.validator = 10 ∨ hdr.validator = 11 := hhdr ▸ hVal
  obtain ⟨pEval, evalRes, hpEval, hpEvalOk, hpEvalEnd, hEvalLoad, hEvalOk, hEvalNe⟩ :=
    (checkTrailingEvalRootStore_10_11 hValHdr).mp hTrail
  have hEvalTree : AuthATreeIn p pEval.addr (addr64ListToList evalRes.leaves) :=
    loadAssumptionTreeStore_sound hEvalLoad hEvalOk
  have hEvalListNe : addr64ListToList evalRes.leaves ≠ [] := by
    cases hl : evalRes.leaves with
    | nil => exact absurd hl hEvalNe
    | cons _ _ => simp [addr64ListToList]
  refine ⟨hHash, hdr, pCtx, pTarget, pAsm, pEval, addr64ListToList evalRes.leaves, rt, st, env,
    hhdr, hhdrOk, hk, hValHdr, hpCtx, hpCtxOk, hpTarget, hpTargetOk,
    hpAsm, hpAsmOk, hpAsmNone, hpEval, hpEvalOk, hpEvalEnd, hEvalTree, hEvalListNe, ?_,
    hRT, hAx, hNotInert, hModT, hBundle, hMod, hCons, ?_, hSeed, hInv, hBlobs, hOrig⟩
  · intro hOk
    have hde := wireCheck_v10_11_refines_deEvalAssumedClaim hOk hhdr hhdrOk hk hValHdr
      hpCtx hpCtxOk hpTarget hpTargetOk hpAsm hpAsmOk hpEval hpEvalOk hpEvalEnd
    rw [hpAsmNone] at hde
    exact hde
  · intro cv hmem
    exact axiomInfo_policy_of_constOrigin (hOrig (.axiomInfo cv) hmem)

/-- Self-contained Validator `10`/`11` `CheckEnv` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d15 = 1`, including Merkle-authenticated non-empty `eval_root`. -/
theorem verify_checkEnv_v10_11_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11)
    (hSC : ClaimBytesSelfContained p.claim) :
    CheckEnvEvalAssumedSemantic V p (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨hHash, hdr, pCtx, pRoot, pAsm, rt, st, seeds, env, hhdr, hhdrOk, hk, _,
    hpCtx, hpCtxOk, hpRoot, hpRootOk, hpAsm, hpAsmOk, hpAsmNone, hTrail, _,
    hRT, hAx, hSeedsTree, hSeedsNe, hModT, hBundle, hMod, hCons, hAll, hInv, hBlobs, hOrig⟩ :=
    verify_checkEnv_selfContained_semantic V h hKind hNoAsm
  have hValHdr : hdr.validator = 10 ∨ hdr.validator = 11 := hhdr ▸ hVal
  obtain ⟨pEval, evalRes, hpEval, hpEvalOk, hpEvalEnd, hEvalLoad, hEvalOk, hEvalNe⟩ :=
    (checkTrailingEvalRootStore_10_11 hValHdr).mp hTrail
  have hEvalTree : AuthATreeIn p pEval.addr (addr64ListToList evalRes.leaves) :=
    loadAssumptionTreeStore_sound hEvalLoad hEvalOk
  have hEvalListNe : addr64ListToList evalRes.leaves ≠ [] := by
    cases hl : evalRes.leaves with
    | nil => exact absurd hl hEvalNe
    | cons _ _ => simp [addr64ListToList]
  refine ⟨hHash, hdr, pCtx, pRoot, pAsm, pEval, addr64ListToList evalRes.leaves, rt, st, seeds, env,
    hhdr, hhdrOk, hk, hValHdr, hpCtx, hpCtxOk, hpRoot, hpRootOk,
    hpAsm, hpAsmOk, hpAsmNone, hpEval, hpEvalOk, hpEvalEnd, hEvalTree, hEvalListNe, ?_,
    hRT, hAx, hSeedsTree, hSeedsNe, hModT, hBundle, hMod, hCons, ?_, hAll, hInv, hBlobs, hOrig⟩
  · intro hOk
    have hde := wireCheckEnv_v10_11_refines_deEvalAssumedClaim hOk hhdr hhdrOk hk hValHdr
      hpCtx hpCtxOk hpRoot hpRootOk hpAsm hpAsmOk hpEval hpEvalOk hpEvalEnd
    rw [hpAsmNone] at hde
    exact hde
  · intro cv hmem
    exact axiomInfo_policy_of_constOrigin (hOrig (.axiomInfo cv) hmem)

/-- **Unconditional Validator `10`/`11` `Check` `eval_root` Merkle Authentication (`S8-08` part 3):**
for ANY accepted validator `10` or `11` `Check` claim (self-contained OR compositional, zero
`SetTheory` hypothesis required), the trailing 32-byte `eval_root` parses cleanly at EOF and
is a non-empty Merkle-authenticated tree root present in `p.trees` (`AuthATreeIn` and
`evalLeaves ≠ []`). -/
theorem verify_check_v10_11_evalRoot_auth
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pTarget := parseAddr64 pCtx.rest
    let pAsm := parseOptAddr64 pTarget.rest
    let pEval := parseAddr64 pAsm.rest
    pEval.ok = true ∧
    pEval.rest = .nil ∧
    ∃ evalLeaves, AuthATreeIn p pEval.addr evalLeaves ∧ evalLeaves ≠ [] := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, _⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      unfold verifyCheckStore at h
      cases hprep : prepareCheckStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some prep =>
        unfold prepareCheckStore at hprep
        cases hv : isCheckValidator hdr.validator with
        | false => rw [hv] at hprep; exact nomatch hprep
        | true =>
          rw [hv] at hprep; dsimp only at hprep
          set pCtx := parseClaimContext hdr.rest
          cases hcok : pCtx.ok with
          | false => rw [hcok] at hprep; exact nomatch hprep
          | true =>
            rw [hcok] at hprep; dsimp only at hprep
            set pTarget := parseAddr64 pCtx.rest
            cases htok : pTarget.ok with
            | false => rw [htok] at hprep; exact nomatch hprep
            | true =>
              rw [htok] at hprep; dsimp only at hprep
              set pAsm := parseOptAddr64 pTarget.rest
              cases haok : pAsm.ok with
              | false => rw [haok] at hprep; exact nomatch hprep
              | true =>
                rw [haok] at hprep; dsimp only at hprep
                cases htr : checkTrailingEvalRootStore p.index hdr.validator pAsm.rest with
                | false => rw [htr] at hprep; exact nomatch hprep
                | true =>
                  obtain ⟨pEval', evalRes, hpEval, hpEvalOk, hpEvalEnd, hEvalLoad, hEvalOk, hEvalNe⟩ :=
                    (checkTrailingEvalRootStore_10_11 hVal).mp htr
                  have hEvalTree :
                      AuthATreeIn p pEval'.addr (addr64ListToList evalRes.leaves) :=
                    loadAssumptionTreeStore_sound hEvalLoad hEvalOk
                  have hEvalListNe : addr64ListToList evalRes.leaves ≠ [] := by
                    cases hl : evalRes.leaves with
                    | nil => exact absurd hl hEvalNe
                    | cons _ _ => simp [addr64ListToList]
                  dsimp only
                  rw [hpEval]
                  exact ⟨hpEvalOk, hpEvalEnd,
                    addr64ListToList evalRes.leaves, hEvalTree, hEvalListNe⟩

/-- **Unconditional Validator `10`/`11` `CheckEnv` `eval_root` Merkle Authentication (`S8-08` part 3):**
for ANY accepted validator `10` or `11` `CheckEnv` claim (self-contained OR compositional, zero
`SetTheory` hypothesis required), the trailing 32-byte `eval_root` parses cleanly at EOF and
is a non-empty Merkle-authenticated tree root present in `p.trees` (`AuthATreeIn` and
`evalLeaves ≠ []`). -/
theorem verify_checkEnv_v10_11_evalRoot_auth
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pRoot := parseAddr64 pCtx.rest
    let pAsm := parseOptAddr64 pRoot.rest
    let pEval := parseAddr64 pAsm.rest
    pEval.ok = true ∧
    pEval.rest = .nil ∧
    ∃ evalLeaves, AuthATreeIn p pEval.addr evalLeaves ∧ evalLeaves ≠ [] := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, _⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      unfold verifyCheckEnvStore at h
      cases hprep : prepareCheckEnvStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some prep =>
        unfold prepareCheckEnvStore at hprep
        cases hv : isCheckValidator hdr.validator with
        | false => rw [hv] at hprep; exact nomatch hprep
        | true =>
          rw [hv] at hprep; dsimp only at hprep
          set pCtx := parseClaimContext hdr.rest
          cases hcok : pCtx.ok with
          | false => rw [hcok] at hprep; exact nomatch hprep
          | true =>
            rw [hcok] at hprep; dsimp only at hprep
            set pRoot := parseAddr64 pCtx.rest
            cases hrok : pRoot.ok with
            | false => rw [hrok] at hprep; exact nomatch hprep
            | true =>
              rw [hrok] at hprep; dsimp only at hprep
              set pAsm := parseOptAddr64 pRoot.rest
              cases haok : pAsm.ok with
              | false => rw [haok] at hprep; exact nomatch hprep
              | true =>
                rw [haok] at hprep; dsimp only at hprep
                cases htr : checkTrailingEvalRootStore p.index hdr.validator pAsm.rest with
                | false => rw [htr] at hprep; exact nomatch hprep
                | true =>
                  obtain ⟨pEval', evalRes, hpEval, hpEvalOk, hpEvalEnd, hEvalLoad, hEvalOk, hEvalNe⟩ :=
                    (checkTrailingEvalRootStore_10_11 hVal).mp htr
                  have hEvalTree :
                      AuthATreeIn p pEval'.addr (addr64ListToList evalRes.leaves) :=
                    loadAssumptionTreeStore_sound hEvalLoad hEvalOk
                  have hEvalListNe : addr64ListToList evalRes.leaves ≠ [] := by
                    cases hl : evalRes.leaves with
                    | nil => exact absurd hl hEvalNe
                    | cons _ _ => simp [addr64ListToList]
                  dsimp only
                  rw [hpEval]
                  exact ⟨hpEvalOk, hpEvalEnd,
                    addr64ListToList evalRes.leaves, hEvalTree, hEvalListNe⟩

/-- **Axioms-tree non-installation theorem for self-contained `Check` (ALL validators `3, 4, 10, 11`,
):** when an accepted self-contained `Check` claim carries a non-empty `axioms`
field (`pCtx.hasAxioms = true`), the axioms tree is Merkle-authenticated (`AuthATreeIn`), `env` is
tied to `st` via `ConstOriginInLoaded`, and no unchecked user axiom is installed in `env`
(`AxiomPolicyInLoaded`). -/
theorem verify_check_axiomsTree_sound (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pTarget := parseAddr64 pCtx.rest
    ∃ (axLeaves : List Addr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      EnvModelT V .verified env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      SeedStoredInEnv rt p env pTarget.addr ∧
      LoadedEnvInv p.index st ∧
      (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨_, hdr, pCtx, pTarget, _, rt, st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, hRT, hAx, _, hModT, _, hMod, hCons, hSeed, hInv, _, hOrig⟩ :=
    verify_check_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpTarget
  obtain ⟨axLeaves, hAuthAx⟩ := hAx hHasAx
  exact ⟨axLeaves, rt, st, env, hAuthAx, hRT, hModT, hMod, hCons, hSeed, hInv, hOrig,
    fun cv hmem => axiomInfo_policy_of_constOrigin (hOrig (.axiomInfo cv) hmem)⟩

/-- **Axioms-tree non-installation theorem for self-contained `CheckEnv` (ALL validators `3, 4, 10, 11`,
).** -/
theorem verify_checkEnv_axiomsTree_sound (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pRoot := parseAddr64 pCtx.rest
    ∃ (axLeaves seeds : List Addr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthATreeIn p pRoot.addr seeds ∧
      seeds ≠ [] ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      EnvModelT V .verified env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, SeedStoredInEnv rt p env a) ∧
      LoadedEnvInv p.index st ∧
      (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨_, hdr, pCtx, pRoot, _, rt, st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, hRT, hAx, hSeedsTree, hSeedsNe, hModT, _, hMod, hCons, hAll, hInv, _, hOrig⟩ :=
    verify_checkEnv_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpRoot
  obtain ⟨axLeaves, hAuthAx⟩ := hAx hHasAx
  exact ⟨axLeaves, seeds, rt, st, env, hAuthAx, hSeedsTree, hSeedsNe, hRT, hModT, hMod, hCons,
    fun a ha => (hAll a ha).2, hInv, hOrig,
    fun cv hmem => axiomInfo_policy_of_constOrigin (hOrig (.axiomInfo cv) hmem)⟩

/-- **Axioms-tree non-installation theorem for self-contained `Eval`:**
ties `env` directly to the authenticated input/output constants (`AuthConstStrictIn`), their
`EvalPairSemantic` + `DefEq`, and `ConstOriginInLoaded`. -/
theorem verify_eval_axiomsTree_sound (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .eval)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pIn := parseAddr64 pCtx.rest
    let pOut := parseAddr64 pIn.rest
    ∃ (axLeaves : List Addr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon)
      (hsem : EvalSound.EvalPairSemantic env (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr)),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      AuthConstStrictIn p pIn.addr ∧
      AuthConstStrictIn p pOut.addr ∧
      EnvModelT V .verified env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
      LoadedEnvInv p.index st ∧
      (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨_, hdr, pCtx, pIn, pOut, _, rt, st, env, hsem, hhdr, _, _, _, hpCtx, _, hpIn, _, hpOut, _,
    _, _, _, _, _, hRT, hAx, hInAuth, hOutAuth, hModT, _, hMod, hCons, _, hDefEq, _, _, hInv, _, hOrig⟩ :=
    verify_eval_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpIn; subst hpOut
  obtain ⟨axLeaves, hAuthAx⟩ := hAx hHasAx
  exact ⟨axLeaves, rt, st, env, hsem, hAuthAx, hRT, hInAuth, hOutAuth, hModT, hMod, hCons, hDefEq,
    hInv, hOrig, fun cv hmem => axiomInfo_policy_of_constOrigin (hOrig (.axiomInfo cv) hmem)⟩

/-! ## Section 3: `Circuit` Theorem-Placeholder Blindness (`B1c-7`, `B1d-3`)

Repackages `IxCK/Kernel/Verify/CoreFastThmBlind.lean` to record that `Circuit` never unfolds
`.thmInfo` values, so two `FinalEnv`s agreeing on all non-theorem lookups (`FinalThmBlindEq`)
produce identical `whnfFinal`, `inferFinal`, `isDefEqFinal`, and `ensureSortFinal` results.

*Honest scope note (`B1c-6`, `B1d-3`):* remaining compositional-shard assuming-leaf differences
(record recursor rules, per-root annotations, syntactic `isRec` in `ClaimVerify.lean`) and
`blockIsModeled*` reading only loaded records (`Store.absent`) lie outside self-contained claims
(`pAsm.hasAddr = false`) and are not resolved by these lemmas. -/

/-- `unfoldConstHeadFinal` NEVER unfolds `.thmInfo cv v` (independent of `v`). -/
theorem unfoldConstHeadFinal_thmInfo {md : Mode} {ctx : FinalEnv md} {n : Key md}
    {us : List Level} {cv : ConstantVal md} {v : Ix.Kernel.Expr md}
    (hf : finalFind? ctx.trie n = some (.thmInfo cv v)) :
    unfoldConstHeadFinal ctx (.const n us) = none := by
  unfold unfoldConstHeadFinal
  dsimp only
  rw [hf]

/-- `unfoldDefinitionFinal` NEVER unfolds `.thmInfo cv v` (independent of `v`). -/
theorem unfoldDefinitionFinal_thmInfo {md : Mode} {ctx : FinalEnv md} {e : Ix.Kernel.Expr md}
    {n : Key md} {us : List Level} {cv : ConstantVal md} {v : Ix.Kernel.Expr md}
    (hfn : e.getAppFn = .const n us)
    (hf : finalFind? ctx.trie n = some (.thmInfo cv v)) :
    unfoldDefinitionFinal ctx e = none := by
  unfold unfoldDefinitionFinal
  rw [hfn]
  dsimp only
  rw [hf]

/-- **Full `Circuit` observational invariance under `.thmInfo` body substitution (`B1c-7`):**
any two `FinalEnv`s agreeing modulo `.thmInfo` body values (`FinalThmBlindEq ctx₁ ctx₂`, e.g.,
replacing real theorem proof terms with the assuming leaf's `.thmInfo cv (.sort .zero)`
placeholder) produce bit-identical results on `whnfFinal`, `inferFinal`, `isDefEqFinal`, and
`ensureSortFinal`. -/
theorem coreFinal_thmPlaceholder_irrel {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) :
    (∀ fuel d e, whnfFinal fuel ctx₁ d e = whnfFinal fuel ctx₂ d e) ∧
    (∀ fuel d e, inferFinal fuel ctx₁ d e = inferFinal fuel ctx₂ d e) ∧
    (∀ fuel d a b, isDefEqFinal fuel ctx₁ d a b = isDefEqFinal fuel ctx₂ d a b) ∧
    (∀ fuel d e, ensureSortFinal fuel ctx₁ d e = ensureSortFinal fuel ctx₂ d e) :=
  ⟨whnfFinal_thmBlind h, inferFinal_thmBlind_eq h, isDefEqFinal_thmBlind h, ensureSortFinal_thmBlind h⟩

/-! ## Section 4: Run-Hashed `ByteArray` Collision & Channel-7 Model-Advice Framework (`A2d-2`, `A2d-3`, `V1-2`, `V1-3`) -/

/-- **Strictly claim-bytes run-scoped BLAKE3 collision (`N4` + `A2c-1`):**
a genuine `ByteArray` collision specifically between `p.claim` and the consumer's `refClaim`. -/
def ClaimBytesCollision (p : VerifyParams) (refClaim : ByteArray) : Prop :=
  byteArrayOfByteList p.claim ≠ refClaim ∧
  addr64OfAddress (_root_.Address.blake3Pure (byteArrayOfByteList p.claim)) =
    addr64OfAddress (_root_.Address.blake3Pure refClaim)

/-- **Strictly role-table run-scoped BLAKE3 collision:**
a genuine `ByteArray` collision specifically between an authenticated `p.roles` entry at `bindAddr`
and the consumer's reference role-table bytes `refRoleBytes`. -/
def RoleTableBytesCollision (p : VerifyParams) (bindAddr : Addr64) (refRoleBytes : ByteArray) : Prop :=
  ∃ raw : ByteList,
    (bindAddr.lo, raw) ∈ p.roles ∧
    byteArrayOfByteList raw ≠ refRoleBytes ∧
    _root_.Address.blake3Pure (byteArrayOfByteList raw) = _root_.Address.blake3Pure refRoleBytes

/-- **Concrete projection image of an authenticated `.muts` block in `p.consts`**
(exact compiled counterpart to `Ix.IxVM.Consistency.StatementRel.HashedBlockProjImage`):
`blkRaw` is an authenticated `.muts ms` entry in `p.consts` (`b2m16PureAddr64 blkRaw = blk`), and
`image` is the exact `ByteArray` encoding of `serWProjConstant v idx optCidx blk` for an actual
member `ms[idx]?` (or constructor `ct ∈ ind.ctors`) of that block. For any fixed `p`, the set of
such images is strictly finite. -/
def BlockProjImageIn (p : VerifyParams) (image : ByteArray) : Prop :=
  ∃ (blk : Addr64) (blkRaw : ByteList) (blkPC : ParsedWConst) (ms : List WMutConst),
    (blk.lo, blkRaw) ∈ p.consts ∧
    b2m16PureAddr64 blkRaw = blk ∧
    parseWConstantWithRefs blkRaw = some blkPC ∧
    blkPC.c.info = .muts ms ∧
    ((∃ (idx : Nat) (ind : WInd) (ct : WCtor),
        ms[idx]? = some (.indc ind) ∧ ct ∈ ind.ctors ∧
        image = byteArrayOfByteList (serWProjConstant 4 idx (some ct.cidx) blk)) ∨
     (∃ (idx : Nat) (r : WRec),
        ms[idx]? = some (.recr r) ∧
        image = byteArrayOfByteList (serWProjConstant 5 idx none blk)) ∨
     (∃ (idx : Nat) (ind : WInd),
        ms[idx]? = some (.indc ind) ∧
        image = byteArrayOfByteList (serWProjConstant 6 idx none blk)) ∨
     (∃ (idx : Nat) (wd : WDef),
        ms[idx]? = some (.defn wd) ∧
        image = byteArrayOfByteList (serWProjConstant 7 idx none blk)))

/-- **Run-scoped constant-bytes BLAKE3 collision (matching `StatementRel.GenuineCollision`):**
EITHER a `p.consts` entry stored under `refConstBytes`'s digest has different `ByteArray` content
with the same pure BLAKE3 hash, OR a finite block projection image (`BlockProjImageIn p`) of an
authenticated `.muts` block in `p.consts` has different `ByteArray` content with the same pure
BLAKE3 hash. Zero unbounded `∃ raw' : ByteArray` escape! -/
def ConstBytesCollision (p : VerifyParams) (refConstBytes : ByteArray) : Prop :=
  let targetAddr := addr64OfAddress (_root_.Address.blake3Pure refConstBytes)
  (∃ raw' : ByteList,
    (targetAddr.lo, raw') ∈ p.consts ∧
    byteArrayOfByteList raw' ≠ refConstBytes ∧
    _root_.Address.blake3Pure (byteArrayOfByteList raw') = _root_.Address.blake3Pure refConstBytes) ∨
  (∃ image : ByteArray,
    BlockProjImageIn p image ∧
    image ≠ refConstBytes ∧
    _root_.Address.blake3Pure image = _root_.Address.blake3Pure refConstBytes)

/-- **Run-scoped byte-array role-table collision between a `Binding` run `pB` and typing run `pT`
.** -/
def GenuineRoleTableCollisionAt (pB pT : VerifyParams) (bindAddr : Addr64) : Prop :=
  ∃ rawB rawT : ByteList,
    (bindAddr.lo, rawB) ∈ pB.roles ∧
    (bindAddr.lo, rawT) ∈ pT.roles ∧
    byteArrayOfByteList rawB ≠ byteArrayOfByteList rawT ∧
    _root_.Address.blake3Pure (byteArrayOfByteList rawB) =
      _root_.Address.blake3Pure (byteArrayOfByteList rawT)

/-- Injectivity of `byteArrayOfByteList` on `ByteListOk` lists (`< 256`). -/
theorem byteArrayOfByteList_inj_of_ok {xs ys : ByteList}
    (hx : ByteListOk xs) (hy : ByteListOk ys)
    (heq : byteArrayOfByteList xs = byteArrayOfByteList ys) : xs = ys := by
  have h1 := congrArg byteListOfByteArray heq
  rw [byteListOfByteArray_ofByteList hx, byteListOfByteArray_ofByteList hy] at h1
  exact h1

/-- Two distinct `ByteListOk` buffers with equal `b2m16PureAddr64` have distinct `ByteArray`
representations with equal `_root_.Address.blake3Pure`. -/
theorem byteArray_collision_of_byteListOk {raw₁ raw₂ : ByteList}
    (h1 : ByteListOk raw₁) (h2 : ByteListOk raw₂)
    (hne : raw₁ ≠ raw₂) (hhash : b2m16PureAddr64 raw₁ = b2m16PureAddr64 raw₂) :
    byteArrayOfByteList raw₁ ≠ byteArrayOfByteList raw₂ ∧
    _root_.Address.blake3Pure (byteArrayOfByteList raw₁) =
      _root_.Address.blake3Pure (byteArrayOfByteList raw₂) :=
  ⟨fun hEq => hne (byteArrayOfByteList_inj_of_ok h1 h2 hEq),
   PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq_words hhash⟩

/-- Lift `LoadedBlockProjOrigin` under `LoadedEnvInv p.index st` directly to `BlockProjImageIn p`. -/
theorem loadedBlockProjOrigin_to_blockProjImageIn {p : VerifyParams} {st : LoadedEnv}
    {v idx : Nat} {optCidx : Option Nat} {blk : Addr64}
    (hInv : LoadedEnvInv p.index st)
    (hProj : LoadedBlockProjOrigin st v idx optCidx blk) :
    BlockProjImageIn p (byteArrayOfByteList (serWProjConstant v idx optCidx blk)) := by
  obtain ⟨blkLC, ms, hLoc, hBlkInfo, hKind⟩ := hProj
  have hAuth : AuthConstStoreEq p.index blk blkLC.c := by
    rcases hLoc with hLk | ⟨k, hMem, hAddrEq⟩
    · exact hInv.consts blk blkLC hLk
    · rw [← hAddrEq]; exact (hInv.recs k blkLC hMem).1
  obtain ⟨blkRaw, blkPC, hRead, hParse, hCEq⟩ := hAuth
  obtain ⟨hLkBlk, hHashBlk⟩ := readAuth_sound hRead
  refine ⟨blk, blkRaw, blkPC, ms, index_consts_mem hLkBlk, hHashBlk, hParse,
    hCEq.symm ▸ hBlkInfo, ?_⟩
  rcases hKind with ⟨rfl, ind, ct, hAt, hCtMem, rfl⟩ | ⟨rfl, ⟨r, hAt⟩, rfl⟩ |
    ⟨rfl, ⟨ind, hAt⟩, rfl⟩ | ⟨rfl, ⟨wd, hAt⟩, rfl⟩
  · exact Or.inl ⟨idx, ind, ct, hAt, hCtMem, rfl⟩
  · exact Or.inr (Or.inl ⟨idx, r, hAt, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨idx, ind, hAt, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨idx, wd, hAt, rfl⟩))

/-- If `b2m16PureAddr64 p.claim` matches `addr64OfAddress (Address.blake3Pure refClaim)`,
then either `p.claim` decodes to `refClaim` identically or `ClaimBytesCollision p refClaim` holds. -/
theorem claim_eq_or_claimBytesCollision {p : VerifyParams} {refClaim : ByteArray}
    (hhash : b2m16PureAddr64 p.claim = addr64OfAddress (_root_.Address.blake3Pure refClaim)) :
    byteArrayOfByteList p.claim = refClaim ∨ ClaimBytesCollision p refClaim := by
  by_cases hEq : byteArrayOfByteList p.claim = refClaim
  · exact Or.inl hEq
  · refine Or.inr ⟨hEq, ?_⟩
    change addr64OfAddress (_root_.Address.b2m16Pure (byteArrayOfByteList p.claim)) = _
    rw [← WireLift.b2m16PureAddr64_eq_addr64OfAddr]
    exact hhash

/-- Under `ParamsByteListOk p`, any authenticated role table `rt'` at `bindAddr` either equals
the consumer's parsed reference role table `rt` or witnesses a genuine `RoleTableBytesCollision`. -/
theorem authRoleTableIn_eq_ref_or_collision {p : VerifyParams} {bindAddr : Addr64}
    {refRoleBytes : ByteArray} {rt rt' : WRoleTable}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRT' : AuthRoleTableIn p bindAddr rt')
    (hRefHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) = bindAddr)
    (hRefParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt) :
    rt' = rt ∨ RoleTableBytesCollision p bindAddr refRoleBytes := by
  obtain ⟨raw, hmem, hhash, hparse, _⟩ := hRT'
  have hRawOk : ByteListOk raw := hPOk.2.2.2.1 (bindAddr.lo, raw) hmem
  by_cases hEq : byteArrayOfByteList raw = refRoleBytes
  · have hRawEq : raw = byteListOfByteArray refRoleBytes := by
      rw [← hEq, byteListOfByteArray_ofByteList hRawOk]
    rw [hRawEq, hRefParse] at hparse
    cases hparse
    exact Or.inl rfl
  · refine Or.inr ⟨raw, hmem, hEq, ?_⟩
    exact PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq
      (_root_.Address.b2m16Pure_size refRoleBytes) (hhash.trans hRefHash.symm)

/-- Under `ParamsByteListOk pB ∧ ParamsByteListOk pT`, `RoleTableCollisionAt` upgrades directly
to `GenuineRoleTableCollisionAt`. -/
theorem genuineRoleTableCollisionAt_of_roleTableCollisionAt {pB pT : VerifyParams}
    {bindAddr : Addr64}
    (hBOk : PartitionGlue.ParamsByteListOk pB) (hTOk : PartitionGlue.ParamsByteListOk pT)
    (h : RoleTableCollisionAt pB pT bindAddr) :
    GenuineRoleTableCollisionAt pB pT bindAddr := by
  obtain ⟨rawB, rawT, hmB, hmT, hne, hhB, hhT⟩ := h
  have hOkB : ByteListOk rawB := hBOk.2.2.2.1 (bindAddr.lo, rawB) hmB
  have hOkT : ByteListOk rawT := hTOk.2.2.2.1 (bindAddr.lo, rawT) hmT
  refine ⟨rawB, rawT, hmB, hmT, ?_,
    PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq_words (hhB.trans hhT.symm)⟩
  intro hArrEq
  exact hne (byteArrayOfByteList_inj_of_ok hOkB hOkT hArrEq)

/-! ### Unconditional `ByteListOk (serWProjConstant ...)` & Non-Vacuous Master Kept-In Theorem -/

private theorem tagNHdr_lt256 (flag shift payload : Nat) :
    tagNHdr flag shift payload < 256 := by
  unfold tagNHdr splitByte256
  exact Nat.mod_lt _ (by decide : 0 < 256)

private theorem byteListOk_prependTrimmedLE :
    ∀ (k v : Nat) {rest : ByteList}, ByteListOk rest → ByteListOk (prependTrimmedLE k v rest)
  | 0, _, _, hr => hr
  | k + 1, v, _, hr =>
    ⟨Nat.mod_lt v (by decide : 0 < 256), byteListOk_prependTrimmedLE k _ hr⟩

private theorem byteListOk_prependTagNSmall (f flag v r1 r2 r3 r4 : Nat)
    {rest : ByteList} (hr : ByteListOk rest) :
    ByteListOk (prependTagNSmall f flag v r1 r2 r3 r4 rest) := by
  unfold prependTagNSmall
  dsimp only
  cases Nat.blt v r1
  · dsimp only
    cases Nat.blt v r2
    · dsimp only
      cases Nat.blt v r3
      · dsimp only
        cases Nat.blt v r4
        · exact ⟨tagNHdr_lt256 _ _ _, byteListOk_prependTrimmedLE 4 _ hr⟩
        · exact ⟨tagNHdr_lt256 _ _ _, byteListOk_prependTrimmedLE 3 _ hr⟩
      · exact ⟨tagNHdr_lt256 _ _ _, byteListOk_prependTrimmedLE 2 _ hr⟩
    · exact ⟨tagNHdr_lt256 _ _ _, Nat.mod_lt _ (by decide : 0 < 256), hr⟩
  · exact ⟨tagNHdr_lt256 _ _ _, hr⟩

/-- Every serialized projection record `serWProjConstant` unconditionally satisfies `ByteListOk`
(every emitted byte is strictly `< 256`). -/
theorem byteListOk_serWProjConstant (v idx : Nat) (optCidx : Option Nat) (blk : Addr64) :
    ByteListOk (serWProjConstant v idx optCidx blk) := by
  unfold serWProjConstant prependTagN4 prependTagN0
  have hTail : ByteListOk (prependAddr64 blk (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))) :=
    byteListOk_prependAddr64 blk ⟨by decide, by decide, by decide, by decide, trivial⟩
  cases optCidx with
  | none =>
    exact byteListOk_prependTagNSmall _ _ _ _ _ _ _ (byteListOk_prependTagNSmall _ _ _ _ _ _ _ hTail)
  | some _ =>
    exact byteListOk_prependTagNSmall _ _ _ _ _ _ _
      (byteListOk_prependTagNSmall _ _ _ _ _ _ _ (byteListOk_prependTagNSmall _ _ _ _ _ _ _ hTail))

private theorem find?_name_eq_aux {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? k = some ci) : ci.name = k := by
  have hs := List.find?_some h
  exact beq_iff_eq.mp hs

/-- **Run-Hashed Master Byte-Tied Kept-In Theorem:**
under `ParamsByteListOk p` (every prover frame has valid bytes `< 256`, automatically discharged at
the compiled-circuit level by `IxVMCertChain.paramsByteListOk_toPureVerifyParams`) and
`ByteListOk raw`, for ANY singleton `.defn` (`.defn`/`.thm`/`.opaq`) or `.axio` constant
`(addr, raw)` stored at `env.find? (keyOfAddr rt addr) = some ci`:
EITHER
1. `DeclMatchesSingleton rt st.blobs addr pc.c ci`, OR
2. `reservedBasisNames.contains (keyOfAddr rt addr) = true`, OR
3. **`ConstBytesCollision p (byteArrayOfByteList raw)`** (strictly run-hashed `ByteArray` collision
   against a `p.consts` entry or finite `BlockProjImageIn p` — zero unbounded `∃ raw' : ByteArray`). -/
theorem singleton_keptIn_of_origin_runHashed {p : VerifyParams} {rAddr addr : Addr64}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {raw : ByteList} {pc : ParsedWConst}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRawOk : ByteListOk raw)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginInLoaded rt st ci)
    (hHash : b2m16PureAddr64 raw = addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a)) :
    DeclMatchesSingleton rt st.blobs addr pc.c ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    ConstBytesCollision p (byteArrayOfByteList raw) := by
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq_aux hFind
  have hOkAddr : Addr64Ok addr := hHash ▸ addr64Ok_b2m16PureAddr64 raw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hTargetEq : addr64OfAddress (_root_.Address.blake3Pure (byteArrayOfByteList raw)) = addr := by
    rw [← PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress, hHash]
  have hProjColl : ∀ (v idx : Nat) (optCidx : Option Nat) (blk : Addr64),
      (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) →
      LoadedBlockProjOrigin st v idx optCidx blk →
      keyOfAddr rt (b2m16PureAddr64 (serWProjConstant v idx optCidx blk)) = keyOfAddr rt addr →
      ConstBytesCollision p (byteArrayOfByteList raw) := by
    intro v idx optCidx blk hv hProj hkeyDirect
    have hEqAddr : b2m16PureAddr64 (serWProjConstant v idx optCidx blk) = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (addr64Ok_b2m16PureAddr64 _) hOkAddr hkeyDirect
    have hNeRaw : serWProjConstant v idx optCidx blk ≠ raw := by
      intro hRawEq
      have hpProj : parseWConstantWithRefs (serWProjConstant v idx optCidx blk) = some pc :=
        hRawEq ▸ hParse
      obtain ⟨hNoDefn, hNoAxio⟩ := serWProjConstant_parse_ne_defn_axio hv hpProj
      rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
      · exact hNoDefn wd hwd
      · exact hNoAxio a ha
    obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
      (byteListOk_serWProjConstant v idx optCidx blk) hRawOk hNeRaw (hEqAddr.trans hHash.symm)
    exact Or.inr ⟨byteArrayOfByteList (serWProjConstant v idx optCidx blk),
      loadedBlockProjOrigin_to_blockProjImageIn hInv hProj, hNeArr, hHashArr⟩
  have hRecColl : ∀ (recAddr : Addr64) (recC : WConstant) (r : WRec),
      AuthConstStoreEq p.index recAddr recC →
      recC.info = .recr r →
      keyOfAddr rt recAddr = keyOfAddr rt addr →
      ConstBytesCollision p (byteArrayOfByteList raw) := by
    intro recAddr recC r hAuth hRecInfo hkeyDirect
    obtain ⟨recRaw, recPC, hRead, hRecParse, hRecCEq⟩ := hAuth
    obtain ⟨hLkRec, hRecHash⟩ := readAuth_sound hRead
    have hRecRawOk : ByteListOk recRaw := hPOk.2.1 (recAddr.lo, recRaw) (index_consts_mem hLkRec)
    have hAddrEq : recAddr = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (hRecHash ▸ addr64Ok_b2m16PureAddr64 recRaw) hOkAddr hkeyDirect
    have hNeRaw : recRaw ≠ raw := by
      intro hRawEq
      subst hRawEq
      rw [hParse] at hRecParse
      cases hRecParse
      rw [← hRecCEq] at hRecInfo
      rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
      · rw [hwd] at hRecInfo; exact nomatch hRecInfo
      · rw [ha] at hRecInfo; exact nomatch hRecInfo
    obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
      hRecRawOk hRawOk hNeRaw (hRecHash.trans (hAddrEq.trans hHash.symm))
    exact Or.inl ⟨recRaw, by rw [hTargetEq, ← hAddrEq]; exact index_consts_mem hLkRec, hNeArr, hHashArr⟩
  obtain ⟨d, hdFrom, hStored⟩ := hOrig
  rcases hdFrom with ⟨srcAddr, lc, pre1, hlk, _, hsing⟩ | ⟨block, nP, rfl, hBlk⟩ | ⟨idx, blk, cv, hProj7, hcvName, hdMuts⟩
  · have hd0Name := wSingletonToDeclPre_decl_name hsing
    have hSelfOrBasis : ci.name = keyOfAddr rt srcAddr ∨ PinnedBasis ci := by
      cases d with
      | defnDecl _ _ _ => obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
      | thmDecl _ _ => obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
      | opaqueDecl _ _ => obtain ⟨_, rfl, _⟩ := hStored; exact Or.inl hd0Name
      | axiomDecl _ => obtain ⟨_, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
      | quotDecl _ _ => exact Or.inr ⟨.quotK, hStored⟩
      | basisDecl _ | indDecl _ _ => exact False.elim hd0Name
    rcases hSelfOrBasis with hEqKey | hPin
    · rw [hciName] at hEqKey
      obtain ⟨srcRaw, srcPC, hSrcRead, hSrcParse, hSrcCEq⟩ := hInv.consts srcAddr lc hlk
      obtain ⟨hLkSrc, hSrcHash⟩ := readAuth_sound hSrcRead
      have hSrcRawOk : ByteListOk srcRaw := hPOk.2.1 (srcAddr.lo, srcRaw) (index_consts_mem hLkSrc)
      have hSrcAddrEq : srcAddr = addr :=
        keyOfAddr_inj_of_authRoleTable hRT (hSrcHash ▸ addr64Ok_b2m16PureAddr64 srcRaw) hOkAddr hEqKey.symm
      subst hSrcAddrEq
      by_cases hRawEq : srcRaw = raw
      · subst hRawEq
        rw [hParse] at hSrcParse
        cases hSrcParse
        rw [← hSrcCEq] at hsing
        exact Or.inl ⟨lc.hintTag, d, pre1, hsing, hStored⟩
      · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
          hSrcRawOk hRawOk hRawEq (hSrcHash.trans hHash.symm)
        exact Or.inr (Or.inr (Or.inl ⟨srcRaw, by rw [hTargetEq]; exact index_consts_mem hLkSrc, hNeArr, hHashArr⟩))
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
  · rcases hStored with hPin | hAux | ⟨c₀, hc₀Mem, hc₀Name, _⟩
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
    · rw [hAux] at hNotAux; exact nomatch hNotAux
    · rcases hBlk c₀ hc₀Mem with hAux | hRes | ⟨v, idx, optCidx, blk, hv, hProj, hkey⟩ | ⟨recAddr, recLC, r, hlk, hRecInfo, hkey⟩ | ⟨k, recLC, r, hm, hRecInfo, hkey⟩
      · rw [← hc₀Name, hNotAux] at hAux; exact nomatch hAux
      · rw [← hc₀Name, hciName] at hRes; exact Or.inr (Or.inl hRes)
      · rw [← hc₀Name, hciName] at hkey
        have hv' : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
          rcases hv with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        exact Or.inr (Or.inr (hProjColl v idx optCidx blk hv' hProj hkey.symm))
      · rw [← hc₀Name, hciName] at hkey
        exact Or.inr (Or.inr (hRecColl recAddr recLC.c r (hInv.consts recAddr recLC hlk) hRecInfo hkey.symm))
      · rw [← hc₀Name, hciName] at hkey
        exact Or.inr (Or.inr (hRecColl recLC.addr recLC.c r (hInv.recs k recLC hm).1 hRecInfo hkey.symm))
  · have hciCv : ci.name = cv.name := by
      rcases hdMuts with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, rfl, _⟩ := hStored; rfl
    rw [hciName] at hciCv
    exact Or.inr (Or.inr (hProjColl 7 idx none blk (Or.inr (Or.inr (Or.inr rfl))) hProj7
      (hcvName.symm.trans hciCv.symm)))

/-- **No unchecked user axiom can be stored in `env`:**
under `ParamsByteListOk p`, if `refAxBytes` parses to an `.axio` wire constant whose key under `rt`
is not reserved, not `propext`, and not `Classical.choice`, then `env.find? (keyOfAddr rt addr) = some ci`
forces a run-hashed `ConstBytesCollision p refAxBytes`. -/
theorem no_user_axiom_stored_runHashed {p : VerifyParams} {rAddr : Addr64}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {refAxBytes : ByteArray} {pc : ParsedWConst} {a : WAxiom}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hOrig : ∀ c ∈ env.consts, ConstOriginInLoaded rt st c)
    (hFind : env.find? (keyOfAddr rt (addr64OfAddress (_root_.Address.blake3Pure refAxBytes))) = some ci)
    (hParse : parseWConstantWithRefs (byteListOfByteArray refAxBytes) = some pc)
    (hAxInfo : pc.c.info = .axio a)
    (hNotRes : reservedBasisNames.contains
      (keyOfAddr rt (addr64OfAddress (_root_.Address.blake3Pure refAxBytes))) = false)
    (hNotPropext : keyOfAddr rt (addr64OfAddress (_root_.Address.blake3Pure refAxBytes)) ≠ propextName)
    (hNotChoice : keyOfAddr rt (addr64OfAddress (_root_.Address.blake3Pure refAxBytes)) ≠ choiceName) :
    ConstBytesCollision p refAxBytes := by
  set raw := byteListOfByteArray refAxBytes
  have hRawOk : ByteListOk raw := byteListOk_ofByteArray refAxBytes
  have hArrEq : byteArrayOfByteList raw = refAxBytes := byteArrayOfByteList_ofByteArray refAxBytes
  have hHash : b2m16PureAddr64 raw = addr64OfAddress (_root_.Address.blake3Pure refAxBytes) := by
    rw [PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress, hArrEq]
  have hciMem := List.mem_of_find?_eq_some hFind
  rcases singleton_keptIn_of_origin_runHashed hPOk hRawOk hRT hInv hFind (hOrig ci hciMem)
      hHash hParse (Or.inr ⟨a, hAxInfo⟩) with hMatch | hRes | hCol
  · obtain ⟨_, _, _, hsing, hStored⟩ := hMatch
    unfold wSingletonToDeclPre at hsing
    rw [hAxInfo] at hsing; dsimp only at hsing
    cases hu : a.isUnsafe with
    | true => rw [hu] at hsing; exact nomatch hsing
    | false =>
      rw [hu] at hsing; dsimp only at hsing
      split at hsing
      · exact nomatch hsing
      · cases hsing
        obtain ⟨_, _, _, hStd⟩ := hStored
        rcases hStd with hP | hC
        · exact absurd hP hNotPropext
        · exact absurd hC hNotChoice
      · cases hsing
        obtain ⟨_, _, _, hStd⟩ := hStored
        rcases hStd with hP | hC
        · exact absurd hP hNotPropext
        · exact absurd hC hNotChoice
  · rw [hNotRes] at hRes; exact nomatch hRes
  · rw [hArrEq] at hCol; exact hCol

/-! ## Section 5: Consumer-Usable Non-Vacuous `no-False` Theorems (Validators `3, 4, 10, 11`) -/

private theorem splitQuad_val (x : Nat) :
    (splitQuad x).q * 4 + quadVal (splitQuad x).r = x := by
  have hlt : x % 4 < 4 := Nat.mod_lt x (by decide : 0 < 4)
  have hdm : x / 4 * 4 + x % 4 = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x 4
  have hqv : quadVal (match x % 4 with | 0 => .q0 | 1 => .q1 | 2 => .q2 | _ => .q3) = x % 4 := by
    match hm : x % 4 with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | k + 4 => rw [hm] at hlt; omega
  change x / 4 * 4 + quadVal (match x % 4 with | 0 => .q0 | 1 => .q1 | 2 => .q2 | _ => .q3) = x
  rw [hqv]
  exact hdm

private theorem splitQuad_eq_imp {a b : Nat}
    (hq : (splitQuad a).q = (splitQuad b).q)
    (hr : (splitQuad a).r = (splitQuad b).r) : a = b := by
  have ha := splitQuad_val a
  have hb := splitQuad_val b
  rw [hq, hr] at ha
  exact ha.symm.trans hb

private theorem idxKeyBlockLookup_node_succ (ev : Key4) (c0 c1 c2 c3 : IdxKeyTree) (j' : Nat) :
    idxKeyBlockLookup (.node ev c0 c1 c2 c3) (j' + 1) =
      match (splitQuad j').r with
      | .q0 => idxKeyBlockLookup c0 (splitQuad j').q
      | .q1 => idxKeyBlockLookup c1 (splitQuad j').q
      | .q2 => idxKeyBlockLookup c2 (splitQuad j').q
      | .q3 => idxKeyBlockLookup c3 (splitQuad j').q := rfl

private theorem idxKeyBlockInsertFuel_empty_succ (fuel i' : Nat) (b : Key4) :
    idxKeyBlockInsertFuel (fuel + 1) .empty (i' + 1) b =
      match (splitQuad i').r with
      | .q0 => .node emptyKey4 (idxKeyBlockInsertFuel fuel .empty (splitQuad i').q b) .empty .empty .empty
      | .q1 => .node emptyKey4 .empty (idxKeyBlockInsertFuel fuel .empty (splitQuad i').q b) .empty .empty
      | .q2 => .node emptyKey4 .empty .empty (idxKeyBlockInsertFuel fuel .empty (splitQuad i').q b) .empty
      | .q3 => .node emptyKey4 .empty .empty .empty (idxKeyBlockInsertFuel fuel .empty (splitQuad i').q b) := rfl

private theorem idxKeyBlockInsertFuel_node_succ (fuel : Nat) (ev : Key4)
    (c0 c1 c2 c3 : IdxKeyTree) (i' : Nat) (b : Key4) :
    idxKeyBlockInsertFuel (fuel + 1) (.node ev c0 c1 c2 c3) (i' + 1) b =
      match (splitQuad i').r with
      | .q0 => .node ev (idxKeyBlockInsertFuel fuel c0 (splitQuad i').q b) c1 c2 c3
      | .q1 => .node ev c0 (idxKeyBlockInsertFuel fuel c1 (splitQuad i').q b) c2 c3
      | .q2 => .node ev c0 c1 (idxKeyBlockInsertFuel fuel c2 (splitQuad i').q b) c3
      | .q3 => .node ev c0 c1 c2 (idxKeyBlockInsertFuel fuel c3 (splitQuad i').q b) := rfl

private theorem idxKeyBlockLookup_idxKeyBlockInsertFuel_same :
    ∀ (fuel : Nat) (t : IdxKeyTree) (i : Nat) (b : Key4),
      i < 4 ^ fuel →
      idxKeyBlockLookup (idxKeyBlockInsertFuel (fuel + 1) t i b) i = b
  | 0, t, i, b, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    cases t <;> rfl
  | fuel + 1, t, 0, b, _ => by
    cases t <;> rfl
  | fuel + 1, t, i' + 1, b, hi => by
    have hqLt : (splitQuad i').q < 4 ^ fuel := by
      change i' / 4 < 4 ^ fuel
      have hpow : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    cases t with
    | empty =>
      rw [idxKeyBlockInsertFuel_empty_succ]
      cases hr : (splitQuad i').r <;>
        (dsimp only; rw [idxKeyBlockLookup_node_succ, hr]; dsimp only;
         exact idxKeyBlockLookup_idxKeyBlockInsertFuel_same fuel .empty (splitQuad i').q b hqLt)
    | node ev c0 c1 c2 c3 =>
      rw [idxKeyBlockInsertFuel_node_succ]
      cases hr : (splitQuad i').r <;>
        (dsimp only; rw [idxKeyBlockLookup_node_succ, hr]; dsimp only;
         exact idxKeyBlockLookup_idxKeyBlockInsertFuel_same fuel _ (splitQuad i').q b hqLt)

private theorem idxKeyBlockLookup_idxKeyBlockInsertFuel_ne :
    ∀ (fuel : Nat) (t : IdxKeyTree) (i j : Nat) (b : Key4),
      i ≠ j →
      idxKeyBlockLookup (idxKeyBlockInsertFuel fuel t i b) j = idxKeyBlockLookup t j
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, _, 0, 0, _, hne => absurd rfl hne
  | fuel + 1, t, 0, j' + 1, b, _ => by
    cases t with
    | empty =>
      change idxKeyBlockLookup (.node b .empty .empty .empty .empty) (j' + 1) = emptyKey4
      rw [idxKeyBlockLookup_node_succ]
      cases (splitQuad j').r <;> rfl
    | node ev c0 c1 c2 c3 =>
      change idxKeyBlockLookup (.node b c0 c1 c2 c3) (j' + 1) =
        idxKeyBlockLookup (.node ev c0 c1 c2 c3) (j' + 1)
      rw [idxKeyBlockLookup_node_succ, idxKeyBlockLookup_node_succ]
  | fuel + 1, t, i' + 1, 0, b, _ => by
    cases t with
    | empty =>
      rw [idxKeyBlockInsertFuel_empty_succ]
      cases (splitQuad i').r <;> rfl
    | node ev c0 c1 c2 c3 =>
      rw [idxKeyBlockInsertFuel_node_succ]
      cases (splitQuad i').r <;> rfl
  | fuel + 1, t, i' + 1, j' + 1, b, hne => by
    have hne' : i' ≠ j' := fun h => hne (congrArg Nat.succ h)
    cases t with
    | empty =>
      rw [idxKeyBlockInsertFuel_empty_succ]
      cases hi : (splitQuad i').r <;> (dsimp only; rw [idxKeyBlockLookup_node_succ]; cases hj : (splitQuad j').r)
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel .empty _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel .empty _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel .empty _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel .empty _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
    | node ev c0 c1 c2 c3 =>
      rw [idxKeyBlockInsertFuel_node_succ, idxKeyBlockLookup_node_succ]
      cases hi : (splitQuad i').r <;> (dsimp only; rw [idxKeyBlockLookup_node_succ]; cases hj : (splitQuad j').r)
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel c0 _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel c1 _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel c2 _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne fuel c3 _ _ b (fun hq => hne' (splitQuad_eq_imp hq (by rw [hi, hj])))

private theorem splitQuad_four_mul_q (q : Nat) : (splitQuad (4 * q)).q = q := by
  change (4 * q) / 4 = q; omega

private theorem splitQuad_four_mul_r (q : Nat) : (splitQuad (4 * q)).r = Quad.q0 := by
  have hm : (4 * q) % 4 = 0 := by omega
  change (match (4 * q) % 4 with | 0 => Quad.q0 | 1 => Quad.q1 | 2 => Quad.q2 | _ => Quad.q3) = Quad.q0
  rw [hm]; rfl

private theorem splitQuad_four_mul_add1_q (q : Nat) : (splitQuad (4 * q + 1)).q = q := by
  change (4 * q + 1) / 4 = q; omega

private theorem splitQuad_four_mul_add1_r (q : Nat) : (splitQuad (4 * q + 1)).r = Quad.q1 := by
  have hm : (4 * q + 1) % 4 = 1 := by omega
  change (match (4 * q + 1) % 4 with | 0 => Quad.q0 | 1 => Quad.q1 | 2 => Quad.q2 | _ => Quad.q3) = Quad.q1
  rw [hm]; rfl

private theorem splitQuad_four_mul_add2_q (q : Nat) : (splitQuad (4 * q + 2)).q = q := by
  change (4 * q + 2) / 4 = q; omega

private theorem splitQuad_four_mul_add2_r (q : Nat) : (splitQuad (4 * q + 2)).r = Quad.q2 := by
  have hm : (4 * q + 2) % 4 = 2 := by omega
  change (match (4 * q + 2) % 4 with | 0 => Quad.q0 | 1 => Quad.q1 | 2 => Quad.q2 | _ => Quad.q3) = Quad.q2
  rw [hm]; rfl

private theorem splitQuad_four_mul_add3_q (q : Nat) : (splitQuad (4 * q + 3)).q = q := by
  change (4 * q + 3) / 4 = q; omega

private theorem splitQuad_four_mul_add3_r (q : Nat) : (splitQuad (4 * q + 3)).r = Quad.q3 := by
  have hm : (4 * q + 3) % 4 = 3 := by omega
  change (match (4 * q + 3) % 4 with | 0 => Quad.q0 | 1 => Quad.q1 | 2 => Quad.q2 | _ => Quad.q3) = Quad.q3
  rw [hm]; rfl

private theorem idxKeyBlockLookup_buildRefKeysTreeAux_lt (rt : WRoleTable) :
    ∀ (q : Nat) (acc : IdxKeyTree) (refs : List Addr64) (j : Nat),
      j < q →
      idxKeyBlockLookup (buildRefKeysTreeAux rt q acc refs) j = idxKeyBlockLookup acc j
  | _, _, [], _, _ => rfl
  | q, acc, [_], j, hlt => by
    unfold buildRefKeysTreeAux
    exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne 17 acc q j _ (by omega)
  | q, acc, [_, _], j, hlt => by
    unfold buildRefKeysTreeAux
    exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne 17 acc q j _ (by omega)
  | q, acc, [_, _, _], j, hlt => by
    unfold buildRefKeysTreeAux
    exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne 17 acc q j _ (by omega)
  | q, acc, _ :: _ :: _ :: _ :: rest, j, hlt => by
    unfold buildRefKeysTreeAux
    rw [idxKeyBlockLookup_buildRefKeysTreeAux_lt rt (Nat.succ q) _ rest j (by omega)]
    exact idxKeyBlockLookup_idxKeyBlockInsertFuel_ne 17 acc q j _ (by omega)

private theorem idxKeyLookup_buildRefKeysTreeAux (rt : WRoleTable) :
    ∀ (q : Nat) (acc : IdxKeyTree) (refs : List Addr64) (k : Nat) (a : Addr64),
      refs[k]? = some a → q + k / 4 < 4 ^ 16 →
      idxKeyLookup (buildRefKeysTreeAux rt q acc refs) (4 * q + k) =
        some (keyOfAddr rt a)
  | _, _, [], _, _, h, _ => nomatch h
  | q, acc, [a0], 0, a, h, hlt => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.add_zero]
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_q, splitQuad_four_mul_r]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | _, _, [_], _ + 1, _, h, _ => nomatch h
  | q, acc, [a0, a1], 0, a, h, hlt => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.add_zero]
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_q, splitQuad_four_mul_r]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, [a0, a1], 1, a, h, hlt => by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_add1_q, splitQuad_four_mul_add1_r]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | _, _, [_, _], _ + 2, _, h, _ => nomatch h
  | q, acc, [a0, a1, a2], 0, a, h, hlt => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.add_zero]
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_q, splitQuad_four_mul_r]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, [a0, a1, a2], 1, a, h, hlt => by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_add1_q, splitQuad_four_mul_add1_r]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, [a0, a1, a2], 2, a, h, hlt => by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_add2_q, splitQuad_four_mul_add2_r]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | _, _, [_, _, _], _ + 3, _, h, _ => nomatch h
  | q, acc, a0 :: a1 :: a2 :: a3 :: rest, 0, a, h, hlt => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.add_zero]
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_q, splitQuad_four_mul_r]
    rw [idxKeyBlockLookup_buildRefKeysTreeAux_lt rt (Nat.succ q) _ rest q (Nat.lt_succ_self q)]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, a0 :: a1 :: a2 :: a3 :: rest, 1, a, h, hlt => by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_add1_q, splitQuad_four_mul_add1_r]
    rw [idxKeyBlockLookup_buildRefKeysTreeAux_lt rt (Nat.succ q) _ rest q (Nat.lt_succ_self q)]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, a0 :: a1 :: a2 :: a3 :: rest, 2, a, h, hlt => by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_add2_q, splitQuad_four_mul_add2_r]
    rw [idxKeyBlockLookup_buildRefKeysTreeAux_lt rt (Nat.succ q) _ rest q (Nat.lt_succ_self q)]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, a0 :: a1 :: a2 :: a3 :: rest, 3, a, h, hlt => by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold buildRefKeysTreeAux idxKeyLookup
    dsimp only
    rw [splitQuad_four_mul_add3_q, splitQuad_four_mul_add3_r]
    rw [idxKeyBlockLookup_buildRefKeysTreeAux_lt rt (Nat.succ q) _ rest q (Nat.lt_succ_self q)]
    rw [idxKeyBlockLookup_idxKeyBlockInsertFuel_same 16 acc q _ (by omega)]
    rfl
  | q, acc, a0 :: a1 :: a2 :: a3 :: rest, k + 4, a, h, hlt => by
    simp only [List.getElem?_cons_succ] at h
    unfold buildRefKeysTreeAux
    rw [show 4 * q + (k + 4) = 4 * Nat.succ q + k by omega]
    exact idxKeyLookup_buildRefKeysTreeAux rt (Nat.succ q) _ rest k a h (by omega)

/-- Exact lookup in `buildRefKeysTree rt refs` at any reference index `rIdx < 4 ^ 16`. -/
theorem idxKeyLookup_buildRefKeysTree (rt : WRoleTable)
    {refs : List Addr64} {rIdx : Nat} {a : Addr64}
    (hMem : refs[rIdx]? = some a) (hLt : rIdx < 4 ^ 16) :
    idxKeyLookup (buildRefKeysTree rt refs) rIdx = some (keyOfAddr rt a) := by
  unfold buildRefKeysTree
  have h := idxKeyLookup_buildRefKeysTreeAux rt 0 .empty refs rIdx a hMem (by omega)
  simpa only [Nat.mul_zero, Nat.zero_add] using h

private theorem convertRootUnannotFallback_ref_nil (conv : ConvCtx) (sharing : List WExpr)
    {rIdx : Nat} {k : Key .anon} (hRef : idxKeyLookup conv.refKeysTree rIdx = some k) :
    convertRootUnannotFallback conv sharing (.ref rIdx .nil) = .okUnannot (.const k []) := by
  obtain ⟨f, hf⟩ : ∃ f, wExprDepthFuel = f + 1 := ⟨wExprDepthFuel - 1, by unfold wExprDepthFuel; omega⟩
  unfold convertRootUnannotFallback
  dsimp only
  rw [hf]
  unfold wExprToKernelExprTreeFuel
  dsimp only
  rw [hRef]
  rfl

private theorem convertRootSlotCtx_ref_nil_cases (rctx : RootConvCtx) (rootIdx rIdx : Nat) {k : Key .anon}
    (hRef : idxKeyLookup rctx.actx.conv.refKeysTree rIdx = some k) :
    convertRootSlotCtx rctx rootIdx (.ref rIdx .nil) = .okPre (.const k []) ∨
    convertRootSlotCtx rctx rootIdx (.ref rIdx .nil) = .okUnannot (.const k []) := by
  obtain ⟨f, hf⟩ : ∃ f, wExprDepthFuel = f + 1 := ⟨wExprDepthFuel - 1, by unfold wExprDepthFuel; omega⟩
  unfold convertRootSlotCtx
  cases lookupBinderTree rctx.rootTree rootIdx 0 with
  | none =>
    dsimp only
    rw [hf]
    unfold convPlainSlotFuel
    dsimp only
    rw [hRef]
    exact Or.inl rfl
  | some rootNodes =>
    dsimp only
    rw [hf]
    unfold annotateWExprSlotFuel annotateWExprSlotRef
    dsimp only
    rw [hRef]
    dsimp only [resolveUnivIdxsTree]
    cases rootNodes with
    | nil => exact Or.inl rfl
    | cons _ _ =>
      dsimp only
      rw [convertRootUnannotFallback_ref_nil rctx.actx.conv rctx.sharing hRef]
      exact Or.inr rfl

private theorem convertRootSlotCtx_ref_nil_res {rctx : RootConvCtx} {rootIdx rIdx : Nat} {k : Key .anon}
    (hRef : idxKeyLookup rctx.actx.conv.refKeysTree rIdx = some k) :
    (convertRootSlotCtx rctx rootIdx (.ref rIdx .nil)).toExpr? = some (.const k []) := by
  rcases convertRootSlotCtx_ref_nil_cases rctx rootIdx rIdx hRef with h | h <;> (rw [h]; rfl)

/-- Converting a wire expression `.ref rIdx .nil` via `convertRootSlotCtx` ALWAYS produces
`.const k []` (independent of `blobs`, `sharing`, `rootTree`, `univsTree`, `remapLarge`). -/
theorem convertRootSlotCtx_ref_nil (rctx : RootConvCtx) (rootIdx rIdx : Nat) {k : Key .anon}
    (hRef : idxKeyLookup rctx.actx.conv.refKeysTree rIdx = some k) :
    ∀ e, (convertRootSlotCtx rctx rootIdx (.ref rIdx .nil)).toExpr? = some e →
      e = .const k [] := by
  intro e he
  rw [convertRootSlotCtx_ref_nil_res hRef] at he
  cases he; rfl

/-- **Zero-`blobs`, zero-`hintTag` type extraction for any singleton `.defn` or `.axio` whose wire
type is `.ref rIdx .nil`:** `wSingletonToDeclPre` ALWAYS sets `cv.type = .const (keyOfAddr rt falseAddr) []`. -/
theorem wSingletonToDeclPre_ref_nil_type {rt : WRoleTable}
    {selfAddr falseAddr : Addr64} {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie}
    {rIdx : Nat} {d₀ : Declaration .anon} {pre1 : Bool}
    (hTyp : (∃ wd, c.info = .defn wd ∧ wd.typ = .ref rIdx .nil) ∨
            (∃ a, c.info = .axio a ∧ a.typ = .ref rIdx .nil))
    (hRef : c.refs[rIdx]? = some falseAddr)
    (hLt : rIdx < 4 ^ 16)
    (hsing : wSingletonToDeclPre rt selfAddr c hint blobs = some (d₀, pre1)) :
    match d₀ with
    | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
      cv.type = .const (keyOfAddr rt falseAddr) []
    | _ => False := by
  have hLookup := idxKeyLookup_buildRefKeysTree rt hRef hLt
  unfold wSingletonToDeclPre at hsing
  dsimp only at hsing
  rcases hTyp with ⟨wd, hinfo, hty⟩ | ⟨a, hinfo, hty⟩
  · rw [hinfo] at hsing; dsimp only at hsing
    rw [hty] at hsing
    cases hk : wd.kind with
    | defn =>
      rw [hk] at hsing; dsimp only at hsing
      cases hs : wd.safety with
      | safe =>
        rw [hs] at hsing; dsimp only at hsing
        rw [convertRootSlotCtx_ref_nil_res (k := keyOfAddr rt falseAddr)] at hsing
        · dsimp only at hsing
          split at hsing; · exact nomatch hsing
          cases hsing; rfl
        · exact hLookup
      | unsaf | part => rw [hs] at hsing; exact nomatch hsing
    | thm =>
      rw [hk] at hsing; dsimp only at hsing
      rw [convertRootSlotCtx_ref_nil_res (k := keyOfAddr rt falseAddr)] at hsing
      · dsimp only at hsing
        split at hsing; · exact nomatch hsing
        cases hsing; rfl
      · exact hLookup
    | opaq =>
      rw [hk] at hsing; dsimp only at hsing
      cases hs : wd.safety with
      | unsaf => rw [hs] at hsing; exact nomatch hsing
      | safe | part =>
        rw [hs] at hsing; dsimp only at hsing
        rw [convertRootSlotCtx_ref_nil_res (k := keyOfAddr rt falseAddr)] at hsing
        · dsimp only at hsing
          split at hsing; · exact nomatch hsing
          cases hsing; rfl
        · exact hLookup
  · rw [hinfo] at hsing; dsimp only at hsing
    rw [hty] at hsing
    cases hu : a.isUnsafe with
    | true => rw [hu] at hsing; exact nomatch hsing
    | false =>
      rw [hu] at hsing; dsimp only at hsing
      have hax : ∀ {rctx : RootConvCtx} {sk : Key .anon},
          (match convertRootSlotCtx rctx 0 (.ref rIdx .nil) with
           | .fail => none
           | .okPre tyE => some (Declaration.axiomDecl ⟨sk, levelParamsRange a.lvls, tyE⟩, true)
           | .okUnannot tyE => some (Declaration.axiomDecl ⟨sk, levelParamsRange a.lvls, tyE⟩, false)) =
            some (d₀, pre1) →
          idxKeyLookup rctx.actx.conv.refKeysTree rIdx = some (keyOfAddr rt falseAddr) →
          ∃ cv, d₀ = .axiomDecl cv ∧ cv.type = .const (keyOfAddr rt falseAddr) [] := by
        intro rctx sk hm hr
        rcases convertRootSlotCtx_ref_nil_cases rctx 0 rIdx hr with hcv | hcv <;>
          (rw [hcv] at hm; cases hm; exact ⟨_, rfl, rfl⟩)
      obtain ⟨cv, rfl, htyEq⟩ := hax hsing hLookup
      exact htyEq

/-- **Concrete consumer predicate for a target wire constant of type `False`:**
depends ONLY on the consumer's ONE concrete role table `rt`, ONE concrete constant byte array
`refConstBytes`, and ONE concrete `falseAddr` — ZERO `∀ rt`, ZERO `∀ mk`, ZERO `∀ blobs`,
ZERO `∀ hintTag`, and ZERO reference to hidden prover parameters `p`. -/
def IsRefFalseConst (rt : WRoleTable) (refConstBytes : ByteArray) (falseAddr : Addr64) : Prop :=
  let targetAddr := addr64OfAddress (_root_.Address.blake3Pure refConstBytes)
  reservedBasisNames.contains (keyOfAddr rt targetAddr) = false ∧
  keyOfAddr rt falseAddr = falseName ∧
  ∃ (pc : ParsedWConst) (rIdx : Nat),
    parseWConstantWithRefs (byteListOfByteArray refConstBytes) = some pc ∧
    ((∃ wd, pc.c.info = .defn wd ∧ wd.typ = .ref rIdx .nil) ∨
     (∃ a, pc.c.info = .axio a ∧ a.typ = .ref rIdx .nil)) ∧
    pc.c.refs[rIdx]? = some falseAddr ∧
    rIdx < 4 ^ 16

private theorem seedStoredInEnv_singleton_find_or_constCollision
    {p : VerifyParams} {rt : WRoleTable} {env : Env .anon} {addr : Addr64}
    {refConstBytes : ByteArray} {pc : ParsedWConst}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hSeed : SeedStoredInEnv rt p env addr)
    (hHash : addr64OfAddress (_root_.Address.blake3Pure refConstBytes) = addr)
    (hParse : parseWConstantWithRefs (byteListOfByteArray refConstBytes) = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a)) :
    (∃ ci, env.find? (keyOfAddr rt addr) = some ci) ∨ ConstBytesCollision p refConstBytes := by
  set raw := byteListOfByteArray refConstBytes
  have hRawOk : ByteListOk raw := byteListOk_ofByteArray refConstBytes
  have hArrEq : byteArrayOfByteList raw = refConstBytes := byteArrayOfByteList_ofByteArray refConstBytes
  have hRawHash : b2m16PureAddr64 raw = addr := by
    rw [PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress, hArrEq]; exact hHash
  obtain ⟨raw', pc', hMem', hHash', hParse', hStore⟩ := hSeed
  have hRaw'Ok : ByteListOk raw' := hPOk.2.1 (addr.lo, raw') hMem'
  by_cases hRawEq : raw' = raw
  · subst hRawEq
    rw [hParse] at hParse'
    cases hParse'
    rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
    · rw [hwd] at hStore; exact Or.inl hStore
    · rw [ha] at hStore; exact Or.inl hStore
  · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
      hRaw'Ok hRawOk hRawEq (hHash'.trans hRawHash.symm)
    rw [hArrEq] at hNeArr hHashArr
    exact Or.inr (Or.inl ⟨raw', by rw [hHash]; exact hMem', hNeArr, hHashArr⟩)

private theorem refFalse_contradiction_or_collision
    {p : VerifyParams} {rAddr targetAddr falseAddr : Addr64}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon}
    {refConstBytes : ByteArray}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)
    (hCons : Ix.Kernel.Consistent env)
    (hSeed : SeedStoredInEnv rt p env targetAddr)
    (hConstHash : addr64OfAddress (_root_.Address.blake3Pure refConstBytes) = targetAddr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ConstBytesCollision p refConstBytes := by
  obtain ⟨hNotRes, hFalseKey, pc, rIdx, hParse, hTyp, hRef, hLt⟩ := hFalseConst
  have hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a) := by
    rcases hTyp with ⟨wd, hinfo, _⟩ | ⟨a, hinfo, _⟩
    · exact Or.inl ⟨wd, hinfo⟩
    · exact Or.inr ⟨a, hinfo⟩
  rcases seedStoredInEnv_singleton_find_or_constCollision hPOk hSeed hConstHash hParse hKind with
    ⟨ci, hFind⟩ | hCol
  · set raw := byteListOfByteArray refConstBytes
    have hRawOk : ByteListOk raw := byteListOk_ofByteArray refConstBytes
    have hArrEq : byteArrayOfByteList raw = refConstBytes := byteArrayOfByteList_ofByteArray refConstBytes
    have hRawHash : b2m16PureAddr64 raw = targetAddr := by
      rw [PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress, hArrEq]; exact hConstHash
    have hciMem := List.mem_of_find?_eq_some hFind
    rcases singleton_keptIn_of_origin_runHashed hPOk hRawOk hRT hInv hFind (hOrig ci hciMem)
        hRawHash hParse hKind with hMatch | hRes | hCol2
    · obtain ⟨_, d₀, _, cv₀, hsing, hcv0, _, _, hAnn⟩ :=
        declMatchesSingleton_type_annot hMatch hKind
      have hTy0 := wSingletonToDeclPre_ref_nil_type hTyp hRef hLt hsing
      have hcv0Ty : cv₀.type = .const falseName [] := by
        cases d₀ with
        | defnDecl cv _ _ => subst hcv0; rw [hFalseKey] at hTy0; exact hTy0
        | thmDecl cv _ => subst hcv0; rw [hFalseKey] at hTy0; exact hTy0
        | opaqueDecl cv _ => subst hcv0; rw [hFalseKey] at hTy0; exact hTy0
        | axiomDecl cv => subst hcv0; rw [hFalseKey] at hTy0; exact hTy0
        | basisDecl _ | indDecl _ _ | quotDecl _ _ => exact False.elim hcv0
      rw [hcv0Ty] at hAnn
      exact False.elim (hCons ci hciMem (rulesAnnot_const_eq hAnn))
    · rw [← hConstHash] at hRes
      rw [hNotRes] at hRes; exact nomatch hRes
    · rw [hArrEq] at hCol2; exact hCol2
  · exact hCol

/-- **Run-Hashed Consumer-Usable `Check` `no-False` Theorem (ALL validators `3, 4, 10, 11`,
arbitrary `p.advice`, pure 3-way run-hashed `ByteArray` collision):**
`loadModelAdviceStore` rejects any channel-7 advice payload remapping a role-bound address
(`noRoleBoundInModelKeys`), unconditionally eliminating `ModelAdviceRemapsAddr` for arbitrary
`p.advice`. Given an accepted `IxCCAiur.IxVM.verify p d0..d15 = 1` with `ParamsByteListOk p`
matching consumer reference bytes `(refClaim, refRoleBytes, refConstBytes)` where `refClaim` is
a self-contained `Check` claim (any check validator `3, 4, 10, 11`) and
`IsRefFalseConst rt refConstBytes falseAddr` holds on the ONE concrete `rt`:
EITHER
1. `ClaimBytesCollision p refClaim` (collision on `p.claim`), OR
2. `RoleTableBytesCollision p bindingAddr refRoleBytes` (collision on `p.roles` at `bindingAddr`), OR
3. `ConstBytesCollision p refConstBytes` (collision on `p.consts` or a finite `BlockProjImageIn p`). -/
theorem verify_check_no_False_runHashed_anyAdvice (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : addr64OfAddress (_root_.Address.blake3Pure refClaim) = (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes := by
  have hClaimHash : b2m16PureAddr64 p.claim = (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
    unfold IxCCAiur.IxVM.verify verifyClaimStore at h
    cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
    | none => rw [hrc] at h; exact nomatch h
    | some _ =>
      obtain ⟨hcb, hh⟩ := readClaim_sound hrc
      have hpeq : p.index.claim = p.claim := rfl
      rw [hpeq] at hcb; subst hcb; exact hh
  rcases claim_eq_or_claimBytesCollision (hClaimHash.trans hRef.symm) with hArrEq | hClaimCol
  · have hClaimEq : p.claim = byteListOfByteArray refClaim := by
      rw [← hArrEq, byteListOfByteArray_ofByteList hPOk.1]
    have hKindP : (parseClaimHeader p.claim).kind = .check := by rw [hClaimEq]; exact hKind
    have hSCP : ClaimBytesSelfContained p.claim := by rw [hClaimEq]; exact hSC
    have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSCP
    obtain ⟨_, hdr, pCtx, pTarget, _, rt', st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
      _, _, _, _, _, hRT', _, _, _, _, _, hCons, hSeed, hInv, _, hOrig⟩ :=
      verify_check_selfContained_semantic V h hKindP hNoAsm
    have hpCtxEq : pCtx = parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest := by
      rw [← hpCtx, ← hhdr, hClaimEq]
    have hpTargetEq : pTarget = parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest := by
      rw [← hpTarget, hpCtxEq]
    rw [hpCtxEq] at hRT'
    rw [hpTargetEq] at hSeed
    rcases authRoleTableIn_eq_ref_or_collision hPOk hRT' hRoleHash hRoleParse with rfl | hRoleCol
    · exact Or.inr (Or.inr
        (refFalse_contradiction_or_collision hPOk hRT' hInv hOrig hCons hSeed hConstHash hFalseConst))
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

/-- **Run-Hashed Consumer-Usable `Check` `no-False` Theorem (`p.advice = []`, ALL validators
`3, 4, 10, 11`, pure 3-way run-hashed `ByteArray` collision disjunct):**
backward-compatible specialization of `verify_check_no_False_runHashed_anyAdvice` (which already
holds for arbitrary `p.advice`). -/
theorem verify_check_no_False_runHashed (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (_hNoAdv : p.advice = [])
    (hRef : addr64OfAddress (_root_.Address.blake3Pure refClaim) = (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes :=
  verify_check_no_False_runHashed_anyAdvice V h hPOk hRef hKind hSC hRoleHash hRoleParse
    hConstHash hFalseConst

/-- **Run-Hashed Consumer-Usable `CheckEnv` `no-False` Theorem (ALL validators `3, 4, 10, 11`,
arbitrary `p.advice`, pure 3-way run-hashed `ByteArray` collision):**
unconditionally eliminates `ModelAdviceRemapsAddr` for arbitrary `p.advice`. -/
theorem verify_checkEnv_no_False_runHashed_anyAdvice (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : addr64OfAddress (_root_.Address.blake3Pure refClaim) = (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes := by
  have hClaimHash : b2m16PureAddr64 p.claim = (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
    unfold IxCCAiur.IxVM.verify verifyClaimStore at h
    cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
    | none => rw [hrc] at h; exact nomatch h
    | some _ =>
      obtain ⟨hcb, hh⟩ := readClaim_sound hrc
      have hpeq : p.index.claim = p.claim := rfl
      rw [hpeq] at hcb; subst hcb; exact hh
  rcases claim_eq_or_claimBytesCollision (hClaimHash.trans hRef.symm) with hArrEq | hClaimCol
  · have hClaimEq : p.claim = byteListOfByteArray refClaim := by
      rw [← hArrEq, byteListOfByteArray_ofByteList hPOk.1]
    have hKindP : (parseClaimHeader p.claim).kind = .checkEnv := by rw [hClaimEq]; exact hKind
    have hSCP : ClaimBytesSelfContained p.claim := by rw [hClaimEq]; exact hSC
    have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSCP
    obtain ⟨_, hdr, pCtx, pRoot, _, rt', st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
      _, _, _, _, _, hRT', _, hAuthTree, _, _, _, _, hCons, hAll, hInv, _, hOrig⟩ :=
      verify_checkEnv_selfContained_semantic V h hKindP hNoAsm
    have hpCtxEq : pCtx = parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest := by
      rw [← hpCtx, ← hhdr, hClaimEq]
    have hpRootEq : pRoot = parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest := by
      rw [← hpRoot, hpCtxEq]
    rw [hpCtxEq] at hRT'
    rw [hpRootEq] at hAuthTree
    rcases authRoleTableIn_eq_ref_or_collision hPOk hRT' hRoleHash hRoleParse with rfl | hRoleCol
    · have hIn := hSeedMem seeds hAuthTree
      exact Or.inr (Or.inr
        (refFalse_contradiction_or_collision hPOk hRT' hInv hOrig hCons
          (hAll _ hIn).2 rfl hFalseConst))
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

/-- **Run-Hashed Consumer-Usable `CheckEnv` `no-False` Theorem (ALL validators `3, 4, 10, 11`,
`p.advice = []`, pure 3-way run-hashed `ByteArray` collision disjunct).** -/
theorem verify_checkEnv_no_False_runHashed (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (_hNoAdv : p.advice = [])
    (hRef : addr64OfAddress (_root_.Address.blake3Pure refClaim) = (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes :=
  verify_checkEnv_no_False_runHashed_anyAdvice V h hPOk hRef hKind hSC hRoleHash hRoleParse
    hSeedMem hFalseConst

/-- **Run-Hashed Binding + Self-Contained `Check` Composition:**
under `ParamsByteListOk pB ∧ ParamsByteListOk pT`, upgrades `RoleTableCollisionAt` in
`verify_binding_and_check_composed` to run-scoped byte-array `GenuineRoleTableCollisionAt`. -/
theorem verify_binding_and_check_composed_runHashed (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    BindingSemantic V pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    CheckSelfContainedSemantic V pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (GenuineRoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        SeedStoredInEnv rt pT envT targetAddr) := by
  obtain ⟨hSemB, hSemT, hBody⟩ :=
    verify_binding_and_check_composed V hB hKindB hT hKindT hSC hBindEq
  refine ⟨hSemB, hSemT, ?_⟩
  rcases hBody with hCol | hShared
  · exact Or.inl (genuineRoleTableCollisionAt_of_roleTableCollisionAt hBOk hTOk hCol)
  · exact Or.inr hShared

/-- **Run-Hashed Binding + Self-Contained `CheckEnv` Composition:**
under `ParamsByteListOk pB ∧ ParamsByteListOk pT`, upgrades `RoleTableCollisionAt` in
`verify_binding_and_checkEnv_composed` to run-scoped byte-array `GenuineRoleTableCollisionAt`. -/
theorem verify_binding_and_checkEnv_composed_runHashed (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let rootAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    BindingSemantic V pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    CheckEnvSelfContainedSemantic V pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (GenuineRoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (seeds : List Addr64) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        AuthATreeIn pT rootAddr seeds ∧
        seeds ≠ [] ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        (∀ a ∈ seeds, SeedStoredInEnv rt pT envT a)) := by
  obtain ⟨hSemB, hSemT, hBody⟩ :=
    verify_binding_and_checkEnv_composed V hB hKindB hT hKindT hSC hBindEq
  refine ⟨hSemB, hSemT, ?_⟩
  rcases hBody with hCol | hShared
  · exact Or.inl (genuineRoleTableCollisionAt_of_roleTableCollisionAt hBOk hTOk hCol)
  · exact Or.inr hShared

/-- **Run-Hashed Consumer-Usable `Binding` Role-Table Certification:**
given an accepted `Binding` run `(pB, dB0..dB15)` matching consumer reference bytes
`(refClaimB, refRoleBytes)` with `parseWRoleTableExact refRoleBytes = some rt`, EITHER
1. `ClaimBytesCollision pB refClaimB`, OR
2. `RoleTableBytesCollision pB bindAddr refRoleBytes`, OR
3. `rt` is genuinely binding-verified in `V` (`allRolesBoundB rt = true`, `AllEqnsBound rt`,
   `BindingRoleShapes envB`, `PrimEqnEnv envB`, `PrimEqnEnv envB.eraseThmVals`, unconditional
   `EnvExt`/`EnvExtThmBlind` transport for every `PrimEnable`, concrete model & consistency). -/
theorem verify_binding_refRole_runHashed (V : Type w) [SetTheory V]
    {pB : VerifyParams} {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {refClaimB refRoleBytes : ByteArray} {rt : WRoleTable}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hRefB : addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt) :
    let bindAddr :=
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr
    ClaimBytesCollision pB refClaimB ∨
    RoleTableBytesCollision pB bindAddr refRoleBytes ∨
    (allRolesBoundB rt = true ∧
     PrimEqnsBridge.AllEqnsBound rt ∧
     ∃ envB : Env .anon,
       PrimEqnsBridge.BindingRoleShapes envB ∧
       Ix.Kernel.Binding.PrimEqnEnv envB ∧
       Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
       (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
       (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
       (∀ X : Env .anon, EnvExtThmBlind envB X →
         ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
       Nonempty (Ix.Kernel.Model V envB) ∧
       Ix.Kernel.Consistent envB) := by
  have hClaimHash : b2m16PureAddr64 pB.claim = (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) := by
    unfold IxCCAiur.IxVM.verify verifyClaimStore at hB
    cases hrc : pB.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) with
    | none => rw [hrc] at hB; exact nomatch hB
    | some _ =>
      obtain ⟨hcb, hh⟩ := readClaim_sound hrc
      have hpeq : pB.index.claim = pB.claim := rfl
      rw [hpeq] at hcb; subst hcb; exact hh
  rcases claim_eq_or_claimBytesCollision (hClaimHash.trans hRefB.symm) with hArrEq | hClaimCol
  · have hClaimEq : pB.claim = byteListOfByteArray refClaimB := by
      rw [← hArrEq, byteListOfByteArray_ofByteList hBOk.1]
    have hKindBP : (parseClaimHeader pB.claim).kind = .binding := by rw [hClaimEq]; exact hKindB
    have hSemB := verify_binding_semantic V hB hKindBP
    obtain ⟨_, hdrB, pSpec, pBind, rtB, _, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
      hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
      _, _, hbrS, hpe, hpeE, hPVal, hPValND, _, _, _⟩ := hSemB
    have hpBindEq :
        pBind = parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest := by
      rw [← hpBind, ← hpSpec, ← hhdrB, hClaimEq]
    rw [hpBindEq] at hRTB
    rcases authRoleTableIn_eq_ref_or_collision hBOk hRTB hRoleHash hRoleParse with rfl | hRoleCol
    · exact Or.inr (Or.inr ⟨hallB, hallE, envB, hbrS, hpe, hpeE,
        fun pe => ⟨hPVal pe, hPValND pe⟩,
        fun _ hext pe => verify_binding_primEnableValid_weaken hpe hext pe,
        fun _ hext pe => ⟨verify_binding_primEnableValid_thmBlind_weaken hpeE hext pe,
          verify_binding_primEnableValidND_weaken hpeE hext pe⟩,
        hModB, hConsB⟩)
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

/-- **Two-Run `Binding + Check` Run-Hashed `no-False` Theorem (ALL check validators `3, 4, 10, 11`,
arbitrary `pB.advice` & `pT.advice`, zero `ModelAdviceRemapsAddr`):**
composes an accepted `Binding` run `(pB, dB)` and an accepted self-contained `Check` run `(pT, dT)`
sharing `bindAddr` against concrete consumer bytes `(refClaimB, refClaimT, refRoleBytes, refConstBytes)`
where `IsRefFalseConst rt refConstBytes falseAddr`:
1. The `Binding` run certifies `rt` (all 108 roles bound, `PrimEqnEnv`, unconditional `EnvExt`/
   `EnvExtThmBlind` transport for every `PrimEnable`, concrete model & consistency) unless `pB`
   exhibits a run-hashed `ClaimBytesCollision` or `RoleTableBytesCollision`; AND
2. The `Check` run forces a pure 3-way run-hashed BLAKE3 collision
   (`ClaimBytesCollision pT refClaimT ∨ RoleTableBytesCollision pT bindAddr refRoleBytes ∨
   ConstBytesCollision pT refConstBytes`) for arbitrary `pT.advice`. -/
theorem verify_binding_and_check_no_False_runHashed_anyAdvice (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hRefB : addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hRefT : addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT refConstBytes) := by
  have hBindRes := verify_binding_refRole_runHashed V hB hBOk hRefB hKindB
    (hRoleHash.trans hBindEq.symm) hRoleParse
  rw [hBindEq] at hBindRes
  exact ⟨hBindRes,
    verify_check_no_False_runHashed_anyAdvice V hT hTOk hRefT hKindT hSC hRoleHash hRoleParse
      hConstHash hFalseConst⟩

/-- **Two-Run `Binding + CheckEnv` Run-Hashed `no-False` Theorem (ALL check validators `3, 4, 10, 11`,
arbitrary `pB.advice` & `pT.advice`, zero `ModelAdviceRemapsAddr`):**
composes an accepted `Binding` run `(pB, dB)` and an accepted self-contained `CheckEnv` run `(pT, dT)`
sharing `bindAddr` against concrete consumer bytes `(refClaimB, refClaimT, refRoleBytes, refConstBytes)`
where `refConstBytes` is an owned seed of `CheckEnv` satisfying `IsRefFalseConst rt refConstBytes falseAddr`. -/
theorem verify_binding_and_checkEnv_no_False_runHashed_anyAdvice (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hRefB : addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hRefT : addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn pT
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr
        seeds →
      addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT refConstBytes) := by
  have hBindRes := verify_binding_refRole_runHashed V hB hBOk hRefB hKindB
    (hRoleHash.trans hBindEq.symm) hRoleParse
  rw [hBindEq] at hBindRes
  exact ⟨hBindRes,
    verify_checkEnv_no_False_runHashed_anyAdvice V hT hTOk hRefT hKindT hSC hRoleHash hRoleParse
      hSeedMem hFalseConst⟩

/-! ## Section 6: Machine-Checked Positive Satisfiability Witness (Non-Vacuity Witness) -/

/-- Synthetic 1-entry role table bytes binding `zeroAddr64` to `Role.false` (`roleIdx = 16`). -/
def witnessFalseRoleBytes : ByteArray :=
  byteArrayOfByteList
    (.cons 0xE8 (.cons 0x03 (.cons Ix.Kernel.specVersion (.cons 1
      (.cons 16 (prependAddr64 zeroAddr64 (.cons 0 .nil)))))))

/-- Synthetic 40-byte `.axio` wire constant declaring `lvls := lvls`, `typ := .ref 0 .nil`,
`refs := [zeroAddr64]`. -/
def witnessFalseConstBytes (lvls : Nat) : ByteArray :=
  byteArrayOfByteList
    (.cons 210 (.cons 0 (.cons lvls (.cons 32 (.cons 0 (.cons 0 (.cons 1
      (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil))))))))))

/-- Synthetic self-contained `Check` claim bytes for validator `3` (`Ix.Claim.de`) or `10`
(`Ix.DynamicLink.deEvalAssumedClaim`) targeting `targetAddr` under `bindingAddr`. -/
def witnessCheckClaimBytes (val : Nat) (bindingAddr targetAddr : Addr64) : ByteArray :=
  let tail : ByteList :=
    if val == 10 then prependAddr64 zeroAddr64 .nil else .nil
  byteArrayOfByteList
    (.cons 228 (.cons 4 (.cons val
      (prependAddr64 specDigest64
        (prependAddr64 bindingAddr
          (.cons 0 (prependAddr64 targetAddr (.cons 0 tail))))))))

private theorem witnessFalseRoleBytes_ok :
    ByteListOk (.cons 0xE8 (.cons 0x03 (.cons Ix.Kernel.specVersion (.cons 1
      (.cons 16 (prependAddr64 zeroAddr64 (.cons 0 .nil))))))) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    byteListOk_prependAddr64 zeroAddr64 ⟨by decide, trivial⟩⟩

private theorem witnessFalseConstBytes_ok {lvls : Nat} (h : lvls < 128) :
    ByteListOk (.cons 210 (.cons 0 (.cons lvls (.cons 32 (.cons 0 (.cons 0 (.cons 1
      (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil)))))))))) :=
  ⟨by decide, by decide, by omega, by decide, by decide, by decide, by decide,
    byteListOk_prependAddr64 zeroAddr64 ⟨by decide, by decide, trivial⟩⟩

private theorem witnessCheckClaimBytes_parse {val : Nat} {bindingAddr targetAddr : Addr64}
    (hv : val = 3 ∨ val = 10)
    (hBOk : Addr64Ok bindingAddr) (hTOk : Addr64Ok targetAddr) :
    let claim := witnessCheckClaimBytes val bindingAddr targetAddr
    let bs := byteListOfByteArray claim
    (parseClaimHeader bs).ok = true ∧
    (parseClaimHeader bs).kind = .check ∧
    (parseClaimHeader bs).validator = val ∧
    ClaimBytesSelfContained bs ∧
    (parseClaimContext (parseClaimHeader bs).rest).bindingAddr = bindingAddr ∧
    (parseAddr64 (parseClaimContext (parseClaimHeader bs).rest).rest).addr = targetAddr := by
  have hSpecOk : Addr64Ok specDigest64 := by
    unfold Addr64Ok DigestWordsOk specDigest64; decide
  have hTailOk : ByteListOk (if val == 10 then prependAddr64 zeroAddr64 .nil else .nil) := by
    rcases hv with rfl | rfl
    · trivial
    · exact byteListOk_prependAddr64 zeroAddr64 trivial
  have hValLt : val < 256 := by rcases hv with rfl | rfl <;> decide
  have hBsOk : ByteListOk (.cons 228 (.cons 4 (.cons val
      (prependAddr64 specDigest64
        (prependAddr64 bindingAddr
          (.cons 0 (prependAddr64 targetAddr
            (.cons 0 (if val == 10 then prependAddr64 zeroAddr64 .nil else .nil))))))))) :=
    ⟨by decide, by decide, hValLt,
      byteListOk_prependAddr64 specDigest64
        (byteListOk_prependAddr64 bindingAddr
          ⟨by decide, byteListOk_prependAddr64 targetAddr ⟨by decide, hTailOk⟩⟩)⟩
  dsimp only [witnessCheckClaimBytes]
  rw [byteListOfByteArray_ofByteList hBsOk]
  have hHdr : parseClaimHeader
      (.cons 228 (.cons 4 (.cons val
        (prependAddr64 specDigest64
          (prependAddr64 bindingAddr
            (.cons 0 (prependAddr64 targetAddr
              (.cons 0 (if val == 10 then prependAddr64 zeroAddr64 .nil else .nil))))))))) =
      { ok := true, kind := .check, validator := val,
        rest := prependAddr64 specDigest64
          (prependAddr64 bindingAddr
            (.cons 0 (prependAddr64 targetAddr
              (.cons 0 (if val == 10 then prependAddr64 zeroAddr64 .nil else .nil))))) } := rfl
  rw [hHdr]
  dsimp only [ClaimBytesSelfContained]
  have hCtx : parseClaimContext
      (prependAddr64 specDigest64
        (prependAddr64 bindingAddr
          (.cons 0 (prependAddr64 targetAddr
            (.cons 0 (if val == 10 then prependAddr64 zeroAddr64 .nil else .nil)))))) =
      { ok := true, bindingAddr := bindingAddr, hasAxioms := false, axiomsAddr := zeroAddr64,
        rest := prependAddr64 targetAddr
          (.cons 0 (if val == 10 then prependAddr64 zeroAddr64 .nil else .nil)) } := by
    unfold parseClaimContext
    dsimp only
    rw [parseAddr64_prependAddr64 hSpecOk]
    dsimp only
    have hEqSpec : addr64Eq specDigest64 specDigest64 = true :=
      (addr64Eq_iff _ _).mpr rfl
    rw [hEqSpec]
    rw [parseAddr64_prependAddr64 hBOk]
    rfl
  rw [hCtx]
  dsimp only
  rw [parseAddr64_prependAddr64 hTOk]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Synthetic consumer-hypothesis satisfiability witness:**
proves (with zero `Blake3` kernel evaluation) that the reader-side consumer hypotheses
(`hKind`, `hSC`, `hRoleHash`, `hRoleParse`, `hConstHash`, `IsRefFalseConst`) are jointly
satisfiable on synthetic data for BOTH validator `3` (`Ix.Claim.de`) AND validator `10`
(`Ix.DynamicLink.deEvalAssumedClaim`) — unless two fixed concrete 40-byte constants
(`witnessFalseConstBytes 1` and `witnessFalseConstBytes 0`, proved unequal at byte 2) collide
under `_root_.Address.blake3Pure` (zero existential collision escape; does not exhibit an
accepting `verify = 1` run). -/
theorem consumer_no_False_hyps_satisfiable :
    (witnessFalseConstBytes 1 ≠ witnessFalseConstBytes 0 ∧
      _root_.Address.blake3Pure (witnessFalseConstBytes 1) =
        _root_.Address.blake3Pure (witnessFalseConstBytes 0)) ∨
    ∃ (refClaim3 refClaim10 refRoleBytes refConstBytes : ByteArray)
      (rt : WRoleTable) (falseAddr : Addr64),
      -- Validator 3 (`Ix.Claim.de`) hypotheses
      (parseClaimHeader (byteListOfByteArray refClaim3)).kind = .check ∧
      (parseClaimHeader (byteListOfByteArray refClaim3)).validator = 3 ∧
      ClaimBytesSelfContained (byteListOfByteArray refClaim3) ∧
      addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim3)).rest).bindingAddr ∧
      addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim3)).rest).rest).addr ∧
      -- Validator 10 (`Ix.DynamicLink.deEvalAssumedClaim`) hypotheses
      (parseClaimHeader (byteListOfByteArray refClaim10)).kind = .check ∧
      (parseClaimHeader (byteListOfByteArray refClaim10)).validator = 10 ∧
      ClaimBytesSelfContained (byteListOfByteArray refClaim10) ∧
      addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim10)).rest).bindingAddr ∧
      addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim10)).rest).rest).addr ∧
      -- Shared single-table `IsRefFalseConst` hypotheses
      parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt ∧
      IsRefFalseConst rt refConstBytes falseAddr := by
  have hRoleParse : ∃ rt,
      parseWRoleTableExact (byteListOfByteArray witnessFalseRoleBytes) = some rt ∧
      rt.byAddr = addrNatInsert .empty zeroAddr64 17 ∧
      keyOfAddr rt zeroAddr64 = falseName := by
    unfold witnessFalseRoleBytes
    rw [byteListOfByteArray_ofByteList witnessFalseRoleBytes_ok]
    refine ⟨_, rfl, rfl, rfl⟩
  obtain ⟨rt, hRTParse, hByAddr, hKeyFalse⟩ := hRoleParse
  have hConstParse : ∀ (lvls : Nat), lvls < 128 →
      ∃ pc, parseWConstantWithRefs (byteListOfByteArray (witnessFalseConstBytes lvls)) = some pc ∧
        pc.c.info = .axio { isUnsafe := false, lvls := lvls, typ := .ref 0 .nil } ∧
        pc.c.refs[0]? = some zeroAddr64 := by
    intro lvls hlt
    unfold witnessFalseConstBytes
    rw [byteListOfByteArray_ofByteList (witnessFalseConstBytes_ok hlt)]
    obtain ⟨f, hf⟩ : ∃ f, wireParseFuel = f + 2 := ⟨wireParseFuel - 2, by decide⟩
    unfold parseWConstantWithRefs
    dsimp only
    rw [hf]
    have hN0 : ∀ (n : Nat) (s : ByteList), n < 128 →
        parseTagN0Small (.cons n s) = { ok := true, val := n, rest := s } := by
      intro n s hn
      unfold parseTagN0Small parseTagN0
      simp only [hn, ↓reduceIte]
    have hT210 : ∀ s : ByteList,
        parseTagN4 (.cons 210 s) = { ok := true, flag := 13, lo32 := 2, hi32 := 0, rest := s } :=
      fun _ => rfl
    have hU0 : ∀ s : ByteList,
        parseU8 (.cons 0 s) = { ok := true, val := 0, rest := s } :=
      fun _ => rfl
    have hZeroOk : Addr64Ok zeroAddr64 := by unfold Addr64Ok DigestWordsOk zeroAddr64 zeroDigestWords; decide
    have hRefParse : parseAddrWordsList 1
        (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil))) =
        { ok := true, vals := [zeroAddr64], rest := .cons 0 (.cons 0 .nil) } := by
      unfold parseAddrWordsList
      rw [parseAddr64_prependAddr64 hZeroOk]
      rfl
    have hExpr : parseWExprFuel (f + 2) emptyWConstRefs
        (.cons 32 (.cons 0 (.cons 0 (.cons 1
          (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil))))))) =
        { ok := true, val := .ref 0 .nil,
          refs := recordConstRefIdx emptyWConstRefs 0,
          rest := .cons 0 (.cons 1
            (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil)))) } := by
      unfold parseWExprFuel
      have hT32 : ∀ s : ByteList,
          parseTagN4 (.cons 32 s) = { ok := true, flag := 2, lo32 := 0, hi32 := 0, rest := s } :=
        fun _ => rfl
      rw [hT32]
      dsimp only
      unfold parseWExprWarmFuel parseWRef
      rw [hN0 0 _ (by decide)]
      rfl
    have hInfo : parseWConstInfo (f + 2) emptyWConstRefs
        (.cons 210 (.cons 0 (.cons lvls (.cons 32 (.cons 0 (.cons 0 (.cons 1
          (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil)))))))))) =
        { ok := true,
          val := .axio { isUnsafe := false, lvls := lvls, typ := .ref 0 .nil },
          refs := recordConstRefIdx emptyWConstRefs 0,
          rest := .cons 0 (.cons 1
            (prependAddr64 zeroAddr64 (.cons 0 (.cons 0 .nil)))) } := by
      unfold parseWConstInfo
      rw [hT210]
      dsimp only
      unfold parseWConstFlag13 parseWAxiom
      rw [hU0]
      dsimp only
      rw [hN0 lvls _ hlt]
      dsimp only
      rw [hExpr]
      rfl
    have hShare : ∀ (rAcc : WConstRefs) (s : ByteList),
        parseWExprListFuel (f + 2) 0 rAcc s =
        { ok := true, vals := [], refs := rAcc, rest := s } := by
      intro rAcc s
      unfold parseWExprListFuel
      rfl
    rw [hInfo]
    dsimp only
    rw [hN0 0 _ (by decide)]
    dsimp only
    rw [hShare]
    dsimp only
    rw [hN0 1 _ (by decide)]
    dsimp only
    rw [hRefParse]
    dsimp only
    rw [hN0 0 _ (by decide)]
    dsimp only [parseWUnivList]
    rw [hN0 0 _ (by decide)]
    dsimp only [parseWBinderBlockList]
    refine ⟨_, rfl, rfl, rfl⟩
  have hNotResOfNe : ∀ a : Addr64, a ≠ zeroAddr64 →
      reservedBasisNames.contains (keyOfAddr rt a) = false := by
    intro a hne
    have hLkNone : lookupRoleByAddr rt a = none := by
      unfold lookupRoleByAddr
      rw [hByAddr]
      unfold addrNatInsert addrNatLookup addrNatLookupLeaf
      dsimp only
      have hdeq : addr64Eq zeroAddr64 a = false := by
        cases hq : addr64Eq zeroAddr64 a with
        | false => rfl
        | true => exact False.elim (hne ((addr64Eq_iff _ _).mp hq).symm)
      rw [hdeq]
    unfold keyOfAddr
    rw [hLkNone]
    rfl
  set bAddr := addr64OfAddress (_root_.Address.blake3Pure witnessFalseRoleBytes)
  have hBOk : Addr64Ok bAddr :=
    addr64Ok_ofAddress (_root_.Address.b2m16Pure_size witnessFalseRoleBytes)
  set t0 := addr64OfAddress (_root_.Address.blake3Pure (witnessFalseConstBytes 0))
  set t1 := addr64OfAddress (_root_.Address.blake3Pure (witnessFalseConstBytes 1))
  have hT0Ok : Addr64Ok t0 :=
    addr64Ok_ofAddress (_root_.Address.b2m16Pure_size (witnessFalseConstBytes 0))
  have hT1Ok : Addr64Ok t1 :=
    addr64Ok_ofAddress (_root_.Address.b2m16Pure_size (witnessFalseConstBytes 1))
  by_cases h0 : t0 = zeroAddr64
  · by_cases h1 : t1 = zeroAddr64
    · refine Or.inl ⟨?_, ?_⟩
      · intro hEq
        have hByte := congrArg (fun ba => ba.data[2]?) hEq
        have hNe : (witnessFalseConstBytes 1).data[2]? ≠ (witnessFalseConstBytes 0).data[2]? := by
          decide
        exact hNe hByte
      · have hAdEq : _root_.Address.blake3Pure (witnessFalseConstBytes 1) =
            _root_.Address.blake3Pure (witnessFalseConstBytes 0) := by
          let a1 : Address := _root_.Address.blake3Pure (witnessFalseConstBytes 1)
          let a0 : Address := _root_.Address.blake3Pure (witnessFalseConstBytes 0)
          have hsz1 : a1.hash.size = 64 := _root_.Address.b2m16Pure_size (witnessFalseConstBytes 1)
          have hsz0 : a0.hash.size = 64 := _root_.Address.b2m16Pure_size (witnessFalseConstBytes 0)
          have hW : addr64OfAddress a1 = addr64OfAddress a0 := h1.trans h0.symm
          have h1' := congrArg addressOfAddr64 hW
          rw [addressOfAddr64_ofAddress hsz1, addressOfAddr64_ofAddress hsz0] at h1'
          exact h1'
        exact hAdEq
    · obtain ⟨pc1, hP1, hI1, hR1⟩ := hConstParse 1 (by decide)
      obtain ⟨_, hk3, hv3, hsc3, hb3, ht3⟩ := witnessCheckClaimBytes_parse (Or.inl rfl) hBOk hT1Ok
      obtain ⟨_, hk10, hv10, hsc10, hb10, ht10⟩ := witnessCheckClaimBytes_parse (Or.inr rfl) hBOk hT1Ok
      exact Or.inr ⟨witnessCheckClaimBytes 3 bAddr t1, witnessCheckClaimBytes 10 bAddr t1,
        witnessFalseRoleBytes, witnessFalseConstBytes 1, rt, zeroAddr64,
        hk3, hv3, hsc3, hb3.symm, ht3.symm, hk10, hv10, hsc10, hb10.symm, ht10.symm, hRTParse,
        hNotResOfNe t1 h1, hKeyFalse, pc1, 0, hP1, Or.inr ⟨_, hI1, rfl⟩, hR1, by decide⟩
  · obtain ⟨pc0, hP0, hI0, hR0⟩ := hConstParse 0 (by decide)
    obtain ⟨_, hk3, hv3, hsc3, hb3, ht3⟩ := witnessCheckClaimBytes_parse (Or.inl rfl) hBOk hT0Ok
    obtain ⟨_, hk10, hv10, hsc10, hb10, ht10⟩ := witnessCheckClaimBytes_parse (Or.inr rfl) hBOk hT0Ok
    exact Or.inr ⟨witnessCheckClaimBytes 3 bAddr t0, witnessCheckClaimBytes 10 bAddr t0,
      witnessFalseRoleBytes, witnessFalseConstBytes 0, rt, zeroAddr64,
      hk3, hv3, hsc3, hb3.symm, ht3.symm, hk10, hv10, hsc10, hb10.symm, ht10.symm, hRTParse,
      hNotResOfNe t0 h0, hKeyFalse, pc0, 0, hP0, Or.inr ⟨_, hI0, rfl⟩, hR0, by decide⟩

/-! ## Section 7: Mechanical Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.wireCheck_v10_11_refines_deEvalAssumedClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireCheck_v10_11_refines_deEvalAssumedClaim

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.wireCheckEnv_v10_11_refines_deEvalAssumedClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireCheckEnv_v10_11_refines_deEvalAssumedClaim

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_v10_11_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_v10_11_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_v10_11_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_v10_11_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_v10_11_evalRoot_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_v10_11_evalRoot_auth

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_v10_11_evalRoot_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_v10_11_evalRoot_auth

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_axiomsTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_axiomsTree_sound

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_axiomsTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_axiomsTree_sound

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_eval_axiomsTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eval_axiomsTree_sound

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.coreFinal_thmPlaceholder_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coreFinal_thmPlaceholder_irrel

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.singleton_keptIn_of_origin_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_keptIn_of_origin_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.no_user_axiom_stored_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_user_axiom_stored_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_no_False_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_check_composed_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_composed_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_checkEnv_composed_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_composed_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_refRole_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_refRole_runHashed

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_check_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_no_False_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_checkEnv_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_no_False_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.consumer_no_False_hyps_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consumer_no_False_hyps_satisfiable

end IxCCAiur.IxVM.AxiomsTreeSemantics
