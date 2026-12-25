import IxCCAiur.Compression.WireBridge.ExtModel

/-! # The lookup sums of public claims and messages (`WireBridge.Accumulator`)

Both verifiers add `multiplicity / (β + ∑_i γ^i * arg_i)` over the claims of a shard (each with
multiplicity one) and over the messages of a batch. The mirror (`claimsAcc`, `messagesAcc`) stops
with `ok = 0` at the first zero denominator; CertiFRI (`claimsAccumulator`,
`messagesAccumulator`) folds through and returns whether every denominator was nonzero with the
sum.

`claimsAcc_bridge` and `messagesAcc_bridge`: if the mirror accepts, CertiFRI's flag is `true` and
its sum is the mirror's, for `β`, `γ` related by `ExtRel` and the claims or messages related
by `Words2Rel` or `MessageRel`. The sums are compared in the field model (`toF3`, `toModel`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

theorem cast_glValBytes (x : U64Bytes) : ((glValBytes x : Nat) : ZP) = ((u64Val x : Nat) : ZP) := by
  unfold glValBytes glOfU32Pair u64Val
  rw [cast_glAdd, cast_glMul]
  push_cast
  ring

theorem cast_of_u64Rel {x : U64Bytes} {a : Goldilocks} (h : U64Rel x a) :
    ((glValBytes x : Nat) : ZP) = Goldilocks.toZMod a := by
  rw [cast_glValBytes, h]; rfl

/-- One step of CertiFRI's `messagesAccumulator`. -/
def accStep (beta gamma : GoldilocksExt3) (acc : Bool × GoldilocksExt3)
    (m : Array Goldilocks × Goldilocks) : Bool × GoldilocksExt3 :=
  let denominator := beta + fingerprint gamma m.1
  (acc.1 && !(denominator == 0), acc.2 + denominator⁻¹ * ExtensionOps.embed m.2)

theorem messagesAccumulator_eq (beta gamma : GoldilocksExt3)
    (ms : List (Array Goldilocks × Goldilocks)) :
    messagesAccumulator beta gamma ms = ms.foldl (accStep beta gamma) (true, 0) := rfl

/-- The mirror's fingerprint is CertiFRI's. -/
theorem fingerprintVals_bridge {fch : ExtGl} {gamma : GoldilocksExt3}
    (hg : toF3 fch = GoldilocksExt3.toModel gamma) :
    ∀ (vals : U64List) (l : List Goldilocks), LRel U64Rel (u64ListToList vals) l →
      toF3 (fingerprintVals fch vals) =
        GoldilocksExt3.toModel (l.foldr (fun a acc => acc * gamma + ExtensionOps.embed a) 0)
  | .nil, [], _ => by rw [fingerprintVals, List.foldr_nil, toF3_extZero, GoldilocksExt3.toModel_zero]
  | .nil, _ :: _, h => by simp [u64ListToList, LRel] at h
  | .cons _ _, [], h => by simp [u64ListToList, LRel] at h
  | .cons v rest, a :: l, h => by
    obtain ⟨hv, hr⟩ := h
    rw [fingerprintVals, List.foldr_cons, toF3_extAdd, toF3_extMul, toF3_extOfBase,
      fingerprintVals_bridge hg rest l hr, GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul,
      toModel_embed, cast_of_u64Rel hv, hg]
    ring

theorem fingerprint_bridge {fch : ExtGl} {gamma : GoldilocksExt3}
    (hg : toF3 fch = GoldilocksExt3.toModel gamma) {vals : U64List} {args : Array Goldilocks}
    (h : WordsRel vals args) :
    toF3 (fingerprintVals fch vals) = GoldilocksExt3.toModel (fingerprint gamma args) := by
  unfold fingerprint
  rw [← Array.foldr_toList]
  exact fingerprintVals_bridge hg vals args.toList h

/-- The model of a nonzero denominator's inverse, and its test against zero. -/
theorem denominator_bridge {msg : ExtGl} {d : GoldilocksExt3}
    (hd : toF3 msg = GoldilocksExt3.toModel d) (hnz : extIsZero msg ≠ 1) :
    (!(d == 0)) = true ∧
      toF3 (extInvDirect msg) = GoldilocksExt3.toModel d⁻¹ := by
  refine ⟨?_, by rw [toF3_extInvDirect, hd, GoldilocksExt3.toModel_inv]⟩
  cases hb : (d == 0)
  · rfl
  · exfalso
    have := (GoldilocksExt3.beq_iff_toModel d 0).mp hb
    rw [GoldilocksExt3.toModel_zero, ← hd, toF3_eq_zero_iff] at this
    exact hnz this

theorem claimsAcc_fold {lch fch : ExtGl} {beta gamma : GoldilocksExt3}
    (hb : toF3 lch = GoldilocksExt3.toModel beta) (hg : toF3 fch = GoldilocksExt3.toModel gamma) :
    ∀ (cs : U64ListList) (l : List (Array Goldilocks)) (acc : ExtGl) (s : GoldilocksExt3),
      LRel WordsRel (u64ListListToList cs) l → toF3 acc = GoldilocksExt3.toModel s →
      (claimsAcc acc cs lch fch).ok = 1 →
      ((l.map fun c => (c, (1 : Goldilocks))).foldl (accStep beta gamma) (true, s)).1 = true ∧
        GoldilocksExt3.toModel
          ((l.map fun c => (c, (1 : Goldilocks))).foldl (accStep beta gamma) (true, s)).2 =
          toF3 (claimsAcc acc cs lch fch).lastAcc
  | .nil, [], acc, s, _, hs, _ => by simp [claimsAcc, hs]
  | .nil, _ :: _, _, _, h, _, _ => by simp [u64ListListToList, LRel] at h
  | .cons _ _, [], _, _, h, _, _ => by simp [u64ListListToList, LRel] at h
  | .cons c rest, a :: l, acc, s, h, hs, hok => by
    obtain ⟨hc, hr⟩ := h
    unfold claimsAcc at hok ⊢
    split at hok
    · cases hok
    rename_i hlt
    simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    split at hok
    · cases hok
    rename_i hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hmsg : toF3 (extAdd lch (fingerprintVals fch c)) =
        GoldilocksExt3.toModel (beta + fingerprint gamma a) := by
      rw [toF3_extAdd, GoldilocksExt3.toModel_add, hb, fingerprint_bridge hg hc]
    have hnz : extIsZero (extAdd lch (fingerprintVals fch c)) ≠ 1 := by simpa using hz
    obtain ⟨hnot, hinv⟩ := denominator_bridge hmsg hnz
    have hs' : toF3 (extAdd acc (extInvDirect (extAdd lch (fingerprintVals fch c)))) =
        GoldilocksExt3.toModel (s + (beta + fingerprint gamma a)⁻¹ *
          ExtensionOps.embed (F := Goldilocks) (1 : Goldilocks)) := by
      rw [toF3_extAdd, hs, hinv, GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul,
        toModel_embed, Goldilocks.toZMod_one, show Fp3Model.embed 1 = 1 by ext <;> simp, mul_one]
    have ih := claimsAcc_fold hb hg rest l _ _ hr hs' hok
    simp only [List.map_cons, List.foldl_cons, accStep, Bool.true_and, hnot]
    exact ih

/-- **The claims of a shard**: if the mirror's `claimsAcc` accepts from zero, CertiFRI's
`claimsAccumulator` finds every denominator nonzero and the same sum. -/
theorem claimsAcc_bridge {lch fch : ExtGl} {beta gamma : GoldilocksExt3}
    (hb : ExtRel lch beta) (hg : ExtRel fch gamma) {cs : U64ListList}
    {claims : Array (Array Goldilocks)} (hc : Words2Rel cs claims)
    (hok : (claimsAcc extZero cs lch fch).ok = 1) :
    (claimsAccumulator beta gamma claims).1 = true ∧
      GoldilocksExt3.toModel (claimsAccumulator beta gamma claims).2 =
        toF3 (claimsAcc extZero cs lch fch).lastAcc := by
  unfold claimsAccumulator
  rw [messagesAccumulator_eq]
  exact claimsAcc_fold (toF3_of_extRel hb) (toF3_of_extRel hg) cs claims.toList extZero 0 hc
    (by rw [toF3_extZero, GoldilocksExt3.toModel_zero]) hok

theorem messagesAcc_fold {lch fch : ExtGl} {beta gamma : GoldilocksExt3}
    (hb : toF3 lch = GoldilocksExt3.toModel beta) (hg : toF3 fch = GoldilocksExt3.toModel gamma) :
    ∀ (ms : BatchMessageList) (l : List (Stark.BatchMessage Goldilocks)) (acc : ExtGl)
      (s : GoldilocksExt3),
      LRel MessageRel (batchMessageListToList ms) l → toF3 acc = GoldilocksExt3.toModel s →
      (messagesAcc acc ms lch fch).ok = 1 →
      ((l.map fun m => (m.args, m.multiplicity)).foldl (accStep beta gamma) (true, s)).1 = true ∧
        GoldilocksExt3.toModel
          ((l.map fun m => (m.args, m.multiplicity)).foldl (accStep beta gamma) (true, s)).2 =
          toF3 (messagesAcc acc ms lch fch).lastAcc
  | .nil, [], acc, s, _, hs, _ => by simp [messagesAcc, hs]
  | .nil, _ :: _, _, _, h, _, _ => by simp [batchMessageListToList, LRel] at h
  | .cons _ _, [], _, _, h, _, _ => by simp [batchMessageListToList, LRel] at h
  | .cons m rest, a :: l, acc, s, h, hs, hok => by
    obtain ⟨⟨hargs, hmult⟩, hr⟩ := h
    unfold messagesAcc at hok ⊢
    dsimp only at hok ⊢
    split at hok
    · cases hok
    rename_i hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hmsg : toF3 (extAdd lch (fingerprintVals fch m.args)) =
        GoldilocksExt3.toModel (beta + fingerprint gamma a.args) := by
      rw [toF3_extAdd, GoldilocksExt3.toModel_add, hb, fingerprint_bridge hg hargs]
    have hnz : extIsZero (extAdd lch (fingerprintVals fch m.args)) ≠ 1 := by simpa using hz
    obtain ⟨hnot, hinv⟩ := denominator_bridge hmsg hnz
    have hs' : toF3 (extAdd acc (extScale (extInvDirect (extAdd lch (fingerprintVals fch m.args)))
        (glValBytes m.multiplicity))) =
        GoldilocksExt3.toModel (s + (beta + fingerprint gamma a.args)⁻¹ *
          ExtensionOps.embed (F := Goldilocks) a.multiplicity) := by
      rw [toF3_extAdd, toF3_extScale, hs, hinv, GoldilocksExt3.toModel_add,
        GoldilocksExt3.toModel_mul, toModel_embed, cast_of_u64Rel hmult]
      ring
    have ih := messagesAcc_fold hb hg rest l _ _ hr hs' hok
    simp only [List.map_cons, List.foldl_cons, accStep, Bool.true_and, hnot]
    exact ih

/-- **The messages of a batch**: if the mirror's `messagesAcc` accepts from zero, CertiFRI's
`messagesAccumulator` finds every denominator nonzero and the same sum. -/
theorem messagesAcc_bridge {lch fch : ExtGl} {beta gamma : GoldilocksExt3}
    (hb : ExtRel lch beta) (hg : ExtRel fch gamma) {ms : BatchMessageList}
    {msgs : Array (Stark.BatchMessage Goldilocks)}
    (hm : LRel MessageRel (batchMessageListToList ms) msgs.toList)
    (hok : (messagesAcc extZero ms lch fch).ok = 1) :
    (messagesAccumulator beta gamma (msgs.toList.map fun m => (m.args, m.multiplicity))).1 = true ∧
      GoldilocksExt3.toModel
        (messagesAccumulator beta gamma (msgs.toList.map fun m => (m.args, m.multiplicity))).2 =
        toF3 (messagesAcc extZero ms lch fch).lastAcc := by
  rw [messagesAccumulator_eq]
  exact messagesAcc_fold (toF3_of_extRel hb) (toF3_of_extRel hg) ms msgs.toList extZero 0 hm
    (by rw [toF3_extZero, GoldilocksExt3.toModel_zero]) hok

end WireBridge
