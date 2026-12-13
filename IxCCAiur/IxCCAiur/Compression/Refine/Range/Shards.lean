import IxCCAiur.Compression.AggregatePure
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.SplitIfs

/-! # Shard ranges and the whole shard loop (`Refine.Range.Shards`)

The mirror's batch verifier runs every shard in one loop (`verifyShardsWithFloor`), summing the
shards' residuals onto the messages' sum. A range leaf runs the shards `lo, …, lo + n - 1` of
the same headers in a loop of its own (`aggrVerifyRangeWithFloor`, from a zero sum), and the
range root adds the residual of the whole range onto the messages' sum (`messagesAcc r …`).
This module relates the three:

* `verifyShards_range`: running a range of `n` shards and then the shard loop on what is left is
  the shard loop on the whole: the range loop and the shard loop take the same steps, with the
  same headers, shard indices and claimed values at `z₀`.
* the three loops are translation-equivariant in their running sum: whether they accept does not
  depend on it, and their sum is the running sum plus the sum from zero (`…_shift`), modulo
  the Goldilocks order. Sums are compared modulo `glPrime` (`ExtCong`), which is all that
  `extIsZero` and `extEq` see. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure AggregatePure

/-! ## Extension elements modulo the field order -/

/-- Componentwise congruence modulo the Goldilocks order. -/
def ExtCong (a b : ExtGl) : Prop :=
  Nat.ModEq glPrime a.c0 b.c0 ∧ Nat.ModEq glPrime a.c1 b.c1 ∧ Nat.ModEq glPrime a.c2 b.c2

theorem ExtCong.refl (a : ExtGl) : ExtCong a a := ⟨rfl, rfl, rfl⟩

theorem ExtCong.symm {a b : ExtGl} (h : ExtCong a b) : ExtCong b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem ExtCong.trans {a b c : ExtGl} (h1 : ExtCong a b) (h2 : ExtCong b c) : ExtCong a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem glAdd_modEq (a b : Nat) : Nat.ModEq glPrime (glAdd a b) (a + b) :=
  Nat.mod_modEq _ _

theorem extAdd_congr {a a' b b' : ExtGl} (ha : ExtCong a a') (hb : ExtCong b b') :
    ExtCong (extAdd a b) (extAdd a' b') :=
  ⟨(glAdd_modEq _ _).trans ((ha.1.add hb.1).trans (glAdd_modEq _ _).symm),
   (glAdd_modEq _ _).trans ((ha.2.1.add hb.2.1).trans (glAdd_modEq _ _).symm),
   (glAdd_modEq _ _).trans ((ha.2.2.add hb.2.2).trans (glAdd_modEq _ _).symm)⟩

theorem glAdd_assoc (a b c : Nat) : Nat.ModEq glPrime (glAdd (glAdd a b) c) (glAdd a (glAdd b c)) := by
  refine (glAdd_modEq _ _).trans (Nat.ModEq.trans ?_ (glAdd_modEq _ _).symm)
  refine ((glAdd_modEq _ _).add_right _).trans ?_
  rw [Nat.add_assoc]
  exact (glAdd_modEq _ _).symm.add_left _

theorem extAdd_assoc (a b c : ExtGl) :
    ExtCong (extAdd (extAdd a b) c) (extAdd a (extAdd b c)) :=
  ⟨glAdd_assoc _ _ _, glAdd_assoc _ _ _, glAdd_assoc _ _ _⟩

theorem extAdd_comm (a b : ExtGl) : ExtCong (extAdd a b) (extAdd b a) := by
  simp only [ExtCong, extAdd, glAdd, Nat.add_comm a.c0, Nat.add_comm a.c1, Nat.add_comm a.c2]
  exact ⟨Nat.ModEq.refl _, Nat.ModEq.refl _, Nat.ModEq.refl _⟩

theorem extAdd_zero (a : ExtGl) : ExtCong (extAdd a extZero) a := by
  simp only [ExtCong, extAdd, extZero, glAdd, Nat.add_zero]
  exact ⟨Nat.mod_modEq _ _, Nat.mod_modEq _ _, Nat.mod_modEq _ _⟩

theorem zero_extAdd (a : ExtGl) : ExtCong (extAdd extZero a) a :=
  (extAdd_comm _ _).trans (extAdd_zero a)

theorem extIsZero_congr {a b : ExtGl} (h : ExtCong a b) : extIsZero a = extIsZero b := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold Nat.ModEq at h0 h1 h2
  unfold extIsZero glIsZero
  rw [h0, h1, h2]

theorem extCong_of_extEq {a b : ExtGl} (h : extEq a b = 1) : ExtCong a b := by
  unfold extEq glEq at h
  refine ⟨?_, ?_, ?_⟩ <;> unfold Nat.ModEq <;> by_contra hne <;> simp [hne] at h

/-! ## Outcomes up to the sum -/

/-- Two outcomes of a summing loop agree: both accept or both reject, and on acceptance their
sums agree modulo the field order. -/
def OutCong (x y : VerifyShardOut) : Prop :=
  x.ok = y.ok ∧ (x.ok = 1 → ExtCong x.lastAcc y.lastAcc)

theorem OutCong.refl (x : VerifyShardOut) : OutCong x x := ⟨rfl, fun _ => ExtCong.refl _⟩

theorem OutCong.trans {x y z : VerifyShardOut} (h1 : OutCong x y) (h2 : OutCong y z) :
    OutCong x z :=
  ⟨h1.1.trans h2.1, fun hx => (h1.2 hx).trans (h2.2 (h1.1 ▸ hx))⟩

theorem OutCong.symm {x y : VerifyShardOut} (h : OutCong x y) : OutCong y x :=
  ⟨h.1.symm, fun hy => (h.2 (h.1 ▸ hy)).symm⟩

/-! ## The messages' sum -/

theorem messagesAcc_congr (lch fch : ExtGl) : ∀ (ms : BatchMessageList) (a b : ExtGl),
    ExtCong a b → OutCong (messagesAcc a ms lch fch) (messagesAcc b ms lch fch)
  | .nil, a, b, h => ⟨rfl, fun _ => by simpa [messagesAcc] using h⟩
  | .cons m rest, a, b, h => by
    simp only [messagesAcc]
    split_ifs
    · exact OutCong.refl _
    · exact messagesAcc_congr lch fch rest _ _ (extAdd_congr h (ExtCong.refl _))

/-- **The messages' sum from `d + a` is `d` plus the sum from `a`.** -/
theorem messagesAcc_shift (lch fch d : ExtGl) : ∀ (ms : BatchMessageList) (a : ExtGl),
    OutCong (messagesAcc (extAdd d a) ms lch fch)
      { ok := (messagesAcc a ms lch fch).ok, lastAcc := extAdd d (messagesAcc a ms lch fch).lastAcc }
  | .nil, a => by simp only [messagesAcc]; exact OutCong.refl _
  | .cons m rest, a => by
    simp only [messagesAcc]
    split_ifs
    · exact ⟨rfl, fun h => by simp at h⟩
    · exact (messagesAcc_congr lch fch rest _ _ (extAdd_assoc _ _ _)).trans
        (messagesAcc_shift lch fch d rest _)

/-! ## The shard loop -/

section Loop

variable (e : Nat) (S : SysKey) (input : ByteList) (lch fch z0 : ExtGl)

theorem verifyShards_congr : ∀ (H : ShardHeaderList) (P : ShardProofList) (pin : OpenedRound)
    (s : Nat) (a b : ExtGl), ExtCong a b →
    OutCong (verifyShardsWithFloor e S H P pin s input lch fch z0 a)
      (verifyShardsWithFloor e S H P pin s input lch fch z0 b)
  | .nil, .nil, _, _, a, b, h => ⟨rfl, fun _ => by simpa [verifyShardsWithFloor] using h⟩
  | .nil, .cons _ _, _, _, _, _, _ => by simp only [verifyShardsWithFloor]; exact OutCong.refl _
  | .cons _ _, .nil, _, _, _, _, _ => by simp only [verifyShardsWithFloor]; exact OutCong.refl _
  | .cons hd hrest, .cons p prest, pin, s, a, b, h => by
    simp only [verifyShardsWithFloor]
    split_ifs
    · exact OutCong.refl _
    · exact verifyShards_congr hrest prest _ _ _ _ (extAdd_congr h (ExtCong.refl _))

/-- **The shard loop from `d + a` is `d` plus the loop from `a`.** -/
theorem verifyShards_shift (d : ExtGl) : ∀ (H : ShardHeaderList) (P : ShardProofList)
    (pin : OpenedRound) (s : Nat) (a : ExtGl),
    OutCong (verifyShardsWithFloor e S H P pin s input lch fch z0 (extAdd d a))
      { ok := (verifyShardsWithFloor e S H P pin s input lch fch z0 a).ok,
        lastAcc := extAdd d (verifyShardsWithFloor e S H P pin s input lch fch z0 a).lastAcc }
  | .nil, .nil, _, _, a => by simp only [verifyShardsWithFloor]; exact OutCong.refl _
  | .nil, .cons _ _, _, _, _ => by
    simp only [verifyShardsWithFloor]; exact ⟨rfl, fun h => by simp at h⟩
  | .cons _ _, .nil, _, _, _ => by
    simp only [verifyShardsWithFloor]; exact ⟨rfl, fun h => by simp at h⟩
  | .cons hd hrest, .cons p prest, pin, s, a => by
    simp only [verifyShardsWithFloor]
    split_ifs
    · exact ⟨rfl, fun h => by simp at h⟩
    · exact (verifyShards_congr e S input lch fch z0 hrest prest _ _ _ _
        (extAdd_assoc _ _ _)).trans (verifyShards_shift d hrest prest _ _ _)

/-- An accepting shard loop runs one proof per header. -/
theorem verifyShards_len : ∀ (H : ShardHeaderList) (P : ShardProofList) (pin : OpenedRound)
    (s : Nat) (a : ExtGl), (verifyShardsWithFloor e S H P pin s input lch fch z0 a).ok = 1 →
    shardProofListLen P = shardHeaderListLen H
  | .nil, .nil, _, _, _, _ => rfl
  | .nil, .cons _ _, _, _, _, h => by simp [verifyShardsWithFloor] at h
  | .cons _ _, .nil, _, _, _, h => by simp [verifyShardsWithFloor] at h
  | .cons hd hrest, .cons p prest, pin, s, a, h => by
    simp only [verifyShardsWithFloor] at h
    split_ifs at h
    simp only [shardProofListLen, shardHeaderListLen]
    rw [verifyShards_len hrest prest _ _ _ h]

end Loop

/-! ## Dropping a prefix -/

theorem shardHeaderListDrop_nil : ∀ n : Nat, shardHeaderListDrop n .nil = .nil
  | 0 => rfl
  | _ + 1 => rfl

theorem shardHeaderListDrop_drop : ∀ (n m : Nat) (H : ShardHeaderList),
    shardHeaderListDrop m (shardHeaderListDrop n H) = shardHeaderListDrop (n + m) H
  | 0, m, H => by simp [shardHeaderListDrop]
  | n + 1, m, .nil => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp [shardHeaderListDrop, shardHeaderListDrop_nil]
  | n + 1, m, .cons _ rest => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [shardHeaderListDrop]
    exact shardHeaderListDrop_drop n m rest

theorem shardHeaderListDrop_len : ∀ H : ShardHeaderList,
    shardHeaderListDrop (shardHeaderListLen H) H = .nil
  | .nil => rfl
  | .cons _ rest => by
    rw [shardHeaderListLen, Nat.add_comm]
    simp only [shardHeaderListDrop]
    exact shardHeaderListDrop_len rest

theorem openedRoundDrop_nil : ∀ n : Nat, openedRoundDrop n .nil = .nil
  | 0 => rfl
  | _ + 1 => rfl

theorem openedRoundDrop_succ : ∀ (n : Nat) (r : OpenedRound),
    openedRoundDrop (n + 1) r = openedRoundDrop n (restPins r)
  | n, .nil => by simp [openedRoundDrop, restPins, openedRoundDrop_nil]
  | n, .cons _ rest => by simp [openedRoundDrop, restPins]

theorem openedRoundDrop_drop : ∀ (n m : Nat) (r : OpenedRound),
    openedRoundDrop m (openedRoundDrop n r) = openedRoundDrop (n + m) r
  | 0, m, r => by simp [openedRoundDrop]
  | n + 1, m, .nil => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp [openedRoundDrop, openedRoundDrop_nil]
  | n + 1, m, .cons _ rest => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [openedRoundDrop]
    exact openedRoundDrop_drop n m rest

/-! ## Concatenating shard proofs -/

/-- The shard proofs of `P` followed by those of `Q`. -/
def proofsApp : ShardProofList → ShardProofList → ShardProofList
  | .nil, Q => Q
  | .cons p P, Q => .cons p (proofsApp P Q)

theorem proofsApp_nil : ∀ P : ShardProofList, proofsApp P .nil = P
  | .nil => rfl
  | .cons p P => by simp [proofsApp, proofsApp_nil P]

theorem proofsApp_assoc : ∀ P Q R : ShardProofList,
    proofsApp (proofsApp P Q) R = proofsApp P (proofsApp Q R)
  | .nil, _, _ => rfl
  | .cons p P, Q, R => by simp [proofsApp, proofsApp_assoc P Q R]

theorem proofsApp_len : ∀ P Q : ShardProofList,
    shardProofListLen (proofsApp P Q) = shardProofListLen P + shardProofListLen Q
  | .nil, Q => by simp [proofsApp, shardProofListLen]
  | .cons p P, Q => by
    simp only [proofsApp, shardProofListLen, proofsApp_len P Q]; omega

/-! ## A range of shards -/

section Range

variable (e : Nat) (S : SysKey) (input : ByteList) (lch fch z0 : ExtGl)

/-- **A range, then the rest, is the whole loop.** If the range loop accepts `n` shards from
`s` on with the proofs `P`, the shard loop on `P` followed by `Q` from the same sum is the shard
loop on `Q` from the range's sum, over the headers and claimed values after the `n` shards,
from shard `s + n` on. -/
theorem verifyShards_range : ∀ (n : Nat) (H : ShardHeaderList) (P : ShardProofList)
    (pin : OpenedRound) (s : Nat) (a : ExtGl) (Q : ShardProofList),
    (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).ok = 1 →
    verifyShardsWithFloor e S H (proofsApp P Q) pin s input lch fch z0 a =
      verifyShardsWithFloor e S (shardHeaderListDrop n H) Q (openedRoundDrop n pin) (s + n)
        input lch fch z0 (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).residual
  | 0, H, .nil, pin, s, a, Q, _ => by
    simp [aggrVerifyRangeWithFloor, proofsApp, shardHeaderListDrop, openedRoundDrop]
  | 0, H, .cons _ _, pin, s, a, Q, h => by simp [aggrVerifyRangeWithFloor] at h
  | n + 1, .nil, P, pin, s, a, Q, h => by simp [aggrVerifyRangeWithFloor] at h
  | n + 1, .cons _ _, .nil, pin, s, a, Q, h => by simp [aggrVerifyRangeWithFloor] at h
  | n + 1, .cons hd hrest, .cons p prest, pin, s, a, Q, h => by
    simp only [aggrVerifyRangeWithFloor] at h ⊢
    simp only [proofsApp, verifyShardsWithFloor]
    split_ifs at h ⊢
    rw [verifyShards_range n hrest prest _ _ _ Q h]
    rw [show s + 1 + n = s + (n + 1) by omega]
    simp only [shardHeaderListDrop, openedRoundDrop_succ]

theorem aggrVerifyRange_congr : ∀ (n : Nat) (H : ShardHeaderList) (P : ShardProofList)
    (pin : OpenedRound) (s : Nat) (a b : ExtGl), ExtCong a b →
    (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).ok =
        (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 b).ok ∧
      ((aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).ok = 1 →
        ExtCong (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).residual
          (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 b).residual)
  | 0, _, .nil, _, _, a, b, h => ⟨rfl, fun _ => by simpa [aggrVerifyRangeWithFloor] using h⟩
  | 0, _, .cons _ _, _, _, _, _, _ => by simp [aggrVerifyRangeWithFloor]
  | _ + 1, .nil, _, _, _, _, _, _ => by simp [aggrVerifyRangeWithFloor]
  | _ + 1, .cons _ _, .nil, _, _, _, _, _ => by simp [aggrVerifyRangeWithFloor]
  | n + 1, .cons hd hrest, .cons p prest, pin, s, a, b, h => by
    simp only [aggrVerifyRangeWithFloor]
    split_ifs
    · simp
    · exact aggrVerifyRange_congr n hrest prest _ _ _ _ (extAdd_congr h (ExtCong.refl _))

/-- **The range loop from `d + a` is `d` plus the loop from `a`.** -/
theorem aggrVerifyRange_shift (d : ExtGl) : ∀ (n : Nat) (H : ShardHeaderList)
    (P : ShardProofList) (pin : OpenedRound) (s : Nat) (a : ExtGl),
    (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 (extAdd d a)).ok =
        (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).ok ∧
      ((aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).ok = 1 →
        ExtCong (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 (extAdd d a)).residual
          (extAdd d (aggrVerifyRangeWithFloor e S H P pin s n input lch fch z0 a).residual))
  | 0, _, .nil, _, _, a => ⟨rfl, fun _ => by simpa [aggrVerifyRangeWithFloor] using ExtCong.refl _⟩
  | 0, _, .cons _ _, _, _, _ => by simp [aggrVerifyRangeWithFloor]
  | _ + 1, .nil, _, _, _, _ => by simp [aggrVerifyRangeWithFloor]
  | _ + 1, .cons _ _, .nil, _, _, _ => by simp [aggrVerifyRangeWithFloor]
  | n + 1, .cons hd hrest, .cons p prest, pin, s, a => by
    simp only [aggrVerifyRangeWithFloor]
    split_ifs
    · simp
    · have c := aggrVerifyRange_congr e S input lch fch z0 n hrest prest (restPins pin) (s + 1)
        _ _ (extAdd_assoc d a (verifyShardWithFloor e S hd s p input lch fch z0
          (nextPins pin)).lastAcc)
      have ih := aggrVerifyRange_shift d n hrest prest (restPins pin) (s + 1)
        (extAdd a (verifyShardWithFloor e S hd s p input lch fch z0 (nextPins pin)).lastAcc)
      exact ⟨c.1.trans ih.1, fun hok => (c.2 ((c.1.trans ih.1).trans hok)).trans (ih.2 hok)⟩

end Range

end Refine.Range
