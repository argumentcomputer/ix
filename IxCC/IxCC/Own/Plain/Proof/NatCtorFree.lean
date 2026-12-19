import IxCC.Own.Plain.Proof.RhsShape
import IxCC.Own.Plain.Proof.Mono
import IxCC.Cfg.Rc.Check

/-! # No `Nat.succ` constructor cell in the big-`Nat` mode

`NatCtorFree K H` (`RhsShape.lean`): every live cell of `H` that is not a natural's leaf cell has a
key other than `Nat.succ`'s. This file proves that `Own.Plain.eval` at `Heap true` keeps it for a
program whose bodies build no constructor cell under a `Nat` key (`Cfg.Rc.codeNoNatCtor`) and whose
`Nat.succ` key is neither an array's or natural cell's (`.arr`) nor `List.cons`'s (`SuccKeyOk`):
two of the conditions the big-`Nat` gate checks (`Cfg.Rc.noNatCtor`).

* Heap layer: a count change, a release and a reset keep every live body (`BodiesKept`); an
  allocation adds one body, which must be `BodyFree`.
* Step layer: one lemma per step of `eval`.
* Code layer: `eval_natCtorFree`, `evalCall_natCtorFree`.

Consequence (`evalRhs_succ_of_free`): from a `NatCtorFree` heap the projection of `Nat.succ`'s field
is the natural's predecessor or stuck; `succField` is never taken. -/

set_option autoImplicit false
namespace IxCC.Own.Plain

open Rc
open IxCC.Sem (Result)

variable {nc : Bool}

/-! ## Heap layer -/

/-- Every live body of `H'` is live in `H` at the same location (counts and modes may differ). -/
def BodiesKept (H H' : Heap nc) : Prop :=
  ∀ ℓ rc m b, H'.cell? ℓ = some (.live rc m b) → ∃ rc₀ m₀, H.cell? ℓ = some (.live rc₀ m₀ b)

theorem BodiesKept.refl (H : Heap nc) : BodiesKept H H := fun _ rc m _ h => ⟨rc, m, h⟩

theorem BodiesKept.trans {H₁ H₂ H₃ : Heap nc} (h₁ : BodiesKept H₁ H₂) (h₂ : BodiesKept H₂ H₃) :
    BodiesKept H₁ H₃ := by
  intro ℓ rc m b h
  obtain ⟨rc₁, m₁, h'⟩ := h₂ ℓ rc m b h
  exact h₁ ℓ rc₁ m₁ b h'

theorem BodiesKept.of_same {H H' : Heap nc} (h : SameBodies H H') : BodiesKept H H' := by
  intro ℓ rc m b hc
  have e := h.2 ℓ
  rw [hc] at e
  cases h0 : H.cell? ℓ with
  | none => simp [h0, body?] at e
  | some c =>
    cases c with
    | dead => simp [h0, body?] at e
    | live rc₀ m₀ b₀ =>
      simp only [h0, Option.bind_some, body?, Option.some.injEq] at e
      subst e
      exact ⟨rc₀, m₀, rfl⟩

theorem setDead_kept {H : Heap nc} {l : Nat} (hl : l < H.size) :
    BodiesKept H (setCell H l .dead) := by
  intro ℓ rc m b hc
  rw [setCell_cell H l .dead hl ℓ] at hc
  split at hc
  · simp at hc
  · exact ⟨rc, m, hc⟩

theorem setLive_kept {H : Heap nc} {l rc rc' : Nat} {m m' : OMode} {b : Body}
    (hc : H.cell? l = some (.live rc m b)) : BodiesKept H (setCell H l (.live rc' m' b)) :=
  .of_same (sameBodies_set hc)

theorem changeCount_kept {f : Nat → Option Nat} {H H' : Heap nc} {v : RVal}
    (h : changeCount f H v = some H') : BodiesKept H H' :=
  .of_same (changeCount_sameBodies h)

theorem releaseOne_kept {H H' : Heap nc} {v : RVal} {ps ps' : List RVal}
    (h : Rc.releaseOne H v ps = some (H', ps')) : BodiesKept H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.releaseOne, hc] at h
    | some cell =>
      cases cell with
      | dead => simp [Rc.releaseOne, hc] at h
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .refl _
        | dyn =>
          cases rc with
          | zero => simp [Rc.releaseOne, hc] at h
          | succ rc =>
            cases rc with
            | zero =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact setDead_kept (Proof.cell?_some hc)
            | succ rc' =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact setLive_kept hc

theorem dropAll_kept (H : Heap nc) (pending : List RVal) {H' : Heap nc}
    (hd : Rc.dropAll H pending = some H') : BodiesKept H H' := by
  match pending with
  | [] =>
    simp only [Rc.dropAll, Option.some.injEq] at hd
    subst hd; exact .refl _
  | v :: ps =>
    rw [Rc.dropAll] at hd
    cases hstep : Rc.releaseOne H v ps with
    | none => rw [hstep] at hd; cases hd
    | some p =>
      obtain ⟨H₁, ps₁⟩ := p
      rw [hstep] at hd
      have hdec := releaseOne_decreases hstep
      exact (releaseOne_kept hstep).trans (dropAll_kept H₁ ps₁ hd)
termination_by (mass H, pending.length)
decreasing_by exact hdec

theorem incList_kept : ∀ {H H' : Heap nc} {vs : List RVal}, incList H vs = some H' → BodiesKept H H'
  | _, _, [], h => by
    simp only [incList, Option.some.injEq] at h
    subst h; exact .refl _
  | H, _, u :: us, h => by
    simp only [incList] at h
    cases hi : Rc.inc H u 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact (changeCount_kept hi).trans (incList_kept h)

/-! ## `NatCtorFree` under allocation -/

/-- The `Nat.succ` key is neither the key of an array or natural cell (`.arr`) nor `List.cons`'s:
the side condition of the big-`Nat` gate (`Cfg.Rc.noNatCtor_succKey`). -/
def SuccKeyOk (K : Lam.Known) : Prop :=
  ∀ k, K.natSucc = some k → k ≠ .arr ∧ K.listCons ≠ some k

/-- A body a `NatCtorFree` heap may hold in a live cell: a natural's leaf cell, or a key other than
`Nat.succ`'s. -/
def BodyFree (K : Lam.Known) (b : Body) : Prop :=
  natCell? .dyn b = none → K.natSucc ≠ some b.ctor.key

theorem bodyFree_of_arr {K : Lam.Known} (hk : SuccKeyOk K) {b : Body} (hb : b.ctor.key = .arr) :
    BodyFree K b :=
  fun _ e => (hk _ e).1 hb

theorem bodyFree_of_cons {K : Lam.Known} (hk : SuccKeyOk K) {b : Body}
    (hb : K.listCons = some b.ctor.key) : BodyFree K b :=
  fun _ e => (hk _ e).2 hb

theorem bodyFree_of_natKey {K : Lam.Known} {b : Body} (hb : Cfg.Rc.natKey K b.ctor.key = false) :
    BodyFree K b :=
  fun _ e => by simp [Cfg.Rc.natKey, e] at hb

theorem NatCtorFree.body {K : Lam.Known} {H : Heap true} (h : NatCtorFree K H) {ℓ rc : Nat}
    {m : OMode} {b : Body} (hc : H.cell? ℓ = some (.live rc m b)) : BodyFree K b :=
  fun hn => h ℓ rc m b hc hn

theorem NatCtorFree.of_kept {K : Lam.Known} {H H' : Heap true} (h : NatCtorFree K H)
    (hk : BodiesKept H H') : NatCtorFree K H' := by
  intro ℓ rc m b hc hn
  obtain ⟨rc₀, m₀, h₀⟩ := hk ℓ rc m b hc
  exact h ℓ rc₀ m₀ b h₀ hn

theorem NatCtorFree.alloc {K : Lam.Known} {H : Heap true} (h : NatCtorFree K H) {b : Body}
    (hb : BodyFree K b) (pol : AllocPol) : NatCtorFree K (H.alloc pol b).2 := by
  intro ℓ rc m b' hc hn
  simp only [Heap.alloc, Heap.cell?] at hc
  rcases Nat.lt_trichotomy ℓ H.cells.size with hl | rfl | hl
  · rw [Array.getElem?_push_lt hl] at hc
    refine h ℓ rc m b' ?_ hn
    simp only [Heap.cell?]
    rw [Array.getElem?_eq_getElem hl]
    exact hc
  · rw [Array.getElem?_push_size] at hc
    simp only [Option.some.injEq, Cell.live.injEq] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact hb hn
  · have hn' : (H.cells.push (.live 1 pol.mode b)).size ≤ ℓ := by
      rw [Array.size_push]; omega
    rw [Array.getElem?_eq_none hn'] at hc
    cases hc

theorem NatCtorFree.reuseCell {K : Lam.Known} {H H' : Heap true} (h : NatCtorFree K H) {l : Nat}
    {b : Body} {r : RVal} (hb : BodyFree K b) (hr : Rc.reuseCell H l b = some (r, H')) :
    NatCtorFree K H' := by
  unfold Rc.reuseCell at hr
  split at hr
  · next hc =>
    have e : H' = (Heap.alloc .rc (setCell H l .dead) b).2 := by
      simp only [Option.some.injEq] at hr; rw [hr]
    rw [e]
    exact (h.of_kept (setDead_kept (Proof.cell?_some hc))).alloc hb .rc
  · cases hr

/-- The empty heap (`run`'s entry) holds no cell. -/
theorem natCtorFree_empty (K : Lam.Known) : NatCtorFree K ({} : Heap true) := by
  intro ℓ rc m b hc _
  simp [Heap.cell?] at hc

theorem NatCtorFree.placeNat {K : Lam.Known} {H : Heap true} (h : NatCtorFree K H)
    (hk : SuccKeyOk K) (n : Nat) : NatCtorFree K (placeNat H n).2 := by
  unfold IxCC.Own.Plain.placeNat
  split
  · exact h
  · exact h.alloc (bodyFree_of_arr hk rfl) .rc

/-! ## Step layer -/

section steps
variable {K : Lam.Known} {H H' : Heap true}

private theorem ofOption_ok {α : Type} {o : Option α} {a : α} (h : Result.ofOption o = .ok a) :
    o = some a := by
  cases o <;> simp_all [Result.ofOption]

private theorem ofOption_map_ok {o : Option (Heap true)} {a v : RVal}
    (h : Result.ofOption (o.map (a, ·)) = .ok (v, H')) : o = some H' := by
  cases o <;> simp_all [Result.ofOption]

private theorem snd_of_eq {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) : b = p.2 := by
  rw [h]

private theorem map_pair_ok {r : Result RVal} {v : RVal} (h : r.map (·, H) = .ok (v, H')) :
    H' = H := by
  cases r <;> simp [Result.map, Result.bind] at h
  exact h.2.symm

theorem evalAction_free {ρ : Own.Env} {a : Action} (h : NatCtorFree K H)
    (he : evalAction ρ H a = .ok H') : NatCtorFree K H' := by
  cases a with
  | inc x n =>
    simp only [evalAction] at he
    split at he
    · exact h.of_kept (changeCount_kept (ofOption_ok he))
    · cases he
  | dec x =>
    simp only [evalAction] at he
    split at he
    · exact h.of_kept (dropAll_kept _ _ (ofOption_ok he))
    · cases he

theorem evalDropVal_free {sv : RVal} (h : NatCtorFree K H) (he : evalDropVal H sv = .ok H') :
    NatCtorFree K H' :=
  h.of_kept (dropAll_kept _ _ (ofOption_ok he))

theorem evalClone_free {l : Nat} {b : Body} {v : RVal} (h : NatCtorFree K H) (hb : BodyFree K b)
    (he : evalClone H l b = .ok (v, H')) : NatCtorFree K H' := by
  rw [evalClone_eq] at he
  cases hi : incList H b.fields with
  | none => simp [hi] at he
  | some H₁ =>
    simp only [hi] at he
    cases hd : Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
    | none => simp [hd, Result.ofOption] at he
    | some H₃ =>
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ((h.of_kept (incList_kept hi)).alloc hb .rc).of_kept (dropAll_kept _ _ hd)

theorem evalEnsureUnique_free {ρ : Own.Env} {src : Fir.Var} {v : RVal} (h : NatCtorFree K H)
    (he : evalEnsureUnique ρ H src = .ok (v, H')) : NatCtorFree K H' := by
  unfold evalEnsureUnique at he
  split at he
  · cases he
  · split at he
    · simp only [Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact h
    · next hc => exact evalClone_free h (h.body hc) he
    · cases he
  · simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact h

theorem evalResetMask_free {ρ : Own.Env} {x : Fir.Var} {ctor : Fir.CtorInfo} {mask : Nat}
    {uniq : Bool} {sv : RVal} (h : NatCtorFree K H) (hk : Cfg.Rc.natKey K ctor.key = false)
    (he : evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) : NatCtorFree K H' := by
  unfold evalResetMask at he
  split at he
  · cases he
  split at he
  · cases he
  · split at he
    · split at he
      · next hr =>
        exact (h.reuseCell (b := resetShell ctor) (bodyFree_of_natKey hk) hr).of_kept
          (dropAll_kept _ _ (ofOption_map_ok he))
      · cases he
    · split at he
      · cases he
      · dsimp only at he
        split at he
        · next hi =>
          exact (h.of_kept (incList_kept hi)).of_kept (dropAll_kept _ _ (ofOption_map_ok he))
        · cases he
    · cases he
  · split at he
    · cases he
    · simp only [Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact h

theorem evalReuseVal_free {ρ : Own.Env} {sv : RVal} {ctor : Fir.CtorInfo} {args : List Fir.Arg}
    {uniq : Bool} {v : RVal} (h : NatCtorFree K H) (hk : Cfg.Rc.natKey K ctor.key = false)
    (he : evalReuseVal ρ H sv ctor args uniq = .ok (v, H')) : NatCtorFree K H' := by
  unfold evalReuseVal at he
  split at he
  · cases he
  · split at he
    · split at he
      · exact h.reuseCell (bodyFree_of_natKey hk) (ofOption_ok he)
      · split at he
        · cases he
        · simp only [Result.ok.injEq] at he
          rw [snd_of_eq he]
          exact h.alloc (bodyFree_of_natKey hk) .rc
      · cases he
    · cases he

theorem evalPrim_free {T : Own.Tables} {p : Lam.Prim} {vs : List RVal} {v : RVal}
    (h : NatCtorFree K H) (hk : SuccKeyOk K) (he : evalPrim T H p vs = .ok (v, H')) :
    NatCtorFree K H' := by
  unfold evalPrim at he
  split at he
  · split at he
    · split at he
      · simp only [Result.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨_, rfl⟩ := he
        exact h
      · simp only [Result.ok.injEq] at he
        rw [snd_of_eq he]
        exact h.placeNat hk _
    · split at he
      · rw [map_pair_ok he]
        exact h
      · cases he
    · cases he
  · cases he

theorem placeVal_free (h : NatCtorFree K H) (hk : SuccKeyOk K) (op : Src.ArrOp) (u : RVal) :
    NatCtorFree K (placeVal op u H).2 := by
  unfold placeVal
  split
  · exact h.placeNat hk _
  · exact h

theorem arrBody_free (hk : SuccKeyOk K) (us : List RVal) : BodyFree K (arrBody us) :=
  bodyFree_of_arr hk rfl

theorem placeInPlace_free {us : List RVal} {l : Nat} {removed : List RVal} {v : RVal}
    (h : NatCtorFree K H) (hk : SuccKeyOk K) (he : placeInPlace H us l removed = .ok (v, H')) :
    NatCtorFree K H' := by
  unfold placeInPlace at he
  split at he
  · next hr =>
    exact (h.reuseCell (arrBody_free hk us) hr).of_kept (dropAll_kept _ _ (ofOption_map_ok he))
  · cases he

theorem placeCopy_free {op : Src.ArrOp} {vs us : List RVal} {v : RVal}
    (h : NatCtorFree K H) (hk : SuccKeyOk K) (he : placeCopy H op vs us = .ok (v, H')) :
    NatCtorFree K H' := by
  unfold placeCopy at he
  split at he
  · next hi =>
    exact ((h.of_kept (incList_kept hi)).alloc (arrBody_free hk us) .rc).of_kept
      (dropAll_kept _ _ (ofOption_map_ok he))
  · cases he

theorem placeArr_free {op : Src.ArrOp} {vs us : List RVal} {v : RVal}
    (h : NatCtorFree K H) (hk : SuccKeyOk K) (he : placeArr H op vs us = .ok (v, H')) :
    NatCtorFree K H' := by
  unfold placeArr at he
  split at he
  · exact h.of_kept (dropAll_kept _ _ (ofOption_map_ok he))
  · split at he
    · exact placeInPlace_free h hk he
    · exact placeCopy_free h hk he

theorem allocListStep_free {consC : Fir.CtorInfo} (hk : SuccKeyOk K)
    (hc : K.listCons = some consC.key) :
    ∀ {H H' : Heap true} {acc r : RVal} {xs : List RVal}, NatCtorFree K H →
      allocListStep consC H acc xs = some (r, H') → NatCtorFree K H'
  | _, _, _, _, [], h, he => by
    simp only [allocListStep, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact h
  | H, _, _, _, x :: xs, h, he => by
    simp only [allocListStep] at he
    cases hi : Rc.inc H x 1 with
    | none => simp [hi] at he
    | some H₁ =>
      simp only [hi] at he
      exact allocListStep_free hk hc
        ((h.of_kept (changeCount_kept hi)).alloc (bodyFree_of_cons hk hc) .rc) he

theorem listCtors_consKey {ctors : List Lam.CtorInfo} {nilC consC : Fir.CtorInfo}
    (h : Fir.listCtors ctors K = some (nilC, consC)) : K.listCons = some consC.key := by
  unfold Fir.listCtors at h
  split at h
  · next consK _ hc =>
    split at h
    · split at h
      · next h₂ =>
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Fir.CtorInfo.ofKey, Option.map_eq_some_iff] at h₂
          obtain ⟨_, _, rfl⟩ := h₂
          exact hc
        · cases h
      · cases h
    · cases h
  · cases h

theorem evalArr_free {op : Src.ArrOp} {vs : List RVal} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : RVal} (h : NatCtorFree K H) (hk : SuccKeyOk K)
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → K.listCons = some consC.key)
    (he : evalArr H op vs lc = .ok (v, H')) : NatCtorFree K H' := by
  unfold evalArr at he
  split at he
  · cases hd : Rc.dropAll H (consumedVals (arrSig op).args vs) with
    | none => simp [hd, Result.ofOption] at he
    | some H₁ =>
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq] at he
      rw [snd_of_eq he]
      exact placeVal_free (h.of_kept (dropAll_kept _ _ hd)) hk op _
  · split at he
    · exact placeArr_free h hk he
    · cases he
  · split at he
    · split at he
      · next hal =>
        exact (allocListStep_free hk (hlc _ _ rfl) h hal).of_kept
          (dropAll_kept _ _ (ofOption_map_ok he))
      · cases he
    · cases he
  · cases he
  · cases he
  · cases he
  · cases he

end steps

/-! ## Right-hand sides -/

section rhs
variable {T : Own.Tables} {ρ : Own.Env} {H H' : Heap true}

/-- `evalRhs_proj_succ`, proved by unfolding only. -/
private theorem evalRhs_proj_succ_eq {y : Fir.Var} {c : Key.CtorKey}
    (hs : T.known.natSucc = some c) :
    evalRhs T ρ H (.proj y c 0) =
      match ρ.get? y with
      | some v =>
        match v.natIn H with
        | some (_ + 1) => evalPrim T H .natPred [v]
        | some 0 => .stuck
        | none => succField T ρ H y c
      | none => .stuck := by
  have e : (T.known.natSucc == some c && (0 : Nat) == 0) = true := by
    rw [hs]; exact Bool.and_eq_true _ _ |>.mpr ⟨beq_self_eq_true _, rfl⟩
  rw [evalRhs]; simp only [e, ↓reduceIte]
  rfl

/-- `Own.evalRhs`'s projection reads the heap only. -/
theorem ownProj_heap {pol : AllocPol} {x : Fir.Var} {c : Key.CtorKey} {i : Nat} {v : RVal}
    (he : Own.evalRhs pol T ρ H (.proj x c i) = .ok (v, H')) : H' = H := by
  simp only [Own.evalRhs] at he
  split at he
  · split at he
    · split at he
      · exact map_pair_ok he
      · cases he
    · cases he
  · cases he

/-- `Own.evalRhs`'s projection is a value or stuck. -/
theorem ownProj_outcome (pol : AllocPol) (x : Fir.Var) (c : Key.CtorKey) (i : Nat) :
    Own.evalRhs pol T ρ H (.proj x c i) = .stuck ∨
      ∃ p, Own.evalRhs pol T ρ H (.proj x c i) = .ok p := by
  cases hx : ρ.get? x with
  | none => left; simp [Own.evalRhs, hx]
  | some v =>
    cases ha : v.asCtor T.known H with
    | none => left; simp [Own.evalRhs, hx, ha]
    | some p =>
      obtain ⟨c', fs⟩ := p
      by_cases hc : c' = c
      · cases hf : fs[i]? <;>
          simp [Own.evalRhs, hx, ha, hc, hf, Result.ofOption, Result.map, Result.bind]
      · left; simp [Own.evalRhs, hx, ha, hc]

theorem succField_free {y : Fir.Var} {c : Key.CtorKey} {v : RVal} (h : NatCtorFree T.known H)
    (he : succField T ρ H y c = .ok (v, H')) : NatCtorFree T.known H' := by
  unfold succField at he
  split at he
  · next f H₁ hp =>
    split at he
    · next H₂ hi =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      rw [ownProj_heap hp] at hi
      exact h.of_kept (changeCount_kept hi)
    · cases he
  · cases he
  · cases he
  · cases he
  · cases he

/-- `succField` is a value or stuck. -/
theorem succField_outcome (y : Fir.Var) (c : Key.CtorKey) :
    succField T ρ H y c = .stuck ∨ ∃ p, succField T ρ H y c = .ok p := by
  unfold succField
  rcases ownProj_outcome (T := T) (ρ := ρ) (H := H) .rc y c 0 with hp | ⟨p, hp⟩
  · rw [hp]; exact .inl rfl
  · rw [hp]
    simp only
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

/-- **A right-hand side keeps `NatCtorFree`** when it builds no constructor cell under a `Nat`
key (`hr`) and `Nat.succ`'s key is neither `.arr` nor `List.cons`'s (`hk`). -/
theorem evalRhs_free {r : Fir.Rhs} {v : RVal} (h : NatCtorFree T.known H)
    (hk : SuccKeyOk T.known)
    (hr : ∀ c args, r = .ctor c args → Cfg.Rc.natKey T.known c.key = false)
    (he : evalRhs T ρ H r = .ok (v, H')) : NatCtorFree T.known H' := by
  cases r with
  | arg a =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at he
    simp only [Own.evalRhs] at he
    split at he
    · simp only [Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact h
    · cases he
  | ctor c args =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at he
    simp only [Own.evalRhs] at he
    split at he
    · split at he
      · split at he
        · simp only [Result.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨_, rfl⟩ := he
          exact h
        · simp only [Result.ok.injEq] at he
          rw [snd_of_eq he]
          exact h.alloc (bodyFree_of_natKey (hr c args rfl)) .rc
      · cases he
    · cases he
  | call f args =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at he
    simp [Own.evalRhs] at he
  | prim op args =>
    cases hpa : op.isArr with
    | true =>
      obtain ⟨a, rfl⟩ := Lam.Prim.isArr_eq_true hpa
      rw [evalRhs_arr] at he
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Result.ofOption, Result.bind] at he
      | some vs =>
        simp only [ha, Result.ofOption, Result.bind_ok] at he
        exact evalArr_free h hk (fun _ _ e => listCtors_consKey e) he
    | false =>
      rw [evalRhs_prim_true T ρ H hpa] at he
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Result.ofOption, Result.bind] at he
      | some vs =>
        simp only [ha, Result.ofOption, Result.bind_ok] at he
        exact evalPrim_free h hk he
  | proj x c i =>
    by_cases hs : (T.known.natSucc == some c && i == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hs, rfl⟩ := hs
      rw [evalRhs_proj_succ_eq hs] at he
      split at he
      · split at he
        · exact evalPrim_free h hk he
        · cases he
        · exact succField_free h he
      · cases he
    · rw [evalRhs_proj_of_not_succ T ρ H (.inr (by simpa using hs))] at he
      rw [ownProj_heap he]
      exact h

/-- **The field of a `Nat.succ` from a `NatCtorFree` heap** is the natural's predecessor
(`natPred`), or stuck: the third branch of `evalRhs`'s projection, `succField`, is never
taken. -/
theorem evalRhs_succ_of_free {y : Fir.Var} {c : Key.CtorKey} (h : NatCtorFree T.known H)
    (hs : T.known.natSucc = some c) :
    evalRhs T ρ H (.proj y c 0) =
      match ρ.get? y with
      | some v =>
        match v.natIn H with
        | some (_ + 1) => evalPrim T H .natPred [v]
        | _ => .stuck
      | none => .stuck := by
  rw [evalRhs_proj_succ_eq hs]
  cases hy : ρ.get? y with
  | none => rfl
  | some v =>
    simp only
    cases hn : v.natIn H with
    | none =>
      simp only
      rcases succField_outcome (T := T) (ρ := ρ) (H := H) y c with hst | ⟨p, hp⟩
      · exact hst
      · exact absurd hp (succField_not_ok h hs hy hn p)
    | some n => cases n <;> rfl

end rhs

/-! ## Code layer -/

section code
open IxCC.Sem (later)

/-- A program whose `Nat.succ` key is neither `.arr` nor `List.cons`'s and whose bodies build no
constructor cell under a `Nat` key: what the big-`Nat` gate checks (`ProgFree.of_noNatCtor`,
`Cfg/Rc/Proof/NatCtorFree.lean`). -/
def ProgFree (P : Program) : Prop :=
  SuccKeyOk P.source.known ∧
    ∀ f b, P.bodies.get? f = some b → Cfg.Rc.codeNoNatCtor P.source.known b = true

/-- Every join point body on the stack builds no constructor cell under a `Nat` key. -/
def StackFree (K : Lam.Known) (J : List JEntry) : Prop :=
  ∀ e ∈ J, Cfg.Rc.codeNoNatCtor K e.body = true

/-- A successful outcome ends in a `NatCtorFree` heap. -/
def FreeResult (K : Lam.Known) (r : Result (RVal × Heap true)) : Prop :=
  ∀ v H', r = .ok (v, H') → NatCtorFree K H'

theorem free_bind {α : Type} {K : Lam.Known} {r : Result α} {f : α → Result (RVal × Heap true)}
    (h : ∀ a, r = .ok a → FreeResult K (f a)) : FreeResult K (r.bind f) := by
  cases r with
  | ok a => exact h a rfl
  | timeout | trap | resource _ | stuck => intro v H' he; cases he

theorem free_ofOption {α : Type} {K : Lam.Known} {o : Option α}
    {f : α → Result (RVal × Heap true)} (h : ∀ a, o = some a → FreeResult K (f a)) :
    FreeResult K ((Result.ofOption o).bind f) := by
  cases ho : o with
  | none => intro v H' he; cases he
  | some a => exact h a ho

theorem free_later {K : Lam.Known} {k : Nat} {f : Nat → Result (RVal × Heap true)}
    (h : ∀ j, j < k → FreeResult K (f j)) : FreeResult K (later k f) := by
  cases k with
  | zero => intro v H' he; cases he
  | succ k => exact h k (by omega)

theorem codeNoNatCtor_bind {K : Lam.Known} {x : Fir.Var} {r : Fir.Rhs} {c : Code}
    (h : Cfg.Rc.codeNoNatCtor K (.bind x r c) = true) :
    (∀ c' args, r = .ctor c' args → Cfg.Rc.natKey K c'.key = false) ∧
      Cfg.Rc.codeNoNatCtor K c = true := by
  cases r with
  | ctor c' args =>
    simp only [Cfg.Rc.codeNoNatCtor, Bool.and_eq_true] at h
    refine ⟨fun c'' args' e => ?_, h.2⟩
    cases e
    simpa using h.1
  | _ => simp only [Cfg.Rc.codeNoNatCtor] at h; exact ⟨fun _ _ e => (by cases e), h⟩

theorem lookupJ_mem {j : Fir.JoinId} :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      lookupJ j J = some (e, rest) → e ∈ J ∧ ∀ x ∈ rest, x ∈ J
  | [], _, _, h => by simp [lookupJ] at h
  | e' :: J, e, rest, h => by
    simp only [lookupJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, h2⟩ := lookupJ_mem h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

/-- `NatCtorFree` is kept by every run of `eval` at clock `k` from a gated body. -/
def FreeAtClock (P : Program) (k : Nat) : Prop :=
  ∀ (H : Heap true) (ρ : Own.Env) (J : List JEntry) (c : Code) (slots : Src.NatMap Own.RVal),
    NatCtorFree P.source.known H → Cfg.Rc.codeNoNatCtor P.source.known c = true →
    StackFree P.source.known J → FreeResult P.source.known (eval P k ρ J H c slots)

variable {P : Program} {k : Nat}

theorem call_free_of_smaller (hP : ProgFree P) (smaller : ∀ j, j < k → FreeAtClock P j)
    (f : Fir.FunId) (vs : List RVal) (H : Heap true) (h : NatCtorFree P.source.known H) :
    FreeResult P.source.known (evalCall P k f vs H) := by
  rw [evalCall_eq]
  apply free_ofOption
  intro fd _
  apply free_ofOption
  intro body hb
  unfold callFun
  split
  · apply free_later
    intro j hj
    exact smaller j hj H _ [] body .leaf h (hP.2 f body hb) (by intro e he; cases he)
  · intro v H' he; cases he

mutual
theorem eval_free (hP : ProgFree P) (smaller : ∀ j, j < k → FreeAtClock P j)
    (H : Heap true) (ρ : Own.Env) (J : List JEntry) (c : Code) (slots : Src.NatMap Own.RVal)
    (h : NatCtorFree P.source.known H) (hc : Cfg.Rc.codeNoNatCtor P.source.known c = true)
    (hJ : StackFree P.source.known J) :
    FreeResult P.source.known (eval P k ρ J H c slots) := by
  match c, hc with
  | .act a c', hc =>
    simp only [Cfg.Rc.codeNoNatCtor] at hc
    rw [eval_act]
    apply free_bind
    intro H' hop
    exact eval_free hP smaller H' ρ J c' slots (evalAction_free h hop) hc hJ
  | .bind x r c', hc =>
    obtain ⟨hr, hc'⟩ := codeNoNatCtor_bind hc
    have rhsCase : (∀ f args, r ≠ .call f args) →
        FreeResult P.source.known (eval P k ρ J H (.bind x r c') slots) := fun hn => by
      rw [eval_bindRhs P k ρ J H x r c' hn]
      apply free_bind
      intro pair hp
      obtain ⟨v, H'⟩ := pair
      exact eval_free hP smaller H' (ρ.insert x v) J c' slots (evalRhs_free h hP.1 hr hp) hc' hJ
    cases r with
    | call f args =>
      rw [eval_bindCall]
      apply free_ofOption
      intro vs _
      apply free_bind
      intro pair hp
      obtain ⟨v, H'⟩ := pair
      exact eval_free hP smaller H' (ρ.insert x v) J c' slots
        (call_free_of_smaller hP smaller f vs H h v H' hp) hc' hJ
    | _ => exact rhsCase (fun _ _ e => by cases e)
  | .reset s x ctor fields uniq c', hc =>
    simp only [Cfg.Rc.codeNoNatCtor, Bool.and_eq_true] at hc
    have hk : Cfg.Rc.natKey P.source.known ctor.key = false := by simpa using hc.1
    rw [eval_reset]
    apply free_bind
    intro pair hp
    obtain ⟨sv, H'⟩ := pair
    exact eval_free hP smaller H' ρ J c' (slots.insert s sv) (evalResetMask_free h hk hp) hc.2 hJ
  | .reuse x s ctor args uniq c', hc =>
    simp only [Cfg.Rc.codeNoNatCtor, Bool.and_eq_true] at hc
    have hk : Cfg.Rc.natKey P.source.known ctor.key = false := by simpa using hc.1
    rw [eval_reuse]
    apply free_ofOption
    intro sv _
    apply free_bind
    intro pair hp
    obtain ⟨v, H'⟩ := pair
    exact eval_free hP smaller H' (ρ.insert x v) J c' (slots.erase s)
      (evalReuseVal_free h hk hp) hc.2 hJ
  | .dropSlot s c', hc =>
    simp only [Cfg.Rc.codeNoNatCtor] at hc
    rw [eval_dropSlot]
    apply free_ofOption
    intro sv _
    apply free_bind
    intro H' hp
    exact eval_free hP smaller H' ρ J c' (slots.erase s) (evalDropVal_free h hp) hc hJ
  | .ensureUnique dst src c', hc =>
    simp only [Cfg.Rc.codeNoNatCtor] at hc
    rw [eval_ensureUnique]
    apply free_bind
    intro pair hp
    obtain ⟨v, H'⟩ := pair
    exact eval_free hP smaller H' (ρ.insert dst v) J c' slots (evalEnsureUnique_free h hp) hc hJ
  | .jp j ps captured rec body c', hc =>
    simp only [Cfg.Rc.codeNoNatCtor, Bool.and_eq_true] at hc
    rw [eval_jp]
    apply eval_free hP smaller H ρ _ c' slots h hc.2
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc.1
    · exact hJ e he
  | .jmp j args, _ =>
    rw [eval_jmp]
    apply free_ofOption
    intro pair lookup
    obtain ⟨e, rest⟩ := pair
    obtain ⟨hmem, hrest⟩ := lookupJ_mem lookup
    have hbody := hJ e hmem
    have hafter : StackFree P.source.known (e.after rest) := by
      unfold JEntry.after
      split
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hbody
        · exact hJ e' (hrest e' he')
      · intro e' he'
        exact hJ e' (hrest e' he')
    apply free_ofOption
    intro vs _
    unfold jumpTo
    split
    · split
      · apply free_later
        intro j hj
        exact smaller j hj H _ _ e.body .leaf h hbody hafter
      · next uncharged =>
        have := jump_measure lookup (by simpa using uncharged)
        exact eval_free hP smaller H _ (e.after rest) e.body .leaf h hbody hafter
    · intro v H' he; cases he
  | .case x alts d, hc =>
    simp only [Cfg.Rc.codeNoNatCtor, Bool.and_eq_true] at hc
    rw [eval_case]
    apply free_ofOption
    intro v _
    cases hv : v.asCtor P.source.known H with
    | none => intro v H' he; cases he
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      exact evalAlts_free hP smaller H ρ J key alts d slots h hc.1 hc.2 hJ
  | .ret a, _ =>
    rw [eval_ret]
    apply free_ofOption
    intro v _
    intro w H' he
    cases he
    exact h
  | .tcall f args, _ =>
    rw [eval_tcall]
    apply free_ofOption
    intro vs _
    exact call_free_of_smaller hP smaller f vs H h
  | .trap, _ =>
    rw [eval_trap]
    intro v H' he
    cases he
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts_free (hP : ProgFree P) (smaller : ∀ j, j < k → FreeAtClock P j)
    (H : Heap true) (ρ : Own.Env) (J : List JEntry) (key : Key.CtorKey)
    (alts : List Alt) (d : Option Code) (slots : Src.NatMap Own.RVal)
    (h : NatCtorFree P.source.known H) (ha : Cfg.Rc.altsNoNatCtor P.source.known alts = true)
    (hd : Cfg.Rc.optNoNatCtor P.source.known d = true) (hJ : StackFree P.source.known J) :
    FreeResult P.source.known (evalAlts P k ρ J H key alts d slots) := by
  match alts, d, ha, hd with
  | [], some c, _, hd =>
    rw [evalAlts_nil]
    simp only [Cfg.Rc.optNoNatCtor] at hd
    exact eval_free hP smaller H ρ J c slots h hd hJ
  | [], none, _, _ =>
    rw [evalAlts_nil]
    intro v H' he
    cases he
  | .mk key' body :: rest, d, ha, hd =>
    simp only [Cfg.Rc.altsNoNatCtor, Bool.and_eq_true] at ha
    rw [evalAlts_cons]
    split
    · exact eval_free hP smaller H ρ J body slots h ha.1 hJ
    · exact evalAlts_free hP smaller H ρ J key rest d slots h ha.2 hd hJ
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)
end

theorem free_at_clock (hP : ProgFree P) : ∀ k, FreeAtClock P k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih => exact eval_free hP ih

/-- **`eval` keeps `NatCtorFree`** for a gated program (`ProgFree`), from a body and a join stack
that build no constructor cell under a `Nat` key. -/
theorem eval_natCtorFree (hP : ProgFree P) {ρ : Own.Env} {J : List JEntry} {H H' : Heap true}
    {c : Code} {slots : Src.NatMap Own.RVal} {v : RVal} (h : NatCtorFree P.source.known H)
    (hc : Cfg.Rc.codeNoNatCtor P.source.known c = true) (hJ : StackFree P.source.known J)
    (he : eval P k ρ J H c slots = .ok (v, H')) : NatCtorFree P.source.known H' :=
  free_at_clock hP k H ρ J c slots h hc hJ v H' he

/-- **A call keeps `NatCtorFree`** in a gated program (`ProgFree`). -/
theorem evalCall_natCtorFree (hP : ProgFree P) {f : Fir.FunId} {vs : List RVal}
    {H H' : Heap true} {v : RVal} (h : NatCtorFree P.source.known H)
    (he : evalCall P k f vs H = .ok (v, H')) : NatCtorFree P.source.known H' :=
  call_free_of_smaller hP (fun j _ => free_at_clock hP j) f vs H h v H' he

end code

end IxCC.Own.Plain
