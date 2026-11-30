import IxCC.Fir.Proof.Mono
import IxCC.Fir.Lower
import IxCC.Anf.Proof.Mono
import IxCC.Sem.Forall2
import IxCC.Lam.WordSem

/-! # Anf and Fir values related

The value relation of `Fir.convert_correct` (`ValRel`):
literals to literals, □ to `erased`, and an Anf constructor to the Fir
constructor of its table row (`CtorInfo.ofKey`) with related fields. There
is no closure case: the lowering declines closures (`fir.closures`), so the
first-order fragment never builds one. A related constructor has the
table's field count, which is what lets Fir select a `case` alternative by
key alone where Anf also compares the arity.

Below: list facts, `asCtor` (constructor reading, with `Nat` literals
peeling into the pinned keys), primitives, and the pinned keys' field
counts that `Lower.pinsOk` and `Lower.boolPinsOk` check. -/

set_option autoImplicit false

namespace IxCC.Fir.Proof

open IxCC.Sem (Result Forall2)

/-- `omega` after unfolding Fir's name types (`Var`, `JoinId` and `FunId`
are `Nat`, which `omega` does not see through). -/
macro "fir_omega" : tactic =>
  `(tactic| ((try dsimp only [IxCC.Fir.Var, IxCC.Fir.JoinId, IxCC.Fir.FunId] at *) <;> omega))


/-- Anf and Fir values related. -/
inductive VR (A : Anf.Program) : Anf.Val → Val → Prop
  | lit (l : Lam.Lit) : VR A (.lit l) (.lit l)
  | box : VR A .box .erased
  | con {c : Key.CtorKey} {info : CtorInfo} {vs : List Anf.Val} {ws : List Val} :
      CtorInfo.ofKey A.ctors c = some info → Forall2 (VR A) vs ws → ws.length = info.arity →
      VR A (.con c vs) (.ctor info ws)

/-- Lists of related values. -/
abbrev VRs (A : Anf.Program) : List Anf.Val → List Val → Prop := Forall2 (VR A)

variable {A : Anf.Program}

/-! ## Constructor info from the table -/

theorem ofKey_key {t : List Lam.CtorInfo} {c : Key.CtorKey} {info : CtorInfo}
    (h : CtorInfo.ofKey t c = some info) : info.key = c := by
  simp only [CtorInfo.ofKey, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-! ## Reading a value as a constructor -/

/-- Related values read as the same constructor with related fields, or
neither does. -/
theorem asCtor_rel {K : Lam.Known} {v : Anf.Val} {w : Val} (h : VR A v w) :
    (∀ c vs, v.asCtor K = some (c, vs) → ∃ ws, w.asCtor K = some (c, ws) ∧ VRs A vs ws) ∧
      (v.asCtor K = none → w.asCtor K = none) := by
  cases h with
  | lit l =>
    rcases l with (_ | n) | s
    · refine ⟨fun c vs hc => ?_, fun hc => ?_⟩
      · simp only [Anf.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
        obtain ⟨c', hc', rfl, rfl⟩ := hc
        exact ⟨[], by simp [Val.asCtor, hc'], .nil⟩
      · simp only [Anf.Val.asCtor, Option.map_eq_none_iff] at hc
        simp [Val.asCtor, hc]
    · refine ⟨fun c vs hc => ?_, fun hc => ?_⟩
      · simp only [Anf.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
        obtain ⟨c', hc', rfl, rfl⟩ := hc
        exact ⟨[.lit (.nat n)], by simp [Val.asCtor, hc'], .cons (.lit _) .nil⟩
      · simp only [Anf.Val.asCtor, Option.map_eq_none_iff] at hc
        simp [Val.asCtor, hc]
    · exact ⟨fun c vs hc => by simp [Anf.Val.asCtor] at hc, fun _ => rfl⟩
  | box => exact ⟨fun c vs hc => by simp [Anf.Val.asCtor] at hc, fun _ => rfl⟩
  | con hk hvs _ =>
    refine ⟨fun c vs hc => ?_, fun hc => by simp [Anf.Val.asCtor] at hc⟩
    simp only [Anf.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, by simp [Val.asCtor, ofKey_key hk], hvs⟩

/-- The table arity of a pinned key, where listed. -/
theorem pinOk_some {n : Nat} {must : Bool} {c : Key.CtorKey} {info : CtorInfo}
    (h : Lower.pinOk A n must (some c) = true) (hi : CtorInfo.ofKey A.ctors c = some info) :
    info.arity = n := by
  simp only [Lower.pinOk, hi, beq_iff_eq] at h
  exact h

theorem pinOk_listed {n : Nat} {c : Key.CtorKey} (h : Lower.pinOk A n true (some c) = true) :
    ∃ info, CtorInfo.ofKey A.ctors c = some info ∧ info.arity = n := by
  simp only [Lower.pinOk] at h
  split at h
  · next info hi => exact ⟨info, hi, by simpa using h⟩
  · simp at h

theorem pinsOk_parts (h : Lower.pinsOk A = true) :
    Lower.pinOk A 0 false A.known.natZero = true ∧ Lower.pinOk A 1 false A.known.natSucc = true ∧
      Lower.pinOk A 0 false A.known.boolFalse = true ∧ Lower.pinOk A 0 false A.known.boolTrue = true := by
  simp only [Lower.pinsOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A related value read as a listed constructor has the table's field
count (the `Nat` pins, where listed, have 0 and 1 fields). -/
theorem asCtor_arity (hp : Lower.pinsOk A = true) {v : Anf.Val} {w : Val} (h : VR A v w)
    {c : Key.CtorKey} {vs : List Anf.Val} (hc : v.asCtor A.known = some (c, vs)) {info : CtorInfo}
    (hi : CtorInfo.ofKey A.ctors c = some info) : vs.length = info.arity := by
  obtain ⟨hz, hs, _, _⟩ := pinsOk_parts hp
  cases h with
  | lit l =>
    rcases l with (_ | n) | s
    · simp only [Anf.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨c', hc', rfl, rfl⟩ := hc
      rw [hc'] at hz
      exact (pinOk_some hz hi).symm
    · simp only [Anf.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨c', hc', rfl, rfl⟩ := hc
      rw [hc'] at hs
      exact (pinOk_some hs hi).symm
    · simp [Anf.Val.asCtor] at hc
  | box => simp [Anf.Val.asCtor] at hc
  | con hk hvs hl =>
    simp only [Anf.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [hk] at hi
    cases hi
    rw [hvs.length, hl]

/-! ## No `Nat.succ` constructor: the invariant of the peel

`Fir.lower` binds the predecessor a `Nat.succ` arm peels to by `natPred` of the scrutinee
(`Lower.fieldRhs`), which agrees with the projection on a literal only. It declines `con` at the
key, and every other way a lowered program makes a value keeps a constructor at the key away: a
primitive returns a literal or a field-less `Bool`, a projection returns a field. So the simulation
carries `NoSucc` of every `Fir` value beside `VR` (`VRS`), and forgets it at its boundary. -/

/-- A `Fir` value has no constructor at the `Nat.succ` key with a field, at any depth. -/
inductive NoSucc (K : Lam.Known) : Val → Prop
  | lit (l : Lam.Lit) : NoSucc K (.lit l)
  | erased : NoSucc K .erased
  | ctor {c : CtorInfo} {ws : List Val} :
      (K.natSucc = some c.key → ws = []) → (∀ w, w ∈ ws → NoSucc K w) → NoSucc K (.ctor c ws)

/-- The relation `Fir.lower`'s simulation runs on: `VR`, and the `Fir` value has no `Nat.succ`
constructor. -/
structure VRS (A : Anf.Program) (v : Anf.Val) (w : Val) : Prop where
  vr : VR A v w
  ns : NoSucc A.known w

/-- Lists of `VRS`-related values. -/
abbrev VRSs (A : Anf.Program) : List Anf.Val → List Val → Prop := Forall2 (VRS A)

theorem VRSs.vrs {vs : List Anf.Val} {ws : List Val} (h : VRSs A vs ws) : VRs A vs ws := by
  induction h with
  | nil => exact .nil
  | cons hvw _ ih => exact .cons hvw.vr ih

theorem VRSs.ns {vs : List Anf.Val} {ws : List Val} (h : VRSs A vs ws) :
    ∀ w, w ∈ ws → NoSucc A.known w := by
  induction h with
  | nil => intro w hw; cases hw
  | cons hvw _ ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hvw.ns
    · exact ih w hw

theorem VRSs.mk {vs : List Anf.Val} {ws : List Val} (h : VRs A vs ws)
    (hns : ∀ w, w ∈ ws → NoSucc A.known w) : VRSs A vs ws := by
  induction h with
  | nil => exact .nil
  | cons hvw _ ih =>
    exact .cons ⟨hvw, hns _ List.mem_cons_self⟩ (ih fun w hw => hns w (List.mem_cons_of_mem _ hw))

/-- The fields a value without `Nat.succ` constructors reads as have none either. -/
theorem NoSucc.asCtor {K : Lam.Known} {w : Val} (h : NoSucc K w) {c : Key.CtorKey} {ws : List Val}
    (hc : w.asCtor K = some (c, ws)) : ∀ x, x ∈ ws → NoSucc K x := by
  cases h with
  | lit l =>
    rcases l with (_ | n) | s
    · simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨_, _, _, rfl⟩ := hc
      intro x hx
      cases hx
    · simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨_, _, _, rfl⟩ := hc
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact .lit _
    · simp [Val.asCtor] at hc
  | erased => simp [Val.asCtor] at hc
  | ctor _ hws =>
    simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact hws

/-- **The peel's fact**: a value without `Nat.succ` constructors that reads as `Nat.succ` with one
field is a literal `n + 1`, and the field is `n`. -/
theorem NoSucc.succ_lit {K : Lam.Known} {w : Val} (h : NoSucc K w) {c : Key.CtorKey} {x : Val}
    (hk : K.natSucc = some c) (hc : w.asCtor K = some (c, [x])) :
    ∃ n, w = .lit (.nat (n + 1)) ∧ x = .lit (.nat n) := by
  cases h with
  | lit l =>
    rcases l with (_ | n) | s
    · simp [Val.asCtor] at hc
    · simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨_, _, _, hx⟩ := hc
      simp only [List.cons.injEq, and_true] at hx
      exact ⟨n, rfl, hx.symm⟩
    · simp [Val.asCtor] at hc
  | erased => simp [Val.asCtor] at hc
  | @ctor info ws hns _ =>
    simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨hkey, rfl⟩ := hc
    have := hns (by rw [hkey]; exact hk)
    cases this

/-! ## Primitives -/

theorem natArgs_rel {vs : List Anf.Val} {ws : List Val} (h : VRs A vs ws) :
    Anf.natArgs vs = Fir.natArgs ws := by
  induction h with
  | nil => rfl
  | cons hvw _ ih =>
    cases hvw with
    | lit l =>
      rcases l with n | s
      · simp [Anf.natArgs, Fir.natArgs, ih]
      · rfl
    | box => rfl
    | con => rfl

/-- Only the comparison primitives return a Boolean. -/
theorem sem_bool {p : Lam.Prim} {ns : List Nat} {b : Bool} (h : p.sem ns = some (.bool b)) :
    Lower.boolPrim p = true := by
  cases p
  case word w o => exact absurd h (Lam.wordSem_ne_bool w o ns b)
  all_goals ((try rfl) <;> (unfold Lam.Prim.sem at h; split at h <;>
    simp_all [Src.PrimOp.eval2, Lam.Prim.sem.srcOp]))

/-- A scalar primitive on related arguments: a related value, or Anf is stuck (the lowering
declines array primitives, `exp_prim_arr`, so `op.isArr = false`). -/
theorem primResult_rel {F : Program} (hk : F.known = A.known) (hc : F.ctors = A.ctors)
    {op : Lam.Prim} (hb : Lower.boolPrim op = true → Lower.boolPinsOk A = true)
    (hna : op.isArr = false) {vs : List Anf.Val} {ws : List Val} (h : VRs A vs ws) :
    (∀ v, Anf.primResult A.known op vs = .ok v → ∃ w, Fir.primResult F op ws = .ok w ∧ VR A v w) ∧
      (Anf.primResult A.known op vs = .stuck ∨ ∃ v, Anf.primResult A.known op vs = .ok v) := by
  constructor
  · intro v hv
    unfold Anf.primResult at hv
    rw [Anf.arrResult_of_not_arr hna] at hv
    unfold Fir.primResult
    rw [← natArgs_rel h]
    split at hv
    · next ns hns =>
      simp only [hns]
      split at hv
      · next n hn => simp only [hn]; cases hv; exact ⟨_, rfl, .lit _⟩
      · next b hb' =>
        simp only [hb']
        have hbp := hb (sem_bool hb')
        simp only [Lower.boolPinsOk, Bool.and_eq_true] at hbp
        split at hv
        · next c hcb =>
          cases hv
          obtain ⟨info, hi, ha⟩ : ∃ info, CtorInfo.ofKey A.ctors c = some info ∧ info.arity = 0 := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcb; rw [hcb] at hbp; exact pinOk_listed hbp.1
            · simp only [↓reduceIte] at hcb; rw [hcb] at hbp; exact pinOk_listed hbp.2
          refine ⟨.ctor info [], ?_, .con hi .nil (by simp [ha])⟩
          simp [boolVal, hk, hcb, Program.ctorInfo?, hc, hi, Result.ofOption]
        · cases hv
      · cases hv
    · cases hv
  · unfold Anf.primResult
    rw [Anf.arrResult_of_not_arr hna]
    split
    · split
      · exact .inr ⟨_, rfl⟩
      · split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl

/-- A scalar primitive returns a literal or a field-less `Bool`: no `Nat.succ` constructor. -/
theorem primResult_noSucc {F : Program} {op : Lam.Prim} (hna : op.isArr = false) {ws : List Val}
    {w : Val} (h : Fir.primResult F op ws = .ok w) : NoSucc F.known w := by
  unfold Fir.primResult at h
  rw [Fir.arrResult_of_not_arr hna] at h
  split at h
  · split at h
    · cases h; exact .lit _
    · unfold boolVal at h
      split at h
      · next c _ =>
        cases hi : F.ctorInfo? c with
        | none => simp [hi, Result.ofOption] at h
        | some info =>
          simp only [hi, Option.map_some, Result.ofOption, Result.ok.injEq] at h
          subst h
          exact .ctor (fun _ => rfl) (fun _ hx => by cases hx)
      · simp [Result.ofOption] at h
    · cases h
  · cases h

/-- **The pins keep `Nat.succ` off the scrutinee of its arm**: where the lowering's pins hold, the
`Nat.succ` key, if the table lists it, has one field. -/
theorem natSucc_arity (hp : Lower.pinsOk A = true) {s : Key.CtorKey} (hs : A.known.natSucc = some s)
    {info : CtorInfo} (hi : CtorInfo.ofKey A.ctors s = some info) : info.arity = 1 := by
  have h := (pinsOk_parts hp).2.1
  rw [hs] at h
  exact pinOk_some h hi

end IxCC.Fir.Proof
