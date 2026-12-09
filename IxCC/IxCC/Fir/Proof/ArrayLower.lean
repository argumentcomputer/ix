import IxCC.Fir.Proof.Lang
import IxCC.Fir.Proof.FirstOrder
import IxCC.Sem.ValModel

/-! # Array-Admitting Anf → Fir Lowering Soundness (`IxCC.Fir.Proof.ArrayLower`)

Proves end-to-end simulation, behavioral refinement, first-order completeness, and array-free
agreement for `Fir.lowerArr` (which lifts `Error.arrays` and lowers `Lam.Prim.arr` directly into
`Fir.Rhs.prim (.arr op) args` for the certified RC array route):

* `ArrVR`: extends the value relation with array values (`.con .arr vs` ↔ `.ctor (arrInfo ws.length) ws`),
  keeping `Fir.Proof.VR` completely unchanged for existing immortal/readback proofs.
* `arrVR_modelRel`: `Sem.ModelRel Anf.model Fir.model (ArrVR A)`, giving every array primitive
  from `Src.ArrOp.parametric` (including out-of-bounds traps on `get` and `set`).
* `Fir.convertArr_correct`, `Fir.convertArr_correct_traced`: exact forward simulation at the same
  clock and timeout simulation at `Fir.tickBound A * (k + 1)`.
* `Fir.Proof.lowerArr_refines`, `Fir.Proof.lowerArr_refines_traced`: full `Sem.Refines A F` on
  every root and every `Nat` input list.
* `Fir.Proof.lowerArr_firstOrder`, `Fir.Proof.lowerArr_ne_closures`, `Fir.Proof.lowerArr_ne_arrays`:
  `Fir.lowerArr` declines no first-order program for closures and declines no program for arrays.
* `Fir.Proof.lowerArr_eq_lower_of_ok` & `Fir.Proof.lowerArr_eq_lower_of_arrFree`: `Fir.lowerArr`
  coincides identically with `Fir.lower` on every array-free program without a reserved `.arr`
  constructor-table row. -/

set_option autoImplicit false

namespace IxCC.Fir.Proof

open IxCC.Sem (Result later ClockMono Sim TSim Obs Lang Forall2 ModelRel)
open IxCC.Fir.Lower

/-! ## Section 1: Array-Aware Value Relation (`ArrVR`) & `ModelRel` -/

/-- Anf and Fir values related across the array-admitting lowering: literals, □, table-bound
non-array constructors, and arrays under the reserved key `Key.CtorKey.arr`. -/
inductive ArrVR (A : Anf.Program) : Anf.Val → Val → Prop
  | lit (l : Lam.Lit) : ArrVR A (.lit l) (.lit l)
  | box : ArrVR A .box .erased
  | con {c : Key.CtorKey} {info : CtorInfo} {vs : List Anf.Val} {ws : List Val} :
      c ≠ .arr → CtorInfo.ofKey A.ctors c = some info → Forall2 (ArrVR A) vs ws →
      ws.length = info.arity → ArrVR A (.con c vs) (.ctor info ws)
  | arr {vs : List Anf.Val} {ws : List Val} :
      Forall2 (ArrVR A) vs ws →
      ArrVR A (.con .arr vs) (.ctor (arrInfo ws.length) ws)

/-- Lists of `ArrVR`-related values. -/
abbrev ArrVRs (A : Anf.Program) : List Anf.Val → List Val → Prop := Forall2 (ArrVR A)

variable {A : Anf.Program}

theorem noArrCtor_ofKey_none (hno : A.ctors.any (·.key == .arr) = false) :
    CtorInfo.ofKey A.ctors .arr = none := by
  unfold CtorInfo.ofKey
  cases hf : A.ctors.find? (·.key == .arr) with
  | none => rfl
  | some row =>
    exfalso
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq := List.find?_some (p := fun r : Lam.CtorInfo => r.key == .arr) hf
    have hany : A.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨row, hmem, hbeq⟩
    rw [hany] at hno
    cases hno

theorem ofKey_ne_arr (hno : A.ctors.any (·.key == .arr) = false)
    {c : Key.CtorKey} {info : CtorInfo} (hi : CtorInfo.ofKey A.ctors c = some info) :
    c ≠ .arr := by
  intro hc
  subst hc
  rw [noArrCtor_ofKey_none hno] at hi
  cases hi

theorem arrVR_asCtor_rel {K : Lam.Known} {v : Anf.Val} {w : Val} (h : ArrVR A v w) :
    (∀ c vs, v.asCtor K = some (c, vs) → ∃ ws, w.asCtor K = some (c, ws) ∧ ArrVRs A vs ws) ∧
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
  | con _ hk hvs _ =>
    refine ⟨fun c vs hc => ?_, fun hc => by simp [Anf.Val.asCtor] at hc⟩
    simp only [Anf.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, by simp [Val.asCtor, ofKey_key hk], hvs⟩
  | arr hvs =>
    refine ⟨fun c vs hc => ?_, fun hc => by simp [Anf.Val.asCtor] at hc⟩
    simp only [Anf.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, by simp [Val.asCtor, arrInfo], hvs⟩

theorem arrVR_asCtor_arity (hp : Lower.pinsOk A = true)
    (hno : A.ctors.any (·.key == .arr) = false)
    {v : Anf.Val} {w : Val} (h : ArrVR A v w)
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
  | con _ hk hvs hl =>
    simp only [Anf.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [hk] at hi
    cases hi
    rw [hvs.length, hl]
  | arr _ =>
    simp only [Anf.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [noArrCtor_ofKey_none hno] at hi
    cases hi

theorem arrVR_natArgs_rel {vs : List Anf.Val} {ws : List Val} (h : ArrVRs A vs ws) :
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
    | arr => rfl

private theorem arrVR_ofList {nilK consK : Key.CtorKey} {nilC consC : CtorInfo}
    (hneN : nilK ≠ .arr) (hneC : consK ≠ .arr)
    (hN : CtorInfo.ofKey A.ctors nilK = some nilC) (haN : nilC.arity = 0)
    (hC : CtorInfo.ofKey A.ctors consK = some consC) (haC : consC.arity = 2) :
    ∀ {xs : List Anf.Val} {ys : List Val}, Forall2 (ArrVR A) xs ys →
      ArrVR A (Anf.Val.ofList nilK consK xs) (Val.ofList nilC consC ys)
  | [], [], .nil => .con hneN hN .nil (by simp [haN])
  | _ :: _, _ :: _, .cons h hs =>
    .con hneC hC (.cons h (.cons (arrVR_ofList hneN hneC hN haN hC haC hs) .nil)) (by simp [haC])

private theorem arrVR_asList {nilK consK : Key.CtorKey} {nilC consC : CtorInfo}
    (hneN : nilK ≠ .arr) (hneC : consK ≠ .arr)
    (hN : CtorInfo.ofKey A.ctors nilK = some nilC)
    (hC : CtorInfo.ofKey A.ctors consK = some consC) :
    ∀ {v : Anf.Val} {w : Val} {xs : List Anf.Val}, ArrVR A v w →
      Anf.Val.asList nilK consK v = some xs →
      ∃ ys, Val.asList nilC consC w = some ys ∧ Forall2 (ArrVR A) xs ys
  | .con k [], w, xs, h, hv => by
    simp only [Anf.Val.asList] at hv
    split at hv
    · next heq =>
      subst heq; cases hv
      cases h with
      | con _ hk hws _ =>
        cases hws
        rw [hN] at hk; cases hk
        exact ⟨[], by simp [Val.asList], .nil⟩
      | arr _ => exact absurd rfl hneN
    · cases hv
  | .con k [hd, tl], w, xs, h, hv => by
    simp only [Anf.Val.asList] at hv
    split at hv
    · next heq =>
      subst heq
      obtain ⟨xs', hxs', rfl⟩ := Option.map_eq_some_iff.mp hv
      cases h with
      | con _ hk hws _ =>
        cases hws with
        | cons hhd htl =>
          cases htl with
          | cons htl' hnil =>
            cases hnil
            rw [hC] at hk; cases hk
            obtain ⟨ys', hys', hrel'⟩ := arrVR_asList hneN hneC hN hC htl' hxs'
            exact ⟨_ :: ys', by simp [Val.asList, hys'], .cons hhd hrel'⟩
      | arr _ => exact absurd rfl hneC
    · cases hv
  | .con _ [_], _, _, _, hv => by simp [Anf.Val.asList] at hv
  | .con _ (_ :: _ :: _ :: _), _, _, _, hv => by simp [Anf.Val.asList] at hv
  | .lit _, _, _, _, hv => by simp [Anf.Val.asList] at hv
  | .box, _, _, _, hv => by simp [Anf.Val.asList] at hv
  | .clos .., _, _, _, hv => by simp [Anf.Val.asList] at hv

/-- **`ArrVR A` relates `Anf.modelOf A.known` to `Fir.modelOf (listCtors A.ctors A.known)`**,
giving all 12 array primitives (including boxed `ofList` and `toList`) by `Src.ArrOp.parametric`. -/
theorem arrVR_modelRel (hp : Lower.listPinsOk A = true) :
    ModelRel (Anf.modelOf A.known) (Fir.modelOf (Fir.listCtors A.ctors A.known)) (ArrVR A) where
  nat n := .lit (.nat n)
  asNat {v w n} h hv := by
    cases h with
    | lit l => cases l <;> simp_all [Anf.modelOf, Fir.modelOf, Anf.Val.asNat, Val.asNat]
    | box => simp [Anf.modelOf, Anf.Val.asNat] at hv
    | con => simp [Anf.modelOf, Anf.Val.asNat] at hv
    | arr => simp [Anf.modelOf, Anf.Val.asNat] at hv
  arr h := .arr h
  asArr {v w xs} h hv := by
    cases h with
    | arr hvs =>
      simp only [Anf.modelOf, Anf.Val.asArr, Option.some.injEq] at hv
      subst hv
      exact ⟨_, by simp [Fir.modelOf, Val.asArr, arrInfo], hvs⟩
    | con hne _ _ _ =>
      cases ‹Key.CtorKey› with
      | arr => exact absurd rfl hne
      | src _ | clo _ _ => simp [Anf.modelOf, Anf.Val.asArr] at hv
    | lit _ => simp [Anf.modelOf, Anf.Val.asArr] at hv
    | box => simp [Anf.modelOf, Anf.Val.asArr] at hv
  list h := by
    simp only [Anf.modelOf, Fir.modelOf, Fir.listCtors]
    cases hn : A.known.listNil with
    | none => exact .box
    | some nilK =>
      cases hc : A.known.listCons with
      | none => exact .box
      | some consK =>
        simp only [Lower.listPinsOk, hn, hc, Bool.and_eq_true, bne_iff_ne] at hp
        obtain ⟨⟨⟨hneN, hneC⟩, hpN⟩, hpC⟩ := hp
        obtain ⟨nilC, hN, haN⟩ := pinOk_listed hpN
        obtain ⟨consC, hC, haC⟩ := pinOk_listed hpC
        have hcond : (nilK != Key.CtorKey.arr && consK != Key.CtorKey.arr) = true := by
          simp [hneN, hneC]
        simp only [hcond, ↓reduceIte, hN, hC, haN, haC, beq_self_eq_true, Bool.and_self]
        exact arrVR_ofList hneN hneC hN haN hC haC h
  asList {v w xs} h hv := by
    simp only [Anf.modelOf, Fir.modelOf, Fir.listCtors] at hv ⊢
    cases hn : A.known.listNil with
    | none => simp [hn] at hv
    | some nilK =>
      cases hc : A.known.listCons with
      | none => simp [hn, hc] at hv
      | some consK =>
        simp only [hn, hc] at hv
        simp only [Lower.listPinsOk, hn, hc, Bool.and_eq_true, bne_iff_ne] at hp
        obtain ⟨⟨⟨hneN, hneC⟩, hpN⟩, hpC⟩ := hp
        obtain ⟨nilC, hN, haN⟩ := pinOk_listed hpN
        obtain ⟨consC, hC, haC⟩ := pinOk_listed hpC
        have hcond : (nilK != Key.CtorKey.arr && consK != Key.CtorKey.arr) = true := by
          simp [hneN, hneC]
        simp only [hcond, ↓reduceIte, hN, hC, haN, haC, beq_self_eq_true, Bool.and_self]
        exact arrVR_asList hneN hneC hN hC h hv

/-- **Every primitive (scalar OR array) on `ArrVR`-related arguments**: a value gives a related
value, a trap gives a trap, and Anf never times out or fails for a resource. -/
theorem arrPrimResult_rel {F : Program} (hk : F.known = A.known) (hc : F.ctors = A.ctors)
    (hp : Lower.pinsOk A = true)
    (hno : A.ctors.any (·.key == .arr) = false)
    {op : Lam.Prim} (hb : Lower.boolPrim op = true → Lower.boolPinsOk A = true)
    {vs : List Anf.Val} {ws : List Val} (h : ArrVRs A vs ws) :
    (∀ v, Anf.primResult A.known op vs = .ok v → ∃ w, Fir.primResult F op ws = .ok w ∧ ArrVR A v w) ∧
    (Anf.primResult A.known op vs = .trap → Fir.primResult F op ws = .trap) ∧
    (Anf.primResult A.known op vs = .stuck ∨ Anf.primResult A.known op vs = .trap ∨
      ∃ v, Anf.primResult A.known op vs = .ok v) := by
  cases op with
  | arr aop =>
    rw [Anf.primResult_arr, Fir.primResult_arr, hk, hc]
    have href := Src.ArrOp.parametric _ _ _ _ _ (arrVR_modelRel (pinsOk_listPinsOk hp)) aop vs ws h
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [hv] at href
      cases hf : aop.eval (Fir.modelOf (Fir.listCtors A.ctors A.known)) ws with
      | ok w =>
        rw [hf] at href
        cases href with
        | ok hvw => exact ⟨w, rfl, hvw⟩
      | resource r => exact absurd hf (Src.ArrOp.eval_ne_resource _ aop ws r)
      | timeout | trap | stuck => rw [hf] at href; cases href
    · intro ht
      rw [ht] at href
      cases hf : aop.eval (Fir.modelOf (Fir.listCtors A.ctors A.known)) ws with
      | trap => rfl
      | resource r => exact absurd hf (Src.ArrOp.eval_ne_resource _ aop ws r)
      | ok _ | timeout | stuck => rw [hf] at href; cases href
    · rcases Src.ArrOp.eval_cases (Anf.modelOf A.known) aop vs with ⟨v, hv⟩ | ht | hs
      · exact .inr (.inr ⟨v, hv⟩)
      · exact .inr (.inl ht)
      · exact .inl hs
  | _ =>
    have hna : ∀ (p : Lam.Prim), p.isArr = false →
        (Lower.boolPrim p = true → Lower.boolPinsOk A = true) →
        (∀ v, Anf.primResult A.known p vs = .ok v → ∃ w, Fir.primResult F p ws = .ok w ∧ ArrVR A v w) ∧
        (Anf.primResult A.known p vs = .trap → Fir.primResult F p ws = .trap) ∧
        (Anf.primResult A.known p vs = .stuck ∨ Anf.primResult A.known p vs = .trap ∨
          ∃ v, Anf.primResult A.known p vs = .ok v) := by
      intro p hna hbp0
      have hsc : Anf.primResult A.known p vs = .stuck ∨ ∃ v, Anf.primResult A.known p vs = .ok v := by
        unfold Anf.primResult
        rw [Anf.arrResult_of_not_arr hna]
        split
        · split
          · exact .inr ⟨_, rfl⟩
          · split
            · exact .inr ⟨_, rfl⟩
            · exact .inl rfl
          · exact .inl rfl
        · exact .inl rfl
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        unfold Anf.primResult at hv
        rw [Anf.arrResult_of_not_arr hna] at hv
        unfold Fir.primResult
        rw [← arrVR_natArgs_rel h]
        split at hv
        · next ns hns =>
          simp only [hns]
          split at hv
          · next n hn => simp only [hn]; cases hv; exact ⟨_, rfl, .lit _⟩
          · next b hb' =>
            simp only [hb']
            have hbp := hbp0 (sem_bool hb')
            simp only [Lower.boolPinsOk, Bool.and_eq_true] at hbp
            split at hv
            · next c hcb =>
              cases hv
              obtain ⟨info, hi, ha⟩ : ∃ info, CtorInfo.ofKey A.ctors c = some info ∧ info.arity = 0 := by
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte] at hcb; rw [hcb] at hbp; exact pinOk_listed hbp.1
                · simp only [↓reduceIte] at hcb; rw [hcb] at hbp; exact pinOk_listed hbp.2
              refine ⟨.ctor info [], ?_, .con (ofKey_ne_arr hno hi) hi .nil (by simp [ha])⟩
              simp [boolVal, hk, hcb, Program.ctorInfo?, hc, hi, Result.ofOption]
            · cases hv
          · cases hv
        · cases hv
      · intro ht
        rcases hsc with hs | ⟨_, ho⟩
        · rw [hs] at ht; cases ht
        · rw [ho] at ht; cases ht
      · rcases hsc with hs | ho
        · exact .inl hs
        · exact .inr (.inr ho)
    exact hna _ rfl hb

mutual

/-- `ArrVR`-related values observe the same. -/
theorem arrVR_obs : ∀ {v : Anf.Val} {w : Val}, ArrVR A v w → Anf.obsV v = obsV w
  | _, _, .lit (.nat n) => rfl
  | _, _, .lit (.str s) => rfl
  | _, _, .box => rfl
  | .con c vs, .ctor info ws, .con _ hi hvs _ => by
    have hk := ofKey_key hi
    cases c with
    | src cid => simp only [Anf.obsV, obsV, hk, arrVRs_obs hvs]
    | clo f n => simp only [Anf.obsV, obsV, hk]
    | arr => simp only [Anf.obsV, obsV, hk, arrVRs_obs hvs]
  | .con .arr _, .ctor _ _, .arr hvs => by
    simp only [Anf.obsV, obsV, arrInfo, arrVRs_obs hvs]

theorem arrVRs_obs : ∀ {vs : List Anf.Val} {ws : List Val}, ArrVRs A vs ws → Anf.obsList vs = obsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [Anf.obsList, obsList, arrVR_obs hvw, arrVRs_obs hvs]
    cases obsV _ <;> cases obsList _ <;> rfl

end

/-! ## Section 2: Inversion Lemmas for `Lower.expArr` / `Fir.lowerArr` -/

section ExpArrInv

variable {g : Anf.GlobalId} {ρ : List Var} {J : List JoinId} {st : St} {code : Code} {st' : St}

theorem expArr_call {c : Ixon.V3.LetMode} {h0 : Anf.GlobalId} {as : List Anf.Atom} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.call h0 as) e) = .ok (code, st')) :
    ∃ args, atoms g ρ as = .ok args ∧ h0 < A.size ∧
      ((tailCall g h0 args.length e = true ∧ code = .tcall h0 args ∧ st' = st) ∨
        (tailCall g h0 args.length e = false ∧
          ∃ k, expArr A g (st.vars :: ρ) J (st.bindFresh c).2 e = .ok (k, st') ∧
          code = .bind st.vars (.call h0 args) k)) := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  cases ha : atoms g ρ as with
  | error => simp [ha] at h
  | ok args =>
    simp only [ha] at h
    refine ⟨args, rfl, ?_⟩
    by_cases hs : h0 < A.size
    · simp only [hs, ↓reduceIte] at h
      refine ⟨hs, ?_⟩
      by_cases hr : tailCall g h0 args.length e = true
      · simp only [hr, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        exact .inl ⟨hr, h.1.symm, h.2.symm⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
        right
        refine ⟨by simpa using hr, ?_⟩
        split at h
        · simp at h
        · rename_i p hk
          simp only [Except.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
          exact ⟨p.1, by simpa [expArr] using hk, by simp⟩
    · simp [hs, throw, throwThe, MonadExceptOf.throw] at h

theorem expArr_glob {c : Ixon.V3.LetMode} {h0 : Anf.GlobalId} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.glob h0) e) = .ok (code, st')) :
    h0 < A.size ∧ ∃ hd, A.global? h0 = some hd ∧ hd.ps = [] ∧
      ((returnsTop e = true ∧ code = .tcall h0 [] ∧ st' = st) ∨
        (returnsTop e = false ∧ ∃ k, expArr A g (st.vars :: ρ) J (st.bindFresh c).2 e = .ok (k, st') ∧
          code = .bind st.vars (.call h0 []) k)) := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  by_cases hs : h0 < A.size
  · simp only [hs, ↓reduceIte] at h
    refine ⟨hs, ?_⟩
    cases hg : A.global? h0 with
    | none => simp [hg, throw, throwThe, MonadExceptOf.throw] at h
    | some hd =>
      simp only [hg] at h
      by_cases hp : hd.ps.isEmpty = true
      · simp only [hp, ↓reduceIte] at h
        refine ⟨hd, rfl, List.isEmpty_iff.1 hp, ?_⟩
        by_cases hr : returnsTop e = true
        · simp only [hr, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          exact .inl ⟨hr, h.1.symm, h.2.symm⟩
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          right
          refine ⟨by simpa using hr, ?_⟩
          split at h
          · simp at h
          · rename_i p hk
            simp only [Except.ok.injEq] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
            exact ⟨p.1, by simpa [expArr] using hk, by simp⟩
      · simp [hp, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at h

theorem expArr_atom {c : Ixon.V3.LetMode} {a : Anf.Atom} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.atom a) e) = .ok (code, st')) :
    ∃ arg k, atom g ρ a = .ok arg ∧ expArr A g (st.vars :: ρ) J (st.bindFresh c).2 e = .ok (k, st') ∧
      code = .bind st.vars (.arg arg) k := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  cases ha : atom g ρ a with
  | error => simp [ha] at h
  | ok arg =>
    simp only [ha] at h
    split at h
    · simp at h
    · rename_i p hk
      simp only [Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      exact ⟨arg, p.1, rfl, by simpa [expArr] using hk, by simp⟩

theorem expArr_con {c : Ixon.V3.LetMode} {key : Key.CtorKey} {as : List Anf.Atom} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.con key as) e) = .ok (code, st')) :
    ∃ args info k, atoms g ρ as = .ok args ∧ CtorInfo.ofKey A.ctors key = some info ∧
      as.length = info.arity ∧ expArr A g (st.vars :: ρ) J (st.bindFresh c).2 e = .ok (k, st') ∧
      code = .bind st.vars (.ctor info args) k := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  cases ha : atoms g ρ as with
  | error => simp [ha] at h
  | ok args =>
    simp only [ha] at h
    cases hi : CtorInfo.ofKey A.ctors key with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
    | some info =>
      simp only [hi] at h
      by_cases hl : as.length = info.arity
      · simp only [hl, ↓reduceIte] at h
        split at h
        · simp at h
        · rename_i p hk
          simp only [Except.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
          exact ⟨args, info, p.1, rfl, rfl, hl, by simpa [expArr] using hk, by simp⟩
      · simp [hl, throw, throwThe, MonadExceptOf.throw] at h

theorem expArr_proj {c : Ixon.V3.LetMode} {key : Key.CtorKey} {i : Nat} {a : Anf.Atom} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.proj key i a) e) = .ok (code, st')) :
    ∃ y pre st₁ k, atomVar g ρ st a = .ok (y, pre, st₁) ∧
      expArr A g (st₁.vars :: ρ) J (st₁.bindFresh c).2 e = .ok (k, st') ∧
      code = pre (.bind st₁.vars (.proj y key i) k) := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  cases ha : atomVar g ρ st a with
  | error => simp [ha] at h
  | ok p =>
    obtain ⟨y, pre, st₁⟩ := p
    simp only [ha] at h
    split at h
    · simp at h
    · rename_i q hk
      simp only [Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      exact ⟨y, pre, st₁, q.1, rfl, by simpa [expArr] using hk, by simp⟩

theorem expArr_prim {c : Ixon.V3.LetMode} {p : Lam.Prim} {as : List Anf.Atom} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.prim p as) e) = .ok (code, st')) :
    ∃ args k, atoms g ρ as = .ok args ∧ (boolPrim p = true → boolPinsOk A = true) ∧
      expArr A g (st.vars :: ρ) J (st.bindFresh c).2 e = .ok (k, st') ∧
      code = .bind st.vars (.prim p args) k := by
  simp only [expArr, expCore, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at h
  cases ha : atoms g ρ as with
  | error => simp [ha] at h
  | ok args =>
    simp only [ha] at h
    by_cases hb : (boolPrim p && !boolPinsOk A) = true
    · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i q hk
        simp only [Except.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        refine ⟨args, q.1, rfl, fun hp => ?_, by simpa [expArr] using hk, by simp⟩
        simpa [hp] using hb

theorem expArr_app {c : Ixon.V3.LetMode} {f : Anf.Atom} {as : List Anf.Atom} {e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.app f as) e) = .ok (code, st')) : False := by
  simp [expArr, expCore, throw, throwThe, MonadExceptOf.throw] at h

theorem expArr_fn {c : Ixon.V3.LetMode} {ps : List Ixon.V3.BinderMode} {b e : Anf.Exp}
    (h : expArr A g ρ J st (.bind c (.fn ps b) e) = .ok (code, st')) : False := by
  simp [expArr, expCore, throw, throwThe, MonadExceptOf.throw] at h

theorem expArr_join {n : Nat} {r : Bool} {b e : Anf.Exp}
    (h : expArr A g ρ J st (.join n r b e) = .ok (code, st')) :
    ∃ st₀ body st₁ k, st₀.vars = st.vars + n ∧ st₀.joins = st.joins + 1 ∧
      expArr A g ((List.range' st.vars n).reverse ++ ρ) (if r then st.joins :: J else J) st₀ b =
        .ok (body, st₁) ∧
      expArr A g ρ (st.joins :: J) st₁ e = .ok (k, st') ∧
      code = .jp st.joins (List.range' st.vars n) r body k := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i p hb
    split at h
    · simp at h
    · rename_i q hk
      simp only [Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      exact ⟨_, p.1, p.2, q.1, rfl, rfl, by simpa [expArr] using hb, hk, by simp⟩

theorem expArr_jump {j : Nat} {as : List Anf.Atom}
    (h : expArr A g ρ J st (.jump j as) = .ok (code, st')) :
    ∃ args j', atoms g ρ as = .ok args ∧ J[j]? = some j' ∧ code = .jmp j' args ∧ st' = st := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  cases ha : atoms g ρ as with
  | error => simp [ha] at h
  | ok args =>
    simp only [ha] at h
    cases hj : J[j]? with
    | none => simp [hj, throw, throwThe, MonadExceptOf.throw] at h
    | some j' =>
      simp only [hj, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨args, j', rfl, rfl, h.1.symm, h.2.symm⟩

theorem expArr_case {x : Anf.Atom} {alts : List Anf.Alt} {d : Option Anf.Exp}
    (h : expArr A g ρ J st (.case x alts d) = .ok (code, st')) :
    ∃ y pre st₁ alts' st₂ d', atomVar g ρ st x = .ok (y, pre, st₁) ∧
      expsArr A g ρ J y st₁ alts = .ok (alts', st₂) ∧ optArr A g ρ J st₂ d = .ok (d', st') ∧
      code = pre (.case y alts' d') := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i p ha
    obtain ⟨y, pre, st₁⟩ := p
    split at h
    · simp at h
    · rename_i q has
      split at h
      · simp at h
      · rename_i r hd
        simp only [Except.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        exact ⟨y, pre, st₁, q.1, q.2, r.1, ha, has, hd, rfl⟩

theorem expArr_ret {a : Anf.Atom} (h : expArr A g ρ J st (.ret a) = .ok (code, st')) :
    ∃ arg, atom g ρ a = .ok arg ∧ code = .ret arg ∧ st' = st := by
  simp only [expArr, expCore, bind, Except.bind, pure, Except.pure] at h
  cases ha : atom g ρ a with
  | error => simp [ha] at h
  | ok arg =>
    simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨arg, rfl, h.1.symm, h.2.symm⟩

theorem expArr_tick {e : Anf.Exp} (h : expArr A g ρ J st (.tick e) = .ok (code, st')) :
    expArr A g ρ J st e = .ok (code, st') := by
  simpa [expArr, expCore] using h

theorem expArr_trap (h : expArr A g ρ J st .trap = .ok (code, st')) : code = .trap ∧ st' = st := by
  simp only [expArr, expCore, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem expsArr_nil {y : Var} {alts' : List Alt} (h : expsArr A g ρ J y st [] = .ok (alts', st')) :
    alts' = [] ∧ st' = st := by
  simp only [expsArr, expsCore, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem expsArr_cons {y : Var} {key : Key.CtorKey} {n : Nat} {body : Anf.Exp} {as : List Anf.Alt}
    {alts' : List Alt} (h : expsArr A g ρ J y st (.mk key n body :: as) = .ok (alts', st')) :
    (CtorInfo.ofKey A.ctors key).map (·.arity) = some n ∧ ∃ b st₁ rest,
      expArr A g ((List.range' st.vars n).reverse ++ ρ) J (st.freshN n).2 body = .ok (b, st₁) ∧
      expsArr A g ρ J y st₁ as = .ok (rest, st') ∧
      alts' = .mk key (projections y key body (List.range' st.vars n) 0 b) :: rest := by
  simp only [expsArr, expsCore, bind, Except.bind, pure, Except.pure] at h
  by_cases hn : (CtorInfo.ofKey A.ctors key).map (·.arity) = some n
  · simp only [hn, ↓reduceIte] at h
    refine ⟨hn, ?_⟩
    split at h
    · simp at h
    · rename_i p hb
      split at h
      · simp at h
      · rename_i q hr
        simp only [Except.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        exact ⟨p.1, p.2, q.1, by simpa [expArr] using hb, hr, by simp⟩
  · simp [hn, throw, throwThe, MonadExceptOf.throw] at h

theorem optArr_none {d' : Option Code} (h : optArr A g ρ J st none = .ok (d', st')) :
    d' = none ∧ st' = st := by
  simp only [optArr, optCore, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem optArr_some {e : Anf.Exp} {d' : Option Code}
    (h : optArr A g ρ J st (some e) = .ok (d', st')) :
    ∃ c, expArr A g ρ J st e = .ok (c, st') ∧ d' = some c := by
  simp only [optArr, optCore, bind, Except.bind, pure, Except.pure] at h
  cases hc : expCore true A g ρ J st e with
  | error => simp [hc] at h
  | ok p =>
    simp only [hc, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    exact ⟨p.1, hc, rfl⟩

end ExpArrInv

mutual

theorem expArr_grows {A : Anf.Program} {g : Anf.GlobalId} :
    ∀ {ρ : List Var} {J : List JoinId} {st : St} {e : Anf.Exp} {code : Code} {st' : St},
      expArr A g ρ J st e = .ok (code, st') → Grows st st'
  | _, _, st, .bind c b e, _, _, h => by
    cases b with
    | call h0 as =>
      obtain ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, _, hk, _⟩⟩ := expArr_call h
      · exact .refl _
      · exact Grows.trans ⟨by simp, by simp⟩ (expArr_grows hk)
    | glob h0 =>
      obtain ⟨_, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, hk, _⟩⟩ := expArr_glob h
      · exact .refl _
      · exact Grows.trans ⟨by simp, by simp⟩ (expArr_grows hk)
    | atom a =>
      obtain ⟨_, _, _, hk, _⟩ := expArr_atom h
      exact Grows.trans ⟨by simp, by simp⟩ (expArr_grows hk)
    | con key as =>
      obtain ⟨_, _, _, _, _, _, hk, _⟩ := expArr_con h
      exact Grows.trans ⟨by simp, by simp⟩ (expArr_grows hk)
    | proj key i a =>
      obtain ⟨_, _, st₁, _, ha, hk, _⟩ := expArr_proj h
      exact (atomVar_grows ha).trans (Grows.trans ⟨by simp, by simp⟩ (expArr_grows hk))
    | prim p as =>
      obtain ⟨_, _, _, _, hk, _⟩ := expArr_prim h
      exact Grows.trans ⟨by simp, by simp⟩ (expArr_grows hk)
    | app f as => exact (expArr_app h).elim
    | fn ps b => exact (expArr_fn h).elim
  | _, _, st, .join n r b e, _, _, h => by
    obtain ⟨st₀, _, _, _, h₀v, h₀j, hb, hk, _⟩ := expArr_join h
    exact Grows.trans ⟨by omega, by omega⟩ ((expArr_grows hb).trans (expArr_grows hk))
  | _, _, _, .jump j as, _, _, h => by
    obtain ⟨_, _, _, _, _, rfl⟩ := expArr_jump h
    exact .refl _
  | _, _, _, .case x alts d, _, _, h => by
    obtain ⟨_, _, _, _, _, _, ha, has, hd, _⟩ := expArr_case h
    exact (atomVar_grows ha).trans ((expsArr_grows has).trans (optArr_grows hd))
  | _, _, _, .ret a, _, _, h => by
    obtain ⟨_, _, _, rfl⟩ := expArr_ret h
    exact .refl _
  | _, _, _, .tick e, _, _, h => expArr_grows (expArr_tick h)
  | _, _, _, .trap, _, _, h => by
    obtain ⟨_, rfl⟩ := expArr_trap h
    exact .refl _

theorem expsArr_grows {A : Anf.Program} {g : Anf.GlobalId} :
    ∀ {ρ : List Var} {J : List JoinId} {y : Var} {st : St} {alts : List Anf.Alt} {alts' : List Alt}
      {st' : St}, expsArr A g ρ J y st alts = .ok (alts', st') → Grows st st'
  | _, _, _, _, [], _, _, h => by
    obtain ⟨_, rfl⟩ := expsArr_nil h
    exact .refl _
  | _, _, _, st, .mk key n body :: as, _, _, h => by
    obtain ⟨_, _, _, _, hb, hr, _⟩ := expsArr_cons h
    exact Grows.trans ⟨by simp, by simp⟩ ((expArr_grows hb).trans (expsArr_grows hr))

theorem optArr_grows {A : Anf.Program} {g : Anf.GlobalId} :
    ∀ {ρ : List Var} {J : List JoinId} {st : St} {d : Option Anf.Exp} {d' : Option Code} {st' : St},
      optArr A g ρ J st d = .ok (d', st') → Grows st st'
  | _, _, _, none, _, _, h => by
    obtain ⟨_, rfl⟩ := optArr_none h
    exact .refl _
  | _, _, _, some e, _, _, h => by
    obtain ⟨_, hc, _⟩ := optArr_some h
    exact expArr_grows hc

end

theorem functionArr_ok {A : Anf.Program} {g : Anf.GlobalId} {gd : Anf.GDef} {fd : Fun}
    (h : functionArr A g gd = .ok fd) :
    ∃ st, expArr A g (List.range gd.ps.length).reverse [] { vars := gd.ps.length } gd.body = .ok (fd.body, st) ∧
      fd.params = (List.range gd.ps.length).map (·, .tobj) := by
  simp only [functionArr, functionCore, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i p hp
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨p.2, by simpa [expArr] using hp, rfl⟩

theorem functionsArr_ok {A : Anf.Program} :
    ∀ {gs : List Anf.GlobalId} {fs : List (FunId × Fun)}, functionsArr A gs = .ok fs →
      fs.map (·.1) = gs ∧ ∀ g fd, (g, fd) ∈ fs → ∃ gd, A.global? g = some gd ∧ functionArr A g gd = .ok fd
  | [], fs, h => by
    simp only [functionsArr, functionsCore, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ h => by cases h⟩
  | g :: gs, fs, h => by
    simp only [functionsArr, functionsCore, bind, Except.bind, pure, Except.pure] at h
    split at h
    · next gd hgd =>
      split at h
      · simp at h
      · rename_i fd hfd
        split at h
        · simp at h
        · rename_i fs' hfs
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨hm, hall⟩ := functionsArr_ok hfs
          refine ⟨by simp [hm], fun g' fd' hmem => ?_⟩
          rcases List.mem_cons.1 hmem with e | hmem
          · cases e; exact ⟨gd, hgd, hfd⟩
          · exact hall g' fd' hmem
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem lowerArr_ok {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) :
    (residual A).isEmpty = true ∧ pinsOk A = true ∧ A.ctors.any (·.key == .arr) = false ∧
      (∀ r ∈ A.roots, r < A.size) ∧
      ∃ fs, functionsArr A (List.range A.size) = .ok fs ∧
        F = { funs := Src.NatMap.ofList fs, size := A.size, exports := A.roots, ctors := A.ctors
              known := A.known } := by
  simp only [lowerArr, bind, Except.bind, pure, Except.pure] at h
  by_cases hr : (residual A).isEmpty = true
  · simp only [hr, ↓reduceIte] at h
    by_cases hp : pinsOk A = true
    · simp only [hp, ↓reduceIte] at h
      by_cases ha : A.ctors.any (·.key == .arr) = true
      · simp [ha, throw, throwThe, MonadExceptOf.throw] at h
      · have hno : A.ctors.any (·.key == .arr) = false := by cases hc : A.ctors.any (·.key == .arr) <;> simp_all
        simp only [hno, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨hr, hp, hno, ?_⟩
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · next hfind =>
          have hroots : ∀ r ∈ A.roots, r < A.size := by
            intro r hmem
            have := List.find?_eq_none.1 (by
              cases hf : List.find? (fun x => decide (A.size ≤ x)) A.roots with
              | none => rfl
              | some r' => exact absurd hf (hfind r')) r hmem
            simp at this
            omega
          refine ⟨hroots, ?_⟩
          split at h
          · simp at h
          · rename_i fs hfs
            simp only [Except.ok.injEq] at h
            exact ⟨fs, hfs, h.symm⟩
    · simp [hp, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hr, throw, throwThe, MonadExceptOf.throw] at h

theorem lowerArr_fields {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) :
    F.size = A.size ∧ F.exports = A.roots ∧ F.ctors = A.ctors ∧ F.known = A.known := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerArr_ok h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lowerArr_fun {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) {g : Anf.GlobalId}
    {gd : Anf.GDef} (hg : A.global? g = some gd) (hs : g < A.size) :
    ∃ fd, F.fun? g = some fd ∧ functionArr A g gd = .ok fd := by
  obtain ⟨_, _, _, _, fs, hfs, rfl⟩ := lowerArr_ok h
  obtain ⟨hm, hall⟩ := functionsArr_ok hfs
  have hmem : g ∈ fs.map (·.1) := by rw [hm]; exact List.mem_range.2 hs
  obtain ⟨⟨g', fd⟩, hfd, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨gd', hgd', hf⟩ := hall g' fd hfd
  rw [hg] at hgd'
  cases hgd'
  refine ⟨fd, ?_, hf⟩
  simp only [Program.fun?]
  exact Src.NatMap.get?_ofList (by rw [hm]; exact List.nodup_range) hfd

theorem lowerArr_global {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) {g : Anf.GlobalId}
    (hs : g < A.size) : ∃ gd, A.global? g = some gd := by
  obtain ⟨_, _, _, _, fs, hfs, _⟩ := lowerArr_ok h
  obtain ⟨hm, hall⟩ := functionsArr_ok hfs
  have hmem : g ∈ fs.map (·.1) := by rw [hm]; exact List.mem_range.2 hs
  obtain ⟨⟨g', fd⟩, hfd, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨gd, hgd, _⟩ := hall g' fd hfd
  exact ⟨gd, hgd⟩

/-! ## Section 3: Exact Agreement with `Fir.lower` on Array-Free Programs -/

mutual

/-- Whether an Anf expression contains no array primitive (`Lam.Prim.arr`). -/
def anfExpArrFree : Anf.Exp → Bool
  | .bind _ b e => anfBindArrFree b && anfExpArrFree e
  | .join _ _ b e => anfExpArrFree b && anfExpArrFree e
  | .case _ alts d => anfAltsArrFree alts && anfOptArrFree d
  | .tick e => anfExpArrFree e
  | .jump .. | .ret _ | .trap => true

def anfBindArrFree : Anf.Bind → Bool
  | .prim p _ => !p.isArr
  | .fn _ b => anfExpArrFree b
  | _ => true

def anfAltsArrFree : List Anf.Alt → Bool
  | [] => true
  | .mk _ _ b :: as => anfExpArrFree b && anfAltsArrFree as

def anfOptArrFree : Option Anf.Exp → Bool
  | none => true
  | some e => anfExpArrFree e

end

/-- Whether every global of an Anf program contains no array primitive. -/
def anfProgArrFree (A : Anf.Program) : Bool :=
  (List.range A.size).all fun g =>
    match A.global? g with
    | some gd => anfExpArrFree gd.body
    | none => true

mutual

theorem expArr_eq_exp_of_arrFree (A : Anf.Program) (g : Anf.GlobalId) :
    ∀ (e : Anf.Exp) (ρ : List Var) (J : List JoinId) (st : St),
      anfExpArrFree e = true → expCore true A g ρ J st e = expCore false A g ρ J st e
  | .bind c b e, ρ, J, st, hf => by
    simp only [anfExpArrFree, Bool.and_eq_true] at hf
    cases b with
    | call h as =>
      simp only [expCore, bind, Except.bind]
      cases atoms g ρ as with
      | error _ => rfl
      | ok args =>
        simp only
        split
        · split
          · rfl
          · rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
        · rfl
    | glob h =>
      simp only [expCore, bind, Except.bind]
      split
      · cases A.global? h with
        | none => rfl
        | some hd =>
          simp only
          split
          · split
            · rfl
            · rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
          · rfl
      · rfl
    | atom a =>
      simp only [expCore, bind, Except.bind]
      cases atom g ρ a with
      | error _ => rfl
      | ok arg => simp only; rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
    | con key as =>
      simp only [expCore, bind, Except.bind]
      cases atoms g ρ as with
      | error _ => rfl
      | ok args =>
        simp only
        cases CtorInfo.ofKey A.ctors key with
        | none => rfl
        | some info =>
          simp only
          split
          · rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
          · rfl
    | proj key i a =>
      simp only [expCore, bind, Except.bind]
      cases atomVar g ρ st a with
      | error _ => rfl
      | ok p => simp only; rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
    | prim p as =>
      have hp : p.isArr = false := by simpa [anfBindArrFree] using hf.1
      simp only [expCore, hp, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
      cases atoms g ρ as with
      | error _ => rfl
      | ok args =>
        simp only
        split
        · rfl
        · rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
    | app f as => rfl
    | fn ps b => rfl
  | .join n r b e, ρ, J, st, hf => by
    simp only [anfExpArrFree, Bool.and_eq_true] at hf
    simp only [expCore, bind, Except.bind]
    rw [expArr_eq_exp_of_arrFree A g b _ _ _ hf.1]
    cases expCore false A g _ _ _ b with
    | error _ => rfl
    | ok p => simp only; rw [expArr_eq_exp_of_arrFree A g e _ _ _ hf.2]
  | .jump j as, _, _, _, _ => rfl
  | .case x alts d, ρ, J, st, hf => by
    simp only [anfExpArrFree, Bool.and_eq_true] at hf
    simp only [expCore, bind, Except.bind]
    cases atomVar g ρ st x with
    | error _ => rfl
    | ok p =>
      simp only
      rw [expsArr_eq_exps_of_arrFree A g alts _ _ _ _ hf.1]
      cases expsCore false A g _ _ _ _ alts with
      | error _ => rfl
      | ok q => simp only; rw [optArr_eq_opt_of_arrFree A g d _ _ _ hf.2]
  | .ret a, _, _, _, _ => rfl
  | .tick e, ρ, J, st, hf => expArr_eq_exp_of_arrFree A g e ρ J st hf
  | .trap, _, _, _, _ => rfl

theorem expsArr_eq_exps_of_arrFree (A : Anf.Program) (g : Anf.GlobalId) :
    ∀ (alts : List Anf.Alt) (ρ : List Var) (J : List JoinId) (y : Var) (st : St),
      anfAltsArrFree alts = true → expsCore true A g ρ J y st alts = expsCore false A g ρ J y st alts
  | [], _, _, _, _, _ => rfl
  | .mk key n body :: as, ρ, J, y, st, hf => by
    simp only [anfAltsArrFree, Bool.and_eq_true] at hf
    simp only [expsCore, bind, Except.bind]
    split
    · rw [expArr_eq_exp_of_arrFree A g body _ _ _ hf.1]
      cases expCore false A g _ _ _ body with
      | error _ => rfl
      | ok p => simp only; rw [expsArr_eq_exps_of_arrFree A g as _ _ _ _ hf.2]
    · rfl

theorem optArr_eq_opt_of_arrFree (A : Anf.Program) (g : Anf.GlobalId) :
    ∀ (d : Option Anf.Exp) (ρ : List Var) (J : List JoinId) (st : St),
      anfOptArrFree d = true → optCore true A g ρ J st d = optCore false A g ρ J st d
  | none, _, _, _, _ => rfl
  | some e, ρ, J, st, hf => by
    simp only [optCore, bind, Except.bind]
    rw [expArr_eq_exp_of_arrFree A g e ρ J st hf]

end

theorem functionsArr_eq_functions_of_arrFree (A : Anf.Program) :
    ∀ (gs : List Anf.GlobalId),
      (∀ g ∈ gs, ∀ gd, A.global? g = some gd → anfExpArrFree gd.body = true) →
      functionsArr A gs = functions A gs
  | [], _ => rfl
  | g :: gs, hf => by
    simp only [functionsArr, functions, functionsCore, bind, Except.bind]
    cases hg : A.global? g with
    | none => rfl
    | some gd =>
      simp only [functionCore, bind, Except.bind]
      rw [expArr_eq_exp_of_arrFree A g gd.body _ _ _ (hf g List.mem_cons_self gd hg)]
      cases expCore false A g _ _ _ gd.body <;> simp
      have ih := functionsArr_eq_functions_of_arrFree A gs (fun g' hg' => hf g' (List.mem_cons_of_mem _ hg'))
      simp only [functionsArr, functions] at ih
      rw [ih]

/-- **`Fir.lowerArr` coincides identically with `Fir.lower`** on every array-free Anf program
whose constructor table does not contain the reserved `.arr` key. -/
theorem lowerArr_eq_lower_of_arrFree {A : Anf.Program} (hfree : anfProgArrFree A = true)
    (hno : A.ctors.any (·.key == .arr) = false) :
    lowerArr A = lower A := by
  have hall : ∀ g ∈ List.range A.size, ∀ gd, A.global? g = some gd → anfExpArrFree gd.body = true := by
    intro g hg gd hgd
    have h1 := List.all_eq_true.mp hfree g hg
    simpa [hgd] using h1
  unfold lowerArr lower
  simp only [hno, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [functionsArr_eq_functions_of_arrFree A (List.range A.size) hall]

mutual

theorem expArr_eq_exp_of_ok {A : Anf.Program} {g : Anf.GlobalId}
    (e : Anf.Exp) :
    ∀ {ρ : List Var} {J : List JoinId} {st : St} {code : Code} {st' : St},
      exp A g ρ J st e = .ok (code, st') → expArr A g ρ J st e = .ok (code, st') := by
  intro ρ J st code st' h
  cases e with
  | bind c b e =>
    cases b with
    | call h0 as =>
      obtain ⟨args, ha, hs, ⟨ht, rfl, rfl⟩ | ⟨ht, k, hk, rfl⟩⟩ := exp_call h
      · simp [expArr, expCore, ha, hs, ht, bind, Except.bind, pure, Except.pure]
      · have hk' := expArr_eq_exp_of_ok e hk
        simp only [expArr] at hk'
        simp [expArr, expCore, ha, hs, ht, hk', bind, Except.bind, pure, Except.pure]
    | glob h0 =>
      obtain ⟨hs, hd, hg, hps, ⟨ht, rfl, rfl⟩ | ⟨ht, k, hk, rfl⟩⟩ := exp_glob h
      · simp [expArr, expCore, hs, hg, hps, ht, pure, Except.pure]
      · have hk' := expArr_eq_exp_of_ok e hk
        simp only [expArr] at hk'
        simp [expArr, expCore, hs, hg, hps, ht, hk', bind, Except.bind, pure, Except.pure]
    | atom a =>
      obtain ⟨arg, k, ha, hk, rfl⟩ := exp_atom h
      have hk' := expArr_eq_exp_of_ok e hk
      simp only [expArr] at hk'
      simp [expArr, expCore, ha, hk', bind, Except.bind, pure, Except.pure]
    | con key as =>
      obtain ⟨args, info, k, ha, hi, hl, hk, rfl⟩ := exp_con h
      have hk' := expArr_eq_exp_of_ok e hk
      simp only [expArr] at hk'
      simp [expArr, expCore, ha, hi, hl, hk', bind, Except.bind, pure, Except.pure]
    | proj key i a =>
      obtain ⟨y, pre, st₁, k, ha, hk, rfl⟩ := exp_proj h
      have hk' := expArr_eq_exp_of_ok e hk
      simp only [expArr] at hk'
      simp [expArr, expCore, ha, hk', bind, Except.bind, pure, Except.pure]
    | prim p as =>
      obtain ⟨args, k, ha, hb, hk, rfl⟩ := exp_prim h
      have hk' := expArr_eq_exp_of_ok e hk
      simp only [expArr] at hk'
      have hnb : (boolPrim p && !boolPinsOk A) = false := by
        cases hbp : boolPrim p with
        | false => rfl
        | true => simp [hb hbp]
      simp [expArr, expCore, ha, hnb, hk', bind, Except.bind, pure, Except.pure]
    | app f as => exact (exp_app h).elim
    | fn ps b => exact (exp_fn h).elim
  | join n r b e =>
    simp only [exp, expCore, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · rename_i p hp
      split at h
      · simp at h
      · rename_i q hq
        have hp' := expArr_eq_exp_of_ok b (show exp A g _ _ _ b = .ok p from hp)
        have hq' := expArr_eq_exp_of_ok e (show exp A g _ _ _ e = .ok q from hq)
        simp only [expArr] at hp' hq'
        simp only [expArr, expCore, bind, Except.bind, pure, Except.pure, hp', hq']
        exact h
  | jump j as =>
    obtain ⟨args, j', ha, hj, rfl, rfl⟩ := exp_jump h
    simp [expArr, expCore, ha, hj, bind, Except.bind, pure, Except.pure]
  | case x alts d =>
    obtain ⟨y, pre, st₁, alts', st₂, d', ha, has, hd, rfl⟩ := exp_case h
    have has' := expsArr_eq_exps_of_ok alts has
    have hd' := optArr_eq_opt_of_ok d hd
    simp only [expsArr, optArr] at has' hd'
    simp [expArr, expCore, ha, has', hd', bind, Except.bind, pure, Except.pure]
  | ret a =>
    obtain ⟨arg, ha, rfl, rfl⟩ := exp_ret h
    simp [expArr, expCore, ha, bind, Except.bind, pure, Except.pure]
  | tick e => exact expArr_eq_exp_of_ok e (exp_tick h)
  | trap =>
    obtain ⟨rfl, rfl⟩ := exp_trap h
    rfl
termination_by sizeOf e

theorem expsArr_eq_exps_of_ok {A : Anf.Program} {g : Anf.GlobalId}
    (alts : List Anf.Alt) :
    ∀ {ρ : List Var} {J : List JoinId} {y : Var} {st : St}
      {alts' : List Alt} {st' : St},
      exps A g ρ J y st alts = .ok (alts', st') → expsArr A g ρ J y st alts = .ok (alts', st') := by
  intro ρ J y st alts' st' h
  cases alts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := exps_nil h; rfl
  | cons a as =>
    cases a with
    | mk key n body =>
      obtain ⟨hn, b, st₁, rest, hb, hr, rfl⟩ := exps_cons h
      have hb' := expArr_eq_exp_of_ok body hb
      have hr' := expsArr_eq_exps_of_ok as hr
      simp only [expArr, expsArr] at hb' hr'
      simp [expsArr, expsCore, hn, hb', hr', bind, Except.bind, pure, Except.pure]
termination_by sizeOf alts

theorem optArr_eq_opt_of_ok {A : Anf.Program} {g : Anf.GlobalId}
    (d : Option Anf.Exp) :
    ∀ {ρ : List Var} {J : List JoinId} {st : St}
      {d' : Option Code} {st' : St},
      opt A g ρ J st d = .ok (d', st') → optArr A g ρ J st d = .ok (d', st') := by
  intro ρ J st d' st' h
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := opt_none h; rfl
  | some e =>
    obtain ⟨c, hc, rfl⟩ := opt_some h
    have hc' := expArr_eq_exp_of_ok e hc
    simp only [expArr] at hc'
    simp [optArr, optCore, hc', bind, Except.bind, pure, Except.pure]
termination_by sizeOf d

end

theorem functionArr_eq_function_of_ok {A : Anf.Program} {g : Anf.GlobalId} {gd : Anf.GDef} {fd : Fun}
    (h : function A g gd = .ok fd) : functionArr A g gd = .ok fd := by
  simp only [function, functionCore, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i p hp
    have hp' := expArr_eq_exp_of_ok gd.body (show exp A g _ _ _ gd.body = .ok p from hp)
    simp only [expArr] at hp'
    simp only [functionArr, functionCore, bind, Except.bind, pure, Except.pure, hp']
    exact h

theorem functionsArr_eq_functions_of_ok {A : Anf.Program} :
    ∀ {gs : List Anf.GlobalId} {fs : List (FunId × Fun)},
      functions A gs = .ok fs → functionsArr A gs = .ok fs
  | [], _, h => by simpa [functions, functionsArr, functionsCore] using h
  | g :: gs, _, h => by
    simp only [functions, functionsCore, bind, Except.bind, pure, Except.pure] at h
    split at h
    · next gd hgd =>
      split at h
      · simp at h
      · rename_i fd hfd
        split at h
        · simp at h
        · rename_i fs' hfs
          have hfd' := functionArr_eq_function_of_ok hfd
          have hfs' := functionsArr_eq_functions_of_ok hfs
          simp only [functionArr, functionsArr] at hfd' hfs'
          simp only [functionsArr, functionsCore, hgd, hfd', hfs', bind, Except.bind, pure, Except.pure]
          exact h
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Every program accepted by `Fir.lower` (without a reserved `.arr` constructor-table row) is
accepted identically by `Fir.lowerArr`. -/
theorem lowerArr_eq_lower_of_ok {A : Anf.Program} {F : Program} (h : lower A = .ok F)
    (hno : A.ctors.any (·.key == .arr) = false) :
    lowerArr A = .ok F := by
  obtain ⟨hr, hp, hroots, fs, hfs, rfl⟩ := lower_ok h
  have hfs' := functionsArr_eq_functions_of_ok hfs
  have hfind : A.roots.find? (fun x => decide (A.size ≤ x)) = none := by
    apply List.find?_eq_none.mpr
    intro r hmem
    have := hroots r hmem
    simp; omega
  simp [lowerArr, hr, hp, hno, hfind, hfs', bind, Except.bind, pure, Except.pure]

/-! ## Section 4: First-Order & Array Completeness (`lowerArr_firstOrder`, `lowerArr_ne_arrays`) -/

/-- An `arrays` refusal. -/
def Error.isArrays : Lower.Error → Bool
  | .arrays _ => true
  | _ => false

/-- A computation that refuses with neither `closures` nor `arrays`. -/
def NoCloArr {α : Type} (x : Except Lower.Error α) : Prop :=
  ∀ e, x = .error e → Error.isClosures e = false ∧ Error.isArrays e = false

private theorem noCloArr_ok {α : Type} (a : α) : NoCloArr (Except.ok a : Except Lower.Error α) :=
  fun _ h => nomatch h

private theorem noCloArr_pure {α : Type} (a : α) : NoCloArr (pure a : Except Lower.Error α) :=
  noCloArr_ok a

private theorem noCloArr_error {α : Type} {e : Lower.Error}
    (hc : Error.isClosures e = false) (ha : Error.isArrays e = false) :
    NoCloArr (Except.error e : Except Lower.Error α) := by
  intro e' he; cases he; exact ⟨hc, ha⟩

private theorem noCloArr_throw {α : Type} {e : Lower.Error}
    (hc : Error.isClosures e = false) (ha : Error.isArrays e = false) :
    NoCloArr (throw e : Except Lower.Error α) := noCloArr_error hc ha

private theorem noCloArr_bind {α β : Type} {x : Except Lower.Error α} {f : α → Except Lower.Error β}
    (hx : NoCloArr x) (hf : ∀ a, NoCloArr (f a)) : NoCloArr (x >>= f) := by
  intro e he
  cases hxe : x with
  | error e' => rw [hxe] at he; cases he; exact hx _ hxe
  | ok a => rw [hxe] at he; exact hf a e he

private theorem noCloArr_atom (g : Anf.GlobalId) (ρ : List Var) (a : Anf.Atom) :
    NoCloArr (atom g ρ a) := by
  cases a with
  | var i =>
    simp only [atom]
    cases ρ[i]? with
    | some _ => exact noCloArr_ok _
    | none => exact noCloArr_error rfl rfl
  | lit _ | box => exact noCloArr_ok _

private theorem noCloArr_atoms (g : Anf.GlobalId) (ρ : List Var) :
    ∀ as : List Anf.Atom, NoCloArr (atoms g ρ as)
  | [] => noCloArr_ok _
  | a :: as => noCloArr_bind (noCloArr_atom g ρ a) fun _ =>
      noCloArr_bind (noCloArr_atoms g ρ as) fun _ => noCloArr_pure _

private theorem noCloArr_atomVar (g : Anf.GlobalId) (ρ : List Var) (st : St) (a : Anf.Atom) :
    NoCloArr (atomVar g ρ st a) := by
  cases a with
  | var i =>
    simp only [atomVar]
    cases ρ[i]? with
    | some _ => exact noCloArr_pure _
    | none => exact noCloArr_throw rfl rfl
  | lit _ | box =>
    simp only [atomVar]
    exact noCloArr_bind (noCloArr_atom g ρ _) fun _ => noCloArr_pure _

set_option hygiene false in
macro "nocloarr" : tactic => `(tactic| repeat (any_goals (first
  | exact noCloArr_pure _
  | exact noCloArr_ok _
  | exact noCloArr_throw rfl rfl
  | exact noCloArr_error rfl rfl
  | exact noCloArr_atoms _ _ _
  | exact noCloArr_atom _ _ _
  | exact noCloArr_atomVar _ _ _ _
  | exact ih1 _ _ _
  | exact ih2 _ _ _
  | exact ih3 _ _ _ _
  | (refine noCloArr_bind ?_ (fun _ => ?_))
  | split
  | (dsimp only))))

mutual

theorem expArr_noCloArr (A : Anf.Program) (g : Anf.GlobalId) :
    ∀ (e : Anf.Exp), Anf.Exp.firstOrder (isFnOf A) e = true →
      ∀ (ρ : List Var) (J : List JoinId) (st : St), NoCloArr (Lower.expArr A g ρ J st e)
  | .bind c b e, hfo, ρ, J, st => by
    simp only [Anf.Exp.firstOrder, Bool.and_eq_true] at hfo
    have ih1 := expArr_noCloArr A g e hfo.2
    cases b with
    | glob h =>
      have hcaf : ∀ hd, A.global? h = some hd → hd.ps.isEmpty = true := by
        intro hd hg
        have hf := hfo.1
        cases hps : hd.ps with
        | nil => simp
        | cons p ps => simp [Anf.Bind.firstOrder, isFnOf, Anf.Program.arity?, hg, Anf.GDef.arity, hps] at hf
      simp only [Lower.expArr, Lower.expCore]
      nocloarr
      all_goals (exfalso; simp_all)
    | app f as => simp [Anf.Bind.firstOrder] at hfo
    | fn ps b => simp [Anf.Bind.firstOrder] at hfo
    | atom a => simp only [Lower.expArr, Lower.expCore]; nocloarr
    | con k as => simp only [Lower.expArr, Lower.expCore]; nocloarr
    | proj k i a => simp only [Lower.expArr, Lower.expCore]; nocloarr
    | prim p as => simp only [Lower.expArr, Lower.expCore, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; nocloarr
    | call h as => simp only [Lower.expArr, Lower.expCore]; nocloarr
  | .join n r b e, hfo, ρ, J, st => by
    simp only [Anf.Exp.firstOrder, Bool.and_eq_true] at hfo
    have ih1 := expArr_noCloArr A g b hfo.1
    have ih2 := expArr_noCloArr A g e hfo.2
    simp only [Lower.expArr, Lower.expCore]
    nocloarr
  | .jump .., _, ρ, J, st => by simp only [Lower.expArr, Lower.expCore]; nocloarr
  | .case _ alts d, hfo, ρ, J, st => by
    simp only [Anf.Exp.firstOrder, Bool.and_eq_true] at hfo
    have ih3 := expsArr_noCloArr A g alts hfo.1
    have ih2 := optArr_noCloArr A g d hfo.2
    simp only [Lower.expArr, Lower.expCore]
    nocloarr
  | .ret _, _, ρ, J, st => by simp only [Lower.expArr, Lower.expCore]; nocloarr
  | .tick e, hfo, ρ, J, st => by
    simp only [Anf.Exp.firstOrder] at hfo
    simp only [Lower.expArr, Lower.expCore]
    exact expArr_noCloArr A g e hfo ρ J st
  | .trap, _, ρ, J, st => by simp only [Lower.expArr, Lower.expCore]; nocloarr

theorem expsArr_noCloArr (A : Anf.Program) (g : Anf.GlobalId) :
    ∀ (alts : List Anf.Alt), Anf.Exp.altsFirstOrder (isFnOf A) alts = true →
      ∀ (ρ : List Var) (J : List JoinId) (y : Var) (st : St), NoCloArr (Lower.expsArr A g ρ J y st alts)
  | [], _, ρ, J, y, st => by simp only [Lower.expsArr, Lower.expsCore]; nocloarr
  | .mk _ _ b :: as, hfo, ρ, J, y, st => by
    simp only [Anf.Exp.altsFirstOrder, Bool.and_eq_true] at hfo
    have ih1 := expArr_noCloArr A g b hfo.1
    have ih3 := expsArr_noCloArr A g as hfo.2
    simp only [Lower.expsArr, Lower.expsCore]
    nocloarr

theorem optArr_noCloArr (A : Anf.Program) (g : Anf.GlobalId) :
    ∀ (d : Option Anf.Exp), Anf.Exp.optFirstOrder (isFnOf A) d = true →
      ∀ (ρ : List Var) (J : List JoinId) (st : St), NoCloArr (Lower.optArr A g ρ J st d)
  | none, _, ρ, J, st => by simp only [Lower.optArr, Lower.optCore]; nocloarr
  | some e, hfo, ρ, J, st => by
    simp only [Anf.Exp.optFirstOrder] at hfo
    have ih1 := expArr_noCloArr A g e hfo
    simp only [Lower.optArr, Lower.optCore]
    nocloarr

end

theorem functionsArr_noCloArr (A : Anf.Program)
    (hfo : ∀ g gd, g < A.size → A.global? g = some gd → Anf.Exp.firstOrder (isFnOf A) gd.body = true) :
    ∀ gs : List Anf.GlobalId, (∀ g ∈ gs, g < A.size) → NoCloArr (Lower.functionsArr A gs)
  | [], _ => by simp only [Lower.functionsArr, Lower.functionsCore]; exact noCloArr_pure _
  | g :: gs, hlt => by
    have ih := functionsArr_noCloArr A hfo gs fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')
    simp only [Lower.functionsArr, Lower.functionsCore]
    split
    · next gd hgd =>
      have ih1 := fun ρ J st => expArr_noCloArr A g gd.body (hfo g gd (hlt g List.mem_cons_self) hgd) ρ J st
      refine noCloArr_bind ?_ fun _ => noCloArr_bind ih fun _ => noCloArr_pure _
      simp only [Lower.functionCore]
      nocloarr
    · exact noCloArr_throw rfl rfl

/-- **`Fir.lowerArr` declines no first-order program for closures or arrays.** -/
theorem lowerArr_firstOrder {A : Anf.Program} (h : Anf.FirstOrder A) :
    ∀ e, lowerArr A = .error e → Error.isClosures e = false ∧ Error.isArrays e = false := by
  have hfo : ∀ g gd, g < A.size → A.global? g = some gd → Anf.Exp.firstOrder (isFnOf A) gd.body = true :=
    fun g gd hlt hgd => fo_globals h g gd (mem_globalList.2 ⟨hlt, hgd⟩)
  have hr := residual_empty h
  have hfs := functionsArr_noCloArr A hfo (List.range A.size) fun g hg => List.mem_range.1 hg
  show NoCloArr (lowerArr A)
  unfold lowerArr
  nocloarr
  all_goals first
    | exact hfs
    | exact noCloArr_pure _
    | (exfalso; simp_all)

theorem lowerArr_ne_closures {A : Anf.Program} (h : Anf.FirstOrder A)
    (fns apps globs : List Anf.GlobalId) :
    lowerArr A ≠ .error (.closures fns apps globs) := fun he => by
  have := (lowerArr_firstOrder h _ he).1
  simp [Error.isClosures] at this

theorem lowerArr_ne_arrays {A : Anf.Program} (h : Anf.FirstOrder A) (g : Anf.GlobalId) :
    lowerArr A ≠ .error (.arrays g) := fun he => by
  have := (lowerArr_firstOrder h _ he).2
  simp [Error.isArrays] at this

theorem lowerArr_ok_firstOrder {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) :
    Anf.FirstOrder A :=
  firstOrder_of_residual (lowerArr_ok h).1

/-! ## Section 5: Environments, Join Points, `ArrCorr`, and Simulation -/

def ArrEnvR (A : Anf.Program) (live : Nat → Prop) (ρ : List Var) (ρa : List Anf.Val) (ρf : Env) : Prop :=
  ρ.length = ρa.length ∧
    ∀ i x v, live i → ρ[i]? = some x → ρa[i]? = some v → ∃ w, ρf.get? x = some w ∧ ArrVR A v w

namespace ArrEnvR

variable {live live' : Nat → Prop} {ρ : List Var} {ρa : List Anf.Val} {ρf : Env}

theorem mono (h : ArrEnvR A live ρ ρa ρf) (hl : ∀ i, live' i → live i) : ArrEnvR A live' ρ ρa ρf :=
  ⟨h.1, fun i x v hi => h.2 i x v (hl i hi)⟩

theorem insert (h : ArrEnvR A live ρ ρa ρf) {x : Var} (hx : x ∉ ρ) (w : Val) :
    ArrEnvR A live ρ ρa (ρf.insert x w) := by
  refine ⟨h.1, fun i y v hi hy hv => ?_⟩
  obtain ⟨w', hw', hvw⟩ := h.2 i y v hi hy hv
  have : y ≠ x := fun e => hx (e ▸ List.mem_of_getElem? hy)
  exact ⟨w', by rw [Src.NatMap.get?_insert_ne _ _ this]; exact hw', hvw⟩

theorem push {n : Nat} (h : ArrEnvR A (fun i => live (i + n)) ρ ρa ρf) {ps : List Var}
    (hps : ps.Nodup) (hfresh : ∀ p ∈ ps, p ∉ ρ) (hn : ps.length = n) {vs : List Anf.Val}
    {ws : List Val} (hvs : ArrVRs A vs ws) (hvl : vs.length = n) :
    ArrEnvR A live (ps.reverse ++ ρ) (vs.reverse ++ ρa) (bindAll ρf ps ws) := by
  have hwl : ws.length = n := hvs.length ▸ hvl
  refine ⟨by simp [h.1, hn, hvl], fun i x v hi hx hv => ?_⟩
  by_cases hin : i < n
  · rw [List.getElem?_append_left (by simpa [hn] using hin), List.getElem?_reverse (by omega)] at hx
    rw [List.getElem?_append_left (by simpa [hvl] using hin), List.getElem?_reverse (by omega)] at hv
    rw [hn] at hx
    rw [hvl] at hv
    obtain ⟨w, hw, hvw⟩ := hvs.get hv
    exact ⟨w, by rw [bindAll_get_mem hps (by rw [hn, hwl]) hx]; exact hw, hvw⟩
  · rw [List.getElem?_append_right (by simp [hn]; omega)] at hx
    rw [List.getElem?_append_right (by simp [hvl]; omega)] at hv
    simp only [List.length_reverse, hn, hvl] at hx hv
    obtain ⟨w, hw, hvw⟩ := h.2 (i - n) x v (by simpa [Nat.sub_add_cancel (by omega : n ≤ i)] using hi)
      hx hv
    have hxps : x ∉ ps := fun hm => hfresh x hm (List.mem_of_getElem? hx)
    exact ⟨w, by rw [bindAll_get_notin hxps]; exact hw, hvw⟩

theorem push1 (h : ArrEnvR A (fun i => live (i + 1)) ρ ρa ρf) {x : Var} (hx : x ∉ ρ) {v : Anf.Val}
    {w : Val} (hvw : ArrVR A v w) : ArrEnvR A live (x :: ρ) (v :: ρa) (ρf.insert x w) := by
  have := h.push (ps := [x]) (by simp) (by simpa using hx) rfl (.cons hvw .nil) rfl
  simpa [bindAll] using this

theorem arm {n : Nat} {ρf' : Env} (h : ArrEnvR A (fun i => live (i + n)) ρ ρa ρf) {fs : List Var}
    (hfresh : ∀ x ∈ fs, x ∉ ρ) (hn : fs.length = n) {vs : List Anf.Val} {ws : List Val}
    (hvs : ArrVRs A vs ws) (hvl : vs.length = n) (hkeep : ∀ x, x ∉ fs → ρf'.get? x = ρf.get? x)
    (hset : ∀ j x, fs[j]? = some x → live (n - 1 - j) → ρf'.get? x = ws[j]?) :
    ArrEnvR A live (fs.reverse ++ ρ) (vs.reverse ++ ρa) ρf' := by
  refine ⟨by simp [h.1, hn, hvl], fun i x v hi hx hv => ?_⟩
  by_cases hin : i < n
  · rw [List.getElem?_append_left (by simpa [hn] using hin), List.getElem?_reverse (by omega)] at hx
    rw [List.getElem?_append_left (by simpa [hvl] using hin), List.getElem?_reverse (by omega)] at hv
    rw [hn] at hx
    rw [hvl] at hv
    obtain ⟨w, hw, hvw⟩ := hvs.get hv
    refine ⟨w, ?_, hvw⟩
    rw [hset (n - 1 - i) x hx (by rw [show n - 1 - (n - 1 - i) = i by omega]; exact hi)]
    exact hw
  · rw [List.getElem?_append_right (by simp [hn]; omega)] at hx
    rw [List.getElem?_append_right (by simp [hvl]; omega)] at hv
    simp only [List.length_reverse, hn, hvl] at hx hv
    obtain ⟨w, hw, hvw⟩ := h.2 (i - n) x v (by simpa [Nat.sub_add_cancel (by omega : n ≤ i)] using hi)
      hx hv
    have hxfs : x ∉ fs := fun hm => hfresh x hm (List.mem_of_getElem? hx)
    exact ⟨w, by rw [hkeep x hxfs]; exact hw, hvw⟩

end ArrEnvR

theorem arrAtom_rel {live : Nat → Prop} {ρ : List Var} {ρa : List Anf.Val} {ρf : Env}
    (h : ArrEnvR A live ρ ρa ρf) {g : Anf.GlobalId} {a : Anf.Atom} {arg : Arg}
    (ha : atom g ρ a = .ok arg) (hl : ∀ i, a.occ i > 0 → live i) {v : Anf.Val}
    (hv : a.eval ρa = some v) : ∃ w, arg.eval ρf = some w ∧ ArrVR A v w := by
  cases a with
  | var i =>
    obtain ⟨x, hx, rfl⟩ := atom_var ha
    exact h.2 i x v (hl i (by simp [Anf.Atom.occ])) hx hv
  | lit l =>
    rw [atom_lit ha]
    simp only [Anf.Atom.eval, Option.some.injEq] at hv
    subst hv
    exact ⟨_, rfl, .lit l⟩
  | box =>
    rw [atom_box ha]
    simp only [Anf.Atom.eval, Option.some.injEq] at hv
    subst hv
    exact ⟨_, rfl, .box⟩

theorem arrAtoms_rel {live : Nat → Prop} {ρ : List Var} {ρa : List Anf.Val} {ρf : Env}
    (h : ArrEnvR A live ρ ρa ρf) {g : Anf.GlobalId} :
    ∀ {as : List Anf.Atom} {args : List Arg}, atoms g ρ as = .ok args →
      (∀ i, Anf.Atom.occList i as > 0 → live i) → ∀ {vs : List Anf.Val}, Anf.evalAtoms ρa as = some vs →
      ∃ ws, evalArgs ρf args = some ws ∧ ArrVRs A vs ws
  | [], args, ha, _, vs, hv => by
    rw [atoms_nil ha]
    simp only [Anf.evalAtoms, Option.some.injEq] at hv
    subst hv
    exact ⟨[], rfl, .nil⟩
  | a :: as, args, ha, hl, vs, hv => by
    obtain ⟨arg, args', ha1, has, rfl⟩ := atoms_cons ha
    rw [Anf.evalAtoms_cons] at hv
    cases hva : a.eval ρa with
    | none => rw [hva] at hv; cases hv
    | some v =>
      rw [hva] at hv
      cases hvs : Anf.evalAtoms ρa as with
      | none => rw [hvs] at hv; cases hv
      | some vs' =>
        rw [hvs] at hv
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hv
        subst hv
        obtain ⟨w, hw, hvw⟩ := arrAtom_rel h ha1 (fun i hi => hl i (by simp [Anf.Atom.occList]; omega)) hva
        obtain ⟨ws, hws, hvws⟩ := arrAtoms_rel h has
          (fun i hi => hl i (by simp [Anf.Atom.occList]; omega)) hvs
        exact ⟨w :: ws, by rw [evalArgs_cons, hw, hws]; rfl, .cons hvw hvws⟩

def ArrEntryR (A : Anf.Program) (N : Nat) (g : Anf.GlobalId) (J : List JoinId) (cs : List Nat)
    (Ja : List Anf.JClo) (jc : Anf.JClo) (e : JEntry) (cost : Nat) : Prop :=
  ∃ (ρa : List Anf.Val) (n : Nat) (b : Anf.Exp) (names : List Var) (s₀ : Nat) (st st' : St),
    jc = .mk ρa Ja n b e.isRec ∧ (e.charged = true → e.isRec = true) ∧
    e.params = List.range' s₀ n ∧ (∀ y ∈ names, y < s₀) ∧ s₀ + n ≤ st.vars ∧
    (∀ j ∈ (if e.isRec then e.id :: J else J), j < st.joins) ∧
    expArr A g (e.params.reverse ++ names) (if e.isRec then e.id :: J else J) st b = .ok (e.body, st') ∧
    ArrEnvR A (fun i => 0 < b.occ (i + n)) names ρa e.env ∧
    (TickBound.exp (if e.isRec then 0 :: cs else cs) b).2 < N ∧
    (e.isRec = true → (TickBound.exp (0 :: cs) b).1 < N) ∧
    cost = (if e.charged then 0 else (TickBound.exp (if e.isRec then 0 :: cs else cs) b).1 + 1)

inductive ArrJRel (A : Anf.Program) (N : Nat) (g : Anf.GlobalId) :
    List JoinId → List Nat → List Anf.JClo → List JEntry → Prop
  | nil : ArrJRel A N g [] [] [] []
  | cons {j : JoinId} {J : List JoinId} {cost : Nat} {cs : List Nat} {jc : Anf.JClo}
      {Ja : List Anf.JClo} {e : JEntry} {Jf : List JEntry} :
      ArrJRel A N g J cs Ja Jf → e.id = j → j ∉ J → ArrEntryR A N g J cs Ja jc e cost →
      ArrJRel A N g (j :: J) (cost :: cs) (jc :: Ja) (e :: Jf)

namespace ArrJRel

variable {N : Nat} {g : Anf.GlobalId}

theorem lookup {J : List JoinId} {cs : List Nat} {Ja : List Anf.JClo} {Jf : List JEntry}
    (h : ArrJRel A N g J cs Ja Jf) :
    ∀ {j : Nat} {j' : JoinId}, J[j]? = some j' →
      ∃ jc e, Ja[j]? = some jc ∧ lookupJ j' Jf = some (e, Jf.drop (j + 1)) ∧
        ArrEntryR A N g (J.drop (j + 1)) (cs.drop (j + 1)) (Ja.drop (j + 1)) jc e (cs.getD j 0) ∧
        ArrJRel A N g (J.drop (j + 1)) (cs.drop (j + 1)) (Ja.drop (j + 1)) (Jf.drop (j + 1)) ∧
        e.id = j' ∧ j' ∉ J.drop (j + 1) := by
  induction h with
  | nil => intro j j' hj; simp at hj
  | @cons j₀ J cost cs jc Ja e Jf hrest hid hnot hent ih =>
    intro j j' hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨jc, e, rfl, ?_, by simpa using hent, by simpa using hrest, hid, by simpa using hnot⟩
      simp [lookupJ, hid]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨jc', e', hjc, hl, hent', hrest', hid', hnot'⟩ := ih hj
      refine ⟨jc', e', by simpa using hjc, ?_, by simpa using hent', by simpa using hrest', hid', by simpa using hnot'⟩
      have hne : e.id ≠ j' := by
        rw [hid]
        intro e
        subst e
        exact hnot (List.mem_of_getElem? hj)
      simp only [lookupJ, hne, ↓reduceIte, List.drop_succ_cons]
      exact hl

theorem after {J : List JoinId} {cs : List Nat} {Ja : List Anf.JClo} {Jf : List JEntry}
    (h : ArrJRel A N g J cs Ja Jf) {jc : Anf.JClo} {e : JEntry} {cost : Nat}
    (he : ArrEntryR A N g J cs Ja jc e cost) (hnot : e.id ∉ J) :
    ArrJRel A N g (if e.isRec then e.id :: J else J) (if e.isRec then 0 :: cs else cs)
      (if e.isRec then jc :: Ja else Ja) (e.after Jf) := by
  unfold JEntry.after
  cases hr : e.isRec with
  | false => simpa using h
  | true =>
    simp only [↓reduceIte]
    obtain ⟨ρa, n, b, names, s₀, st, st', hjc, _, hps, hnm, hs₀, hjs, hlow, henv, hs, hd, _⟩ := he
    refine .cons h rfl hnot ⟨ρa, n, b, names, s₀, st, st', ?_, fun _ => rfl, hps, hnm, hs₀, ?_, ?_, henv,
      ?_, ?_, by simp⟩
    · simpa [hr] using hjc
    · simpa [hr] using hjs
    · simpa [hr] using hlow
    · simpa [hr] using hs
    · simpa [hr] using hd

end ArrJRel

structure ArrCorr (A : Anf.Program) (N a D : Nat) (ra : Result Anf.Val) (cf : Nat → Result Val) : Prop where
  ok : ∀ v, ra = .ok v → ∃ w, cf a = .ok w ∧ ArrVR A v w
  trap : ra = .trap → cf a = .trap
  res : ∀ f, ra = .resource f → cf a = .resource f
  tmo : ra = .timeout → ∀ k, N * k + D ≤ a → cf k = .timeout

namespace ArrCorr

variable {N a D : Nat} {ra : Result Anf.Val} {cf : Nat → Result Val}

theorem stuck (cf : Nat → Result Val) : ArrCorr A N a D .stuck cf where
  ok _ h := nomatch h; trap h := nomatch h; res _ h := nomatch h; tmo h := nomatch h

theorem okv {v : Anf.Val} {w : Val} (hvw : ArrVR A v w) (hc : cf a = .ok w) :
    ArrCorr A N a D (.ok v) cf where
  ok _ h := by cases h; exact ⟨w, hc, hvw⟩
  trap h := nomatch h; res _ h := nomatch h; tmo h := nomatch h

theorem trapv (hc : cf a = .trap) : ArrCorr A N a D .trap cf where
  ok _ h := nomatch h; trap _ := hc; res _ h := nomatch h; tmo h := nomatch h

theorem weaken {D' : Nat} (h : ArrCorr A N a D ra cf) (hD : D ≤ D') : ArrCorr A N a D' ra cf where
  ok := h.ok; trap := h.trap; res := h.res; tmo ht k hk := h.tmo ht k (by omega)

theorem congr {cf' : Nat → Result Val} (h : ArrCorr A N a D ra cf) (hc : ∀ k, cf' k = cf k) :
    ArrCorr A N a D ra cf' where
  ok v hv := by rw [hc]; exact h.ok v hv
  trap ht := by rw [hc]; exact h.trap ht
  res f hf := by rw [hc]; exact h.res f hf
  tmo ht k hk := by rw [hc]; exact h.tmo ht k hk

theorem ofEq {ra' : Result Anf.Val} (h : ArrCorr A N a D ra cf) (e : ra' = ra) :
    ArrCorr A N a D ra' cf := e ▸ h

theorem ofOption {α : Type} {o : Option α} {f : α → Result Anf.Val}
    (h : ∀ x, o = some x → ArrCorr A N a D (f x) cf) :
    ArrCorr A N a D ((Result.ofOption o).bind f) cf := by
  cases o with
  | none => exact stuck cf
  | some x => exact h x rfl

theorem bind (hN : 0 < N) {r : Result Anf.Val} {f : Anf.Val → Result Anf.Val}
    {c : Nat → Result Val} {g : Val → Nat → Result Val} (hc : ClockMono c) (h₁ : ArrCorr A N a 0 r c)
    (h₂ : ∀ v w, r = .ok v → c a = .ok w → ArrVR A v w → ArrCorr A N a D (f v) (g w)) :
    ArrCorr A N a D (r.bind f) (fun k => (c k).bind fun w => g w k) where
  ok v' hv' := by
    obtain ⟨v, hr, hf⟩ := Result.bind_eq_ok_iff.1 hv'
    obtain ⟨w, hw, hvw⟩ := h₁.ok v hr
    obtain ⟨w', hw', hvw'⟩ := (h₂ v w hr hw hvw).ok v' hf
    exact ⟨w', by simp only [hw, Result.bind_ok]; exact hw', hvw'⟩
  trap ht := by
    rcases Result.bind_eq_trap_iff.1 ht with hr | ⟨v, hr, hf⟩
    · simp only [h₁.trap hr]; rfl
    · obtain ⟨w, hw, hvw⟩ := h₁.ok v hr
      simp only [hw, Result.bind_ok]
      exact (h₂ v w hr hw hvw).trap hf
  res fl hr' := by
    rcases Result.bind_eq_resource_iff.1 hr' with hr | ⟨v, hr, hf⟩
    · simp only [h₁.res fl hr]; rfl
    · obtain ⟨w, hw, hvw⟩ := h₁.ok v hr
      simp only [hw, Result.bind_ok]
      exact (h₂ v w hr hw hvw).res fl hf
  tmo ht k hk := by
    rcases Result.bind_eq_timeout_iff.1 ht with hr | ⟨v, hr, hf⟩
    · simp only [h₁.tmo hr k (by omega)]; rfl
    · obtain ⟨w, hw, hvw⟩ := h₁.ok v hr
      have hka : k ≤ a := by
        have : k ≤ N * k := Nat.le_mul_of_pos_left k hN
        omega
      by_cases hck : c k = .timeout
      · simp only [hck]; rfl
      · rw [show c k = .ok w by rw [← hw]; exact (hc hka hck).symm, Result.bind_ok]
        exact (h₂ v w hr hw hvw).tmo hf k hk

theorem tick {r : Nat → Result Anf.Val} (hc : ClockMono cf)
    (h : ∀ a', a = a' + 1 → ArrCorr A N a' D (r a') cf) : ArrCorr A N a (D + 1) (later a r) cf := by
  cases a with
  | zero =>
    refine ⟨(fun _ h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), fun _ k hk => ?_⟩
    omega
  | succ a' =>
    have h' := h a' rfl
    refine ⟨fun v hv => ?_, fun ht => ?_, fun fl hr => ?_, fun ht k hk => h'.tmo ht k (by omega)⟩
    · obtain ⟨w, hw, hvw⟩ := h'.ok v hv
      exact ⟨w, hc.ok (Nat.le_succ a') hw, hvw⟩
    · rw [hc (Nat.le_succ a') (by rw [h'.trap ht]; simp)]; exact h'.trap ht
    · rw [hc (Nat.le_succ a') (by rw [h'.res fl hr]; simp)]; exact h'.res fl hr

theorem charge {r : Nat → Result Anf.Val} (hD : D < N)
    (h : ∀ a', a = a' + 1 → ArrCorr A N a' D (r a') cf) :
    ArrCorr A N a 0 (later a r) (fun k => later k cf) := by
  cases a with
  | zero =>
    refine ⟨(fun _ h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), fun _ k hk => ?_⟩
    have : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · have := Nat.mul_le_mul_left N h; omega
    subst this; rfl
  | succ a' =>
    have h' := h a' rfl
    refine ⟨fun v hv => h'.ok v hv, fun ht => h'.trap ht, fun fl hr => h'.res fl hr, fun ht k hk => ?_⟩
    cases k with
    | zero => rfl
    | succ k => exact h'.tmo ht k (by rw [Nat.mul_succ] at hk; omega)

theorem bindTail {m : Nat} {r : Result Anf.Val} (h : ArrCorr A N a 0 r cf) :
    ArrCorr A N a m (r.bind fun v => if m ≤ a then .ok v else .timeout) cf where
  ok v' hv' := by
    obtain ⟨v, hr, hf⟩ := Result.bind_eq_ok_iff.1 hv'
    split at hf
    · cases hf; exact h.ok _ hr
    · cases hf
  trap ht := by
    rcases Result.bind_eq_trap_iff.1 ht with hr | ⟨v, _, hf⟩
    · exact h.trap hr
    · split at hf <;> cases hf
  res fl hr' := by
    rcases Result.bind_eq_resource_iff.1 hr' with hr | ⟨v, _, hf⟩
    · exact h.res fl hr
    · split at hf <;> cases hf
  tmo ht k hk := by
    rcases Result.bind_eq_timeout_iff.1 ht with hr | ⟨v, _, hf⟩
    · exact h.tmo hr k (by omega)
    · split at hf
      · cases hf
      · omega

end ArrCorr

structure ArrSetting (A : Anf.Program) (F : Program) (N : Nat) : Prop where
  pos : 0 < N
  known : F.known = A.known
  ctors : F.ctors = A.ctors
  pins : pinsOk A = true
  noArrCtor : A.ctors.any (·.key == .arr) = false
  funs : ∀ {h : Anf.GlobalId} {gd : Anf.GDef}, A.global? h = some gd → h < A.size →
    ∃ fd, F.fun? h = some fd ∧ functionArr A h gd = .ok fd
  depth : ∀ {h : Anf.GlobalId} {gd : Anf.GDef}, A.global? h = some gd → h < A.size → tickDepth gd < N

theorem arrSetting_of {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) :
    ArrSetting A F (tickBound A) where
  pos := by unfold tickBound; fir_omega
  known := (lowerArr_fields h).2.2.2
  ctors := (lowerArr_fields h).2.2.1
  pins := (lowerArr_ok h).2.1
  noArrCtor := (lowerArr_ok h).2.2.1
  funs hg hs := lowerArr_fun h hg hs
  depth hg hs := tickDepth_lt hg hs

def ArrStmt (A : Anf.Program) (F : Program) (N a : Nat) : Prop :=
  ∀ (g : Anf.GlobalId) (e : Anf.Exp) (ρ : List Var) (J : List JoinId) (st : St) (c : Code) (st' : St)
    (cs : List Nat) (ρa : List Anf.Val) (ρf : Env) (Ja : List Anf.JClo) (Jf : List JEntry),
    expArr A g ρ J st e = .ok (c, st') → (∀ x ∈ ρ, x < st.vars) → (∀ j ∈ J, j < st.joins) →
    (TickBound.exp cs e).2 < N → ArrEnvR A (fun i => 0 < e.occ i) ρ ρa ρf → ArrJRel A N g J cs Ja Jf →
    ArrCorr A N a (TickBound.exp cs e).1 (Anf.eval A a ρa Ja e) (fun k => eval F k ρf Jf c)

theorem arrCall_corr {A : Anf.Program} {F : Program} {N a : Nat} (S : ArrSetting A F N)
    (ih : ∀ a' < a, ArrStmt A F N a') {h : Anf.GlobalId} {gd : Anf.GDef} (hg : A.global? h = some gd)
    (hs : h < A.size) {fd : Fun} (hfd : functionArr A h gd = .ok fd) {vs : List Anf.Val} {ws : List Val}
    (hvs : ArrVRs A vs ws) (hl : vs.length = gd.ps.length) :
    ArrCorr A N a 0 (Anf.callVal A a gd vs) (fun k => callFun F k fd ws) := by
  obtain ⟨st, hlow, hps⟩ := functionArr_ok hfd
  have hmap : fd.params.map (·.1) = List.range gd.ps.length := by rw [hps]; simp [Function.comp_def]
  have hwl : ws.length = fd.params.length := by rw [← hvs.length, hl, hps]; simp
  have hD := tickDepth_ge gd
  have hdep := S.depth hg hs
  unfold Anf.callVal callFun
  simp only [hl, hwl, hmap, ↓reduceIte]
  refine ArrCorr.charge (D := (TickBound.exp [] gd.body).1) (by fir_omega) fun a' ha => ?_
  refine ih a' (by fir_omega) h gd.body _ [] _ fd.body st [] vs.reverse _ [] [] hlow
    (fun x hx => by simpa using hx) (fun _ h => by cases h) (by fir_omega) ?_ .nil
  have := ArrEnvR.push (live := fun i => 0 < gd.body.occ i) (n := gd.ps.length) (ρ := [])
    (ρa := []) (ρf := .leaf) ⟨rfl, fun _ _ _ _ h => by simp at h⟩
    (ps := List.range gd.ps.length) List.nodup_range (fun _ _ h => by simp at h) (by simp) hvs hl
  simpa using this

theorem arrProjVal_rel {A : Anf.Program} {F : Program} {key : Key.CtorKey}
    {i : Nat} {v : Anf.Val} {w : Val} (h : ArrVR A v w) :
    (∀ v', Anf.projVal key i v = .ok v' → ∃ w', projVal F key i w = .ok w' ∧ ArrVR A v' w') ∧
      (Anf.projVal key i v = .stuck ∨ ∃ v', Anf.projVal key i v = .ok v') := by
  cases h with
  | lit _ => exact ⟨fun _ h => by simp [Anf.projVal] at h, .inl rfl⟩
  | box => exact ⟨fun _ h => by simp [Anf.projVal] at h, .inl rfl⟩
  | @con c info vs ws _ hi hvs _ =>
    unfold Anf.projVal
    by_cases hc : c = key
    · subst hc
      simp only [↓reduceIte]
      refine ⟨fun v' hv' => ?_, ?_⟩
      · cases hvi : vs[i]? with
        | none => rw [hvi] at hv'; cases hv'
        | some v'' =>
          rw [hvi] at hv'; cases hv'
          obtain ⟨w', hw', hvw'⟩ := hvs.get hvi
          exact ⟨w', by simp [projVal, Val.asCtor, ofKey_key hi, hw', Result.ofOption], hvw'⟩
      · cases vs[i]? with
        | none => exact .inl rfl
        | some v'' => exact .inr ⟨v'', rfl⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨(fun _ h => by cases h), .inl trivial⟩
  | @arr vs ws hvs =>
    unfold Anf.projVal
    by_cases hc : Key.CtorKey.arr = key
    · subst hc
      simp only [↓reduceIte]
      refine ⟨fun v' hv' => ?_, ?_⟩
      · cases hvi : vs[i]? with
        | none => rw [hvi] at hv'; cases hv'
        | some v'' =>
          rw [hvi] at hv'; cases hv'
          obtain ⟨w', hw', hvw'⟩ := hvs.get hvi
          exact ⟨w', by simp [projVal, Val.asCtor, arrInfo, hw', Result.ofOption], hvw'⟩
      · cases vs[i]? with
        | none => exact .inl rfl
        | some v'' => exact .inr ⟨v'', rfl⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨(fun _ h => by cases h), .inl trivial⟩

section ArrStep

variable {A : Anf.Program} {F : Program} {N a : Nat} (S : ArrSetting A F N)
  (ih : ∀ a' < a, ArrStmt A F N a')
include S ih

set_option maxHeartbeats 1000000 in
set_option linter.unusedSectionVars false in
mutual

theorem arrStep_exp (g : Anf.GlobalId) (e : Anf.Exp) (ρ : List Var) (J : List JoinId) (st : St)
    (c : Code) (st' : St) (cs : List Nat) (ρa : List Anf.Val) (ρf : Env) (Ja : List Anf.JClo)
    (Jf : List JEntry) (hlow : expArr A g ρ J st e = .ok (c, st')) (hρ : ∀ x ∈ ρ, x < st.vars)
    (hJ : ∀ j ∈ J, j < st.joins) (hs : (TickBound.exp cs e).2 < N)
    (henv : ArrEnvR A (fun i => 0 < e.occ i) ρ ρa ρf) (hjr : ArrJRel A N g J cs Ja Jf) :
    ArrCorr A N a (TickBound.exp cs e).1 (Anf.eval A a ρa Ja e) (fun k => eval F k ρf Jf c) := by
  match e with
  | .bind cc b e' =>
    have hs' : (TickBound.exp cs e').2 < N := hs
    have hD : (TickBound.exp cs (.bind cc b e')).1 = (TickBound.exp cs e').1 := rfl
    rw [hD, Anf.eval_bind]
    have hrest : ∀ (x : Var) (st₁ : St) (kc : Code) (v : Anf.Val) (w : Val),
        (∀ y ∈ ρ, y < x) → st₁.vars = x + 1 → st₁.joins = st.joins →
        expArr A g (x :: ρ) J st₁ e' = .ok (kc, st') → ArrVR A v w →
        ArrCorr A N a (TickBound.exp cs e').1 (Anf.eval A a (v :: ρa) Ja e')
          (fun k => eval F k (ρf.insert x w) Jf kc) := by
      intro x st₁ kc v w hx hv hj hk hvw
      have hρ' : ∀ y ∈ x :: ρ, y < st₁.vars := by
        intro y hy; rw [hv]
        rcases List.mem_cons.1 hy with h | h
        · exact h ▸ Nat.lt_succ_self x
        · exact Nat.lt_succ_of_lt (hx y h)
      have hJ' : ∀ j ∈ J, j < st₁.joins := by intro j hj'; rw [hj]; exact hJ j hj'
      have henv' : ArrEnvR A (fun i => 0 < e'.occ i) (x :: ρ) (v :: ρa) (ρf.insert x w) := by
        refine ArrEnvR.push1 (henv.mono fun i hi => ?_) (fun hm => Nat.lt_irrefl _ (hx x hm)) hvw
        simp only [Anf.Exp.occ]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_left _ _)
      exact arrStep_exp g e' (x :: ρ) J st₁ kc st' cs (v :: ρa) (ρf.insert x w) Ja Jf hk hρ' hJ' hs' henv' hjr
    cases b with
    | call h0 as =>
      obtain ⟨args, hargs, hsz, hcase⟩ := expArr_call hlow
      rw [Anf.evalBind_call, Result.bind_assoc]
      refine ArrCorr.ofOption fun gd hg => ?_
      rw [Result.bind_assoc]
      refine ArrCorr.ofOption fun vs hvs => ?_
      obtain ⟨ws, hws, hvws⟩ := arrAtoms_rel henv hargs (fun i hi => by simp only [Anf.Exp.occ, Anf.Bind.occ]; fir_omega) hvs
      obtain ⟨fd, hfd, hfun⟩ := S.funs hg hsz
      by_cases hl : vs.length = gd.ps.length
      · have hcall := arrCall_corr S ih hg hsz hfun hvws hl
        rcases hcase with ⟨htop, rfl, rfl⟩ | ⟨htop, kc, hk, rfl⟩
        · obtain ⟨hcs, hev⟩ := returnsTop_spec (A := A) (tailCall_returnsTop htop)
          rw [hcs]
          refine (ArrCorr.bindTail hcall).ofEq (Result.bind_congr _ fun v => hev a v ρa Ja) |>.congr fun k => ?_
          rw [eval_tcall, hws]
          exact evalCall_of F k hfd ws
        · refine (ArrCorr.bind S.pos (callFun_mono F fd ws) hcall fun v w _ _ hvw =>
            hrest _ _ kc v w hρ (by simp) (by simp) hk hvw).congr fun k => ?_
          rw [eval_bindCall, hws]
          simp only [Result.ofOption, Result.bind_ok]
          rw [evalCall_of F k hfd ws]
      · simp only [Anf.callVal, hl, ↓reduceIte]; exact ArrCorr.stuck _
    | glob h0 =>
      obtain ⟨hsz, hd, hg, hps, hcase⟩ := expArr_glob hlow
      rw [Anf.evalBind_glob, hg]
      simp only [Result.ofOption, Result.bind_ok]
      rw [globVal_eq hps]
      obtain ⟨fd, hfd, hfun⟩ := S.funs hg hsz
      have hcall := arrCall_corr S ih hg hsz hfun (vs := []) (ws := []) .nil (by simp [hps])
      rcases hcase with ⟨htop, rfl, rfl⟩ | ⟨htop, kc, hk, rfl⟩
      · obtain ⟨hcs, hev⟩ := returnsTop_spec (A := A) htop
        rw [hcs]
        refine (ArrCorr.bindTail hcall).ofEq (Result.bind_congr _ fun v => hev a v ρa Ja) |>.congr fun k => ?_
        rw [eval_tcall]
        exact evalCall_of F k hfd []
      · refine (ArrCorr.bind S.pos (callFun_mono F fd []) hcall fun v w _ _ hvw =>
          hrest _ _ kc v w hρ (by simp) (by simp) hk hvw).congr fun k => ?_
        rw [eval_bindCall]
        simp only [evalArgs, Result.ofOption, Result.bind_ok]
        rw [evalCall_of F k hfd []]
    | atom a0 =>
      obtain ⟨arg, kc, harg, hk, rfl⟩ := expArr_atom hlow
      rw [Anf.evalBind_atom]
      refine ArrCorr.ofOption fun v hv => ?_
      obtain ⟨w, hw, hvw⟩ := arrAtom_rel henv harg (fun i hi => by simp only [Anf.Exp.occ, Anf.Bind.occ]; fir_omega) hv
      refine (hrest _ _ kc v w hρ (by simp) (by simp) hk hvw).congr fun k => ?_
      rw [eval_bind_arg, evalRhs_arg, hw]
      rfl
    | con key as =>
      obtain ⟨args, info, kc, hargs, hi, hal, hk, rfl⟩ := expArr_con hlow
      rw [Anf.evalBind_con, Result.bind_assoc]
      refine ArrCorr.ofOption fun vs hvs => ?_
      obtain ⟨ws, hws, hvws⟩ := arrAtoms_rel henv hargs (fun i hi => by simp only [Anf.Exp.occ, Anf.Bind.occ]; fir_omega) hvs
      have hwl : ws.length = info.arity := by
        rw [← hvws.length, Anf.evalAtoms_length _ hvs, hal]
      simp only [Result.bind_ok]
      refine (hrest _ _ kc _ _ hρ (by simp) (by simp) hk (.con (ofKey_ne_arr S.noArrCtor hi) hi hvws hwl)).congr fun k => ?_
      rw [eval_bind_ctor, evalRhs_ctor, hws]
      simp [Result.ofOption, hwl]
    | proj key i a0 =>
      obtain ⟨y, pre, st₁, kc, hav, hk, rfl⟩ := expArr_proj hlow
      rw [Anf.evalBind_proj, Result.bind_assoc]
      refine ArrCorr.ofOption fun v hv => ?_
      rcases atomVar_inv hav with ⟨j, rfl, hy, rfl, rfl⟩ | ⟨arg, hnv, harg, rfl, rfl, rfl⟩
      · obtain ⟨w, hw, hvw⟩ := henv.2 j y v (by simp only [Anf.Exp.occ, Anf.Bind.occ, Anf.Atom.occ, beq_self_eq_true, ↓reduceIte]; fir_omega)
          hy hv
        obtain ⟨hpv, hcases⟩ := arrProjVal_rel (F := F) (key := key) (i := i) hvw
        rcases hcases with hst | ⟨v', hv'⟩
        · rw [hst]; exact ArrCorr.stuck _
        · rw [hv', Result.bind_ok]
          obtain ⟨w', hw', hvw'⟩ := hpv v' hv'
          refine (hrest _ _ kc v' w' hρ (by simp) (by simp) hk hvw').congr fun k => ?_
          simp only [id]
          rw [eval_bind_proj, evalRhs_proj, hw]
          simp only [Result.ofOption, Result.bind_ok, hw']
      · have : Anf.projVal key i v = .stuck := by
          cases a0 with
          | var j => exact absurd rfl (hnv j)
          | lit l => simp only [Anf.Atom.eval, Option.some.injEq] at hv; subst hv; rfl
          | box => simp only [Anf.Atom.eval, Option.some.injEq] at hv; subst hv; rfl
        rw [this]
        exact ArrCorr.stuck _
    | prim p as =>
      obtain ⟨args, kc, hargs, hb, hk, rfl⟩ := expArr_prim hlow
      rw [Anf.evalBind_prim, Result.bind_assoc]
      refine ArrCorr.ofOption fun vs hvs => ?_
      obtain ⟨ws, hws, hvws⟩ := arrAtoms_rel henv hargs (fun i hi => by simp only [Anf.Exp.occ, Anf.Bind.occ]; fir_omega) hvs
      obtain ⟨hpv, htr, hcases⟩ := arrPrimResult_rel S.known S.ctors S.pins S.noArrCtor hb hvws
      rcases hcases with hst | htrap | ⟨v, hv⟩
      · rw [hst]; exact ArrCorr.stuck _
      · rw [htrap]
        refine ArrCorr.trapv ?_
        rw [eval_bind_prim, evalRhs_prim, hws]
        simp only [Result.ofOption, Result.bind_ok, htr htrap]
        rfl
      · rw [hv, Result.bind_ok]
        obtain ⟨w, hw, hvw⟩ := hpv v hv
        refine (hrest _ _ kc v w hρ (by simp) (by simp) hk hvw).congr fun k => ?_
        rw [eval_bind_prim, evalRhs_prim, hws]
        simp only [Result.ofOption, Result.bind_ok, hw]
    | app f as => exact (expArr_app hlow).elim
    | fn ps b' => exact (expArr_fn hlow).elim
  | .join n r b e' =>
    obtain ⟨st₀, body, st₁, kc, h₀v, h₀j, hb, hk, rfl⟩ := expArr_join hlow
    have g₀₁ := expArr_grows hb
    rw [Anf.eval_join']; simp only [eval_jp]
    have hD : (TickBound.exp cs (.join n r b e')).1 =
        (TickBound.exp (((TickBound.exp (if r then 0 :: cs else cs) b).1 + 1) :: cs) e').1 := rfl
    have hsj : (TickBound.exp cs (.join n r b e')).2 =
        max (max (TickBound.exp (if r then 0 :: cs else cs) b).2
          (TickBound.exp (((TickBound.exp (if r then 0 :: cs else cs) b).1 + 1) :: cs) e').2)
          (if r then (TickBound.exp (if r then 0 :: cs else cs) b).1 else 0) := rfl
    rw [hD]
    have hv₁ := g₀₁.1
    have hj₁ := g₀₁.2
    have hρ₁ : ∀ x ∈ ρ, x < st₁.vars := fun x hx => by have := hρ x hx; fir_omega
    have hJ₁ : ∀ j ∈ st.joins :: J, j < st₁.joins := by
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · fir_omega
      · have := hJ j hj; fir_omega
    have hJ₀ : ∀ j ∈ (if r then st.joins :: J else J), j < st₀.joins := by
      intro j hj
      cases r
      · simp only [Bool.false_eq_true, ↓reduceIte] at hj; have := hJ j hj; fir_omega
      · simp only [↓reduceIte] at hj
        rcases List.mem_cons.1 hj with rfl | hj
        · fir_omega
        · have := hJ j hj; fir_omega
    have hsb : (TickBound.exp (if r then 0 :: cs else cs) b).2 < N := by fir_omega
    have hdb : r = true → (TickBound.exp (0 :: cs) b).1 < N := by
      intro hr; subst hr; simp only [↓reduceIte] at hsj ⊢; fir_omega
    have hent : ArrEntryR A N g J cs Ja (.mk ρa Ja n b r)
        { id := st.joins, charged := false, env := ρf, params := List.range' st.vars n, body := body
          isRec := r } ((TickBound.exp (if r then 0 :: cs else cs) b).1 + 1) :=
      ⟨ρa, n, b, ρ, st.vars, st₀, st₁, rfl, (fun h => by cases h), rfl, hρ, (by fir_omega), hJ₀, hb,
        henv.mono (fun i hi => by simp only [Anf.Exp.occ]; fir_omega), hsb, hdb, (by simp)⟩
    exact arrStep_exp g e' ρ (st.joins :: J) st₁ kc st' _ ρa _ (.mk ρa Ja n b r :: Ja) _ hk hρ₁ hJ₁
      (by fir_omega) (henv.mono fun i hi => by simp only [Anf.Exp.occ]; fir_omega)
      (.cons hjr rfl (fun hm => Nat.lt_irrefl _ (hJ _ hm)) hent)
  | .jump j as =>
    obtain ⟨args, j', hargs, hj, rfl, rfl⟩ := expArr_jump hlow
    obtain ⟨jc, ent, hjc, hlk, hent, hrest, hid, hnot⟩ := hjr.lookup hj
    have hD : (TickBound.exp cs (.jump j as)).1 = cs.getD j 0 := rfl
    rw [hD, Anf.eval_jump, hjc]
    simp only [Result.ofOption, Result.bind_ok]
    obtain ⟨ρa', n, b, names, s₀, stb, stb', rfl, hch, hps, hnm, hs₀, hjs, hlowb, henvb, hsb, hdb, hcost⟩ :=
      hent
    cases hvs : Anf.evalAtoms ρa as with
    | none => exact ArrCorr.stuck _
    | some vs =>
      simp only [Result.bind_ok]
      obtain ⟨ws, hws, hvws⟩ := arrAtoms_rel henv hargs (fun i hi => by simpa [Anf.Exp.occ] using hi) hvs
      have hfir : ∀ k, eval F k ρf Jf (.jmp j' args) = jumpTo F k ent (Jf.drop (j + 1)) ws := fun k =>
        eval_jmp_of F k ρf Jf hlk hws
      simp only [Anf.jumpTo]
      by_cases hn : vs.length = n
      · simp only [hn, ↓reduceIte]
        have hwl : ws.length = ent.params.length := by rw [← hvws.length, hn, hps]; simp
        have hnot' : ent.id ∉ J.drop (j + 1) := by rw [hid]; exact hnot
        have hbody : ∀ a', a' < a → ArrCorr A N a' (TickBound.exp (if ent.isRec then 0 :: cs.drop (j + 1)
              else cs.drop (j + 1)) b).1
            (Anf.eval A a' (vs.reverse ++ ρa') (if ent.isRec then .mk ρa' (Ja.drop (j + 1)) n b ent.isRec ::
              Ja.drop (j + 1) else Ja.drop (j + 1)) b)
            (fun k => eval F k (bindAll ent.env ent.params ws) (ent.after (Jf.drop (j + 1))) ent.body) := by
          intro a' ha'
          have hρb : ∀ x ∈ ent.params.reverse ++ names, x < stb.vars := by
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · rw [hps] at hx; simp at hx; fir_omega
            · have := hnm x hx; fir_omega
          have henvb' : ArrEnvR A (fun i => 0 < b.occ i) (ent.params.reverse ++ names) (vs.reverse ++ ρa')
              (bindAll ent.env ent.params ws) := by
            rw [hps]
            refine henvb.push List.nodup_range' (fun p hp hpn => ?_) (by simp) hvws hn
            have := hnm p hpn; simp at hp; fir_omega
          have hjrb := hrest.after (cost := cs.getD j 0) ⟨ρa', n, b, names, s₀, stb, stb', rfl, hch, hps, hnm,
            hs₀, hjs, hlowb, henvb, hsb, hdb, hcost⟩ hnot'
          exact ih a' ha' g b (ent.params.reverse ++ names) (if ent.isRec then ent.id :: J.drop (j + 1)
            else J.drop (j + 1)) stb ent.body stb' _ (vs.reverse ++ ρa') _ _ _ hlowb hρb hjs hsb henvb' hjrb
        cases hc : ent.charged with
        | true =>
          have hr := hch hc
          rw [hcost, hc]
          simp only [↓reduceIte]
          have hdb' : (TickBound.exp (if ent.isRec then 0 :: cs.drop (j + 1) else cs.drop (j + 1)) b).1 < N := by
            rw [hr]; exact hdb hr
          refine (ArrCorr.charge hdb' fun a' ha => hbody a' (by fir_omega)).congr fun k => ?_
          rw [hfir]; unfold jumpTo; simp only [hwl, hc, ↓reduceIte]
        | false =>
          rw [hcost, hc]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (ArrCorr.tick (eval_mono F _ _ _) fun a' ha => hbody a' (by fir_omega)).congr fun k => ?_
          rw [hfir]; unfold jumpTo; simp only [hwl, hc, Bool.false_eq_true, ↓reduceIte]
      · simp only [hn, ↓reduceIte]; exact ArrCorr.stuck _
  | .case x alts d =>
    obtain ⟨y, pre, st₁, alts', st₂, d', hav, has, hd, rfl⟩ := expArr_case hlow
    have g₀ := atomVar_grows hav
    have hD : TickBound.exp cs (.case x alts d) =
        TickBound.maxPair (TickBound.alts' cs alts) (TickBound.opt cs d) := rfl
    rw [hD] at hs ⊢
    rw [Anf.eval_case]
    refine ArrCorr.ofOption fun v hv => ?_
    obtain ⟨ρf₁, w, hρf₁, hw, hvw, henv₁, hy⟩ : ∃ ρf₁ w, (∀ k, eval F k ρf Jf (pre (.case y alts' d')) =
          eval F k ρf₁ Jf (.case y alts' d')) ∧ ρf₁.get? y = some w ∧ ArrVR A v w ∧
        ArrEnvR A (fun i => 0 < Anf.Exp.altsOcc i alts + Anf.Exp.optOcc i d) ρ ρa ρf₁ ∧ y < st₁.vars := by
      rcases atomVar_inv hav with ⟨i, rfl, hyi, rfl, rfl⟩ | ⟨arg, hnv, harg, rfl, rfl, rfl⟩
      · obtain ⟨w, hw, hvw⟩ := henv.2 i y v (by simp only [Anf.Exp.occ, Anf.Atom.occ, beq_self_eq_true, ↓reduceIte]; fir_omega) hyi hv
        exact ⟨ρf, w, fun _ => rfl, hw, hvw, henv.mono fun i hi => by simp only [Anf.Exp.occ]; fir_omega,
          hρ y (List.mem_of_getElem? hyi)⟩
      · obtain ⟨w, hw, hvw⟩ := arrAtom_rel henv harg (fun i hi => by
          cases x with
          | var j => exact absurd rfl (hnv j)
          | _ => simp [Anf.Atom.occ] at hi) hv
        refine ⟨ρf.insert st.vars w, w, fun k => ?_, by simp [Src.NatMap.get?_insert_self], hvw,
          (henv.mono fun i hi => by simp only [Anf.Exp.occ]; fir_omega).insert
            (fun hm => Nat.lt_irrefl _ (hρ _ hm)) w, by simp⟩
        rw [eval_bind_arg, evalRhs_arg, hw]
        rfl
    refine ArrCorr.congr ?_ fun k => (hρf₁ k).trans (eval_case F k ρf₁ Jf y alts' d')
    simp only [hw, Result.ofOption, Result.bind_ok, S.known]
    obtain ⟨hsome, hnone⟩ := arrVR_asCtor_rel (K := A.known) hvw
    cases hac : v.asCtor A.known with
    | none => simp only [hnone hac]; exact ArrCorr.stuck _
    | some cf =>
      obtain ⟨c, vs⟩ := cf
      obtain ⟨ws, hws, hvws⟩ := hsome c vs hac
      simp only [hws]
      exact arrStep_alts g alts d ρ J y st₁ st₂ st' alts' d' cs ρa ρf₁ Ja Jf c vs w ws has hd
        (fun x hx => by have := hρ x hx; exact Nat.lt_of_lt_of_le this g₀.1) hy
        (fun j hj => by have := hJ j hj; exact Nat.lt_of_lt_of_le this g₀.2) hs henv₁ hjr hw
        (by rw [S.known]; exact hws) hvws (fun info hi => arrVR_asCtor_arity S.pins S.noArrCtor hvw hac hi)
  | .ret a0 =>
    obtain ⟨arg, harg, rfl, rfl⟩ := expArr_ret hlow
    rw [Anf.eval_ret']
    cases hv : a0.eval ρa with
    | none => exact ArrCorr.stuck _
    | some v =>
      obtain ⟨w, hw, hvw⟩ := arrAtom_rel henv harg (fun i hi => by simpa [Anf.Exp.occ] using hi) hv
      exact ArrCorr.okv hvw (by rw [eval_ret, hw]; rfl)
  | .tick e' =>
    have hlow' := expArr_tick hlow
    have hD : (TickBound.exp cs (.tick e')).1 = (TickBound.exp cs e').1 + 1 := rfl
    have hs' : (TickBound.exp cs e').2 < N := hs
    rw [hD, Anf.eval_tick]
    exact ArrCorr.tick (eval_mono F _ _ _) fun a' ha =>
      ih a' (by fir_omega) g e' ρ J st c st' cs ρa ρf Ja Jf hlow' hρ hJ hs' henv hjr
  | .trap =>
    obtain ⟨rfl, rfl⟩ := expArr_trap hlow
    rw [Anf.eval_trap']
    exact ArrCorr.trapv (eval_trap F a ρf Jf)
termination_by sizeOf e
decreasing_by all_goals simp_wf <;> fir_omega

theorem arrStep_alts (g : Anf.GlobalId) (alts : List Anf.Alt) (d : Option Anf.Exp) (ρ : List Var)
    (J : List JoinId) (y : Var) (st₁ st₂ st' : St) (alts' : List Alt) (d' : Option Code) (cs : List Nat)
    (ρa : List Anf.Val) (ρf : Env) (Ja : List Anf.JClo) (Jf : List JEntry) (c : Key.CtorKey)
    (vs : List Anf.Val) (wv : Val) (ws : List Val)
    (has : expsArr A g ρ J y st₁ alts = .ok (alts', st₂)) (hd : optArr A g ρ J st₂ d = .ok (d', st'))
    (hρ : ∀ x ∈ ρ, x < st₁.vars) (hy : y < st₁.vars) (hJ : ∀ j ∈ J, j < st₁.joins)
    (hs : (TickBound.maxPair (TickBound.alts' cs alts) (TickBound.opt cs d)).2 < N)
    (henv : ArrEnvR A (fun i => 0 < Anf.Exp.altsOcc i alts + Anf.Exp.optOcc i d) ρ ρa ρf)
    (hjr : ArrJRel A N g J cs Ja Jf) (hwv : ρf.get? y = some wv) (hac : wv.asCtor F.known = some (c, ws))
    (hvws : ArrVRs A vs ws) (har : ∀ info, CtorInfo.ofKey A.ctors c = some info → vs.length = info.arity) :
    ArrCorr A N a (TickBound.maxPair (TickBound.alts' cs alts) (TickBound.opt cs d)).1
      (Anf.evalAlts A a ρa Ja c vs alts d) (fun k => evalAlts F k ρf Jf c alts' d') := by
  match alts, d with
  | [], none =>
    obtain ⟨rfl, _⟩ := expsArr_nil has
    rw [Anf.evalAlts_nil]
    exact ArrCorr.stuck _
  | [], some e =>
    obtain ⟨rfl, hst⟩ := expsArr_nil has
    rw [hst] at hd
    rw [Anf.evalAlts_nil]
    obtain ⟨ce, hce, rfl⟩ := optArr_some hd
    have hDs : TickBound.maxPair (TickBound.alts' cs []) (TickBound.opt cs (some e)) =
        (max 0 (TickBound.exp cs e).1, max 0 (TickBound.exp cs e).2) := rfl
    rw [hDs] at hs ⊢
    refine (arrStep_exp g e ρ J st₁ ce st' cs ρa ρf Ja Jf hce hρ hJ (by fir_omega)
      (henv.mono fun i hi => by simp only [Anf.Exp.altsOcc, Anf.Exp.optOcc]; fir_omega) hjr).weaken
      (by fir_omega) |>.congr fun k => ?_
    rw [evalAlts_nil]
  | .mk key n body :: rest, d =>
    obtain ⟨hn, b, st₃, rest', hb, hr, rfl⟩ := expsArr_cons has
    have g₃ := expArr_grows hb
    have hfv := St.freshN_vars st₁ n
    have hfj := St.freshN_joins st₁ n
    have hDs : TickBound.maxPair (TickBound.alts' cs (.mk key n body :: rest)) (TickBound.opt cs d) =
        TickBound.maxPair (TickBound.maxPair (TickBound.exp cs body) (TickBound.alts' cs rest))
          (TickBound.opt cs d) := rfl
    rw [hDs] at hs ⊢
    simp only [TickBound.maxPair] at hs ⊢
    rw [Anf.evalAlts_cons]
    by_cases hkc : key = c
    · subst hkc
      obtain ⟨info, hi, hia⟩ : ∃ info, CtorInfo.ofKey A.ctors key = some info ∧ info.arity = n := by
        cases hk : CtorInfo.ofKey A.ctors key with
        | none => rw [hk] at hn; cases hn
        | some info => rw [hk] at hn; exact ⟨info, rfl, by simpa using hn⟩
      have hvl : vs.length = n := by rw [har info hi, hia]
      simp only [hvl, and_self, ↓reduceIte]
      obtain ⟨ρf', hrun, hkeep, hset⟩ := projections_run F (body := body) hac Jf b
        (List.range' st₁.vars n) 0 ρf hwv (by intro hm; simp only [List.mem_range'] at hm; fir_omega)
        List.nodup_range' (by rw [← hvws.length]; simp [hvl])
      refine (arrStep_exp g body _ J _ b st₃ cs (vs.reverse ++ ρa) ρf' Ja Jf hb (fun x hx => ?_)
        (fun j hj => by simpa using hJ j hj) (by fir_omega) ?_ hjr).weaken ?_ |>.congr fun k => ?_
      · rcases List.mem_append.1 hx with hx | hx
        · simp at hx; simp; fir_omega
        · have := hρ x hx; simp; fir_omega
      · refine ArrEnvR.arm (n := n) (henv.mono fun i hi => by
            simp only [Anf.Exp.altsOcc]; fir_omega) (fun x hx hxr => ?_) (by simp) hvws hvl
          hkeep fun j x hj hl => ?_
        · have := hρ x hxr; simp at hx; fir_omega
        · rw [hset j x hj (by simpa using hl)]
          simp
      · fir_omega
      · simp only [evalAlts_cons, ↓reduceIte, hrun]
    · simp only [show (key = c ∧ n = vs.length) = False from eq_false (fun h => hkc h.1), ↓reduceIte]
      refine (arrStep_alts g rest d ρ J y st₃ st₂ st' rest' d' cs ρa ρf Ja Jf c vs wv ws hr hd
        (fun x hx => by have := hρ x hx; have := g₃.1; fir_omega) (by have := g₃.1; fir_omega)
        (fun j hj => by have := hJ j hj; have := g₃.2; fir_omega) (by simp only [TickBound.maxPair] at hs ⊢; fir_omega)
        (henv.mono fun i hi => by simp only [Anf.Exp.altsOcc] at hi ⊢; fir_omega) hjr hwv hac
        hvws har).weaken (by simp [TickBound.maxPair]; fir_omega) |>.congr fun k => ?_
      simp only [evalAlts_cons, hkc, ↓reduceIte]
termination_by sizeOf alts + sizeOf d
decreasing_by all_goals simp_wf <;> fir_omega

end

end ArrStep

theorem arrStmt {A : Anf.Program} {F : Program} {N : Nat} (S : ArrSetting A F N) :
    ∀ a, ArrStmt A F N a := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih => exact fun g e ρ J st c st' cs ρa ρf Ja Jf =>
      arrStep_exp S ih g e ρ J st c st' cs ρa ρf Ja Jf

/-! ## Section 6: Runs, `convertArr_correct`, and `lowerArr_refines` -/

theorem arrRun_sim {F : Program} (h : lowerArr A = .ok F) {g : Anf.GlobalId} (hs : g < A.size)
    {gd : Anf.GDef} (hg : A.global? g = some gd) {xs : List Anf.Val} {ws : List Val}
    (hvs : ArrVRs A xs ws) (hl : xs.length = gd.ps.length) :
    Sim (ArrVR A) (fun k => tickBound A * (k + 1)) (fun k => Anf.run A k g xs) (fun k => run F k g ws) := by
  have S := arrSetting_of h
  obtain ⟨fd, hfd, hfun⟩ := S.funs hg hs
  have hc : ∀ a, ArrCorr A (tickBound A) a 0 (Anf.run A a g xs) (fun k => run F k g ws) := by
    intro a
    have := arrCall_corr S (fun a' _ => arrStmt S a') hg hs hfun hvs hl (a := a)
    rw [anf_run_eq hg hl]
    exact this.congr fun k => by rw [run_eq, evalCall_of F k hfd ws]
  refine ⟨fun k hk => ⟨k, ?_⟩, fun k hk => .inl ((hc _).tmo hk k (by
    rw [Nat.mul_succ]; omega))⟩
  cases hr : Anf.run A k g xs with
  | ok v =>
    obtain ⟨w, hw, hvw⟩ := (hc k).ok v hr
    rw [hw]; exact .ok hvw
  | timeout => exact absurd hr hk
  | resource f => rw [(hc k).res f hr]; exact .resource f
  | trap => rw [(hc k).trap hr]; exact .trap
  | stuck => exact .stuck

theorem arrRun_ok {F : Program} (h : lowerArr A = .ok F) {g : Anf.GlobalId} (hs : g < A.size)
    {gd : Anf.GDef} (hg : A.global? g = some gd) {xs : List Anf.Val} {ws : List Val}
    (hvs : ArrVRs A xs ws) (hl : xs.length = gd.ps.length) {k : Nat} {v : Anf.Val}
    (hv : Anf.run A k g xs = .ok v) :
    ∃ w, run F k g ws = .ok w ∧ ArrVR A v w := by
  have S := arrSetting_of h
  obtain ⟨fd, hfd, hfun⟩ := S.funs hg hs
  have hc := arrCall_corr S (fun a' _ => arrStmt S a') hg hs hfun hvs hl (a := k)
  rw [anf_run_eq hg hl] at hv
  obtain ⟨w, hw, hvw⟩ := hc.ok v hv
  exact ⟨w, by rw [run_eq, evalCall_of F k hfd ws]; exact hw, hvw⟩

theorem arrVRs_lits (ns : List Nat) :
    ArrVRs A (ns.map fun n => Anf.Val.lit (.nat n)) (litArgs ns) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons (.lit _) ih

theorem applyN_arrVR {v : Anf.Val} {w : Val} (h : ArrVR A v w) {k : Nat} {xs : List Anf.Val}
    (hxs : xs ≠ []) : Anf.applyN A k v xs = .stuck := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons x rest =>
    refine Anf.applyN_not_clos A k v x rest fun ρ n b got e => ?_
    subst e
    cases h

/-- **`Fir.lowerArr` refines**: every array-admitting Anf program accepted by `Fir.lowerArr`
refines Anf on every root and every `Nat` input list (`Sem.Refines A F`). -/
theorem lowerArr_refines {F : Program} (h : lowerArr A = .ok F) : Sem.Refines A F := by
  refine Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i => ⟨fun k => tickBound A * (k + 1), ?_⟩
  obtain ⟨r, ns⟩ := i
  show Sim _ _ (Anf.anfRun A (r, ns)) (firRun F (r, ns))
  have hex := (lowerArr_fields h).2.1
  unfold Anf.anfRun firRun
  simp only [hex]
  cases hr : A.roots[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some g =>
    simp only
    have hs := (lowerArr_ok h).2.2.2.1 g (List.mem_of_getElem? hr)
    obtain ⟨gd, hg⟩ := lowerArr_global h hs
    obtain ⟨fd, hfd, hfun⟩ := (arrSetting_of h).funs hg hs
    obtain ⟨st, -, hps⟩ := functionArr_ok hfun
    have hn : fd.params.length = gd.ps.length := by rw [hps]; simp
    simp only [hfd, hn]
    have hobs : ∀ v w, ArrVR A v w → Lang.ObsEq (S := Anf.Program) (T := Program) v w :=
      fun _ _ h => arrVR_obs h
    by_cases he : ns.length = gd.ps.length
    · simp only [Sem.entryRun, he, ↓reduceIte]
      exact (arrRun_sim h hs hg (arrVRs_lits ns) (by simpa using he)).mono hobs
    · by_cases hlt : ns.length < gd.ps.length
      · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
        obtain ⟨p, ps, hps'⟩ : ∃ p ps, gd.ps = p :: ps := by
          cases hq : gd.ps with
          | nil => rw [hq] at hlt; simp at hlt
          | cons p ps => exact ⟨p, ps, rfl⟩
        have hclos : ∀ k, Anf.run A k g (ns.map fun n => .lit (.nat n)) =
            Anf.applyN A k (.clos [] gd.ps.length gd.body []) (ns.map fun n => .lit (.nat n)) := by
          intro k
          rw [Anf.run_eq, Anf.evalBind_glob, hg]
          simp only [Result.ofOption, Result.bind_ok, Anf.globVal, hps']
        by_cases hnil : ns = []
        · subst hnil
          simp only [↓reduceIte]
          refine (Sim.okConst (a := Anf.Val.clos [] gd.ps.length gd.body []) (b := Val.erased)
            (R := Lang.ObsEq (S := Anf.Program) (T := Program)) rfl).ofEq ?_ (fun _ => rfl)
          intro k; rw [hclos k]; simp [Anf.applyN_nil']
        · simp only [hnil, ↓reduceIte]
          obtain ⟨n₀, ns', rfl⟩ : ∃ n₀ ns', ns = n₀ :: ns' := by
            cases ns with
            | nil => exact absurd rfl hnil
            | cons n₀ ns' => exact ⟨n₀, ns', rfl⟩
          refine (Sim.laterConst
            (a := Anf.Val.clos [] gd.ps.length gd.body ((n₀ :: ns').map fun n => .lit (.nat n)))
            (b := Val.erased) (R := Lang.ObsEq (S := Anf.Program) (T := Program)) rfl
            (fun k hk => absurd hk (Nat.pos_iff_ne_zero.1
              (Nat.mul_pos (arrSetting_of h).pos (Nat.succ_pos k))))).ofEq ?_ (fun _ => rfl)
          intro k
          rw [hclos k, List.map_cons, Anf.applyN_clos]
          cases k with
          | zero => rfl
          | succ k =>
            simp only [IxCC.Sem.later_succ, List.length_nil, List.length_cons, Nat.zero_add,
              List.nil_append]
            have : 0 < gd.ps.length := by rw [hps']; simp
            simp only [List.length_cons] at hlt
            simp [this, hlt]
      · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
        have hgt : gd.ps.length < ns.length := by omega
        have hxs : gd.ps.length < (ns.map fun n => Anf.Val.lit (.nat n)).length := by simpa using hgt
        refine Sim.bindStuck (arrRun_sim h hs hg ((arrVRs_lits ns).take gd.ps.length) (by simp; omega))
          (fun k v hv => ?_) |>.ofEq (fun k => anf_run_over hg hxs) (fun k => ?_)
        · obtain ⟨w, -, hvw⟩ := arrRun_ok h hs hg ((arrVRs_lits ns).take gd.ps.length) (by simp; omega) hv
          exact applyN_arrVR hvw (by simp; omega)
        · simp only [litArgs, List.map_take]

theorem lowerArr_refines_traced {F : Program} (h : lowerArr A = .ok F) : Sem.TRefines A F :=
  Sem.Refines.ofPure (lowerArr_refines h)

def lowerArrPass : Sem.Transform Anf.Program Program where
  name := "Fir.lowerArr"
  pre _ := True
  run A _ := (lowerArr A).mapError (·.render)
  post F := ∃ A, lowerArr A = .ok F
  correct A _ F _ h := by
    have hl : lowerArr A = .ok F := by
      cases hl : lowerArr A with
      | error e => simp [hl, Except.mapError] at h
      | ok F' => simp only [hl, Except.mapError, Except.ok.injEq] at h; subst h; rfl
    exact ⟨⟨A, hl⟩, lowerArr_refines hl⟩

def lowerArrTPass : Sem.TTransform Anf.Program Program := lowerArrPass.lift

end IxCC.Fir.Proof

namespace IxCC.Fir

open IxCC.Sem (Sim TSim)
open IxCC.Fir.Proof

/-- **`Fir.convertArr_correct`**: for any Anf program `Fir.lowerArr` accepts (including all 12
array primitives `Lam.Prim.arr`), related values observe the same, every root is a global below
the size, and from every global, on related arguments of its arity, Fir simulates Anf with the
tick bound's clock map `k ↦ N · (k + 1)`, `N = Fir.tickBound A`. -/
theorem convertArr_correct {A : Anf.Program} {F : Program} (h : lowerArr A = .ok F) :
    (∀ v w, ArrVR A v w → Anf.obsV v = obsV w) ∧ F.exports = A.roots ∧ (∀ r ∈ A.roots, r < A.size) ∧
      ∀ g gd, g < A.size → A.global? g = some gd → ∀ xs ws, ArrVRs A xs ws → xs.length = gd.ps.length →
        Sim (ArrVR A) (fun k => tickBound A * (k + 1)) (fun k => Anf.run A k g xs) (fun k => run F k g ws) :=
  ⟨fun _ _ hvw => arrVR_obs hvw, (lowerArr_fields h).2.1, (lowerArr_ok h).2.2.2.1,
    fun _ _ hs hg _ _ hvs hl => arrRun_sim h hs hg hvs hl⟩

/-- `Fir.convertArr_correct` in the traced shape, for every environment and event type. -/
theorem convertArr_correct_traced {Env E : Type} {A : Anf.Program} {F : Program}
    (h : lowerArr A = .ok F) {g : Anf.GlobalId} {gd : Anf.GDef} (hs : g < A.size)
    (hg : A.global? g = some gd) {xs : List Anf.Val} {ws : List Val} (hvs : ArrVRs A xs ws)
    (hl : xs.length = gd.ps.length) :
    TSim (Env := Env) (E := E) (ArrVR A) (fun k => tickBound A * (k + 1))
      (fun _ k => Sem.Traced.lift (Anf.run A k g xs)) (fun _ k => Sem.Traced.lift (run F k g ws)) :=
  TSim.ofPure (arrRun_sim h hs hg hvs hl)

end IxCC.Fir
