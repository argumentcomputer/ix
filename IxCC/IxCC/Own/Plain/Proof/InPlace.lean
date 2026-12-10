import IxCC.Own.Plain.InPlace

/-!
# Soundness Proofs for `@[in_place]` (`IxCC.Own.Plain.Proof.InPlace`)

Proves:
- `checkInPlaceCode_safe`: any `Own.Plain.Code` body accepted by
  `checkInPlaceCode` satisfies `InPlaceCodeSafe` (zero `.ensureUnique`,
  every `.reset`/`.reuse` has `uniq = true`, zero fresh non-0-arity `.ctor`
  allocations, zero allocating array constructors, all calls/tcalls inside
  `inPlaceFuns`).
- `checkInPlace_sound`: whenever `checkInPlaceLir` accepts a function `f` over
  `reach` in `P`, then:
  1. `rcOwn? = some rcOwn` (fail-closed against immortal/zero-RC `none`),
  2. every `g` transitively reachable from `f` (`LirReach P f g`) has
     `funcHasInPlaceFallback rcOwn.forbiddenProcs P g = false` (zero dynamic
     `isUnique` / COW fallback calls anywhere in `Reach(f)`),
  3. every reachable user function `g < cfgSize` belongs to `inPlaceFuns`, and
  4. every reachable function `g < rcOwn.fir.size` in `inPlaceFuns` erases to
     its `Fir` body, passes `checkInPlaceCode`, and satisfies `InPlaceCodeSafe`.
- `checkInPlace_rejects_none_rcOwn`: explicit fail-closed rejection when
  `rcOwn? = none`.
-/

set_option autoImplicit false

namespace IxCC.Own.Plain.InPlace

open IxCC.Fir (Var JoinId FunId Arg Rhs)
open IxCC.Own.Plain (Code Alt JCtx DeepCtx BorrowSigs UniqSigs DunSigs JUniq JDun
  erases checkDeepOwnedHonoured inferDeepAuto)

/-! ## Inductive LIR call-graph reachability -/

/-- One direct call edge (non-tail or tail) `g → h` in `P`. -/
def LirEdge (P : Lir.Program) (g h : Lir.FunId) : Prop :=
  ∃ fn : Lir.Func, P.funcs[g]? = some fn ∧ h ∈ lirCallees fn

/-- Reflexive-transitive closure of `LirEdge` in `P`. -/
inductive LirReach (P : Lir.Program) (f : Lir.FunId) : Lir.FunId → Prop where
  | refl : LirReach P f f
  | step {g h : Lir.FunId} : LirReach P f g → LirEdge P g h → LirReach P f h

theorem lirReach_mem_of_closed {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (hcl : checkLirReachClosed P f reach = true) :
    ∀ {g : Lir.FunId}, LirReach P f g → g ∈ reach := by
  unfold checkLirReachClosed at hcl
  rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hcl
  obtain ⟨hf, hclosed⟩ := hcl
  intro g hr
  induction hr with
  | refl => exact hf
  | step _ hedge ih =>
    have hg := hclosed _ ih
    rcases hedge with ⟨fn, hfn, hmem⟩
    rw [hfn, List.all_eq_true] at hg
    exact List.contains_iff_mem.mp (hg _ hmem)

/-! ## Structural safety predicate on `Own.Plain.Code` -/

/-- Whether `aop` is an allowed read-only or in-place array primitive (`push` is not: growth). -/
def ArrOpInPlaceAllowed : Src.ArrOp → Prop
  | .empty | .size | .get | .set | .pop | .copySlice => True
  | .push | .replicate | .extract | .ofList | .toList | .append | .toLimbs | .ofLimbs => False

theorem arrOpInPlaceOk_allowed {Γ : DeepCtx} {aop : Src.ArrOp} {args : List Arg}
    (h : arrOpInPlaceOk Γ aop args = true) : ArrOpInPlaceAllowed aop := by
  cases aop <;> simp [arrOpInPlaceOk, ArrOpInPlaceAllowed] at h ⊢

mutual
/-- Structural in-place safety of an `Own.Plain.Code` body:
- zero `.ensureUnique` dynamic clones;
- every `.reset` and `.reuse` uses static `uniq = true`;
- zero fresh non-0-arity `.ctor` allocations;
- every array primitive is read-only or in-place (`ArrOpInPlaceAllowed`);
- every direct `.call` and `.tcall` stays within `inPlaceFuns`. -/
def InPlaceCodeSafe (inPlaceFuns : Src.NatSet) : Code → Prop
  | .act _ k => InPlaceCodeSafe inPlaceFuns k
  | .bind _ r k =>
    (match r with
     | .ctor c _ => c.arity = 0
     | .call g _ => inPlaceFuns.contains g = true
     | .prim (.arr aop) _ => ArrOpInPlaceAllowed aop
     | _ => True) ∧
    InPlaceCodeSafe inPlaceFuns k
  | .reset _ _ _ _ uniq k => uniq = true ∧ InPlaceCodeSafe inPlaceFuns k
  | .reuse _ _ _ _ uniq k => uniq = true ∧ InPlaceCodeSafe inPlaceFuns k
  | .dropSlot _ k => InPlaceCodeSafe inPlaceFuns k
  | .ensureUnique _ _ _ => False
  | .jp _ _ _ _ body k => InPlaceCodeSafe inPlaceFuns body ∧ InPlaceCodeSafe inPlaceFuns k
  | .jmp _ _ => True
  | .case _ alts dflt => InPlaceAltsSafe inPlaceFuns alts ∧ InPlaceOptSafe inPlaceFuns dflt
  | .ret _ => True
  | .tcall g _ => inPlaceFuns.contains g = true
  | .trap => True

def InPlaceAltsSafe (inPlaceFuns : Src.NatSet) : List Alt → Prop
  | [] => True
  | .mk _ body :: rest => InPlaceCodeSafe inPlaceFuns body ∧ InPlaceAltsSafe inPlaceFuns rest

def InPlaceOptSafe (inPlaceFuns : Src.NatSet) : Option Code → Prop
  | none => True
  | some c => InPlaceCodeSafe inPlaceFuns c
end

mutual
/-- Every `Code` accepted by `checkInPlaceCode` satisfies `InPlaceCodeSafe`. -/
theorem checkInPlaceCode_safe {inPlaceFuns : Src.NatSet} {Δ : JCtx} {Γ : DeepCtx} {c : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool}
    (h : checkInPlaceCode inPlaceFuns Δ Γ c borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok ()) :
    InPlaceCodeSafe inPlaceFuns c := by
  cases c with
  | act a k =>
    cases a with
    | inc x n =>
      unfold checkInPlaceCode at h
      simp only [bind, Except.bind] at h
      cases hinc : Γ.inc x n with
      | error e => simp [hinc] at h
      | ok Γ' =>
        simp only [hinc] at h
        exact checkInPlaceCode_safe (c := k) h
    | dec x =>
      unfold checkInPlaceCode at h
      simp only [bind, Except.bind] at h
      cases hdec : Γ.dec x with
      | error e => simp [hdec] at h
      | ok Γ' =>
        simp only [hdec] at h
        exact checkInPlaceCode_safe (c := k) h
  | bind x r k =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    by_cases hkn : Γ.ctx.known x
    · simp [hkn, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
      cases r with
      | ctor ctor args =>
        simp only at h
        by_cases har : ctor.arity > 0
        · simp [har, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [har, ↓reduceIte] at h
          cases hstep : Γ.bindStepDeep x (.ctor ctor args) borrows uniqs duns ctors natCells with
          | error e => simp [hstep] at h
          | ok Γ' =>
            simp only [hstep] at h
            exact ⟨by omega, checkInPlaceCode_safe h⟩
      | call g args =>
        simp only at h
        by_cases hmem : inPlaceFuns.contains g
        · simp only [hmem, ↓reduceIte] at h
          cases hstep : Γ.bindStepDeep x (.call g args) borrows uniqs duns ctors natCells with
          | error e => simp [hstep] at h
          | ok Γ' =>
            simp only [hstep] at h
            exact ⟨hmem, checkInPlaceCode_safe h⟩
        · simp [hmem, throw, throwThe, MonadExceptOf.throw] at h
      | prim op args =>
        cases op with
        | arr aop =>
          simp only at h
          by_cases haop : arrOpInPlaceOk Γ aop args
          · simp only [haop, ↓reduceIte] at h
            cases hstep : Γ.bindStepDeep x (.prim (.arr aop) args) borrows uniqs duns ctors natCells with
            | error e => simp [hstep] at h
            | ok Γ' =>
              simp only [hstep] at h
              exact ⟨arrOpInPlaceOk_allowed haop, checkInPlaceCode_safe h⟩
          · simp [haop, throw, throwThe, MonadExceptOf.throw] at h
        | _ =>
          dsimp only at h
          split at h
          · simp at h
          · exact ⟨trivial, checkInPlaceCode_safe h⟩
      | arg a =>
        cases hstep : Γ.bindStepDeep x (.arg a) borrows uniqs duns ctors natCells with
        | error e => simp [hstep] at h
        | ok Γ' =>
          simp only [hstep] at h
          exact ⟨trivial, checkInPlaceCode_safe h⟩
      | proj y c i =>
        cases hstep : Γ.bindStepDeep x (.proj y c i) borrows uniqs duns ctors natCells with
        | error e => simp [hstep] at h
        | ok Γ' =>
          simp only [hstep] at h
          exact ⟨trivial, checkInPlaceCode_safe h⟩
  | reset s x ctor fields uniq k =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    cases uniq with
    | false => simp [throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [↓reduceIte] at h
      cases hres : Γ.reset ctors s x ctor fields true known with
      | error e => simp [hres] at h
      | ok Γ' =>
        simp only [hres] at h
        exact ⟨rfl, checkInPlaceCode_safe h⟩
  | reuse x s ctor args uniq k =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    cases uniq with
    | false => simp [throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [↓reduceIte] at h
      cases hreu : Γ.reuse ctors x s ctor args true known with
      | error e => simp [hreu] at h
      | ok Γ' =>
        simp only [hreu] at h
        exact ⟨rfl, checkInPlaceCode_safe h⟩
  | dropSlot s k =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    cases hrset : Γ.ctx.rset.get? s with
    | none => simp [hrset, throw, throwThe, MonadExceptOf.throw] at h
    | some pair =>
      rcases pair with ⟨cls, su⟩
      cases su with
      | false => simp [hrset, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hrset] at h
        cases hds : Γ.dropSlot s with
        | error e => simp [hds] at h
        | ok Γ' =>
          simp only [hds] at h
          exact checkInPlaceCode_safe (c := k) h
  | ensureUnique dst src k =>
    unfold checkInPlaceCode at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  | jp j ps captured rec body k =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    by_cases hnd : nodupVars captured
    · simp only [hnd, ↓reduceIte] at h
      cases hnc : Γ.ctx.needCaptured j captured with
      | error e => simp [hnc] at h
      | ok u =>
        cases u
        simp only [hnc] at h
        cases hbody : checkInPlaceCode inPlaceFuns (if rec then Δ.insert j captured else Δ)
            (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
            borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells with
        | error e => simp [hbody] at h
        | ok u2 =>
          cases u2
          simp only [hbody] at h
          exact ⟨checkInPlaceCode_safe hbody, checkInPlaceCode_safe h⟩
    · simp [hnd, throw, throwThe, MonadExceptOf.throw] at h
  | jmp j args => exact trivial
  | case x alts dflt =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    cases hneed : Γ.ctx.need x "scrutinised" with
    | error e => simp [hneed] at h
    | ok u =>
      cases u
      simp only [hneed] at h
      cases halts : checkInPlaceAlts inPlaceFuns Δ Γ x alts borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells with
      | error e => simp [halts] at h
      | ok u2 =>
        cases u2
        simp only [halts] at h
        exact ⟨checkInPlaceAlts_safe halts, checkInPlaceOpt_safe h⟩
  | ret a => exact trivial
  | tcall g args =>
    unfold checkInPlaceCode at h
    simp only [bind, Except.bind] at h
    by_cases hmem : inPlaceFuns.contains g
    · exact hmem
    · simp [hmem, throw, throwThe, MonadExceptOf.throw] at h
  | trap => exact trivial

theorem checkInPlaceAlts_safe {inPlaceFuns : Src.NatSet} {Δ : JCtx} {Γ : DeepCtx} {x : Var}
    {alts : List Alt} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool}
    (h : checkInPlaceAlts inPlaceFuns Δ Γ x alts borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok ()) :
    InPlaceAltsSafe inPlaceFuns alts := by
  cases alts with
  | nil => exact trivial
  | cons alt rest =>
    cases alt with
    | mk key body =>
      unfold checkInPlaceAlts at h
      simp only [bind, Except.bind] at h
      cases hb : checkInPlaceCode inPlaceFuns Δ (Γ.setCtor x key) body borrows uniqs duns
          retUniq retDun ctors known jUniqs jDuns natCells with
      | error e => simp [hb] at h
      | ok u =>
        cases u
        simp only [hb] at h
        exact ⟨checkInPlaceCode_safe hb, checkInPlaceAlts_safe h⟩

theorem checkInPlaceOpt_safe {inPlaceFuns : Src.NatSet} {Δ : JCtx} {Γ : DeepCtx}
    {dflt : Option Code} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool}
    (h : checkInPlaceOpt inPlaceFuns Δ Γ dflt borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok ()) :
    InPlaceOptSafe inPlaceFuns dflt := by
  cases dflt with
  | none => exact trivial
  | some c =>
    unfold checkInPlaceOpt at h
    exact checkInPlaceCode_safe h
end

/-! ## Program-level & LIR gate soundness -/

private theorem checkInPlaceFun_spec {F : Fir.Program} {candidate : Src.NatMap Code}
    {inPlaceFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool} {f : FunId}
    (h : checkInPlaceFun F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells f = .ok ()) :
    ∃ fd body,
      F.fun? f = some fd ∧
      candidate.get? f = some body ∧
      erases body fd.body = true ∧
      checkInPlaceCode inPlaceFuns .leaf
        (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
          (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
        body borrows uniqs duns
        (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells = .ok () ∧
      InPlaceCodeSafe inPlaceFuns body := by
  unfold checkInPlaceFun at h
  cases hfd : F.fun? f with
  | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
  | some fd =>
    cases hbody : candidate.get? f with
    | none => simp [hfd, hbody, throw, throwThe, MonadExceptOf.throw] at h
    | some body =>
      simp only [hfd, hbody, bind, Except.bind] at h
      by_cases her : erases body fd.body
      · simp only [her, ↓reduceIte, pure, Except.pure] at h
        cases hchk : checkInPlaceCode inPlaceFuns .leaf
            (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
              (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
            body borrows uniqs duns
            (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells with
        | error e => simp [hchk, throw, throwThe, MonadExceptOf.throw] at h
        | ok u =>
          cases u
          exact ⟨fd, body, rfl, rfl, her, hchk, checkInPlaceCode_safe hchk⟩
      · simp [her, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkInPlaceFuns_mem {F : Fir.Program} {candidate : Src.NatMap Code}
    {inPlaceFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool}
    {fs : List FunId}
    (h : checkInPlaceFuns F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs = .ok ()) :
    ∀ f ∈ fs, inPlaceFuns.contains f = true →
      checkInPlaceFun F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells f = .ok () := by
  induction fs with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    unfold checkInPlaceFuns at h
    simp only [bind, Except.bind] at h
    intro f hf hmem
    rcases List.mem_cons.mp hf with rfl | hrest
    · simp only [hmem, ↓reduceIte] at h
      cases hfa : checkInPlaceFun F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells f with
      | error e => simp [hfa] at h
      | ok u => cases u; rfl
    · by_cases ha : inPlaceFuns.contains a
      · simp only [ha, ↓reduceIte] at h
        cases hfa : checkInPlaceFun F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells a with
        | error e => simp [hfa] at h
        | ok u =>
          cases u
          simp only [hfa] at h
          exact ih h f hrest hmem
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h f hrest hmem

/-- **Fail-closed immortal/zero-RC rejection**: `checkInPlaceLir` always rejects
when `rcOwn? = none`. -/
theorem checkInPlace_rejects_none_rcOwn {cfgSize : Nat} {inPlaceFuns : Src.NatSet}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId} :
    (checkInPlaceLir cfgSize none inPlaceFuns P f reach).isOk = false := by
  rfl

/-- **`@[in_place]` Soundness (`checkInPlace_sound`)**: whenever `checkInPlaceLir`
accepts function `f` over `reach` in `P`, then:
1. A plain-RC ownership witness `rcOwn` is present (`rcOwn? = some rcOwn`);
2. Every `g` transitively reachable from `f` (`LirReach P f g`) has zero dynamic
   `isUnique`/COW fallback calls (`funcHasInPlaceFallback rcOwn.forbiddenProcs P g = false`);
3. Every reachable user function `g < cfgSize` belongs to `inPlaceFuns`;
4. The program passes `checkDeepOwnedHonoured` under `inferDeepAuto`, and every
   function `g < rcOwn.fir.size` in `inPlaceFuns` (in particular every reachable
   user function when `cfgSize ≤ rcOwn.fir.size`) erases to its `Fir` body, passes
   `checkInPlaceCode`, and satisfies `InPlaceCodeSafe`. -/
theorem checkInPlace_sound {cfgSize : Nat} {rcOwn? : Option InPlaceOwnCtx}
    {inPlaceFuns : Src.NatSet} {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkInPlaceLir cfgSize rcOwn? inPlaceFuns P f reach = .ok ()) :
    ∃ rcOwn : InPlaceOwnCtx,
      rcOwn? = some rcOwn ∧
      (∀ g, LirReach P f g → funcHasInPlaceFallback rcOwn.forbiddenProcs P g = false) ∧
      (∀ g, LirReach P f g → g < cfgSize → inPlaceFuns.contains g = true) ∧
      (let (duns, jUniqsMap, jDunsMap) :=
        inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
       checkDeepOwnedHonoured rcOwn.fir rcOwn.own.bodies
         rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap false = true ∧
       ∀ g, g < rcOwn.fir.size → inPlaceFuns.contains g = true →
         ∃ fd body,
           rcOwn.fir.fun? g = some fd ∧
           rcOwn.own.bodies.get? g = some body ∧
           erases body fd.body = true ∧
           checkInPlaceCode inPlaceFuns .leaf
             (DeepCtx.entryWith (fd.params.map (·.1)) (rcOwn.own.borrows.getD g [])
               (rcOwn.own.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1)
             body rcOwn.own.borrows rcOwn.own.uniqs duns
             (rcOwn.own.uniqs.getD g ([], false)).2 (duns.getD g ([], false)).2
             rcOwn.fir.ctors rcOwn.fir.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf) false = .ok () ∧
           InPlaceCodeSafe inPlaceFuns body) := by
  cases rcOwn? with
  | none =>
    simp [checkInPlaceLir, throw, throwThe, MonadExceptOf.throw] at h
  | some rcOwn =>
    unfold checkInPlaceLir at h
    simp only [bind, Except.bind] at h
    by_cases hcl : checkLirReachClosed P f reach
    · simp only [hcl, ↓reduceIte] at h
      cases hfb : reach.find? (funcHasInPlaceFallback rcOwn.forbiddenProcs P) with
      | some bad => simp [hfb, throw, throwThe, MonadExceptOf.throw] at h
      | none =>
        simp only [hfb] at h
        cases hmk : reach.find? (fun g => g < cfgSize && !inPlaceFuns.contains g) with
        | some bad => simp [hmk, throw, throwThe, MonadExceptOf.throw] at h
        | none =>
          simp only [hmk] at h
          unfold checkInPlaceProgramE at h
          simp only [bind, Except.bind] at h
          match hinf : inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs with
          | (duns, jUniqsMap, jDunsMap) =>
            rw [hinf] at h
            dsimp only at h
            by_cases hdeep : checkDeepOwnedHonoured rcOwn.fir rcOwn.own.bodies
                rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap false
            · simp only [hdeep, ↓reduceIte] at h
              refine ⟨rcOwn, rfl, ?_, ?_, ?_⟩
              · intro g hrg
                have hmem := lirReach_mem_of_closed hcl hrg
                have hne := List.find?_eq_none.mp hfb g hmem
                cases hval : funcHasInPlaceFallback rcOwn.forbiddenProcs P g with
                | false => rfl
                | true => exact False.elim (hne hval)
              · intro g hrg hlt
                have hmem := lirReach_mem_of_closed hcl hrg
                have hne := List.find?_eq_none.mp hmk g hmem
                cases hcont : inPlaceFuns.contains g with
                | true => rfl
                | false =>
                  exfalso
                  apply hne
                  simp [hlt, hcont]
              · rw [hinf]
                refine ⟨hdeep, ?_⟩
                intro g hlt hcont
                have hmem : g ∈ List.range rcOwn.fir.size := List.mem_range.mpr hlt
                exact checkInPlaceFun_spec (checkInPlaceFuns_mem h g hmem hcont)
            · simp [hdeep, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hcl, throw, throwThe, MonadExceptOf.throw] at h

/-- What `funcHasInPlaceFallback … g = false` states about `g`: it is present, is no forbidden
procedure, calls none, and writes no bump pointer inline. -/
theorem funcHasInPlaceFallback_eq_false {forbiddenProcs : List Lir.FunId} {P : Lir.Program}
    {g : Lir.FunId} (h : funcHasInPlaceFallback forbiddenProcs P g = false) :
    ∃ fn, P.funcs[g]? = some fn ∧ forbiddenProcs.contains g = false ∧
      (lirCallees fn).any forbiddenProcs.contains = false ∧
      fn.blocks.any (fun blk => blk.body.toList.any stmtWritesBump) = false := by
  unfold funcHasInPlaceFallback at h
  cases hf : P.funcs[g]? with
  | none => simp [hf] at h
  | some fn =>
    simp only [hf, Bool.or_eq_false_iff] at h
    exact ⟨fn, rfl, h.1.1, h.1.2, h.2⟩

/-- On the array-RC route, `inPlaceForbiddenProcs layout true` includes the array-route
dynamic reuse runtime procedures (`arrIsUniqueProc`, `arrResetWrapper`, `arrReuseWrapper`)
located at `arrReuseBase layout`. -/
theorem inPlaceForbiddenProcs_arr_contains_arrReuse (layout : Cfg.Rc.Native.Layout) :
    Cfg.Rc.ArrayNative.arrIsUniqueProc layout ∈ inPlaceForbiddenProcs layout true ∧
    (∀ i < layout.ctors.length,
      Cfg.Rc.ArrayNative.arrResetWrapper layout i ∈ inPlaceForbiddenProcs layout true ∧
      Cfg.Rc.ArrayNative.arrReuseWrapper layout i ∈ inPlaceForbiddenProcs layout true) := by
  unfold inPlaceForbiddenProcs
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
  refine ⟨Or.inr (Or.inl trivial), fun i hi =>
    ⟨Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩), Or.inr (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩⟩

end IxCC.Own.Plain.InPlace
