import IxCC.Cfg.Rc.Auto
import IxCC.Own.Plain.Proof.Auto
import IxCC.Own.Plain.Proof.Certificate
import IxCC.Cfg.Rc.Proof.Check
import IxCC.Cfg.Rc.Proof.Scoped
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Public
import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Cfg.Rc.Proof.Physical.CheckedPrefix
import IxCC.Cfg.Rc.Proof.Physical.BindLayout
import IxCC.Cfg.Rc.Proof.Physical.CallResume
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarAdmission
import IxCC.Cfg.Rc.Proof.Physical.PublicInit
import IxCC.Cfg.Rc.Proof.Prune
import IxCC.Cfg.Rc.Proof.InlineWrappers
import IxCC.Cfg.Rc.Proof.FastDec
import IxCC.Rt.Proof.Roots

/-! # Proof Bridges for `Cfg.Rc.Auto` (O2 Live Wiring)

Connects `checkProgramAuto`, `checkScopedProgramAuto`, `Native.lowerAuto`, `Public.lowerAuto`,
and `Public.lowerUnifiedAuto` to either:
* the existing shallow `checkOwned` / `checkScopedProgram` / `Public.lower` proofs, OR
* the deep-uniqueness `checkDeepOwned` / `checkScopedProgramDeep` proofs (on array-free programs),
with zero changes to existing `Owned.lean`, `Cfg/Rc/*`, or `Physical/*`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc

/-- Proof-side deep-uniqueness program gate with explicit `(duns, jUniqsMap, jDunsMap)`. -/
def checkProgramDeep (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (candidate : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (duns : Own.Plain.DunSigs := .leaf)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq := .leaf)
    (jDunsMap : Src.NatMap Own.Plain.JDun := .leaf) : Bool :=
  Own.Plain.programDomain F &&
    Own.Plain.checkDeepOwned F bodies borrows uniqs duns jUniqsMap jDunsMap &&
    match generate F bodies candidate.raw with
    | none => false
    | some expected => programEq expected candidate

/-- Proof-side scoped dense-source deep-uniqueness program gate. -/
def checkScopedProgramDeep (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (duns : Own.Plain.DunSigs := .leaf)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq := .leaf)
    (jDunsMap : Src.NatMap Own.Plain.JDun := .leaf) : Bool :=
  checkProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap &&
    programNames F bodies && sourceDense F

theorem checkProgramAuto_parts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {candidate : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkProgramAuto F bodies candidate borrows uniqs = true) :
    Own.Plain.checkOwnedAuto F bodies borrows uniqs = true ∧
      generate F bodies candidate.raw = some candidate := by
  simp only [checkProgramAuto, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases hg : generate F bodies candidate.raw with
  | none => simp [hg] at h
  | some expected =>
    have eq : expected = candidate := (programEq_iff ..).mp (by simpa [hg] using h.2)
    rw [eq]

theorem checkProgramAuto_of_checkProgram {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {candidate : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkProgram F bodies candidate borrows uniqs = true) :
    checkProgramAuto F bodies candidate borrows uniqs = true := by
  simp only [checkProgram, checkProgramAuto, Bool.and_eq_true] at h ⊢
  exact ⟨Own.Plain.checkOwnedAuto_of_checkOwned h.1, h.2⟩

private theorem codeHasArrPrim_eq : ∀ (c : Fir.Code), Own.Plain.codeHasArrPrim c = c.hasArrPrim
  | .bind _ rhs k => by simp [Own.Plain.codeHasArrPrim, Fir.Code.hasArrPrim, codeHasArrPrim_eq k]
  | .jp _ _ _ b k => by simp [Own.Plain.codeHasArrPrim, Fir.Code.hasArrPrim, codeHasArrPrim_eq b, codeHasArrPrim_eq k]
  | .case _ alts d => by simp [Own.Plain.codeHasArrPrim, Fir.Code.hasArrPrim, altsHasArrPrim_eq alts, optHasArrPrim_eq d]
  | .jmp .. | .ret _ | .tcall .. | .trap => rfl
where
  altsHasArrPrim_eq : ∀ (as : List Fir.Alt), Own.Plain.altsHasArrPrim as = Fir.altsHaveArrPrim as
    | [] => rfl
    | .mk _ b :: rest => by simp [Own.Plain.altsHasArrPrim, Fir.altsHaveArrPrim, codeHasArrPrim_eq b, altsHasArrPrim_eq rest]
  optHasArrPrim_eq : ∀ (d : Option Fir.Code), Own.Plain.optHasArrPrim d = Fir.optHasArrPrim d
    | none => rfl
    | some c => codeHasArrPrim_eq c

theorem firHasArrPrim_eq (F : Fir.Program) : Own.Plain.firHasArrPrim F = F.hasArrPrim := by
  unfold Own.Plain.firHasArrPrim Fir.Program.hasArrPrim
  congr 1
  funext f
  cases F.fun? f with
  | none => rfl
  | some fd => exact codeHasArrPrim_eq fd.body

theorem checkProgramAuto_arr_iff {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {candidate : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (harr : F.hasArrPrim = true) :
    checkProgramAuto F bodies candidate borrows uniqs =
      checkProgram F bodies candidate borrows uniqs := by
  unfold checkProgramAuto checkProgram
  rw [Own.Plain.checkOwnedAuto_arr_iff ((firHasArrPrim_eq F).trans harr)]
  rfl

theorem checkScopedProgramAuto_parts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    checkProgramAuto F bodies P borrows uniqs = true ∧ programNames F bodies = true := by
  simp only [checkScopedProgramAuto, Bool.and_eq_true] at h
  exact h.1

theorem checkScopedProgramAuto_of_checkScopedProgram {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgram F bodies P borrows uniqs = true) :
    checkScopedProgramAuto F bodies P borrows uniqs = true := by
  simp only [checkScopedProgram, checkScopedProgramAuto, Bool.and_eq_true] at h ⊢
  exact ⟨⟨checkProgramAuto_of_checkProgram h.1.1, h.1.2⟩, h.2⟩

theorem checkScopedProgramAuto_arr_iff {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (harr : F.hasArrPrim = true) :
    checkScopedProgramAuto F bodies P borrows uniqs =
      checkScopedProgram F bodies P borrows uniqs := by
  simp [checkScopedProgramAuto, checkScopedProgram, checkProgramAuto_arr_iff harr]

theorem checkScopedProgramAuto_generate {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    generate F bodies P.raw = some P :=
  (checkProgramAuto_parts (checkScopedProgramAuto_parts h).1).2

theorem checkScopedProgramAuto_dense {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true)
    {f : Nat} {fd : Fir.Fun} (lookup : F.fun? f = some fd) : f < F.size := by
  simp only [checkScopedProgramAuto, Bool.and_eq_true] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h.2) (f, fd) (Src.NatMap.mem_toList lookup))

theorem checkScopedProgramAuto_cases {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    checkScopedProgram F bodies P borrows uniqs = true ∨
      (F.hasArrPrim = false ∧
        let (duns, jUniqsMap, jDunsMap) := Own.Plain.inferDeepAuto F bodies borrows uniqs
        checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true) := by
  simp only [checkScopedProgramAuto, checkProgramAuto, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hauto, hgen⟩, hnames⟩, hdense⟩ := h
  rcases Own.Plain.checkOwnedAuto_cases hauto with hsh | ⟨hfree, hdom, hdeep⟩
  · left
    simp only [checkScopedProgram, checkProgram, Bool.and_eq_true]
    exact ⟨⟨⟨hsh, hgen⟩, hnames⟩, hdense⟩
  · right
    refine ⟨(firHasArrPrim_eq F).symm.trans hfree, ?_⟩
    simp only [checkScopedProgramDeep, checkProgramDeep, Bool.and_eq_true]
    exact ⟨⟨⟨⟨hdom, hdeep⟩, hgen⟩, hnames⟩, hdense⟩

theorem checkProgramDeep_parts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (h : checkProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true) :
    Own.Plain.programDomain F = true ∧
      Own.Plain.checkDeepOwned F bodies borrows uniqs duns jUniqsMap jDunsMap = true ∧
      generate F bodies P.raw = some P := by
  simp only [checkProgramDeep, Bool.and_eq_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  cases hg : generate F bodies P.raw with
  | none => simp [hg] at h
  | some expected =>
    have eq : expected = P := (programEq_iff ..).mp (by simpa [hg] using h.2)
    rw [eq]

theorem checkScopedProgramDeep_parts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (h : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true) :
    checkProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true ∧
      programNames F bodies = true := by
  simp only [checkScopedProgramDeep, Bool.and_eq_true] at h
  exact h.1

theorem checkScopedProgramDeep_generate {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (h : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true) :
    generate F bodies P.raw = some P :=
  (checkProgramDeep_parts (checkScopedProgramDeep_parts h).1).2.2

theorem checkScopedProgramDeep_dense {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (h : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} {fd : Fir.Fun} (lookup : F.fun? f = some fd) : f < F.size := by
  simp only [checkScopedProgramDeep, Bool.and_eq_true] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h.2) (f, fd) (Src.NatMap.mem_toList lookup))

private theorem checkDeepFuns_exact {F : Fir.Program} {candidate : Src.NatMap Own.Plain.Code}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {allowUniqReset : Bool} :
    ∀ {fs : List Fir.FunId},
      Own.Plain.checkDeepFuns F candidate fs borrows uniqs duns jUniqsMap jDunsMap allowUniqReset false = .ok () →
      ∀ f, f ∈ fs → ∀ fd, F.fun? f = some fd →
        ∃ body, candidate.get? f = some body ∧ Own.Plain.eraseCode body = fd.body ∧
          Own.Plain.checkDeepCode .leaf
            (Own.Plain.DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
              (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
            body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) allowUniqReset false = .ok ()
  | [], _, _, hf, _, _ => by simp at hf
  | g :: gs, h, f, hf, fd, hfd => by
    unfold Own.Plain.checkDeepFuns at h
    cases hg : F.fun? g with
    | none => simp [hg] at h
    | some gd =>
      cases hb : candidate.get? g with
      | none => simp [hg, hb] at h
      | some body =>
        simp only [hg, hb] at h
        cases hc : Own.Plain.checkDeepBodyE gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            duns (duns.getD g ([], false)) F.ctors F.known
            (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf) allowUniqReset false with
        | error _ => simp [hc] at h
        | ok u =>
          cases u; simp only [hc] at h
          rcases List.mem_cons.mp hf with rfl | hf'
          · have : gd = fd := Option.some.inj (hg.symm.trans hfd); subst this
            obtain ⟨he, ht⟩ := Own.Plain.checkDeepBodyE_ok hc
            exact ⟨body, hb, he, ht⟩
          · exact checkDeepFuns_exact h f hf' fd hfd

theorem checkScopedProgramDeep_ownedParts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (h : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true) :
    Own.Plain.programDomain F = true ∧ Own.Plain.checkBoolPins F = true ∧
      (∀ f fd, f < F.size → F.fun? f = some fd →
        ∃ body, bodies.get? f = some body ∧ Own.Plain.eraseCode body = fd.body ∧
          Own.Plain.checkDeepCode .leaf
            (Own.Plain.DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
              (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
            body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
            (!Own.Plain.mapHasEnsureUnique bodies) false = .ok ()) ∧
      Own.Plain.borrowsValid F borrows = true ∧ Own.Plain.uniqsValid F borrows uniqs = true ∧
      Own.Plain.dunsValid F borrows uniqs duns = true := by
  obtain ⟨hdom, hdeep, _⟩ := checkProgramDeep_parts (checkScopedProgramDeep_parts h).1
  simp only [Own.Plain.checkDeepOwned, Bool.and_eq_true] at hdeep
  have hmap : Own.Plain.checkDeepMapE F bodies borrows uniqs duns jUniqsMap jDunsMap false = .ok () :=
    Own.Plain.except_isOk hdeep.2
  refine ⟨hdom, hdeep.1.1.1.1.2, ?_, hdeep.1.1.1.2, hdeep.1.1.2, hdeep.1.2⟩
  intro f fd hf hfd
  unfold Own.Plain.checkDeepMapE at hmap
  cases hs : Own.Plain.sameShape F.funs bodies with
  | false => simp [hs, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hmap
  | true =>
    simp only [hs, ↓reduceIte] at hmap
    exact checkDeepFuns_exact hmap f (List.mem_range.mpr hf) fd hfd

theorem checked_names_full_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (h : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (hf : f < F.size) {fd : Fir.Fun} {body : Own.Plain.Code}
    (source : F.fun? f = some fd) (code : bodies.get? f = some body) :
    ∃ lo, (∀ p ∈ fd.params.map (·.1), p < lo) ∧ lo ≤ fd.vars ∧
      names lo body = true ∧ varsBelow fd.vars body = true ∧
      reuseCtorsOk F.ctors body = true := by
  obtain ⟨hn, hp, hv, hr⟩ := programNames_parts (checkScopedProgramDeep_parts h).2 hf source code
  refine ⟨paramBound 0 (fd.params.map (·.1)), fun _ member => paramBound_mem 0 member, ?_, hn, hv, hr⟩
  apply paramBound_le (Nat.zero_le _)
  intro x hx
  obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true ((List.all_eq_true.mp hp) p hmem)

end IxCC.Cfg.Rc

namespace IxCC.Cfg.Rc.Native.Spec

theorem lowerAuto_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Rt.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Native.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    ∃ main pairs funcs,
      checkProgramAuto F bodies P borrows uniqs = true ∧
      Rt.checkSwitches P.base = .ok () ∧
      P.base.exports.head? = some main ∧
      (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true ∧
      consumeAll P = .ok pairs ∧ (Raw.rawOk P.raw (consumed P pairs)) = true ∧
      Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
        (List.range P.base.size) = .ok funcs ∧
      funcs.length = P.base.size ∧
      lowered.program = (inlinedProgram (layoutOf P) funcs main).splitCriticalEdges ∧
      lowered.init = (layoutOf P).init ∧
      lowered.natPow = (layoutOf P).init + 1 ∧
      lowered.natGcd = (layoutOf P).init + 2 ∧
      lowered.roots = rootsOf config P ∧ lowered.program.check = .ok () := by
  change ((do
    unless checkProgramAuto F bodies P borrows uniqs do throw "unchecked RC Cfg candidate"
    (Rt.checkSwitches P.base).mapError Rt.SwitchError.render
    let some main := P.base.exports.head? | throw "no exports"
    unless (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
      throw "constructor table has a layout the counted heap does not allocate"
    let pairs ← consumeAll P
    unless Raw.rawOk P.raw (consumed P pairs) do
      throw "the raw word layout fails the native flow check"
    let funcs ← (Rt.Lower.functions (tablesOf P pairs) (consumed P pairs)
      (rootsOf config P) (List.range P.base.size)).mapError Rt.Error.render
    let program := (inlinedProgram (layoutOf P) funcs main).splitCriticalEdges
    program.check
    return {
      program, init := (layoutOf P).init, natPow := (layoutOf P).init + 1
      natGcd := (layoutOf P).init + 2, roots := rootsOf config P }) : Except String Rt.Lowered) = .ok lowered at accepted
  cases hc : checkProgramAuto F bodies P borrows uniqs with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind] at accepted
    cases accepted
  | true =>
    simp only [hc, ↓reduceIte, pure, Except.pure, bind, Except.bind] at accepted
    cases hs : Rt.checkSwitches P.base with
    | error e => rw [hs] at accepted; cases accepted
    | ok u =>
      cases u
      simp only [hs, Except.mapError] at accepted
      cases hm : P.base.exports.head? with
      | none => rw [hm] at accepted; cases accepted
      | some main =>
        simp only [hm] at accepted
        cases hl : (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) with
        | false =>
          simp only [hl, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
            MonadExceptOf.throw] at accepted
          cases accepted
        | true =>
          simp only [hl, ↓reduceIte] at accepted
          cases hp : consumeAll P with
          | error e => rw [hp] at accepted; cases accepted
          | ok pairs =>
            simp only [hp] at accepted
            cases hraw : Raw.rawOk P.raw (consumed P pairs)
            · simp only [hraw, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
                MonadExceptOf.throw] at accepted
              cases accepted
            simp only [hraw, ↓reduceIte] at accepted
            cases hf : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs)
                (rootsOf config P) (List.range P.base.size) with
            | error e => rw [hf] at accepted; cases accepted
            | ok funcs =>
              simp only [hf] at accepted
              cases hcheck : (inlinedProgram (layoutOf P) funcs main).splitCriticalEdges.check with
              | error e => rw [hcheck] at accepted; cases accepted
              | ok u =>
                cases u
                simp only [hcheck, Except.ok.injEq] at accepted
                subst lowered
                exact ⟨main, pairs, funcs, rfl, rfl, rfl, rfl, rfl, hraw, hf,
                  by simpa using (Rt.Proof.functions_spec hf).1, rfl, rfl, rfl, rfl, rfl, hcheck⟩

theorem lowerAuto_eq_lower {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkProgram F bodies P borrows uniqs = true) :
    Native.lowerAuto config F bodies P borrows uniqs =
      Native.lower config F bodies P borrows uniqs := by
  have ha : checkProgramAuto F bodies P borrows uniqs = true := checkProgramAuto_of_checkProgram h
  unfold Native.lowerAuto Native.lower
  rw [h, ha]
  rfl

theorem checked_source_bounds_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd) :
    functionBounds P.base.size (funcFirst bodies f source) fd = true := by
  obtain ⟨actual, table, actualLookup, _, source', body, sourceLookup', bodyLookup, lowering,
    bounds, _⟩ := generate_entry (checkScopedProgramDeep_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have ht : actual = fd := Option.some.inj (actualLookup.symm.trans lookup)
  subst source'; subst actual
  rw [generate_size (checkScopedProgramDeep_generate checked), funcFirst_eq bodyLookup]
  exact bounds

theorem checked_block_params_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    {index : Nat} {block : Cfg.Block} (blockLookup : fd.blocks[index]? = some block) :
    ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies f source :=
  functionBounds_params (checked_source_bounds_deep checked range sourceLookup lookup) blockLookup

theorem checked_consumed_sup_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd actual : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    (consuming : consumeFunction P (layoutOf P) fd = .ok actual) :
    funcFirst bodies f source ≤ Rt.Proof.supOf actual := by
  obtain ⟨original, table, originalLookup, _, source', body, sourceLookup', bodyLookup, lowering, _⟩ :=
    generate_entry (checkScopedProgramDeep_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have ht : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst source'; subst original
  have vars : fd.vars = source.vars + Own.Plain.slotBound body + actionCount body := by
    rw [lowering]; rfl
  have retained := (consumeFunction_parts consuming).2.2.1
  rw [funcFirst_eq bodyLookup]
  unfold Rt.Proof.supOf
  omega

theorem checked_marker_bounds_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    {index : Nat} {block : Cfg.Block} (blockLookup : fd.blocks[index]? = some block)
    {instruction : Cfg.Instr} (member : instruction ∈ block.body)
    (reserved : Rc.reserved P.base.size instruction = true) {slot : Nat} {action : Action}
    (decoded : decode P.base.size instruction = some (slot, action)) :
    funcFirst bodies f source ≤ slot ∧
      (match action with | .inc x _ | .dec x => x < funcFirst bodies f source) := by
  cases action <;>
    exact functionBounds_marker (checked_source_bounds_deep checked range sourceLookup lookup)
      blockLookup member reserved decoded

theorem checked_entry_step_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size)
    {source : Fir.Fun} {body : Own.Plain.Code} (sourceLookup : F.fun? f = some source)
    (bodyLookup : bodies.get? f = some body) (vs : List Own.RVal)
    (arity : vs.length = source.params.length) (stk : List (Cfg.Frame × Fir.Var))
    (H : Own.Heap) :
    ∃ fr, step P (.call f vs stk H) = .next (.run fr stk H) true ∧
      At F P fr (Own.bindAll .leaf (source.params.map (·.1)) vs) [] body .leaf := by
  obtain ⟨fd, table, targetLookup, tableLookup, source', body', sourceLookup', bodyLookup',
    lowering, bounds, collected⟩ := generate_entry (checkScopedProgramDeep_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have hc : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst source'; subst body'; subst fd
  let first := source.vars + Own.Plain.slotBound body
  let ownFd : Own.Fun := { Own.immFun source with
    body := skeleton F.size first body F.ctors source.vars
    vars := first + actionCount body }
  obtain ⟨term, entry⟩ := Cfg.Proof.block_zero f ownFd
  have paramsEq : (ownFd.params.zip ownFd.sig.params).map (·.1) = ownFd.params :=
    Cfg.Proof.zip_fst (by simp [ownFd, Own.immFun])
  let fr : Cfg.Frame := {
    fn := f, blk := 0, rest := Cfg.Proof.spine ownFd.body
    env := Own.bindAll .leaf ownFd.params vs }
  have size := generate_size (checkScopedProgramDeep_generate checked)
  obtain ⟨lo, paramsBound, loSlot, scopedNames, vb, rc⟩ :=
    checked_names_full_deep checked range sourceLookup bodyLookup
  refine ⟨fr, ?_, ?_⟩
  · have len : vs.length = (ownFd.params.zip ownFd.sig.params).length := by
      simp [ownFd, Own.immFun, arity]
    have actual := Cfg.Proof.step_callN (pol := Own.AllocPol.rc) targetLookup entry len (stk := stk)
      (H := H)
    change Cfg.step .rc P.base (.call f vs stk H) = _
    simpa only [paramsEq] using actual
  · refine ⟨_, [], ownFd.params.zip ownFd.sig.params, [], 1, first, lo, source.vars,
      targetLookup, range, ?_, ?_, ?_, ?_, loSlot, SlotSub.leaf source.vars _,
      scopedNames, vb, rc, .nil⟩
    · rw [size]; exact Cfg.Proof.function_impl f ownFd
    · simp only [fr, ownFd, size]
    · exact fun _ _ h => h
    · exact Cfg.Proof.below_bindAll (Cfg.Proof.below_leaf lo) paramsBound vs

theorem checked_entry_block_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body) :
    ∃ fd block, P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      block.params.map Prod.fst = source.params.map Prod.fst ∧
      block.params.length = source.params.length ∧
      block.body = Cfg.Proof.spine (skeleton P.base.size (funcFirst bodies f source) body F.ctors source.vars) ∧
      functionBounds P.base.size (funcFirst bodies f source) fd = true := by
  obtain ⟨fd, table, lookup, _, source', body', sourceLookup', bodyLookup', lowering,
    bounds, _⟩ := generate_entry (checkScopedProgramDeep_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have hc : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst source'; subst body'
  let first := source.vars + Own.Plain.slotBound body
  let ownFd : Own.Fun := { Own.immFun source with
    body := skeleton F.size first body F.ctors source.vars, vars := first + actionCount body }
  obtain ⟨terminal, entry⟩ := Cfg.Proof.block_zero f ownFd
  have params : (ownFd.params.zip ownFd.sig.params).map Prod.fst = ownFd.params :=
    Cfg.Proof.zip_fst (by simp [ownFd, Own.immFun])
  have size := generate_size (checkScopedProgramDeep_generate checked)
  refine ⟨fd, {
    params := ownFd.params.zip ownFd.sig.params
    body := Cfg.Proof.spine ownFd.body
    term := terminal }, lookup, ?_, params, ?_, ?_, ?_⟩
  · simpa only [lowering, lowerFunction, Cfg.Fun.block?, ownFd, first] using entry
  · simp [ownFd, Own.immFun]
  · dsimp only [ownFd, first]; rw [size, funcFirst_eq bodyLookup]
  · simpa only [size, funcFirst_eq bodyLookup] using bounds

theorem checked_entry_at_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[0]? = some block)
    (values : List Own.RVal) (arity : values.length = source.params.length)
    (callers : List (Cfg.Frame × Fir.Var)) (H : Own.Heap) :
    let entry : Cfg.Frame := {
      fn := f, blk := 0, rest := block.body
      env := Own.bindAll .leaf (source.params.map Prod.fst) values }
    step P (.call f values callers H) = .next (.run entry callers H) true ∧
      At F P entry (Own.bindAll .leaf (source.params.map Prod.fst) values) [] body .leaf := by
  obtain ⟨fd', block', lookup', blockLookup', params, length, _, _⟩ :=
    checked_entry_block_deep checked range sourceLookup bodyLookup
  have sameFd : fd' = fd := Option.some.inj (lookup'.symm.trans lookup)
  subst fd'
  have sameBlock : block' = block := Option.some.inj (blockLookup'.symm.trans blockLookup)
  subst block'
  intro entry
  have actual : step P (.call f values callers H) = .next (.run entry callers H) true := by
    have called := Cfg.Proof.step_callN (pol := Own.AllocPol.rc) lookup blockLookup
      (arity.trans length.symm) (stk := callers) (H := H)
    rw [params] at called
    exact called
  obtain ⟨frame, sourceStep, layout⟩ := checked_entry_step_deep checked range sourceLookup bodyLookup
    values arity callers H
  have equal := sourceStep.symm.trans actual
  have frameEq := (Cfg.State.run.inj (Sem.Step.next.inj equal).1).1
  subst frame
  exact ⟨actual, layout⟩

theorem checked_prefix_cursor_deep
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {actions : List Action} {code : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (layout : At F P source ρ saved (Own.Plain.actionPrefix actions code) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    {addresses : Rt.Rc.Procs.AddressMap} {D : Nat → Prop} {target : Lir.Env}
    (words : Proof.Physical.Bridge.FusedWords addresses D (funcFirst bodies source.fn sourceFunction) source.env target) :
    ∃ first tail,
      source.rest = encodePrefix P.base.size first actions ++ tail ∧
      At F P {source with rest := tail} ρ saved code rslots ∧
      (∀ dummy, first ≤ dummy → source.env.get? dummy = none) := by
  obtain ⟨emitted, slotBase, head, after⟩ := layout.action_prefix_cursor
  cases actions with
  | nil =>
    refine ⟨funcFirst bodies source.fn sourceFunction, _, ?_, after,
      fun dummy bound => words.reserved_absent bound⟩
    simpa only [encodePrefix, List.nil_append] using head
  | cons action actions =>
    obtain ⟨fd, scope, params, acc, next, supply, lower, slotBase', lookup, range, codeLayout, cursor,
      sub, bounded, loSlot, slotSub, names, vb, rc, joins⟩ := layout
    obtain ⟨terminal, blockLookup⟩ := Cfg.Proof.impl_head codeLayout
    have member : marker P.base.size emitted action ∈
        (acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size supply
          (Own.Plain.actionPrefix (action :: actions) code) F.ctors slotBase')) := by
      rw [← cursor, head]; simp [encodePrefix]
    have markerBound := (checked_marker_bounds_deep checked range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size emitted action) (decode_marker P.base.size emitted action)).1
    exact ⟨emitted, _, head, after,
      fun dummy bound => words.reserved_absent (Nat.le_trans markerBound bound)⟩

theorem checked_binding_real_deep
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {rhs : Fir.Rhs} {code : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : At F P source ρ saved (.bind x rhs code) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    (unreserved : reserved P.base.size (.bind x (Own.immRhs rhs)) = false)
    (nonReuse : isReuseOp P.base.size (.bind x (Own.immRhs rhs)) = false) :
    x < funcFirst bodies source.fn sourceFunction := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before
  obtain ⟨terminal, blockLookup⟩ := Cfg.Proof.impl_head layout
  have checkedFunction := checked_source_bounds_deep checked range sourceLookup lookup
  have each := (functionBounds_block checkedFunction blockLookup).2.1
  have member : Cfg.Instr.bind x (Own.immRhs rhs) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.bind x rhs code) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have bound := List.all_eq_true.mp each _ member
  cases heu : isEnsureUniqOp P.base.size (.bind x (Own.immRhs rhs)) with
  | false =>
    simp only [instrBound, unreserved, nonReuse, heu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at bound
    exact bound.1
  | true =>
    simp only [instrBound, unreserved, nonReuse, heu, Bool.false_eq_true, ↓reduceIte] at bound
    cases hd : decodeEnsureUniq P.base.size (.bind x (Own.immRhs rhs)) with
    | none => simp [hd] at bound
    | some p =>
      obtain ⟨dst, src⟩ := p
      have hdst : dst = x := by
        cases hrhs : Own.immRhs rhs with
        | fir frhs =>
          cases frhs with
          | call f args =>
            simp only [hrhs, decodeEnsureUniq] at hd
            split at hd
            · cases args with
              | nil => cases hd
              | cons a rest =>
                cases a with
                | var _ =>
                  cases rest with
                  | nil => exact (Prod.mk.inj (Option.some.inj hd)).1.symm
                  | cons _ _ => cases hd
                | _ => cases hd
            · cases hd
          | _ => simp [hrhs, decodeEnsureUniq] at hd
        | _ => simp [hrhs, decodeEnsureUniq] at hd
      subst hdst
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at bound
      exact bound.1

theorem checked_binding_bounds_deep
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {pairs : List (Nat × Cfg.Fun)} (consuming : consumeAll P = .ok pairs)
    {source : Cfg.Frame} {sourceFd : Fir.Fun} {actualFd : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFd)
    (actualLookup : (consumed P pairs).fun? source.fn = some actualFd)
    {env : Own.Env} {joins : List Own.Plain.JEntry} {x : Nat} {rhs : Fir.Rhs}
    {cont : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBind : At F P source env joins (.bind x rhs cont) rslots)
    (pureRhs : Proof.Physical.Bridge.Scalar.PureRhs (Own.immRhs rhs)) :
    funcFirst bodies source.fn sourceFd ≤ Rt.Proof.supOf actualFd ∧
      x < funcFirst bodies source.fn sourceFd := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    _, _, _, _, _, _, _, _⟩ := atBind
  have size := generate_size (checkScopedProgramDeep_generate checked)
  have rangeP : source.fn < P.base.size := by rw [size]; exact range
  obtain ⟨original, actual, lookup', consume, actualLookup'⟩ := consumed_entry consuming rangeP
  have eqOriginal : original = fd := Option.some.inj (lookup'.symm.trans lookup)
  have eqActual : actual = actualFd := Option.some.inj (actualLookup'.symm.trans actualLookup)
  subst original; subst actual
  refine ⟨checked_consumed_sup_deep checked range sourceLookup lookup consume, ?_⟩
  obtain ⟨term, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block (checked_source_bounds_deep checked range sourceLookup lookup) blockLookup
  have member : Cfg.Instr.bind x (Own.immRhs rhs) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.bind x rhs cont) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have binding := List.all_eq_true.mp bound.2.1 _ member
  have ordinary := Proof.Physical.Bridge.Scalar.pure_unreserved P.base.size x pureRhs
  have nonReuse := Proof.Physical.Bridge.Scalar.pure_nonReuse P.base.size x pureRhs
  have nonEnsureUniq := Proof.Physical.Bridge.Scalar.pure_nonEnsureUniq P.base.size x pureRhs
  simp only [instrBound, ordinary, nonReuse, nonEnsureUniq, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at binding
  exact binding.1

end IxCC.Cfg.Rc.Native.Spec

namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec

theorem lowerAuto_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    ∃ original, Native.lowerAuto config F bodies P borrows uniqs = .ok original ∧
      lowered = assemble original (layoutOf P) ∧ lowered.runtime.program.check = .ok () := by
  change ((do
    let original ← Native.lowerAuto config F bodies P borrows uniqs
    let result := assemble original (layoutOf P)
    result.runtime.program.check
    return result) : Except String Lowered) = .ok lowered at accepted
  cases hn : Native.lowerAuto config F bodies P borrows uniqs with
  | error e => rw [hn] at accepted; cases accepted
  | ok original =>
    simp only [hn, bind, Except.bind] at accepted
    cases hc : (assemble original (layoutOf P)).runtime.program.check with
    | error e => rw [hc] at accepted; cases accepted
    | ok u =>
      cases u
      simp only [hc, pure, Except.pure, Except.ok.injEq] at accepted
      subst lowered
      exact ⟨original, rfl, rfl, hc⟩

theorem lowerAuto_eq_lower {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkProgram F bodies P borrows uniqs = true) :
    Public.lowerAuto config F bodies P borrows uniqs =
      Public.lower config F bodies P borrows uniqs := by
  unfold Public.lowerAuto Public.lower
  rw [Native.Spec.lowerAuto_eq_lower h]

theorem accepted_drop_auto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    lowered.runtime.program.funcs[lowered.drop]? =
      some (dropWrapper (layoutOf P).decProc) := by
  obtain ⟨original, _, rfl, _⟩ := lowerAuto_parts accepted
  exact assemble_drop original (layoutOf P)

theorem accepted_init_auto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    lowered.runtime.program.funcs[lowered.runtime.init]? = some Rt.Procs.cxInit := by
  obtain ⟨original, native, rfl, _⟩ := lowerAuto_parts accepted
  obtain ⟨main, pairs, funcs, _, _, _, _, _, _, _, length, program, init, _⟩ :=
    Native.Spec.lowerAuto_parts native
  have lookup : original.program.funcs[original.init]? = some Rt.Procs.cxInit := by
    rw [program, init]
    have hge : (layoutOf P).sourceCount ≤ (layoutOf P).init := by
      simp [layoutOf, Native.Layout.init, Native.Layout.incProc]; omega
    have hinl : (inlinedProgram (layoutOf P) funcs main).funcs[(layoutOf P).init]? = some Rt.Procs.cxInit := by
      have hle : (layoutOf P).init ≤ (layoutOf P).isUniqueProc := by
        simp [Native.Layout.isUniqueProc]
      have hneDec : (layoutOf P).init ≠ (layoutOf P).decProc := by
        simp [Native.Layout.init, Native.Layout.decProc]; omega
      have hnpInit : Prune.isPrunableDeadRuntime (layoutOf P) (layoutOf P).init = false :=
        Prune.isPrunableDeadRuntime_init (layoutOf P)
      rw [inlinedProgram, Prune.pruneDeadRuntime_get_not_prunable hnpInit,
        FastDec.install_get_ne _ _ hneDec, InlineWrappers.inlineProgram_get_le hle,
        Prune.pruneUnusedReuse_get_le hle, Inline.inlineProgram_get_ge _ _ hge]
      exact raw_init (l := layoutOf P) (funcs := funcs) length main
    simp only [Lir.Program.splitCriticalEdges_eq, Array.getElem?_map, hinl, Option.map_some, cxInit_split]
  exact (assemble_existing original (layoutOf P) (Array.getElem?_eq_some_iff.mp lookup).1).trans lookup

theorem initialize_heap_auto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered)
    (pairs : List (Nat × Cfg.Fun))
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval {lowered.runtime.program with main := lowered.runtime.init}
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      HeapState P pairs ({} : Own.Heap) (fun _ => none) initialized (fun _ => 0) []
        context base base limit size.toNat [] (fun _ => []) :=
  HeapState.initialize (program := {lowered.runtime.program with main := lowered.runtime.init})
    (accepted_init_auto accepted) rfl region readable

private theorem consumed_params_auto {P : Cfg.Rc.Program} {layout : Native.Layout} {fd actual : Cfg.Fun}
    (accepted : Native.consumeFunction P layout fd = .ok actual) : actual.params = fd.params := by
  have parts := consumeFunction_parts accepted
  cases blocks : fd.blocks with
  | nil =>
    have empty : actual.blocks = [] := List.length_eq_zero_iff.mp (by simpa [blocks] using parts.2.2.2.2.1)
    simp [Cfg.Fun.params, blocks, empty]
  | cons block rest =>
    obtain ⟨body, _, first⟩ := parts.2.2.2.2.2 (show fd.blocks[0]? = some block by simp [blocks])
    have head : actual.blocks.head? = some {block with body} := by
      simpa only [List.head?_eq_getElem?] using first
    simp [Cfg.Fun.params, blocks, head]

private theorem assembled_function_auto {original : Rt.Lowered} {layout : Native.Layout}
    {functions : List Lir.Func} {main f : Nat} {function : Lir.Func}
    (program : original.program = (inlinedProgram layout functions main).splitCriticalEdges)
    (lookup : (inlinedProgram layout functions main).funcs[f]? = some function) :
    (assemble original layout).runtime.program.funcs[f]? =
      some function.splitCriticalEdges := by
  have actual : original.program.funcs[f]? = some function.splitCriticalEdges := by
    rw [program]; simp [Lir.Program.splitCriticalEdges_eq, lookup]
  exact (assemble_existing original layout (Array.getElem?_eq_some_iff.mp actual).1).trans actual

theorem public_root_auto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered)
    {r fn : Nat} {symbol : String} (root : lowered.runtime.roots[r]? = some (fn, symbol))
    (range : fn < P.base.size) :
    ∃ fd function, P.base.fun? fn = some fd ∧
      lowered.runtime.program.funcs[fn]? = some function ∧
      function.conv = .sysvExport symbol ∧ function.params.length = fd.params.length ∧
      fn ≠ lowered.runtime.init ∧ fn ≠ lowered.drop := by
  obtain ⟨original, native, rfl, _⟩ := lowerAuto_parts accepted
  obtain ⟨main, pairs, functions, _, _, _, _, consuming, _, lowering, length, program,
    init, _, _, roots, _⟩ := Native.Spec.lowerAuto_parts native
  obtain ⟨fd, actual, fdLookup, consumed, actualLookup⟩ := consumed_entry consuming range
  obtain ⟨actual', function, actualLookup', loweredFunction, functionLookup⟩ :=
    (Rt.Proof.functions_spec lowering).2 (i := fn) (f := fn) (by simp [range])
  have equal : actual' = actual := Option.some.inj (actualLookup'.symm.trans actualLookup)
  subst actual'
  have convention : Rt.Proof.convOf (rootsOf config P) fn = .sysvExport symbol := by
    have member : (fn, symbol) ∈ rootsOf config P := by
      rw [← roots]; exact List.mem_of_getElem? root
    have found := Rt.Proof.lookup_dedup
      (P.base.exports.zipIdx.map fun (f, i) =>
        (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))) member
    change (rootsOf config P).lookup fn = some symbol at found
    simp only [Rt.Proof.convOf, found]
  obtain ⟨params, conv⟩ := Rt.Proof.function_params loweredFunction
  have raw : (rawProgram (layoutOf P) functions main).funcs[fn]? = some function :=
    (raw_source main fn (by omega)).trans functionLookup
  have inlFn : (inlinedProgram (layoutOf P) functions main).funcs[fn]? =
      some (Inline.inlineFunc (layoutOf P) function) := by
    have hlt : fn < (layoutOf P).sourceCount := range
    have hle : fn ≤ (layoutOf P).isUniqueProc := by
      simp [layoutOf, Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.incProc]; omega
    have hneDec : fn ≠ (layoutOf P).decProc := by
      simp [layoutOf, Native.Layout.decProc, Native.Layout.incProc]; omega
    have hnpFn : Prune.isPrunableDeadRuntime (layoutOf P) fn = false := by
      unfold Prune.isPrunableDeadRuntime
      rw [decide_eq_false_iff_not]
      simp only [layoutOf, Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc,
        Native.Layout.incProc]
      intro hbad; rcases hbad with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ | h1 <;> omega
    rw [inlinedProgram, Prune.pruneDeadRuntime_get_not_prunable hnpFn,
      FastDec.install_get_ne _ _ hneDec,
      InlineWrappers.inlineProgram_get_le hle,
      Prune.pruneUnusedReuse_get_le hle,
      Inline.inlineProgram_get_lt _ _ hlt, raw]; rfl
  have final := assembled_function_auto program inlFn
  refine ⟨fd, (Inline.inlineFunc (layoutOf P) function).splitCriticalEdges, fdLookup, final, ?_, ?_, ?_, ?_⟩
  · exact (Rt.Proof.split_params_conv (Inline.inlineFunc (layoutOf P) function)).2.trans (conv.trans convention)
  · rw [(Rt.Proof.split_params_conv (Inline.inlineFunc (layoutOf P) function)).1]
    change function.params.length = fd.params.length
    rw [params, consumed_params_auto consumed]
  · change fn ≠ original.init
    rw [init]; simp only [layoutOf, Native.Layout.init, Native.Layout.incProc]; omega
  · change fn ≠ original.program.funcs.size
    have splitLookup : original.program.funcs[fn]? =
        some (Inline.inlineFunc (layoutOf P) function).splitCriticalEdges := by
      rw [program]; simp [Lir.Program.splitCriticalEdges_eq, inlFn]
    exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp splitLookup).1

theorem public_init_auto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    ∃ function, lowered.runtime.program.funcs[lowered.runtime.init]? = some function ∧
      function.conv = .sysvExport Rt.Procs.initSymbol ∧ function.params.length = 2 ∧
      lowered.runtime.init ≠ lowered.drop := by
  obtain ⟨original, native, rfl, _⟩ := lowerAuto_parts accepted
  obtain ⟨main, pairs, functions, _, _, _, _, _, _, _, length, program, init, _⟩ :=
    Native.Spec.lowerAuto_parts native
  have raw := raw_init (l := layoutOf P) length main
  have hge : (layoutOf P).sourceCount ≤ (layoutOf P).init := by
    simp [layoutOf, Native.Layout.init, Native.Layout.incProc]; omega
  have inlInit : (inlinedProgram (layoutOf P) functions main).funcs[(layoutOf P).init]? =
      some Rt.Procs.cxInit := by
    have hle : (layoutOf P).init ≤ (layoutOf P).isUniqueProc := by
      simp [Native.Layout.isUniqueProc]
    have hneDec : (layoutOf P).init ≠ (layoutOf P).decProc := by
      simp [Native.Layout.init, Native.Layout.decProc]; omega
    rw [inlinedProgram,
      Prune.pruneDeadRuntime_get_not_prunable (Prune.isPrunableDeadRuntime_init _),
      FastDec.install_get_ne _ _ hneDec,
      InlineWrappers.inlineProgram_get_le hle,
      Prune.pruneUnusedReuse_get_le hle,
      Inline.inlineProgram_get_ge _ _ hge]
    exact raw
  have final := assembled_function_auto program inlInit
  refine ⟨Rt.Procs.cxInit.splitCriticalEdges, ?_, ?_, ?_, ?_⟩
  · change (assemble original (layoutOf P)).runtime.program.funcs[original.init]? = _
    rw [init]; exact final
  · exact (Rt.Proof.split_params_conv Rt.Procs.cxInit).2
  · exact congrArg List.length (Rt.Proof.split_params_conv Rt.Procs.cxInit).1
  · change original.init ≠ original.program.funcs.size
    have splitLookup : original.program.funcs[(layoutOf P).init]? = some Rt.Procs.cxInit.splitCriticalEdges := by
      rw [program]; simp [Lir.Program.splitCriticalEdges_eq, inlInit]
    rw [init]; exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp splitLookup).1

theorem public_roots_auto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    lowered.runtime.roots.map Prod.fst = P.base.exports := by
  obtain ⟨original, native, rfl, _⟩ := lowerAuto_parts accepted
  obtain ⟨main, pairs, functions, _, _, _, _, _, _, _, _, _, _, _, _, roots, _⟩ :=
    Native.Spec.lowerAuto_parts native
  change original.roots.map Prod.fst = _
  rw [roots]
  simp [rootsOf, List.map_map, Function.comp_def]

end IxCC.Cfg.Rc.Public.Spec
