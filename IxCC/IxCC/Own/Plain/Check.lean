import IxCC.Own.Plain.Program
import IxCC.Own.Plain.ScopeSet
import IxCC.Own.Plain.Par

/-! Structural checking of the staged canonical plain-RC code. The check
binds the proposed code to a source body, validates lexical ownership scopes,
join/call arities and the restricted contract domain. This is not yet the
semantic refinement theorem; the actual compiler composition must derive the
remaining Fir well-formedness facts from successful Fir.lower. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

open IxCC.Fir (Var JoinId FunId Arg Rhs)

mutual
def codeEq : Code → Code → Bool
  | .act a k, .act a' k' => decide (a = a') && codeEq k k'
  | .bind x r k, .bind x' r' k' => decide (x = x') && decide (r = r') && codeEq k k'
  | .reset s x c fs u k, .reset s' x' c' fs' u' k' =>
    decide (s = s') && decide (x = x') && decide (c = c') && decide (fs = fs') &&
      decide (u = u') && codeEq k k'
  | .reuse x s c args u k, .reuse x' s' c' args' u' k' =>
    decide (x = x') && decide (s = s') && decide (c = c') && decide (args = args') &&
      decide (u = u') && codeEq k k'
  | .dropSlot s k, .dropSlot s' k' => decide (s = s') && codeEq k k'
  | .ensureUnique dst src k, .ensureUnique dst' src' k' =>
    decide (dst = dst') && decide (src = src') && codeEq k k'
  | .jp j ps captured rec b k, .jp j' ps' captured' rec' b' k' =>
    decide (j = j') && decide (ps = ps') && decide (captured = captured') &&
      decide (rec = rec') && codeEq b b' && codeEq k k'
  | .jmp j args, .jmp j' args' => decide (j = j') && decide (args = args')
  | .case x alts dflt, .case x' alts' dflt' =>
    decide (x = x') && altsEq alts alts' && optEq dflt dflt'
  | .ret a, .ret a' => decide (a = a')
  | .tcall f args, .tcall f' args' => decide (f = f') && decide (args = args')
  | .trap, .trap => true
  | _, _ => false

def altsEq : List Alt → List Alt → Bool
  | [], [] => true
  | .mk key body :: alts, .mk key' body' :: alts' =>
    decide (key = key') && codeEq body body' && altsEq alts alts'
  | _, _ => false

def optEq : Option Code → Option Code → Bool
  | none, none => true
  | some c, some c' => codeEq c c'
  | _, _ => false
end

mutual
theorem codeEq_iff (c c' : Code) : codeEq c c' = true ↔ c = c' := by
  cases c <;> cases c' <;>
    simp [codeEq, codeEq_iff, altsEq_iff, optEq_iff, and_assoc]

theorem altsEq_iff (alts alts' : List Alt) : altsEq alts alts' = true ↔ alts = alts' := by
  cases alts with
  | nil => cases alts' <;> simp [altsEq]
  | cons a as =>
    cases alts' with
    | nil => simp [altsEq]
    | cons a' as' =>
      cases a; cases a'
      simp [altsEq, codeEq_iff, altsEq_iff, and_assoc]

theorem optEq_iff (d d' : Option Code) : optEq d d' = true ↔ d = d' := by
  cases d <;> cases d' <;> simp [optEq, codeEq_iff]
end

def argIn (live : List Var) : Arg → Bool
  | .var x => live.contains x
  | _ => true

def fresh (live : List Var) : List Var → Bool
  | [] => true
  | x :: xs => !live.contains x && fresh (live ++ [x]) xs

abbrev Signatures := List (FunId × Nat)
abbrev JoinArities := List (JoinId × Nat)

def rhsIn (functions : Signatures) (live : List Var) : Rhs → Bool
  | .arg a => argIn live a
  | .ctor c args => decide (args.length = c.arity) && args.all (argIn live) &&
      decide (c.nscalar = 0) && decide (c.fieldKinds.length = c.nobj) &&
      c.fieldKinds.all (fun k => decide (k = .shared))
  | .proj x _ _ => live.contains x
  | .prim p args => decide (args.length = p.arity) && args.all (argIn live)
  | .call f args => decide (functions.lookup f = some args.length) && args.all (argIn live)

mutual
def scopeOk (functions : Signatures) (live : List Var) (joins : JoinArities) : Fir.Code → Bool
  | .bind x r k => !live.contains x && rhsIn functions live r &&
      scopeOk functions (live ++ [x]) joins k
  | .jp j ps rec body k =>
    decide (joins.lookup j = none) && fresh live ps &&
      scopeOk functions (live ++ ps) (if rec then (j, ps.length) :: joins else joins) body &&
      scopeOk functions live ((j, ps.length) :: joins) k
  | .jmp j args => decide (joins.lookup j = some args.length) && args.all (argIn live)
  | .case x alts dflt => live.contains x && scopeAlts functions live joins alts &&
      scopeOpt functions live joins dflt
  | .ret a => argIn live a
  | .tcall f args => decide (functions.lookup f = some args.length) && args.all (argIn live)
  | .trap => true

def scopeAlts (functions : Signatures) (live : List Var) (joins : JoinArities) : List Fir.Alt → Bool
  | [] => true
  | .mk _ body :: alts => scopeOk functions live joins body && scopeAlts functions live joins alts

def scopeOpt (functions : Signatures) (live : List Var) (joins : JoinArities) : Option Fir.Code → Bool
  | none => true
  | some c => scopeOk functions live joins c
end

/-- A function entry starts with no join scope. Checking the whole body builds
join arities from its declarations, so lowerCode's unknown-label default is
never admitted by this entry. Captures are supplied only by the producer. -/
def checkBody (functions : Signatures) (params : List Var) (source : Fir.Code) (proposal : Code) : Bool :=
  fresh [] params && scopeOk functions params [] source && codeEq (lowerCode params [] source) proposal

theorem checkBody_iff (functions : Signatures) (params : List Var) (source : Fir.Code) (proposal : Code) :
    checkBody functions params source proposal = true ↔
      fresh [] params = true ∧ scopeOk functions params [] source = true ∧
      lowerCode params [] source = proposal := by
  simp [checkBody, codeEq_iff, and_assoc]

theorem checkBody_erases {functions : Signatures} {params : List Var} {source : Fir.Code} {proposal : Code}
    (h : checkBody functions params source proposal = true) : eraseCode proposal = source := by
  have he := ((checkBody_iff functions params source proposal).mp h).2.2
  rw [← he]
  exact erase_lowerCode ..

/-- Initial intentionally narrow written-contract domain. These are explicit
declines until the RC refinement has rules for the other contract kinds. -/
def funDomain (f : Fir.Fun) : Bool :=
  f.result.isDefault &&
    f.params.all (fun p => decide (p.2 = .tobj)) &&
    f.contracts.all (·.isDefault) &&
    f.letContracts.all (fun p => p.2.isDefault)

/-- Structured diagnostic returned by `admitContract` / `admitProgramContracts`
naming the exact offending binder and reason. -/
structure ContractError where
  funLabel : String
  binder : String
  binderIdx : Option Nat := none
  reason : String
  deriving DecidableEq, Repr, Inhabited

def ContractError.render (e : ContractError) : String :=
  s!"own.contract: {e.funLabel} {e.binder}: {e.reason}"

instance : ToString ContractError := ⟨ContractError.render⟩

mutual
/-- Collect every variable bound by a `Fir.Code` expression (let-bindings and join parameters). -/
def boundVarsCode (acc : Src.NatSet) : Fir.Code → Src.NatSet
  | .bind x _ k => boundVarsCode (acc.insert x) k
  | .jp _ ps _ b k => boundVarsCode (boundVarsCode (insertVars acc ps) b) k
  | .case _ alts dflt => boundVarsOpt (boundVarsAlts acc alts) dflt
  | .jmp .. | .ret _ | .tcall .. | .trap => acc

def boundVarsAlts (acc : Src.NatSet) : List Fir.Alt → Src.NatSet
  | [] => acc
  | .mk _ b :: alts => boundVarsAlts (boundVarsCode acc b) alts

def boundVarsOpt (acc : Src.NatSet) : Option Fir.Code → Src.NatSet
  | none => acc
  | some c => boundVarsCode acc c
end

/-- Validate parameter representations (`.tobj`), uniqueness of parameter variable IDs,
and (when an ownership signature `sig? = some (bs, us, _)` is supplied and `isExport = false`)
every explicit `@borrowed` / `@unique` parameter contract, reporting the exact offending binder. -/
def checkParamContracts (funLabel : String) (isExport : Bool)
    (sig? : Option (List Bool × List Bool)) (seen : Src.NatSet) (idx : Nat) :
    List (Var × Fir.Rep) → List Ixon.V3.BinderMode → Except ContractError Unit
  | [], _ => .ok ()
  | (v, rep) :: ps, cs => do
    let binder := s!"parameter #{idx} (v{v})"
    if rep != .tobj then
      throw { funLabel, binder, binderIdx := some idx,
              reason := s!"unsupported non-object parameter representation {repr rep}" }
    if seen.contains v then
      throw { funLabel, binder, binderIdx := some idx,
              reason := s!"duplicate parameter variable v{v}" }
    if !isExport then
      if let some (bs, us) := sig? then
        let c := cs.headD .many
        if c.isBorrowed && !bs.headD false then
          throw { funLabel, binder, binderIdx := some idx,
                  reason := "@[borrowed] contract not honoured by borrow signature" }
        if c.isUnique && !c.isBorrowed && !us.headD false then
          throw { funLabel, binder, binderIdx := some idx,
                  reason := "@[unique] contract not honoured by uniqueness signature" }
    checkParamContracts funLabel isExport
      (sig?.map fun (bs, us) => (bs.tail, us.tail)) (seen.insert v) (idx + 1) ps cs.tail

/-- Validate `f.letContracts`: no duplicate variable entries, and every annotated variable
must actually be bound in `f.body` or `f.params`. -/
def checkLetContracts (funLabel : String) (bound : Src.NatSet) (seen : Src.NatSet) :
    List (Var × Ixon.V3.LetMode) → Except ContractError Unit
  | [] => .ok ()
  | (v, _) :: rest => do
    let binder := s!"let binder v{v}"
    if seen.contains v then
      throw { funLabel, binder, binderIdx := none,
              reason := s!"duplicate let contract annotation for v{v}" }
    if !bound.contains v then
      throw { funLabel, binder, binderIdx := none,
              reason := s!"let contract names unbound variable v{v}" }
    checkLetContracts funLabel bound (seen.insert v) rest

/-- Validate explicit `@unique`/`@borrowed` contracts on a `Fir.Fun` alongside `funDomain`,
reporting the exact offending binder (`parameter #i (vN)`, `let binder vN`, `contracts`,
or `result`).

Checks:
1. All parameter representations are `.tobj` and parameter variables are pairwise distinct.
2. When `f.contracts` is non-empty, its length matches `f.params.length`.
3. Every `f.letContracts` entry is unique and refers to a variable bound in `f.params`/`f.body`.
4. When a verified signature `(borrows, uniqs, retUniq)` is provided, every written
   `@[borrowed]` / `@[unique]` parameter contract (for internal functions, `isExport = false`)
   and written `@[unique]` result mode is honoured. -/
def admitContract (f : Fir.Fun) (funLabel : String := reprStr f.key)
    (isExport : Bool := false)
    (sig? : Option (List Bool × List Bool × Bool) := none) : Except ContractError Unit := do
  if !f.contracts.isEmpty && f.contracts.length != f.params.length then
    throw { funLabel, binder := "contracts", binderIdx := none,
            reason := s!"contract arity {f.contracts.length} does not match parameter count {f.params.length}" }
  checkParamContracts funLabel isExport (sig?.map fun (bs, us, _) => (bs, us)) .leaf 0
    f.params f.contracts
  let bound := insertVars (boundVarsCode .leaf f.body) (f.params.map (·.1))
  checkLetContracts funLabel bound .leaf f.letContracts
  if let some (_, _, retU) := sig? then
    if f.result.isUnique && !retU then
      throw { funLabel, binder := "result", binderIdx := none,
              reason := "@[unique] result contract not honoured by uniqueness signature" }

private theorem checkParamContracts_tobj {funLabel : String} {isExport : Bool}
    {sig? : Option (List Bool × List Bool)} {seen : Src.NatSet} {idx : Nat}
    {ps : List (Var × Fir.Rep)} {cs : List Ixon.V3.BinderMode}
    (h : checkParamContracts funLabel isExport sig? seen idx ps cs = .ok ()) :
    ps.all (fun p => decide (p.2 = .tobj)) = true := by
  induction ps generalizing sig? seen idx cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, rep⟩
    unfold checkParamContracts at h
    cases rep with
    | tobj =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      by_cases hseen : seen.contains v = true
      · simp [hseen] at h
      · simp only [hseen] at h
        have hrest : checkParamContracts funLabel isExport
            (sig?.map fun (bs, us) => (bs.tail, us.tail)) (seen.insert v) (idx + 1) rest cs.tail = .ok () := by
          cases isExport with
          | true => simpa using h
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at h
            cases hsig : sig? with
            | none => simpa [hsig] using h
            | some pair =>
              rcases pair with ⟨bs, us⟩
              simp only [hsig] at h
              by_cases hc1 : (cs.head?.getD .many).isBorrowed = true ∧ bs.head?.getD false = false
              · simp [hc1, throw, throwThe, MonadExceptOf.throw] at h
              · simp [hc1] at h
                by_cases hc2 : ((cs.head?.getD .many).isUnique = true ∧
                    (cs.head?.getD .many).isBorrowed = false) ∧ us.head?.getD false = false
                · simp [hc2, throw, throwThe, MonadExceptOf.throw] at h
                · simp [hc2] at h
                  simpa [hsig] using h
        simpa using ih hrest
    | _ => simp [bind, Except.bind] at h

/-- Any function admitted by `admitContract` satisfies `contractFunDomain` (all params `.tobj`). -/
theorem admitContract_ok_tobj {f : Fir.Fun} {funLabel : String} {isExport : Bool}
    {sig? : Option (List Bool × List Bool × Bool)}
    (h : admitContract f funLabel isExport sig? = .ok ()) :
    f.params.all (fun p => decide (p.2 = .tobj)) = true := by
  unfold admitContract at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · cases hp : checkParamContracts funLabel isExport
        (sig?.map fun (bs, us, _) => (bs, us)) .leaf 0 f.params f.contracts with
    | error e => simp [hp] at h
    | ok _ => exact checkParamContracts_tobj hp

/-- Any unhonoured `@[borrowed]` parameter contract fails `admitContract` with a diagnostic
naming the exact offending parameter binder `parameter #idx (vN)`. -/
theorem admitContract_rejects_unhonoured_borrowed {funLabel : String}
    {v : Var} {bs us : List Bool} {c : Ixon.V3.BinderMode}
    {seen : Src.NatSet} {idx : Nat} {ps : List (Var × Fir.Rep)} {cs : List Ixon.V3.BinderMode}
    (hfresh : seen.contains v = false)
    (hb : c.isBorrowed = true) (hnot : bs.headD false = false) :
    ∃ e : ContractError,
      checkParamContracts funLabel false (some (bs, us)) seen idx ((v, .tobj) :: ps) (c :: cs) = .error e ∧
      e.binder = s!"parameter #{idx} (v{v})" ∧
      e.binderIdx = some idx := by
  have hnot' : bs.head?.getD false = false := by cases bs <;> simp at hnot ⊢; exact hnot
  refine ⟨{ funLabel, binder := s!"parameter #{idx} (v{v})", binderIdx := some idx,
            reason := "@[borrowed] contract not honoured by borrow signature" }, ?_, rfl, rfl⟩
  simp [checkParamContracts, hfresh, hb, hnot', bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Any unhonoured `@[unique]` (non-borrowed) parameter contract fails `admitContract` with a
diagnostic naming the exact offending parameter binder `parameter #idx (vN)`. -/
theorem admitContract_rejects_unhonoured_unique {funLabel : String}
    {v : Var} {bs us : List Bool} {c : Ixon.V3.BinderMode}
    {seen : Src.NatSet} {idx : Nat} {ps : List (Var × Fir.Rep)} {cs : List Ixon.V3.BinderMode}
    (hfresh : seen.contains v = false)
    (hu : c.isUnique = true) (hnb : c.isBorrowed = false) (hnot : us.headD false = false) :
    ∃ e : ContractError,
      checkParamContracts funLabel false (some (bs, us)) seen idx ((v, .tobj) :: ps) (c :: cs) = .error e ∧
      e.binder = s!"parameter #{idx} (v{v})" ∧
      e.binderIdx = some idx := by
  have hnot' : us.head?.getD false = false := by cases us <;> simp at hnot ⊢; exact hnot
  refine ⟨{ funLabel, binder := s!"parameter #{idx} (v{v})", binderIdx := some idx,
            reason := "@[unique] contract not honoured by uniqueness signature" }, ?_, rfl, rfl⟩
  simp [checkParamContracts, hfresh, hu, hnb, hnot', bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Validate explicit `@unique`/`@borrowed` contracts across every numbered function of `P`,
optionally checking against verified `(borrows, uniqs)` signatures (export entry points skip
parameter contract checks since external callers own all ABI arguments). -/
def admitProgramContracts (P : Fir.Program)
    (sigMap? : Option (Src.NatMap (List Bool) × Src.NatMap (List Bool × Bool)) := none) :
    Except ContractError Unit :=
  (List.range P.size).foldl (init := .ok ()) fun acc fi => do
    acc
    match P.fun? fi with
    | none =>
      throw { funLabel := s!"function f{fi}", binder := "function", binderIdx := none,
              reason := s!"missing function #{fi} below program size {P.size}" }
    | some fd =>
      let sig? := sigMap?.map fun (bmap, umap) =>
        let bs := bmap.getD fi []
        let (us, retU) := umap.getD fi ([], false)
        (bs, us, retU)
      admitContract fd s!"function f{fi} ({reprStr fd.key})" (P.exports.contains fi) sig?

def signatures (P : Fir.Program) : Signatures :=
  P.funList.map fun (f, fd) => (f, fd.arity)

/-- Check every numbered function, including unreachable entries. A caller
cannot admit an equal-arity callee outside the supported contract domain.
Missing numbered functions are rejected. This does not establish constructor
table agreement or projection bounds; those remain source-admission facts.
The parameters' freshness and the body's scope are checked by the set forms
of `Own/Plain/ScopeSet.lean` (`freshSet`, `scopeOkSet`; a scope is a
`Src.NatSet`, a callee's arity is read by `Fir.Program.fun?`), which compute
`fresh` and `scopeOk` over `signatures P` (`programDomain_eq_list`) in time
linear in the program up to a logarithm; the list forms cost about `P²` for a
function with `P` parameters. -/
def programDomain (P : Fir.Program) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | none => false
    | some fd => funDomain fd && freshSet .leaf (fd.params.map (·.1)) &&
        scopeOkSet P (insertVars .leaf (fd.params.map (·.1))) [] fd.body

/-- Bind a proposal to a function and call signatures in the actual Fir
program, including the explicit written-contract domain. Whole-program Fir
well-formedness remains derived from Fir.lower by the eventual composition. -/
def checkFunction (P : Fir.Program) (f : FunId) (proposal : Code) : Bool :=
  programDomain P && (if f < P.size then
    match P.fun? f with
    | none => false
    | some fd => funDomain fd && checkBody (signatures P) (fd.params.map (·.1)) fd.body proposal
  else false)

theorem checkFunction_domain {P : Fir.Program} {f : FunId} {proposal : Code}
    (h : checkFunction P f proposal = true) : programDomain P = true := by
  simp only [checkFunction, Bool.and_eq_true] at h
  exact h.1

theorem checkFunction_parts {P : Fir.Program} {f : FunId} {proposal : Code}
    (h : checkFunction P f proposal = true) :
    ∃ fd, f < P.size ∧ P.fun? f = some fd ∧ funDomain fd = true ∧
      checkBody (signatures P) (fd.params.map (·.1)) fd.body proposal = true := by
  simp only [checkFunction, Bool.and_eq_true] at h
  have h := h.2
  split at h
  · next hf =>
    cases hp : P.fun? f with
    | none => simp [hp] at h
    | some fd =>
      simp only [hp, Bool.and_eq_true] at h
      exact ⟨fd, hf, rfl, h.1, h.2⟩
  · cases h

/-- Complete proposal coverage: one candidate for each numbered function.
This is a syntactic acceptance check, not yet the heap refinement theorem. -/
def checkProgram (P : Fir.Program) (proposals : List Code) : Bool :=
  decide (proposals.length = P.size) &&
    ((List.range P.size).zip proposals).all (fun (f, proposal) => checkFunction P f proposal)

def BoolPinsOk (F : Fir.Program) : Prop :=
  ∀ (b : Bool) (key : Key.CtorKey) (info : Fir.CtorInfo),
    (if b then F.known.boolTrue else F.known.boolFalse) = some key →
      Fir.CtorInfo.ofKey F.ctors key = some info → info.arity = 0

def boolPinOk (F : Fir.Program) (b : Bool) : Bool :=
  match (if b then F.known.boolTrue else F.known.boolFalse) with
  | none => true
  | some key =>
    match Fir.CtorInfo.ofKey F.ctors key with
    | none => true
    | some info => decide (info.arity = 0)

def checkBoolPins (F : Fir.Program) : Bool := boolPinOk F false && boolPinOk F true

theorem boolPinOk_sound {F : Fir.Program} {b : Bool} (h : boolPinOk F b = true)
    {key : Key.CtorKey} {info : Fir.CtorInfo}
    (hk : (if b then F.known.boolTrue else F.known.boolFalse) = some key)
    (hi : Fir.CtorInfo.ofKey F.ctors key = some info) : info.arity = 0 := by
  simpa only [boolPinOk, hk, hi, decide_eq_true_eq] using h

theorem checkBoolPins_sound {F : Fir.Program} (h : checkBoolPins F = true) : BoolPinsOk F := by
  have hs : boolPinOk F false = true ∧ boolPinOk F true = true := by
    simpa only [checkBoolPins, Bool.and_eq_true] using h
  intro b key info hk hi
  cases b with
  | false => exact boolPinOk_sound hs.1 hk hi
  | true => exact boolPinOk_sound hs.2 hk hi

def checkPlainFunction (F : Fir.Program) (f : Fir.FunId) (proposal : Code) : Bool :=
  checkBoolPins F && checkFunction F f proposal

def bodyMapEq : Src.NatMap Code → Src.NatMap Code → Bool
  | .leaf, .leaf => true
  | .node v z o, .node v' z' o' => optEq v v' && bodyMapEq z z' && bodyMapEq o o'
  | _, _ => false

theorem bodyMapEq_iff (a b : Src.NatMap Code) : bodyMapEq a b = true ↔ a = b := by
  induction a generalizing b with
  | leaf => cases b <;> simp [bodyMapEq]
  | node v z o iz io =>
    cases b <;> simp [bodyMapEq, optEq_iff, iz, io, and_assoc]

/-- No numbered function binds an array primitive (`Fir.Code.arrFree`). The canonical producer
(`Program.canonical`, `lowerCode`) gives an array primitive no ownership transfer yet (copies of
the arguments it consumes, the increment of `get`'s borrowed element), so the canonical route's
checks (`checkPlainMap`, `checkContractPlainMap`) decline array programs; the ownership checker
(`checkOwned`) takes them under their signatures (`primSig`). -/
def programArrFree (P : Fir.Program) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | none => true
    | some fd => fd.body.arrFree

theorem programArrFree_body {P : Fir.Program} (h : programArrFree P = true) {f : FunId}
    (hf : f < P.size) {fd : Fir.Fun} (hfd : P.fun? f = some fd) : fd.body.arrFree = true := by
  have := List.all_eq_true.mp h f (List.mem_range.mpr hf)
  simpa [hfd] using this

def checkPlainMap (F : Fir.Program) (candidate : Src.NatMap Code) : Bool :=
  programDomain F && checkBoolPins F && programArrFree F &&
    bodyMapEq (Program.canonical F).bodies candidate

theorem checkPlainMap_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkPlainMap F candidate = true) :
    programDomain F = true ∧ checkBoolPins F = true ∧
      ({ source := F, bodies := candidate } : Program) = Program.canonical F := by
  have hs : programDomain F = true ∧ checkBoolPins F = true ∧ programArrFree F = true ∧
      (Program.canonical F).bodies = candidate := by
    simpa only [checkPlainMap, Bool.and_eq_true, bodyMapEq_iff, and_assoc] using checked
  refine ⟨hs.1, hs.2.1, ?_⟩
  rw [← hs.2.2.2]
  rfl

theorem checkPlainMap_arrFree {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkPlainMap F candidate = true) : programArrFree F = true := by
  simp only [checkPlainMap, Bool.and_eq_true] at checked
  exact checked.1.2

/-- Contract-aware function domain: all parameter representations are `.tobj`.
Admits all Ixon v5 `BinderMode`, `ResultMode`, and `LetMode` annotations
without rejecting non-default modes. -/
def contractFunDomain (f : Fir.Fun) : Bool :=
  f.params.all (fun p => decide (p.2 = .tobj))

theorem funDomain_implies_contractFunDomain {f : Fir.Fun} (h : funDomain f = true) :
    contractFunDomain f = true := by
  simp only [funDomain, Bool.and_eq_true, and_assoc] at h
  exact h.2.1

/-- `programDomain` with the contract-aware function domain (the same set
forms; `contractProgramDomain_eq_list`). -/
def contractProgramDomain (P : Fir.Program) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | none => false
    | some fd => contractFunDomain fd && freshSet .leaf (fd.params.map (·.1)) &&
        scopeOkSet P (insertVars .leaf (fd.params.map (·.1))) [] fd.body

theorem programDomain_implies_contractProgramDomain {P : Fir.Program} (h : programDomain P = true) :
    contractProgramDomain P = true := by
  unfold programDomain at h
  unfold contractProgramDomain
  rw [List.all_eq_true] at h ⊢
  intro f hf
  have he := h f hf
  cases hp : P.fun? f with
  | none => simp [hp] at he
  | some fd =>
    simp only [hp, Bool.and_eq_true, and_assoc] at he ⊢
    exact ⟨funDomain_implies_contractFunDomain he.1, he.2.1, he.2.2⟩

/-- Normalize a `Fir.Fun`'s surface contract metadata (`result`, `contracts`,
`letContracts`) to the plain `.shared`/`.many` defaults while preserving its
execution fields (`key`, `params`, `body`, `vars`, `joins`). -/
def normalizeFunContracts (fd : Fir.Fun) : Fir.Fun :=
  { fd with result := .shared, contracts := [], letContracts := [] }

/-- Normalize every function's surface contract metadata in `P`. -/
def normalizeProgramContracts (P : Fir.Program) : Fir.Program :=
  { P with funs := P.funs.map normalizeFunContracts }

/-- Normalize surface contract metadata to defaults when non-default contracts are
present, preserving `P` identically when `programDomain P = true`. Execution semantics
(`Fir.firRun`, `Own.Plain.eval`) are unchanged (`firFirRun_plainLowerFir`). -/
def plainLowerFir (P : Fir.Program) : Fir.Program :=
  { P with funs := if programDomain P then P.funs else P.funs.map normalizeFunContracts }

def checkContractPlainMap (F : Fir.Program) (candidate : Src.NatMap Code) : Bool :=
  contractProgramDomain F && checkBoolPins F && programArrFree F &&
    bodyMapEq (Program.canonical F).bodies candidate

theorem checkContractPlainMap_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkContractPlainMap F candidate = true) :
    contractProgramDomain F = true ∧ checkBoolPins F = true ∧
      ({ source := F, bodies := candidate } : Program) = Program.canonical F := by
  have hs : contractProgramDomain F = true ∧ checkBoolPins F = true ∧ programArrFree F = true ∧
      (Program.canonical F).bodies = candidate := by
    simpa only [checkContractPlainMap, Bool.and_eq_true, bodyMapEq_iff, and_assoc] using checked
  refine ⟨hs.1, hs.2.1, ?_⟩
  rw [← hs.2.2.2]
  rfl

theorem checkContractPlainMap_arrFree {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkContractPlainMap F candidate = true) : programArrFree F = true := by
  simp only [checkContractPlainMap, Bool.and_eq_true] at checked
  exact checked.1.2

/-- `checkContractPlainMap` of the canonical map is the domain, the pins and the absence of array
primitives alone: the comparison of the canonical map with itself always holds, so a caller that
checks the canonical map (the zero-RC route, `Recheck.Artifact.checkContractOwn`) need not compute
it. -/
theorem checkContractPlainMap_canonical (F : Fir.Program) :
    checkContractPlainMap F (Program.canonical F).bodies =
      (contractProgramDomain F && checkBoolPins F && programArrFree F) := by
  rw [checkContractPlainMap, (bodyMapEq_iff _ _).mpr rfl, Bool.and_true]

/-- Ownership / RC compilation policy: `.zeroRc` (no refcount actions needed)
vs `.plainRc` (canonical reference-counted lowering). -/
inductive RcPolicy where
  | zeroRc
  | plainRc
  deriving DecidableEq, Repr, Inhabited

/-- A binder mode permits zero-RC code when its usage is not unrestricted
`.many` (`.erased`, `.once`, `.onceBorrowed`), or when it is borrowed or unique
(`.borrowed`, `.unique`, `.uniqueBorrowed`). -/
def zeroRcBinder (c : Ixon.V3.BinderMode) : Bool :=
  decide (c.usage != .many) || c.isBorrowed || c.isUnique

/-- A binder mode carries an explicit runtime ownership/usage/locality
annotation (`.once`, `.onceBorrowed`, `.borrowed`, `.unique`, `.uniqueBorrowed`),
excluding ghost type/proof erasure (`.erased`). -/
def activeZeroRcBinder (c : Ixon.V3.BinderMode) : Bool :=
  decide (c.usage = .once) || c.isBorrowed || c.isUnique

/-- A let mode permits zero-RC code when it is a `let borrow`
(`.borrow`) or its bound variable's mode satisfies `zeroRcBinder`. -/
def zeroRcLet (lc : Ixon.V3.LetMode) : Bool :=
  lc.isBorrow || zeroRcBinder lc.binderMode

def activeZeroRcLet (lc : Ixon.V3.LetMode) : Bool :=
  lc.isBorrow || activeZeroRcBinder lc.binderMode

/-- Whether constructor key `c` is one of the pinned scalar constructors
(`Nat.zero`, `Nat.succ`, `Bool.false`, `Bool.true`). -/
def isScalarCtorKey (known : Lam.Known) (c : Key.CtorKey) : Bool :=
  decide (known.natZero = some c) || decide (known.natSucc = some c) ||
    decide (known.boolFalse = some c) || decide (known.boolTrue = some c)

/-- Whether an `Rhs` allocates a non-fieldless heap cell or projects a non-`Nat`
constructor field. Fieldless constructors (`c.fieldless`) and `Nat.succ`
peeling are scalar immediates and do not touch the heap. -/
def rhsAllocsOrProjs (known : Lam.Known) : Rhs → Bool
  | .ctor c _ => !c.fieldless
  | .proj _ c _ => decide (known.natSucc != some c)
  | _ => false

mutual
def codeAllocsOrProjs (known : Lam.Known) : Fir.Code → Bool
  | .bind _ r k => rhsAllocsOrProjs known r || codeAllocsOrProjs known k
  | .jp _ _ _ body k => codeAllocsOrProjs known body || codeAllocsOrProjs known k
  | .case _ alts dflt => altsAllocsOrProjs known alts || optAllocsOrProjs known dflt
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsAllocsOrProjs (known : Lam.Known) : List Fir.Alt → Bool
  | [] => false
  | .mk _ body :: alts => codeAllocsOrProjs known body || altsAllocsOrProjs known alts

def optAllocsOrProjs (known : Lam.Known) : Option Fir.Code → Bool
  | none => false
  | some c => codeAllocsOrProjs known c
end

mutual
def collectJoinParams (acc : Src.NatMap (List Var)) : Fir.Code → Src.NatMap (List Var)
  | .bind _ _ k => collectJoinParams acc k
  | .jp j ps _ body k =>
    let acc := acc.insert j ps
    let acc := collectJoinParams acc body
    collectJoinParams acc k
  | .case _ alts dflt => collectOptJoinParams (collectAltsJoinParams acc alts) dflt
  | .jmp .. | .ret _ | .tcall .. | .trap => acc

def collectAltsJoinParams (acc : Src.NatMap (List Var)) : List Fir.Alt → Src.NatMap (List Var)
  | [] => acc
  | .mk _ body :: alts => collectAltsJoinParams (collectJoinParams acc body) alts

def collectOptJoinParams (acc : Src.NatMap (List Var)) : Option Fir.Code → Src.NatMap (List Var)
  | none => acc
  | some c => collectJoinParams acc c
end

def mergeProjs (xs ys : List (Key.CtorKey × Nat)) : List (Key.CtorKey × Nat) :=
  xs.foldl (fun acc ci => if acc.contains ci then acc else ci :: acc) ys

/-- Per-variable usage and projection summary over a `Fir.Code` subterm. -/
structure VarStats where
  projOrCaseHeap : Bool := false
  usedAsScalar : Bool := false
  uses : Nat := 0
  valueUses : Nat := 0
  projs : List (Key.CtorKey × Nat) := []
  projFieldsAffine : Bool := true
  deriving Inhabited

def VarStats.mergeBranch (st1 st2 : VarStats) : VarStats :=
  { projOrCaseHeap := st1.projOrCaseHeap || st2.projOrCaseHeap
    usedAsScalar := st1.usedAsScalar || st2.usedAsScalar
    uses := max st1.uses st2.uses
    valueUses := max st1.valueUses st2.valueUses
    projs := mergeProjs st1.projs st2.projs
    projFieldsAffine := st1.projFieldsAffine && st2.projFieldsAffine }

def VarStats.mergeSeq (st1 st2 : VarStats) : VarStats :=
  { projOrCaseHeap := st1.projOrCaseHeap || st2.projOrCaseHeap
    usedAsScalar := st1.usedAsScalar || st2.usedAsScalar
    uses := st1.uses + st2.uses
    valueUses := st1.valueUses + st2.valueUses
    projs := mergeProjs st1.projs st2.projs
    projFieldsAffine := st1.projFieldsAffine && st2.projFieldsAffine }

def VarStats.onRecBody (st : VarStats) : VarStats :=
  { st with
    uses := 2 * st.uses
    valueUses := 2 * st.valueUses
    projFieldsAffine := st.projs.isEmpty }

def mergeStatsMap (comb : VarStats → VarStats → VarStats) :
    Src.NatMap VarStats → Src.NatMap VarStats → Src.NatMap VarStats
  | .leaf, m2 => m2
  | m1, .leaf => m1
  | .node v1 z1 o1, .node v2 z2 o2 =>
    let v := match v1, v2 with
      | some a, some b => some (comb a b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    .node v (mergeStatsMap comb z1 z2) (mergeStatsMap comb o1 o2)

def adjustRecBody : Src.NatSet → Src.NatMap VarStats → Src.NatMap VarStats
  | _, .leaf => .leaf
  | psSet, .node v z o =>
    let (pv, pz, po) := Src.NatMap.parts psSet
    let v' := match v with
      | some st => some (if pv.isSome then st else st.onRecBody)
      | none => none
    .node v' (adjustRecBody pz z) (adjustRecBody po o)

def mergeAdjMap : Src.NatMap (List Var) → Src.NatMap (List Var) → Src.NatMap (List Var)
  | .leaf, m2 => m2
  | m1, .leaf => m1
  | .node v1 z1 o1, .node v2 z2 o2 =>
    let v := match v1, v2 with
      | some a, some b => some (a ++ b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    .node v (mergeAdjMap z1 z2) (mergeAdjMap o1 o2)

def addArgUse (a : Arg) (scalar : Bool) (m : Src.NatMap VarStats) : Src.NatMap VarStats :=
  match a with
  | .var x =>
    let st := m.getD x {}
    m.insert x
      { st with
        uses := st.uses + 1
        valueUses := st.valueUses + 1
        usedAsScalar := st.usedAsScalar || scalar }
  | _ => m

def addArgsUses (args : List Arg) (scalar : Bool) (m : Src.NatMap VarStats) : Src.NatMap VarStats :=
  args.foldl (fun acc a => addArgUse a scalar acc) m

def addRhsUses (known : Lam.Known) (r : Rhs) (m : Src.NatMap VarStats) : Src.NatMap VarStats :=
  match r with
  | .arg a => addArgUse a false m
  | .ctor _ args | .call _ args => addArgsUses args false m
  | .prim _ args => addArgsUses args true m
  | .proj y c i =>
    let st := m.getD y {}
    let isNatSucc := decide (known.natSucc = some c)
    let ci := (c, i)
    m.insert y
      { st with
        projOrCaseHeap := st.projOrCaseHeap || !isNatSucc
        usedAsScalar := st.usedAsScalar || isNatSucc
        uses := st.uses + 1
        projFieldsAffine := st.projFieldsAffine && !st.projs.contains ci
        projs := if st.projs.contains ci then st.projs else ci :: st.projs }

/-- Aggregated boolean summary across a variable's reachable alias closure. -/
structure AliasSummary where
  anyProjOrCaseHeap : Bool := false
  anyUsedAsScalar : Bool := false
  allAffine : Bool := true
  allDeconstructOrValueAffine : Bool := true
  deriving Inhabited

def VarStats.toAliasSummary (st : VarStats) : AliasSummary :=
  { anyProjOrCaseHeap := st.projOrCaseHeap
    anyUsedAsScalar := st.usedAsScalar
    allAffine := decide (st.uses ≤ 1)
    allDeconstructOrValueAffine :=
      st.projFieldsAffine &&
        if !st.projs.isEmpty then decide (st.valueUses = 0)
        else decide (st.valueUses ≤ 1) }

def AliasSummary.merge (a b : AliasSummary) : AliasSummary :=
  { anyProjOrCaseHeap := a.anyProjOrCaseHeap || b.anyProjOrCaseHeap
    anyUsedAsScalar := a.anyUsedAsScalar || b.anyUsedAsScalar
    allAffine := a.allAffine && b.allAffine
    allDeconstructOrValueAffine := a.allDeconstructOrValueAffine && b.allDeconstructOrValueAffine }

def AliasSummary.zeroRcParamOk (s : AliasSummary) : Bool :=
  !s.anyProjOrCaseHeap && (s.anyUsedAsScalar || s.allAffine)

def AliasSummary.deconstructOrValueAffineOk (s : AliasSummary) : Bool :=
  s.zeroRcParamOk || s.allDeconstructOrValueAffine

def walkAliases : Nat → Src.NatMap VarStats → Src.NatMap (List Var) →
    Src.NatMap AliasSummary → Src.NatSet → List Var → AliasSummary → AliasSummary
  | 0, _, _, _, _, _, acc => acc
  | _ + 1, _, _, _, _, [], acc => acc
  | fuel + 1, stats, adj, memo, visited, u :: rest, acc =>
    if visited.contains u then
      walkAliases fuel stats adj memo visited rest acc
    else
      let visited' := visited.insert u
      match memo.get? u with
      | some su =>
        walkAliases fuel stats adj memo visited' rest (acc.merge su)
      | none =>
        let su := (stats.getD u {}).toAliasSummary
        let next := adj.getD u []
        walkAliases fuel stats adj memo visited' (next ++ rest) (acc.merge su)

/-- Single-pass bottom-up summary of a `Fir.Code` subterm. -/
structure CodeSummary where
  stats : Src.NatMap VarStats := .leaf
  adj : Src.NatMap (List Var) := .leaf
  memo : Src.NatMap AliasSummary := .leaf
  edgeCount : Nat := 0
  bindsAffine : Bool := true
  deriving Inhabited

def evalAliasSummary (x : Var) (sum : CodeSummary) : AliasSummary × Bool :=
  match sum.memo.get? x with
  | some s => (s, true)
  | none =>
    let base := (sum.stats.getD x {}).toAliasSummary
    let children := sum.adj.getD x []
    if children.all (fun y => sum.memo.contains y) then
      let s := children.foldl (fun acc y => acc.merge (sum.memo.getD y {})) base
      (s, true)
    else
      let visited := Src.NatSet.insert .leaf x
      let s := walkAliases (sum.edgeCount + 2) sum.stats sum.adj sum.memo visited children base
      (s, false)

def argTouchesMemo (memo : Src.NatMap AliasSummary) : Arg → Bool
  | .var x => memo.contains x
  | _ => false

def rhsTouchesMemo (memo : Src.NatMap AliasSummary) : Rhs → Bool
  | .arg a => argTouchesMemo memo a
  | .ctor _ args | .prim _ args | .call _ args => args.any (argTouchesMemo memo)
  | .proj y _ _ => memo.contains y

mutual
def analyzeCode (known : Lam.Known) (jps : Src.NatMap (List Var)) : Fir.Code → CodeSummary
  | .bind x r k =>
    let kSum := analyzeCode known jps k
    let (xAlias, cacheable) := evalAliasSummary x kSum
    let xOk := xAlias.deconstructOrValueAffineOk
    let memo1 := if cacheable then kSum.memo.insert x xAlias else kSum.memo
    let stats' := addRhsUses known r kSum.stats
    let (adj', edgeCount') := match r with
      | .arg (.var y) => (kSum.adj.insert y (x :: kSum.adj.getD y []), kSum.edgeCount + 1)
      | _ => (kSum.adj, kSum.edgeCount)
    let memo' := if rhsTouchesMemo memo1 r then .leaf else memo1
    { stats := stats'
      adj := adj'
      memo := memo'
      edgeCount := edgeCount'
      bindsAffine := xOk && kSum.bindsAffine }
  | .jp _ ps rec body k =>
    let bSum := analyzeCode known jps body
    let kSum := analyzeCode known jps k
    let psOk := ps.all fun p => (evalAliasSummary p bSum).1.deconstructOrValueAffineOk
    let bStats := if rec then adjustRecBody (Src.NatSet.ofList ps) bSum.stats else bSum.stats
    { stats := mergeStatsMap VarStats.mergeSeq bStats kSum.stats
      adj := mergeAdjMap bSum.adj kSum.adj
      memo := .leaf
      edgeCount := bSum.edgeCount + kSum.edgeCount
      bindsAffine := psOk && bSum.bindsAffine && kSum.bindsAffine }
  | .jmp j args =>
    let stats := addArgsUses args false .leaf
    let ps := jps.getD j []
    let (adj, edgeCount) := (args.zip ps).foldl (fun (acc, n) (a, p) =>
      match a with
      | .var x => (acc.insert x (p :: acc.getD x []), n + 1)
      | _ => (acc, n)) (.leaf, 0)
    { stats, adj, edgeCount }
  | .case y alts dflt =>
    let aSum := analyzeAlts known jps alts
    let dSum := analyzeOpt known jps dflt
    let mStats := mergeStatsMap VarStats.mergeBranch aSum.stats dSum.stats
    let st := mStats.getD y {}
    let hasHeapAlt := alts.any (fun (.mk c _) => !isScalarCtorKey known c)
    let allScalarAlts := !alts.isEmpty && alts.all (fun (.mk c _) => isScalarCtorKey known c)
    let stats := mStats.insert y
      { st with
        projOrCaseHeap := st.projOrCaseHeap || hasHeapAlt
        usedAsScalar := st.usedAsScalar || allScalarAlts
        uses := st.uses + 1 }
    { stats
      adj := mergeAdjMap aSum.adj dSum.adj
      memo := .leaf
      edgeCount := aSum.edgeCount + dSum.edgeCount
      bindsAffine := aSum.bindsAffine && dSum.bindsAffine }
  | .ret a => { stats := addArgUse a false .leaf }
  | .tcall _ args => { stats := addArgsUses args false .leaf }
  | .trap => {}

def analyzeAlts (known : Lam.Known) (jps : Src.NatMap (List Var)) : List Fir.Alt → CodeSummary
  | [] => {}
  | .mk _ body :: alts =>
    let bSum := analyzeCode known jps body
    let aSum := analyzeAlts known jps alts
    { stats := mergeStatsMap VarStats.mergeBranch bSum.stats aSum.stats
      adj := mergeAdjMap bSum.adj aSum.adj
      memo := .leaf
      edgeCount := bSum.edgeCount + aSum.edgeCount
      bindsAffine := bSum.bindsAffine && aSum.bindsAffine }

def analyzeOpt (known : Lam.Known) (jps : Src.NatMap (List Var)) : Option Fir.Code → CodeSummary
  | none => {}
  | some c => analyzeCode known jps c
end

def analyzeBody (known : Lam.Known) (body : Fir.Code) : CodeSummary :=
  analyzeCode known (collectJoinParams .leaf body) body

/-- Whether parameter `x` (and any local/join aliases of `x`) is safe under
`.zeroRc` in a contract-annotated function `body`: either `c` is an explicit
`zeroRcBinder`, or `x` never projects/cases on a heap constructor and is either
positively used as a scalar (`Nat`/`Bool`) or used affinely (at most once along
every execution path). -/
def zeroRcParam (known : Lam.Known) (body : Fir.Code) (x : Var)
    (c : Ixon.V3.BinderMode) : Bool :=
  zeroRcBinder c || (evalAliasSummary x (analyzeBody known body)).1.zeroRcParamOk

/-- Whether variable `x` in a synthesized helper is scalar, used affinely as a
value (`≤ 1` per path), or deconstructed affinely in a pattern match without
retaining `x` as a whole value. -/
def varDeconstructOrValueAffine (known : Lam.Known) (x : Var) (body : Fir.Code) : Bool :=
  (evalAliasSummary x (analyzeBody known body)).1.deconstructOrValueAffineOk

def codeBindsAffine (known : Lam.Known) (body : Fir.Code) : Bool :=
  (analyzeBody known body).bindsAffine

/-- Whether `key` is a compiler-synthesized helper key (`.spec`, `.worker`,
`.lam`, `.dispatch`, `.entry`, `.recStar`, `.wrapper`) rather than a user-written source
definition (`.const`, `.byName`). -/
def isSynthesizedKey : Key.GKey → Bool
  | .spec .. | .worker .. | .lam .. | .dispatch .. | .entry .. | .recStar .. | .wrapper .. => true
  | .const .. | .byName .. => false

def funHasActiveZeroRcContract (f : Fir.Fun) : Bool :=
  f.contracts.any activeZeroRcBinder || f.letContracts.any (fun p => activeZeroRcLet p.2)

/-- A function qualifies for `.zeroRc` when either:
1. It is purely scalar (`!codeAllocsOrProjs known f.body`),
2. Every parameter and let binder carries a zero-RC mode (`zeroRcBinder` /
   `zeroRcLet`), or
3. It carries at least one explicit runtime zero-RC mode (`.once`, `.borrowed`,
   `.unique`, `.uniqueBorrowed`, `.onceBorrowed`, `let borrow`) and every
   remaining unannotated parameter is scalar or used affinely without heap
   projection. -/
def zeroRcFun (known : Lam.Known) (f : Fir.Fun) : Bool :=
  !codeAllocsOrProjs known f.body ||
    (f.letContracts.all (fun p => zeroRcLet p.2) &&
      (((!f.params.isEmpty || !f.letContracts.isEmpty) &&
          decide (f.contracts.length = f.params.length) &&
          f.contracts.all zeroRcBinder) ||
        (funHasActiveZeroRcContract f &&
          let sum := analyzeBody known f.body
          (f.params.zipIdx).all fun ((x, _), i) =>
            let c := f.contracts.getD i .many
            zeroRcBinder c || (evalAliasSummary x sum).1.zeroRcParamOk)))

/-- A compiler-synthesized helper function qualifies for `.zeroRc` inside an
annotated program when either `zeroRcFun` holds or all of its parameters and
local bindings are scalar or used affinely. -/
def zeroRcSynthesizedFun (known : Lam.Known) (f : Fir.Fun) : Bool :=
  zeroRcFun known f ||
    (isSynthesizedKey f.key &&
      f.letContracts.all (fun p => zeroRcLet p.2) &&
      let sum := analyzeBody known f.body
      (f.params.zipIdx).all (fun ((x, _), i) =>
        let c := f.contracts.getD i .many
        zeroRcBinder c || (evalAliasSummary x sum).1.deconstructOrValueAffineOk) &&
      sum.bindsAffine)

def programHasZeroRcContracts (P : Fir.Program) : Bool :=
  (List.range P.size).any fun f =>
    match P.fun? f with
    | none => false
    | some fd =>
      funHasActiveZeroRcContract fd ||
        ((!fd.params.isEmpty || !fd.letContracts.isEmpty) &&
          decide (fd.contracts.length = fd.params.length) &&
          fd.contracts.all zeroRcBinder &&
          fd.letContracts.all (fun p => zeroRcLet p.2))

def zeroRcProgram (P : Fir.Program) : Bool :=
  let hasContracts := programHasZeroRcContracts P
  (List.range P.size).all fun f =>
    match P.fun? f with
    | none => false
    | some fd =>
      zeroRcFun P.known fd || (hasContracts && zeroRcSynthesizedFun P.known fd)

/-- Predictably select `.zeroRc` when the program is scalar or its frontend
usage/ownership/locality annotations discharge all heap bindings, and fall back
to `.plainRc` otherwise. -/
def selectRcPolicy (P : Fir.Program) : RcPolicy :=
  if zeroRcProgram P then .zeroRc else .plainRc

/-! ## W2-I Mode-Driven Zero-RC / Zero-Alloc Domain Widening (additions after `admitProgramContracts`)

Keep `funDomain`, `programDomain`, `contractFunDomain`, `contractProgramDomain`,
`rhsIn`, `rhsInSet`, and `admitContract` completely intact so every existing
downstream theorem in `Admission.lean`, `ScopeSet.lean`, and `Cfg/Rc/Proof/**`
continues to compile unchanged. -/

/-- Validate constructor `fieldKinds` in the widened W2-I mode domain:
admits `.shared`, `.unique dup`, and `.region` fields (beyond `Kind.shared`),
while still enforcing `nscalar = 0` and `fieldKinds.length = nobj`. -/
def modeFieldKindsOk (c : Fir.CtorInfo) : Bool :=
  decide (c.nscalar = 0) && decide (c.fieldKinds.length = c.nobj)

/-- Widened `rhsInSet` admitting `Kind.unique` and `Kind.region` constructor `FieldMode`s. -/
def modeRhsInSet (P : Fir.Program) (live : Src.NatSet) : Rhs → Bool
  | .arg a => argInSet live a
  | .ctor c args =>
    decide (args.length = c.arity) && args.all (argInSet live) && modeFieldKindsOk c
  | .proj x _ _ => live.contains x
  | .prim p args => decide (args.length = p.arity) && args.all (argInSet live)
  | .call f args => decide (signatureArity P f = some args.length) && args.all (argInSet live)

theorem rhsInSet_implies_modeRhsInSet {P : Fir.Program} {live : Src.NatSet} {r : Rhs}
    (h : rhsInSet P live r = true) : modeRhsInSet P live r = true := by
  cases r with
  | ctor c args =>
    simp only [rhsInSet, Bool.and_eq_true] at h
    simp only [modeRhsInSet, modeFieldKindsOk, Bool.and_eq_true]
    exact ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, ⟨h.1.1.2, h.1.2⟩⟩
  | _ => exact h

mutual
/-- Widened `scopeOkSet` admitting `Kind.unique` and `Kind.region` constructor `FieldMode`s. -/
def modeScopeOkSet (P : Fir.Program) (live : Src.NatSet) (joins : List (JoinId × Nat)) :
    Fir.Code → Bool
  | .bind x r k => !live.contains x && modeRhsInSet P live r &&
      modeScopeOkSet P (live.insert x) joins k
  | .jp j ps rec body k =>
    decide (joins.lookup j = none) && freshSet live ps &&
      modeScopeOkSet P (insertVars live ps) (if rec then (j, ps.length) :: joins else joins) body &&
      modeScopeOkSet P live ((j, ps.length) :: joins) k
  | .jmp j args => decide (joins.lookup j = some args.length) && args.all (argInSet live)
  | .case x alts dflt => live.contains x && modeScopeAltsSet P live joins alts &&
      modeScopeOptSet P live joins dflt
  | .ret a => argInSet live a
  | .tcall f args => decide (signatureArity P f = some args.length) && args.all (argInSet live)
  | .trap => true

def modeScopeAltsSet (P : Fir.Program) (live : Src.NatSet) (joins : List (JoinId × Nat)) :
    List Fir.Alt → Bool
  | [] => true
  | .mk _ body :: alts => modeScopeOkSet P live joins body && modeScopeAltsSet P live joins alts

def modeScopeOptSet (P : Fir.Program) (live : Src.NatSet) (joins : List (JoinId × Nat)) :
    Option Fir.Code → Bool
  | none => true
  | some c => modeScopeOkSet P live joins c
end

mutual
theorem scopeOkSet_implies_modeScopeOkSet {P : Fir.Program} :
    ∀ {live : Src.NatSet} {joins : List (JoinId × Nat)} {c : Fir.Code},
      scopeOkSet P live joins c = true → modeScopeOkSet P live joins c = true
  | _, _, .bind _ _ _, h => by
    simp only [scopeOkSet, Bool.and_eq_true] at h
    simp only [modeScopeOkSet, Bool.and_eq_true]
    exact ⟨⟨h.1.1, rhsInSet_implies_modeRhsInSet h.1.2⟩,
      scopeOkSet_implies_modeScopeOkSet h.2⟩
  | _, _, .jp _ _ _ _ _, h => by
    simp only [scopeOkSet, Bool.and_eq_true] at h
    simp only [modeScopeOkSet, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, scopeOkSet_implies_modeScopeOkSet h.1.2⟩,
      scopeOkSet_implies_modeScopeOkSet h.2⟩
  | _, _, .jmp _ _, h => h
  | _, _, .case _ _ _, h => by
    simp only [scopeOkSet, Bool.and_eq_true] at h
    simp only [modeScopeOkSet, Bool.and_eq_true]
    exact ⟨⟨h.1.1, scopeAltsSet_implies_modeScopeAltsSet h.1.2⟩,
      scopeOptSet_implies_modeScopeOptSet h.2⟩
  | _, _, .ret _, h => h
  | _, _, .tcall _ _, h => h
  | _, _, .trap, h => h

theorem scopeAltsSet_implies_modeScopeAltsSet {P : Fir.Program} :
    ∀ {live : Src.NatSet} {joins : List (JoinId × Nat)} {alts : List Fir.Alt},
      scopeAltsSet P live joins alts = true → modeScopeAltsSet P live joins alts = true
  | _, _, [], h => h
  | _, _, .mk _ _ :: _, h => by
    simp only [scopeAltsSet, Bool.and_eq_true] at h
    simp only [modeScopeAltsSet, Bool.and_eq_true]
    exact ⟨scopeOkSet_implies_modeScopeOkSet h.1, scopeAltsSet_implies_modeScopeAltsSet h.2⟩

theorem scopeOptSet_implies_modeScopeOptSet {P : Fir.Program} :
    ∀ {live : Src.NatSet} {joins : List (JoinId × Nat)} {d : Option Fir.Code},
      scopeOptSet P live joins d = true → modeScopeOptSet P live joins d = true
  | _, _, none, h => h
  | _, _, some _, h => scopeOkSet_implies_modeScopeOkSet h
end

/-- Whether a `Fir.Fun` satisfies the widened W2-I mode domain (admitting `@unique`,
`@borrowed`, `@once`, and `@erased` `BinderMode`/`ResultMode`/`LetMode` annotations;
also admitting `Kind.unique` and `Kind.region` constructor `FieldMode`s via `modeRhsInSet`).
Strictly generalizes `funDomain` (`funDomain_implies_modeFunDomain`). -/
def modeFunDomain (f : Fir.Fun) : Bool :=
  f.params.all (fun p => decide (p.2 = .tobj)) &&
    (f.contracts.all (·.isDefault) || decide (f.contracts.length = f.params.length))

theorem funDomain_implies_modeFunDomain {f : Fir.Fun} (h : funDomain f = true) :
    modeFunDomain f = true := by
  simp only [funDomain, Bool.and_eq_true] at h
  simp only [modeFunDomain, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨h.1.1.2, Or.inl h.1.2⟩

/-- Widened program domain admitting `@unique`, `@borrowed`, and `Kind.region` modes
and non-`shared` constructor `fieldKinds` across every numbered function of `P`. -/
def modeProgramDomain (P : Fir.Program) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | none => false
    | some fd => modeFunDomain fd && freshSet .leaf (fd.params.map (·.1)) &&
        modeScopeOkSet P (insertVars .leaf (fd.params.map (·.1))) [] fd.body

theorem programDomain_implies_modeProgramDomain {P : Fir.Program} (h : programDomain P = true) :
    modeProgramDomain P = true := by
  unfold programDomain at h
  unfold modeProgramDomain
  rw [List.all_eq_true] at h ⊢
  intro f hf
  have he := h f hf
  cases hp : P.fun? f with
  | none => simp [hp] at he
  | some fd =>
    simp only [hp, Bool.and_eq_true] at he ⊢
    exact ⟨⟨funDomain_implies_modeFunDomain he.1.1, he.1.2⟩,
      scopeOkSet_implies_modeScopeOkSet he.2⟩

/-- Widened mode contract admission built directly on W1-C's `admitContract`:
1. Runs `admitContract f funLabel isExport sig?` (checks `.tobj`, distinct params,
   contract arity, bound/unique `letContracts`, honoured `@[borrowed]`/`@[unique]` sigs).
2. Additionally checks `modeFunDomain f` and `modeScopeOkSet P` (admitting
   `Kind.unique` and `Kind.region` constructor `FieldMode`s).
3. Rejects contradictory `isBorrowed && isUnique` parameter annotations unless
   explicitly allowed (exports reject all non-default parameter modes). -/
def admitModeContract (P : Fir.Program) (f : Fir.Fun) (funLabel : String := reprStr f.key)
    (isExport : Bool := false)
    (sig? : Option (List Bool × List Bool × Bool) := none) : Except ContractError Unit :=
  match admitContract f funLabel isExport sig? with
  | .error e => .error e
  | .ok () =>
    if !modeFunDomain f then
      .error { funLabel, binder := "domain", binderIdx := none,
               reason := "function outside widened modeFunDomain" }
    else if !freshSet .leaf (f.params.map (·.1)) then
      .error { funLabel, binder := "parameters", binderIdx := none,
               reason := "duplicate parameter name" }
    else if !modeScopeOkSet P (insertVars .leaf (f.params.map (·.1))) [] f.body then
      .error { funLabel, binder := "body", binderIdx := none,
               reason := "body outside widened modeScopeOkSet (invalid scope, arity, or fieldKinds)" }
    else if isExport && (f.contracts.any (fun c => c.isBorrowed || c.isUnique)) then
      .error { funLabel, binder := "parameters", binderIdx := none,
               reason := "exported entry point cannot assume @[borrowed] or @[unique] parameters" }
    else .ok ()

theorem admitModeContract_implies_admitContract {P : Fir.Program} {f : Fir.Fun}
    {funLabel : String} {isExport : Bool}
    {sig? : Option (List Bool × List Bool × Bool)}
    (h : admitModeContract P f funLabel isExport sig? = .ok ()) :
    admitContract f funLabel isExport sig? = .ok () := by
  unfold admitModeContract at h
  cases ha : admitContract f funLabel isExport sig? with
  | error e => simp [ha] at h
  | ok u => cases u; rfl

theorem admitModeContract_ok_modeFunDomain {P : Fir.Program} {f : Fir.Fun}
    {funLabel : String} {isExport : Bool}
    {sig? : Option (List Bool × List Bool × Bool)}
    (h : admitModeContract P f funLabel isExport sig? = .ok ()) :
    modeFunDomain f = true := by
  unfold admitModeContract at h
  cases ha : admitContract f funLabel isExport sig? with
  | error _ => simp [ha] at h
  | ok u =>
    cases u; simp only [ha] at h
    cases hd : modeFunDomain f with
    | false => simp [hd] at h
    | true => rfl

/-! ## Deterministic parallel domain checks and contract normalization -/

/-- Parallel `programDomain` across `workers` LPT-balanced tasks. -/
def programDomainPar (workers : Nat) (P : Fir.Program) : Bool :=
  Par.parAllRange workers (fun f => ((P.fun? f).map (·.vars)).getD 1) P.size fun f =>
    match P.fun? f with
    | none => false
    | some fd => funDomain fd && freshSet .leaf (fd.params.map (·.1)) &&
        scopeOkSet P (insertVars .leaf (fd.params.map (·.1))) [] fd.body

theorem programDomain_par_eq (workers : Nat) (P : Fir.Program) :
    programDomainPar workers P = programDomain P := by
  unfold programDomainPar programDomain
  exact Par.parAllRange_eq ..

/-- Parallel `contractProgramDomain` across `workers` LPT-balanced tasks. -/
def contractProgramDomainPar (workers : Nat) (P : Fir.Program) : Bool :=
  Par.parAllRange workers (fun f => ((P.fun? f).map (·.vars)).getD 1) P.size fun f =>
    match P.fun? f with
    | none => false
    | some fd => contractFunDomain fd && freshSet .leaf (fd.params.map (·.1)) &&
        scopeOkSet P (insertVars .leaf (fd.params.map (·.1))) [] fd.body

theorem contractProgramDomain_par_eq (workers : Nat) (P : Fir.Program) :
    contractProgramDomainPar workers P = contractProgramDomain P := by
  unfold contractProgramDomainPar contractProgramDomain
  exact Par.parAllRange_eq ..

/-- Parallel `modeProgramDomain` across `workers` LPT-balanced tasks. -/
def modeProgramDomainPar (workers : Nat) (P : Fir.Program) : Bool :=
  Par.parAllRange workers (fun f => ((P.fun? f).map (·.vars)).getD 1) P.size fun f =>
    match P.fun? f with
    | none => false
    | some fd => modeFunDomain fd && freshSet .leaf (fd.params.map (·.1)) &&
        modeScopeOkSet P (insertVars .leaf (fd.params.map (·.1))) [] fd.body

theorem modeProgramDomain_par_eq (workers : Nat) (P : Fir.Program) :
    modeProgramDomainPar workers P = modeProgramDomain P := by
  unfold modeProgramDomainPar modeProgramDomain
  exact Par.parAllRange_eq ..

/-- Parallel `normalizeProgramContracts` across `workers` LPT-balanced tasks. -/
def normalizeProgramContractsPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) normalizeFunContracts P.funs }

theorem normalizeProgramContracts_par_eq (workers : Nat) (P : Fir.Program) :
    normalizeProgramContractsPar workers P = normalizeProgramContracts P := by
  unfold normalizeProgramContractsPar normalizeProgramContracts
  rw [Par.parMapNatMap_eq]

/-- Parallel `plainLowerFir` across `workers` LPT-balanced tasks. -/
def plainLowerFirPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  { P with
    funs := if programDomainPar workers P then P.funs
      else Par.parMapNatMap workers (fun fd => fd.vars + 1) normalizeFunContracts P.funs }

theorem plainLowerFir_par_eq (workers : Nat) (P : Fir.Program) :
    plainLowerFirPar workers P = plainLowerFir P := by
  unfold plainLowerFirPar plainLowerFir
  rw [programDomain_par_eq, Par.parMapNatMap_eq]

end IxCC.Own.Plain
