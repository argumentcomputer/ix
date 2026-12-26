import IxCCAiur.PartialEval
import IxCCAiur.TypedGadgets
import IxCCAiur.Backward

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

/-! ## Section 1: World Infrastructure & `pruneUnreachable` Soundness -/

section WorldInfra

variable {F : Type} [Field F] [DecidableEq F]

/-- Two worlds share identical hint typing and global constant tables. -/
structure SameAuxWorld (w1 w2 : World F) : Prop where
  typed_eq : w1.typed = w2.typed
  constant_eq : w1.constant = w2.constant
  constDepth_eq : w1.constDepth = w2.constDepth

omit [Field F] [DecidableEq F] in
theorem SameAuxWorld.refl (w : World F) : SameAuxWorld w w := ⟨rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
theorem SameAuxWorld.symm {w1 w2 : World F} (h : SameAuxWorld w1 w2) : SameAuxWorld w2 w1 :=
  ⟨h.typed_eq.symm, h.constant_eq.symm, h.constDepth_eq.symm⟩

omit [Field F] [DecidableEq F] in
theorem SameAuxWorld.trans {w1 w2 w3 : World F}
    (h12 : SameAuxWorld w1 w2) (h23 : SameAuxWorld w2 w3) : SameAuxWorld w1 w3 :=
  ⟨h12.typed_eq.trans h23.typed_eq, h12.constant_eq.trans h23.constant_eq,
   h12.constDepth_eq.trans h23.constDepth_eq⟩

omit [Field F] in
theorem SameAuxWorld.matchPattern_eq {w1 w2 : World F} (h : SameAuxWorld w1 w2) :
    w1.matchPattern = w2.matchPattern := by
  unfold World.matchPattern
  rw [h.constant_eq, h.constDepth_eq]

omit [Field F] in
theorem SameAuxWorld.selectArm_eq {w1 w2 : World F} (h : SameAuxWorld w1 w2)
    (types : Types) (heap : Heap F) (v : SourceValue F)
    (arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)) :
    SourceSemantics.selectArm w1 types heap v arms =
      SourceSemantics.selectArm w2 types heap v arms := by
  induction arms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [SourceSemantics.selectArm, h.matchPattern_eq, ih]

/-- Constructive converse of `WorldHasFn`: `world` prepares non-generic function `name`
on any argument list of length `paramNames.length`. -/
def WorldProvidesFn (world : World F) (name : String) (paramNames : List String)
    (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args : List (SourceValue F),
    args.length = paramNames.length →
    world.prepare name args = .ok ([], paramNames.zip args, body)

/-- Every function in `fns` is bound in `world` under `Prog::<name>` (inversion direction). -/
def WorldHasFns (world : World F) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, WorldHasFn world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body)

/-- Every function in `fns` can be prepared in `world` under `Prog::<name>` (constructive direction). -/
def WorldProvidesFns (world : World F) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, WorldProvidesFn world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body)

/-- `w1` embeds monotonically into `w2`: same auxiliary tables and every `prepare` success
in `w1` produces the exact same triple in `w2`. -/
structure WorldSub (w1 w2 : World F) : Prop where
  aux : SameAuxWorld w1 w2
  prepare_sub : ∀ nm args res, w1.prepare nm args = .ok res → w2.prepare nm args = .ok res

mutual

theorem evalExpr_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      EvalExpr w1 types locals e h r h' → EvalExpr w2 types locals e h r h'
  | _, _, _, _, _, _, .block b => .block (evalExpr_of_worldSub hsub b)
  | _, _, _, _, _, _, .blockExit b => .blockExit (evalExit_of_worldSub hsub b)
  | _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← hsub.aux.constant_eq]; exact hl) hi (evalExpr_of_worldSub hsub v)
  | _, _, _, _, _, _, .tuple xs => .tuple (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .array xs => .array (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .repeat x => .repeat (evalExpr_of_worldSub hsub x)
  | _, _, _, _, _, _, .index x hp => .index (evalExpr_of_worldSub hsub x) hp
  | _, _, _, _, _, _, .slice x hs => .slice (evalExpr_of_worldSub hsub x) hs
  | _, _, _, _, _, _, .builtin xs ha => .builtin (evalArgs_of_worldSub hsub xs) ha
  | _, _, _, _, _, _, .update xs hu => .update (evalArgs_of_worldSub hsub xs) hu
  | _, _, _, _, _, _, .record xs => .record (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .member x hp => .member (evalExpr_of_worldSub hsub x) hp
  | _, _, _, _, _, _, .construct xs => .construct (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .constructAs xs => .constructAs (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .project x hp => .project (evalExpr_of_worldSub hsub x) hp
  | _, _, _, _, _, _, .letValue v hm b =>
    .letValue (evalExpr_of_worldSub hsub v) (by rw [← hsub.aux.matchPattern_eq]; exact hm)
      (evalExpr_of_worldSub hsub b)
  | _, _, _, _, _, _, .store v => .store (evalExpr_of_worldSub hsub v)
  | _, _, _, _, _, _, .load v hl => .load (evalExpr_of_worldSub hsub v) hl
  | _, _, _, _, _, _, .hint k ht =>
    .hint (evalExpr_of_worldSub hsub k) (by rw [← hsub.aux.typed_eq]; exact ht)
  | _, _, _, _, _, _, .neg v hop => .neg (evalExpr_of_worldSub hsub v) hop
  | _, _, _, _, _, _, .binary l r hop =>
    .binary (evalExpr_of_worldSub hsub l) (evalExpr_of_worldSub hsub r) hop
  | _, _, _, _, _, _, .call xs c => .call (evalArgs_of_worldSub hsub xs) (evalFn_of_worldSub hsub c)
  | _, _, _, _, _, _, .matchValue v hs b =>
    .matchValue (evalExpr_of_worldSub hsub v) (by rw [← hsub.aux.selectArm_eq]; exact hs)
      (evalExpr_of_worldSub hsub b)

theorem evalArgs_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs w1 types locals es h vs h' → EvalArgs w2 types locals es h vs h'
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hd tl => .cons (evalExpr_of_worldSub hsub hd) (evalArgs_of_worldSub hsub tl)

theorem evalFn_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      EvalFn w1 name args h r h' → EvalFn w2 name args h r h'
  | _, _, _, _, _, .intro hp b => .intro (hsub.prepare_sub _ _ _ hp) (evalExpr_of_worldSub hsub b)
  | _, _, _, _, _, .returned hp b => .returned (hsub.prepare_sub _ _ _ hp) (evalExit_of_worldSub hsub b)

theorem evalExit_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalExit w1 types locals e h t r h' → EvalExit w2 types locals e h t r h'
  | _, _, _, _, _, _, _, .exit v => .exit (evalExpr_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .exitPayload v => .exitPayload (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromBlock hd b => .fromBlock hd (evalExit_of_worldSub hsub b)
  | _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← hsub.aux.constant_eq]; exact hl) hi (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromTuple xs => .fromTuple (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromArray xs => .fromArray (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromRepeat v => .fromRepeat (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromIndex v => .fromIndex (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromSlice v => .fromSlice (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromBuiltin xs => .fromBuiltin (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromUpdate xs => .fromUpdate (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromRecord xs => .fromRecord (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromMember v => .fromMember (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromConstruct xs => .fromConstruct (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromConstructAs xs => .fromConstructAs (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromProject v => .fromProject (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromLetValue v => .fromLetValue (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .letBody v hm b =>
    .letBody (evalExpr_of_worldSub hsub v) (by rw [← hsub.aux.matchPattern_eq]; exact hm)
      (evalExit_of_worldSub hsub b)
  | _, _, _, _, _, _, _, .fromStore v => .fromStore (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromLoad v => .fromLoad (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromHint v => .fromHint (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .fromNeg v => .fromNeg (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .binaryLeft v => .binaryLeft (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .binaryRight l r =>
    .binaryRight (evalExpr_of_worldSub hsub l) (evalExit_of_worldSub hsub r)
  | _, _, _, _, _, _, _, .fromCall xs => .fromCall (evalArgsExit_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .fromMatchValue v => .fromMatchValue (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .matchBody v hs b =>
    .matchBody (evalExpr_of_worldSub hsub v) (by rw [← hsub.aux.selectArm_eq]; exact hs)
      (evalExit_of_worldSub hsub b)

theorem evalArgsExit_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalArgsExit w1 types locals es h t r h' → EvalArgsExit w2 types locals es h t r h'
  | _, _, _, _, _, _, _, .head v => .head (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .tail hd tl =>
    .tail (evalExpr_of_worldSub hsub hd) (evalArgsExit_of_worldSub hsub tl)

end

/-- Whether a qualified symbol belongs to `Prog::`. -/
def isProgQName (s : String) : Bool :=
  s.toList.take 6 == ['P', 'r', 'o', 'g', ':', ':']

theorem isProgQName_qualified (nm : String) : isProgQName (qualified nm) = true := by
  unfold isProgQName qualified moduleName
  change (String.toList ("Prog::" ++ nm)).take 6 == ['P', 'r', 'o', 'g', ':', ':']
  rw [String.toList_append]
  rfl

/-- Overlay `Prog` function list `fns` onto a base world `base` (leaving all non-`Prog`
entries delegated to `base`). -/
def overlayWorld (base : World F) (fns : List Fn) : World F where
  prepare := fun nm args =>
    match fns.find? (fun f => qualified f.name == nm) with
    | some f =>
      if args.length = f.params.length then
        .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
      else
        .error (.arityMismatch nm f.params.length args.length)
    | none => base.prepare nm args
  typed := base.typed
  constant := base.constant
  constDepth := base.constDepth

omit [DecidableEq F] in
theorem sameAuxWorld_overlayWorld (base : World F) (fns : List Fn) :
    SameAuxWorld (overlayWorld base fns) base := ⟨rfl, rfl, rfl⟩

theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  unfold qualified moduleName at h
  have h1 := congrArg String.toList h
  simp only [String.toList_append] at h1
  have h2 := List.append_cancel_left h1
  exact String.toList_injective h2

theorem find?_eq_of_nodup {fns : List Fn} (hnd : (fns.map (·.name)).Nodup)
    {f : Fn} (hf : f ∈ fns) :
    fns.find? (fun g => qualified g.name == qualified f.name) = some f := by
  induction fns with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hmem
    · simp [List.find?]
    · have hne : hd.name ≠ f.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
      have hqne : (qualified hd.name == qualified f.name) = false := by
        cases hq : (qualified hd.name == qualified f.name) with
        | false => rfl
        | true => exact absurd (qualified_inj (beq_iff_eq.mp hq)) hne
      simp only [List.find?, hqne]
      exact ih hnd.2 hmem

omit [DecidableEq F] in
theorem overlayWorld_hasFns (base : World F) {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) : WorldHasFns (overlayWorld base fns) fns := by
  intro f hf args types locals body hprep
  unfold overlayWorld at hprep
  dsimp only at hprep
  rw [find?_eq_of_nodup hnd hf] at hprep
  dsimp only at hprep
  split at hprep
  · rename_i hlen
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    exact ⟨rfl, by simp [hlen], rfl, rfl⟩
  · cases hprep

omit [DecidableEq F] in
theorem overlayWorld_prepare_nonProg (base : World F) (fns : List Fn)
    {nm : String} (hnp : isProgQName nm = false) (args : List (SourceValue F)) :
    (overlayWorld base fns).prepare nm args = base.prepare nm args := by
  unfold overlayWorld; dsimp only
  have hnone : fns.find? (fun f => qualified f.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f _ hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [← heq, isProgQName_qualified] at hnp
    cases hnp
  rw [hnone]

/-- `pruneUnreachable` is strictly backward-sound via `overlayWorld`: any `EvalFn`
derivation in `wPruned` transfers directly to `overlayWorld wPruned fns`. -/
theorem pruneUnreachable_overlay_backward {wPruned : World F} {roots : List String} {fns : List Fn}
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots fns))
    (hOnlyPruned : ∀ f ∈ fns, f ∉ pruneUnreachable roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn (overlayWorld wPruned fns) nm args h r h' := by
  apply evalFn_of_worldSub _ ev
  refine ⟨(sameAuxWorld_overlayWorld wPruned fns).symm, ?_⟩
  intro m a res hprep
  unfold overlayWorld; dsimp only
  cases hfind : fns.find? (fun f => qualified f.name == m) with
  | none => exact hprep
  | some f =>
    have hfmem : f ∈ fns := List.mem_of_find?_eq_some hfind
    have hbeq : (qualified f.name == m) = true :=
      List.find?_some (p := fun (g : Fn) => qualified g.name == m) hfind
    have hmeq : qualified f.name = m := beq_iff_eq.mp hbeq
    subst hmeq
    by_cases hkept : f ∈ pruneUnreachable roots fns
    · rcases res with ⟨types, locals, body⟩
      obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hkept a types locals body hprep
      simp only [List.length_map] at hlen
      simp only [hlen, ↓reduceIte]
    · exact absurd hprep (hOnlyPruned f hfmem hkept a res)

/-- Non-`Prog` library functions (e.g. `U8Byte::check`, `UInt8::*`, `UInt32::*`, `UInt64::*`,
`Fields::*`) prepare identically on equally long argument lists regardless of pointer addresses. -/
def PrepareSameOnNonProg (wOpt wOrig : World F) : Prop :=
  ∀ m (args1 args2 : List (SourceValue F)) types loc1 body,
    isProgQName m = false →
    args1.length = args2.length →
    wOpt.prepare m args1 = .ok (types, loc1, body) →
    ∃ pnames : List String, loc1 = pnames.zip args1 ∧
      wOrig.prepare m args2 = .ok (types, pnames.zip args2, body)

/-- Every `Prog::*` function prepared in `wOpt` belongs to `optFns` (or prepares identically
in `wOrig` if outside `optFns`). -/
def PrepareClosedOnProg (wOpt wOrig : World F) (optFns : List Fn) : Prop :=
  ∀ m (args1 args2 : List (SourceValue F)) types loc1 body,
    isProgQName m = true →
    (∀ f ∈ optFns, qualified f.name ≠ m) →
    args1.length = args2.length →
    wOpt.prepare m args1 = .ok (types, loc1, body) →
    ∃ pnames : List String, loc1 = pnames.zip args1 ∧
      wOrig.prepare m args2 = .ok (types, pnames.zip args2, body)

end WorldInfra


end IxCC.AiurBackend.PartialEvalProof
