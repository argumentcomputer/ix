import IxCCAiur.InlineFuse
import IxCCAiur.Gadgets
import IxCCAiur.Backward

set_option linter.unusedTactic false

/-! # World Infrastructure, Transfer & `pruneUnreachable` Soundness (`IxCCAiur.WorldTransform`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse

/-! ## Section 1: World Infrastructure, World Transfer & `pruneUnreachable` Soundness -/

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

mutual

/-- Core type contains no `.enum` constructors (so every value of that type is
automatically `Generic.wellFormed` under any enum environment). -/
def isEnumFreeCoreTy : Aiur.Ty → Bool
  | .field | .ptr _ => true
  | .tuple ts => isEnumFreeCoreTyList ts
  | .enum _ => false

def isEnumFreeCoreTyList : List Aiur.Ty → Bool
  | [] => true
  | t :: ts => isEnumFreeCoreTy t && isEnumFreeCoreTyList ts

end

omit [Field F] [DecidableEq F] in
theorem isEnumFreeCoreTyList_iff {ts : List Aiur.Ty} :
    isEnumFreeCoreTyList ts = true ↔ ∀ t ∈ ts, isEnumFreeCoreTy t = true := by
  induction ts with
  | nil => simp [isEnumFreeCoreTyList]
  | cons t ts ih => simp [isEnumFreeCoreTyList, ih]

omit [Field F] [DecidableEq F] in
theorem wellFormed_of_enumFreeCoreTy (enums : String → Option Aiur.EnumDecl) :
    ∀ (v : SourceValue F), isEnumFreeCoreTy v.type = true → Generic.wellFormed enums v = true
  | .field _, _ => by simp [Generic.wellFormed]
  | .ptr _ _, _ => by simp [Generic.wellFormed]
  | .construct _ _ _, h => by simp [Value.type, isEnumFreeCoreTy] at h
  | .tuple xs, h => by
    simp only [Value.type, isEnumFreeCoreTy, isEnumFreeCoreTyList_iff, List.mem_map] at h
    rw [Generic.wellFormed, List.all_eq_true]
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have hsz : sizeOf x < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hx
      simp [Value.tuple.sizeOf_spec]; omega
    exact wellFormed_of_enumFreeCoreTy enums x (h x.type ⟨x, hx, rfl⟩)
termination_by v _ => sizeOf v

/-- Typed constructive converse of `WorldHasFn`, matching `SourceFunction.prepare`
(`Aiur/Generic/Runtime.lean:94-98`): `world` prepares non-generic function `nm` on any
argument list whose core types match `params.map Prod.snd`. -/
def WorldProvidesFnTyped (world : World F) (nm : String)
    (params : List (String × Aiur.Ty)) (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args : List (SourceValue F),
    args.map Value.type = params.map Prod.snd →
    world.prepare nm args = .ok ([], (params.map Prod.fst).zip args, body)

omit [Field F] [DecidableEq F] in
theorem WorldProvidesFn.toTyped {world : World F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (h : WorldProvidesFn world nm (params.map Prod.fst) body) :
    WorldProvidesFnTyped world nm params body := by
  intro args hty
  have hlen : args.length = (params.map Prod.fst).length := by
    have := congrArg List.length hty
    simpa using this
  exact h args hlen

omit [Field F] in
/-- Any non-generic enum-free-parameter function present in a prepared `Generic.Source F`
satisfies `WorldProvidesFnTyped` on `s.world`, matching `SourceFunction.prepare` verbatim. -/
theorem worldProvidesFnTyped_of_findFunction (s : Generic.Source F) {nm : String}
    {f : Generic.Function F} (hnoDollar : nm.toList.head? ≠ some '$')
    (hfind : s.program.findFunction? nm = some f) (htp : f.typeParams = [])
    (hef : ∀ p ∈ f.params, isEnumFreeCoreTy (p.2.subst []).toCore = true) :
    WorldProvidesFnTyped s.world nm
      (f.params.map fun (n, t) => (n, (t.subst []).toCore)) f.body := by
  intro args hty
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs =>
      rw [hl] at hnoDollar
      have hc : c ≠ '$' := by simpa using hnoDollar
      simp [hc]
  have hsf : s.program.sourceFunction? nm =
      some { types := [], params := f.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := f.body } := by
    unfold Program.sourceFunction?
    rw [hsym]
    simp [Except.toOption, hfind, arguments, htp, pure, Except.pure, bind, Except.bind]
  have hwf : (args.map (Generic.wellFormed s.program.enum?)).all id = true := by
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hat : a.type ∈ args.map Value.type := List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hty, List.mem_map] at hat
    obtain ⟨⟨n, ct⟩, hmem, hact⟩ := hat
    rw [List.mem_map] at hmem
    obtain ⟨p, hp, hpeq⟩ := hmem
    have hct : a.type = (p.2.subst []).toCore := by
      have h1 : (p.2.subst []).toCore = ct := congrArg Prod.snd hpeq
      exact hact.symm.trans h1.symm
    exact wellFormed_of_enumFreeCoreTy s.program.enum? a (by rw [hct]; exact hef p hp)
  have hty' : (List.map (fun x => (x.1, (x.2.subst []).toCore)) f.params).map Prod.snd =
      args.map Value.type := hty.symm
  simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare, hty', hwf,
    and_self, ↓reduceIte]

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
  | _, _, _, _, _, _, .repeat v => .repeat (evalExpr_of_worldSub hsub v)
  | _, _, _, _, _, _, .index v hp => .index (evalExpr_of_worldSub hsub v) hp
  | _, _, _, _, _, _, .slice v hs => .slice (evalExpr_of_worldSub hsub v) hs
  | _, _, _, _, _, _, .builtin xs ha => .builtin (evalArgs_of_worldSub hsub xs) ha
  | _, _, _, _, _, _, .update xs ha => .update (evalArgs_of_worldSub hsub xs) ha
  | _, _, _, _, _, _, .record xs => .record (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .member v hp => .member (evalExpr_of_worldSub hsub v) hp
  | _, _, _, _, _, _, .construct xs => .construct (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .constructAs xs => .constructAs (evalArgs_of_worldSub hsub xs)
  | _, _, _, _, _, _, .project v hp => .project (evalExpr_of_worldSub hsub v) hp
  | _, _, _, _, _, _, .letValue v hm b =>
    .letValue (evalExpr_of_worldSub hsub v)
      (by rw [← hsub.aux.matchPattern_eq]; exact hm) (evalExpr_of_worldSub hsub b)
  | _, _, _, _, _, _, .store v => .store (evalExpr_of_worldSub hsub v)
  | _, _, _, _, _, _, .load v hl => .load (evalExpr_of_worldSub hsub v) hl
  | _, _, _, _, _, _, .hint k ht =>
    .hint (evalExpr_of_worldSub hsub k) (by rw [← hsub.aux.typed_eq]; exact ht)
  | _, _, _, _, _, _, .neg v hop => .neg (evalExpr_of_worldSub hsub v) hop
  | _, _, _, _, _, _, .binary l r hop =>
    .binary (evalExpr_of_worldSub hsub l) (evalExpr_of_worldSub hsub r) hop
  | _, _, _, _, _, _, .call xs cal =>
    .call (evalArgs_of_worldSub hsub xs) (evalFn_of_worldSub hsub cal)
  | _, _, _, _, _, _, .matchValue v hs b =>
    .matchValue (evalExpr_of_worldSub hsub v)
      (by rw [← hsub.aux.selectArm_eq]; exact hs) (evalExpr_of_worldSub hsub b)

theorem evalArgs_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs w1 types locals es h vs h' → EvalArgs w2 types locals es h vs h'
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hd tl =>
    .cons (evalExpr_of_worldSub hsub hd) (evalArgs_of_worldSub hsub tl)

theorem evalFn_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h'
  | _, _, _, _, _, .intro hp b =>
    .intro (hsub.prepare_sub _ _ _ hp) (evalExpr_of_worldSub hsub b)
  | _, _, _, _, _, .returned hp b =>
    .returned (hsub.prepare_sub _ _ _ hp) (evalExit_of_worldSub hsub b)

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
    .letBody (evalExpr_of_worldSub hsub v)
      (by rw [← hsub.aux.matchPattern_eq]; exact hm) (evalExit_of_worldSub hsub b)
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
    .matchBody (evalExpr_of_worldSub hsub v)
      (by rw [← hsub.aux.selectArm_eq]; exact hs) (evalExit_of_worldSub hsub b)

theorem evalArgsExit_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalArgsExit w1 types locals es h t r h' → EvalArgsExit w2 types locals es h t r h'
  | _, _, _, _, _, _, _, .head v => .head (evalExit_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .tail hd tl =>
    .tail (evalExpr_of_worldSub hsub hd) (evalArgsExit_of_worldSub hsub tl)

end

/-- Overlay a list of `Prog` functions onto `base`, keeping `base`'s auxiliary tables and
all non-`Prog` library functions intact. -/
def overlayWorld (base : World F) (fns : List Fn) : World F where
  prepare nm args :=
    match fns.find? (fun f => qualified f.name == nm) with
    | some f =>
      if args.length == f.params.length then
        .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
      else .error (.malformedValue (.tuple (args.map Value.type)))
    | none => base.prepare nm args
  typed := base.typed
  constant := base.constant
  constDepth := base.constDepth

omit [DecidableEq F] in
theorem sameAuxWorld_overlayWorld (base : World F) (fns : List Fn) :
    SameAuxWorld (overlayWorld base fns) base :=
  ⟨rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  unfold qualified moduleName at h
  have h1 := congrArg String.toList h
  simp only [String.toList_append] at h1
  have h2 := List.append_cancel_left h1
  exact String.ext_iff.mpr h2

omit [Field F] [DecidableEq F] in
private theorem find?_eq_of_nodup {fns : List Fn} (hnd : (fns.map (·.name)).Nodup)
    {f : Fn} (hf : f ∈ fns) :
    fns.find? (fun g => qualified g.name == qualified f.name) = some f := by
  induction fns with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | htl
    · simp
    · have hne : hd.name ≠ f.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨f, htl, rfl⟩)
      have hqne : (qualified hd.name == qualified f.name) = false :=
        beq_false_of_ne fun heq => hne (qualified_inj heq)
      simp only [List.find?_cons, hqne]
      exact ih hnd.2 htl

omit [DecidableEq F] in
theorem overlayWorld_hasFns (base : World F) {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) :
    WorldHasFns (overlayWorld base fns) fns := by
  intro f hf args types locals expr hprep
  simp only [overlayWorld, find?_eq_of_nodup hnd hf] at hprep
  split at hprep
  · next hlen =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    simp only [beq_iff_eq] at hlen
    exact ⟨rfl, by simp [hlen], rfl, rfl⟩
  · cases hprep

omit [DecidableEq F] in
theorem overlayWorld_providesFns (base : World F) {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) :
    WorldProvidesFns (overlayWorld base fns) fns := by
  intro f hf args hlen
  simp only [overlayWorld, find?_eq_of_nodup hnd hf]
  have hlen' : args.length = f.params.length := by simpa using hlen
  simp [hlen']

omit [DecidableEq F] in
theorem overlayWorld_prepare_other (base : World F) (fns : List Fn)
    {nm : String} (hnot : ∀ f ∈ fns, qualified f.name ≠ nm) (args : List (SourceValue F)) :
    (overlayWorld base fns).prepare nm args = base.prepare nm args := by
  have hnone : fns.find? (fun f => qualified f.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f hf
    simp [beq_false_of_ne (hnot f hf)]
  simp [overlayWorld, hnone]

/-- Pure `List Char` check for `"Prog::"`-qualified names (reduces definitionally by `rfl`/`decide`). -/
def isProgQName (nm : String) : Bool :=
  nm.toList.take 6 == "Prog::".toList

omit [Field F] [DecidableEq F] in
theorem isProgQName_qualified (nm : String) : isProgQName (qualified nm) = true := by
  simp [isProgQName, qualified, moduleName, String.toList_append]

omit [DecidableEq F] in
theorem overlayWorld_prepare_nonProg (base : World F) (fns : List Fn)
    {nm : String} (hnot : isProgQName nm = false) (args : List (SourceValue F)) :
    (overlayWorld base fns).prepare nm args = base.prepare nm args := by
  apply overlayWorld_prepare_other
  intro f _ heq
  subst heq
  have h1 := isProgQName_qualified f.name
  rw [h1] at hnot
  cases hnot

omit [DecidableEq F] in
/-- **Stage 1 (`pruneUnreachable`) Soundness (World-Sub Embedding):**
Any `EvalFn` derivation in a world for `pruneUnreachable roots fns` lifts directly to
`EvalFn` in any world for `fns` (agreeing on auxiliary tables and external calls). -/
theorem pruneUnreachable_worldSub {wPruned wOrig : World F}
    {roots : List String} {fns : List Fn}
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots fns))
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f ∈ pruneUnreachable roots fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wOrig.prepare nm args = .ok res) :
    WorldSub wPruned wOrig := by
  refine ⟨haux, fun nm args res hprep => ?_⟩
  by_cases hex : ∃ f ∈ pruneUnreachable roots fns, qualified f.name = nm
  · obtain ⟨f, hf, rfl⟩ := hex
    rcases res with ⟨types, locals, body⟩
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args types locals body hprep
    have hfOrig : f ∈ fns := by
      unfold pruneUnreachable at hf
      exact (List.mem_filter.mp hf).1
    exact hOrigProv f hfOrig args hlen
  · exact hExt nm args res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep

/-- **Stage 1 (`pruneUnreachable`) Backward Simulation:**
Any `EvalFn` derivation in the pruned world lifts verbatim to the unpruned world. -/
theorem pruneUnreachable_backward {wPruned wOrig : World F}
    {roots : List String} {fns : List Fn}
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots fns))
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f ∈ pruneUnreachable roots fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  evalFn_of_worldSub (pruneUnreachable_worldSub haux hPrunedHas hOrigProv hExt) ev

/-- Concrete `overlayWorld` instantiation of `pruneUnreachable_backward`:
when `wPruned` only defines `Prog::` functions present in `pruneUnreachable roots fns`,
every `EvalFn` in `wPruned` lifts directly to `overlayWorld wPruned fns`. -/
theorem pruneUnreachable_overlay_backward {wPruned : World F}
    {roots : List String} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots fns))
    (hOnlyPruned : ∀ f ∈ fns, f ∉ pruneUnreachable roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn (overlayWorld wPruned fns) nm args h r h' := by
  apply pruneUnreachable_backward (sameAuxWorld_overlayWorld wPruned fns).symm
    hPrunedHas (overlayWorld_providesFns wPruned hnd) _ ev
  intro nm' args' res hnot hprep
  have hnotFns : ∀ f ∈ fns, qualified f.name ≠ nm' := by
    intro f hf heq
    subst heq
    have hnotMem : f ∉ pruneUnreachable roots fns := fun hm => hnot f hm rfl
    exact hOnlyPruned f hf hnotMem args' res hprep
  rw [overlayWorld_prepare_other wPruned fns hnotFns]
  exact hprep

/-! ### Generic Depth-Indexed World Transfer (`evalExprN_transfer_world`) -/

mutual

/-- Transfer an `EvalExprN` derivation at depth `d` from `w1` to `w2` whenever `w1` and `w2`
have identical auxiliary tables and every call at depth `< d` transfers from `w1` to `w2`. -/
theorem evalExprN_transfer_world {w1 w2 : World F} {d : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d, ∀ nm args h r h', EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      EvalExprN w1 d types locals e h r h' → EvalExpr w2 types locals e h r h'
  | _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← haux.constant_eq]; exact hl) hi (evalExprN_transfer_world haux hcall v)
  | _, _, _, _, _, _, .tuple xs => .tuple (evalArgsN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, .array xs => .array (evalArgsN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, .repeat v => .repeat (evalExprN_transfer_world haux hcall v)
  | _, _, _, _, _, _, .index v hp => .index (evalExprN_transfer_world haux hcall v) hp
  | _, _, _, _, _, _, .slice v hs => .slice (evalExprN_transfer_world haux hcall v) hs
  | _, _, _, _, _, _, .builtin xs ha => .builtin (evalArgsN_transfer_world haux hcall xs) ha
  | _, _, _, _, _, _, .update xs ha => .update (evalArgsN_transfer_world haux hcall xs) ha
  | _, _, _, _, _, _, .record xs => .record (evalArgsN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, .member v hp => .member (evalExprN_transfer_world haux hcall v) hp
  | _, _, _, _, _, _, .construct xs => .construct (evalArgsN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, .constructAs xs => .constructAs (evalArgsN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, .project v hp => .project (evalExprN_transfer_world haux hcall v) hp
  | _, _, _, _, _, _, .letValue v hm b =>
    .letValue (evalExprN_transfer_world haux hcall v)
      (by rw [← haux.matchPattern_eq]; exact hm) (evalExprN_transfer_world haux hcall b)
  | _, _, _, _, _, _, .store v => .store (evalExprN_transfer_world haux hcall v)
  | _, _, _, _, _, _, .load v hl => .load (evalExprN_transfer_world haux hcall v) hl
  | _, _, _, _, _, _, .hint k ht =>
    .hint (evalExprN_transfer_world haux hcall k) (by rw [← haux.typed_eq]; exact ht)
  | _, _, _, _, _, _, .neg v hop => .neg (evalExprN_transfer_world haux hcall v) hop
  | _, _, _, _, _, _, .binary l r hop =>
    .binary (evalExprN_transfer_world haux hcall l) (evalExprN_transfer_world haux hcall r) hop
  | _, _, _, _, _, _, .call hlt xs cal =>
    .call (evalArgsN_transfer_world haux hcall xs) (hcall _ hlt _ _ _ _ _ cal)
  | _, _, _, _, _, _, .matchValue v hs b =>
    .matchValue (evalExprN_transfer_world haux hcall v)
      (by rw [← haux.selectArm_eq]; exact hs) (evalExprN_transfer_world haux hcall b)
  | _, _, _, _, _, _, .block b => .block (evalExprN_transfer_world haux hcall b)
  | _, _, _, _, _, _, .blockExit b => .blockExit (evalExitN_transfer_world haux hcall b)

theorem evalArgsN_transfer_world {w1 w2 : World F} {d : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d, ∀ nm args h r h', EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN w1 d types locals es h vs h' → EvalArgs w2 types locals es h vs h'
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hd tl =>
    .cons (evalExprN_transfer_world haux hcall hd) (evalArgsN_transfer_world haux hcall tl)

theorem evalExitN_transfer_world {w1 w2 : World F} {d : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d, ∀ nm args h r h', EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalExitN w1 d types locals e h t r h' → EvalExit w2 types locals e h t r h'
  | _, _, _, _, _, _, _, .exit v => .exit (evalExprN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .exitPayload v => .exitPayload (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromBlock hd b => .fromBlock hd (evalExitN_transfer_world haux hcall b)
  | _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromTuple xs => .fromTuple (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromArray xs => .fromArray (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromRepeat v => .fromRepeat (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromIndex v => .fromIndex (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromSlice v => .fromSlice (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromBuiltin xs => .fromBuiltin (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromUpdate xs => .fromUpdate (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromRecord xs => .fromRecord (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromMember v => .fromMember (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromConstruct xs => .fromConstruct (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromConstructAs xs => .fromConstructAs (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromProject v => .fromProject (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromLetValue v => .fromLetValue (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .letBody v hm b =>
    .letBody (evalExprN_transfer_world haux hcall v)
      (by rw [← haux.matchPattern_eq]; exact hm) (evalExitN_transfer_world haux hcall b)
  | _, _, _, _, _, _, _, .fromStore v => .fromStore (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromLoad v => .fromLoad (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromHint v => .fromHint (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .fromNeg v => .fromNeg (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .binaryLeft v => .binaryLeft (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .binaryRight l r =>
    .binaryRight (evalExprN_transfer_world haux hcall l) (evalExitN_transfer_world haux hcall r)
  | _, _, _, _, _, _, _, .fromCall xs => .fromCall (evalArgsExitN_transfer_world haux hcall xs)
  | _, _, _, _, _, _, _, .fromMatchValue v => .fromMatchValue (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .matchBody v hs b =>
    .matchBody (evalExprN_transfer_world haux hcall v)
      (by rw [← haux.selectArm_eq]; exact hs) (evalExitN_transfer_world haux hcall b)

theorem evalArgsExitN_transfer_world {w1 w2 : World F} {d : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d, ∀ nm args h r h', EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalArgsExitN w1 d types locals es h t r h' → EvalArgsExit w2 types locals es h t r h'
  | _, _, _, _, _, _, _, .head v => .head (evalExitN_transfer_world haux hcall v)
  | _, _, _, _, _, _, _, .tail hd tl =>
    .tail (evalExprN_transfer_world haux hcall hd) (evalArgsExitN_transfer_world haux hcall tl)

end

/-- **Generic Program-Body Transformation Lifting Lemma (Untyped):**
Lifts any per-function same-world body backward simulation `f'.body → f.body`
to a full world-level `EvalFn wOpt → EvalFn wOrig` backward simulation. -/
theorem world_transformBodies_backward {wOpt wOrig : World F}
    {fns fns' : List Fn}
    (haux : SameAuxWorld wOpt wOrig)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns')
    (hOptHas : WorldHasFns wOpt fns')
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ fns', qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hPlain : ∀ f' ∈ fns', isPlainExpr f'.body = true)
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' → f'.name = f.name → f'.params = f.params →
      ∀ args h r h', args.length = f.params.length →
        EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params := by
    clear hOptHas hOrigProv hExt hPlain hBodySim ev
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2⟩
      · obtain ⟨f, hf, hn, hp⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp⟩
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  revert nm args h h' r ev evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm args h h' r _ evN
    have hcall : ∀ d' < d, ∀ nm' args' h1 r1 h2,
        EvalFnN wOpt d' nm' args' h1 r1 h2 → EvalFn wOrig nm' args' h1 r1 h2 :=
      fun d' hlt nm' args' h1 r1 h2 e => ih d' hlt e.toEvalFn e
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = nm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar⟩ := hPair f' hf'
      cases evN with
      | intro prep body =>
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        have bodyOrig := evalExprN_transfer_world haux hcall body
        have hlen' : args.length = f.params.length := by
          rw [← hpar]; simpa using hlen
        have bodyOrig' : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
            (qualifyExprF F f'.body) h r h' := by
          rw [← hpar]; exact bodyOrig
        have bodySim := hBodySim f f' hf hf' hnm hpar args h r h' hlen' bodyOrig'
        have prepOrig : wOrig.prepare (qualified f'.name) args =
            .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
          rw [hnm]
          exact hOrigProv f hf args (by simpa using hlen')
        exact .intro prepOrig bodySim
      | returned prep body =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        exact False.elim (no_evalExit_of_plain
          (by rw [isPlainExpr_qualifyExprF]; exact hPlain f' hf') body.toEvalExit)
    · have hnot : ∀ f' ∈ fns', qualified f'.name ≠ nm := fun f' hf' heq => hex ⟨f', hf', heq⟩
      cases evN with
      | intro prep body =>
        exact .intro (hExt nm args _ hnot prep) (evalExprN_transfer_world haux hcall body)
      | returned prep body =>
        exact .returned (hExt nm args _ hnot prep) (evalExitN_transfer_world haux hcall body)

end WorldInfra


section QualifyMapHelpers

variable {F : Type} [Field F]

theorem map_qualifyExprF (xs : List Expr) :
    List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) (List.map qualifyExpr xs) =
      xs.map (qualifyExprF F) := by
  simp [qualifyExprF, List.map_map, Function.comp_def]

theorem map_qualifyArmsF (arms : List (Pat × Expr)) :
    List.map (fun arm => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) arm.1,
        Aiur.Generic.Expr.map (Nat.cast : Nat → F) arm.2))
      (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) arms) =
    arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2) := by
  simp [qualifyPatF, qualifyExprF, List.map_map, Function.comp_def]


end QualifyMapHelpers

end IxCC.AiurBackend.InlineFuseProof
