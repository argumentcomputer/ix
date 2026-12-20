module
public import IxCK.Kernel.Inductives.BlockInstallF


@[expose] public section

/-!
# The recursor stage's class kit

The pieces of the generated recursor stage (`genRecCheck`,
`GenRec.lean`) that concern a recursor's CLASS — the
inductive application `I.{us} D⃗` its major premise eliminates, a
member of the block or (a nested block's container) any other stored
inductive at one of the block's auxiliary types — and the recursors'
record pins:

* the member abstraction (`targetAbs`, the holes) and
  the per-component class match (`targetClassMatch`), which ties a class
  to the positivity check's recorded instantiations (`targetMajorNfs`)
  and a recursive field's walked leaf to its class (node agreement,
  `targetK53`);
* a class resolved from a recursor's major domain (`targetMajorOf`,
  `TargetMajor`) and an outside class's parameters typed
  (`targetMajorPins`);
* the recursor records' pins (`targetRecPins`);
* the stored family's formats (`tgtRs`, `tgtStoredRules`,
  `consBlockRecsTF`) and the container bit (`blockNestedBit`).

Everything is written over an `FEnv`, parameterised by `ShadowOps` (the
operations at an index, a flush, the walkers), so the pure install
(`ShadowOps.ofOps`) and any index-bound instantiation run the same
code.
-/

namespace Ix.Kernel

variable {md : Mode}

/-- **The operations the shadow runs on**, per index: the checker's
entry points at an `FEnv` (`opsAt`), their rule-annotation variant
(`opsRuleR`: an index-bound one may flush at the two environment
transitions a rule makes), the flush at an environment change, and the
syntactic walkers.  The pure instantiation ignores the index (the pure
operations read the `Env` they are handed). -/
structure ShadowOps (md : Mode) (m : Type → Type) where
  opsAt : (FEnv md) → CheckerOps md m
  opsRuleR : (FEnv md) → CheckerOps md m
  flush : m Unit
  walkers : (StructWalkers md)

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- A checker's operations as shadow operations: the same at every
index, no flush, the plain walkers — how the PURE install runs the
check (`checkBlockRec`, `BlockTail.lean`). -/
def ShadowOps.ofOps (ops : CheckerOps md m) : ShadowOps md m :=
  ⟨fun _ => ops, fun _ => ops, Pure.pure (), .plain⟩

/-- The pure operations at fuel `F`, at every index (the fueled
instantiation the model reads a run of). -/
def ShadowOps.fueled (mode : CheckMode) (F : Nat) : ShadowOps md (CheckM md) :=
  ShadowOps.ofOps (fueledOps mode F)

/-! ## The holes: the block's members abstracted to free variables

The holes are ordinary open terms (members abstracted to fvars).  A
class's parameters are compared with a recorded
instantiation on the member-ABSTRACTED terms (`targetClassMatch`), not
on the concrete ones, because that is the only form whose soundness says
something at the model's SEPARATED tuple: a defeq run on the concrete
terms (members as constants, read as their carriers) equates the two
readings at the carrier alone.  On the abstract terms the same defeq
holds at EVERY value of the holes, the separated tuple included.

Member `t` at the block's levels becomes `.fvar (base + t) T_t.type`
(the former's own closed type, so the hole is applied to the
parameters exactly as the member was); a member at other levels stays
a constant.  A free variable's ANNOTATION is not abstracted: the
frame's fields keep their concrete types (a field's value fits them at
the carrier, and the separated tuple lies below it), so a hole occurs
in the abstract term only where the term itself names a member, and a
hole-free abstract term IS a concrete one.  Memoised on the node (tower-shaped DAG
fields).  It is NOT `replaceConsts` (`Inductives/ReplaceConsts.lean`) at the member map, on purpose: that one
rewrites free variables' annotations too, and here the frame's fields
must keep their concrete types (see below) — an abstracted annotation
would make every domain that names an earlier recursive field look
holed. -/

/-- The member abstraction of one term: every member at the block's
levels becomes its hole; `fvar` annotations are not entered. -/
def targetAbs (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) : (Expr md) → (Expr md)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l
  | e@(.const n us) =>
    if us == lvls then
      match names.findIdx? (· == n) with
      | some t => holes.getD t e
      | none => e
    else e
  | .app a b => .app (targetAbs names lvls holes a) (targetAbs names lvls holes b)
  | .lam ty body bm => .lam (targetAbs names lvls holes ty) (targetAbs names lvls holes body) bm
  | .forallE ty body bm =>
    .forallE (targetAbs names lvls holes ty) (targetAbs names lvls holes body) bm
  | .letE ty v body lm =>
    .letE (targetAbs names lvls holes ty) (targetAbs names lvls holes v)
      (targetAbs names lvls holes body) lm
  | .proj s i sub => .proj s i (targetAbs names lvls holes sub)

/-- The memo's invariant: every recorded answer is the real one. -/
def TargetAbsMemoInv (names : List (Key md)) (lvls : List Level) (holes : List (Expr md))
    (memo : Std.HashMap (Expr md) (Expr md)) : Prop :=
  ∀ k v, memo[k]? = some v → v = targetAbs names lvls holes k

theorem TargetAbsMemoInv.insert {names : List (Key md)} {lvls : List Level} {holes : List (Expr md)}
    {memo : Std.HashMap (Expr md) (Expr md)}
    (hm : TargetAbsMemoInv names lvls holes memo) {e r : (Expr md)}
    (heq : r = targetAbs names lvls holes e) :
    TargetAbsMemoInv names lvls holes (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm k v hk

/-- The member abstraction, memoised on the node (tower DAGs). -/
def targetAbsGo (names : List (Key md)) (lvls : List Level) (holes : List (Expr md))
    (memo : Std.HashMap (Expr md) (Expr md)) : (Expr md) → (Expr md) × Std.HashMap (Expr md) (Expr md)
  | e@(.bvar _) => (e, memo)
  | e@(.sort _) => (e, memo)
  | e@(.lit _) => (e, memo)
  | e@(.fvar _ _) => (e, memo)
  | e@(.const n us) =>
    if us == lvls then
      match names.findIdx? (· == n) with
      | some t => (holes.getD t e, memo)
      | none => (e, memo)
    else (e, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : (Expr md) × Std.HashMap (Expr md) (Expr md) :=
        match e with
        | .app a b =>
          let (a', memo) := targetAbsGo names lvls holes memo a
          let (b', memo) := targetAbsGo names lvls holes memo b
          (.app a' b', memo)
        | .lam ty body bm =>
          let (t, memo) := targetAbsGo names lvls holes memo ty
          let (b, memo) := targetAbsGo names lvls holes memo body
          (.lam t b bm, memo)
        | .forallE ty body bm =>
          let (t, memo) := targetAbsGo names lvls holes memo ty
          let (b, memo) := targetAbsGo names lvls holes memo body
          (.forallE t b bm, memo)
        | .letE ty v body lm =>
          let (t, memo) := targetAbsGo names lvls holes memo ty
          let (v', memo) := targetAbsGo names lvls holes memo v
          let (b, memo) := targetAbsGo names lvls holes memo body
          (.letE t v' b lm, memo)
        | .proj s i sub =>
          let (u, memo) := targetAbsGo names lvls holes memo sub
          (.proj s i u, memo)
        | e => (e, memo)
      (r, memo.insert e r)

/-- **The memoised walk is `targetAbs`.** -/
theorem targetAbsGo_spec {names : List (Key md)} {lvls : List Level} {holes : List (Expr md)} :
    ∀ (e : (Expr md)) {memo : Std.HashMap (Expr md) (Expr md)}, TargetAbsMemoInv names lvls holes memo →
      (targetAbsGo names lvls holes memo e).1 = targetAbs names lvls holes e ∧
        TargetAbsMemoInv names lvls holes (targetAbsGo names lvls holes memo e).2 := by
  intro e
  induction e with
  | bvar i => intro memo hm; exact ⟨rfl, hm⟩
  | sort u => intro memo hm; exact ⟨rfl, hm⟩
  | lit l => intro memo hm; exact ⟨rfl, hm⟩
  | fvar i ty _ => intro memo hm; exact ⟨rfl, hm⟩
  | const n us =>
    intro memo hm
    simp only [targetAbsGo, targetAbs]
    split
    · split <;> exact ⟨rfl, hm⟩
    · exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm
    rw [targetAbsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iha hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [targetAbs, h1, h3], ?_⟩
      exact h4.insert (by simp [targetAbs, h1, h3])
  | lam ty body m iht ihb =>
    intro memo hm
    rw [targetAbsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [targetAbs, h1, h3], ?_⟩
      exact h4.insert (by simp [targetAbs, h1, h3])
  | forallE ty body m iht ihb =>
    intro memo hm
    rw [targetAbsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [targetAbs, h1, h3], ?_⟩
      exact h4.insert (by simp [targetAbs, h1, h3])
  | letE ty v body lm iht ihv ihb =>
    intro memo hm
    rw [targetAbsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihv h2
      obtain ⟨h5, h6⟩ := ihb h4
      refine ⟨by simp [targetAbs, h1, h3, h5], ?_⟩
      exact h6.insert (by simp [targetAbs, h1, h3, h5])
  | proj s i sub ih =>
    intro memo hm
    rw [targetAbsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      refine ⟨by simp [targetAbs, h1], ?_⟩
      exact h2.insert (by simp [targetAbs, h1])

/-- The executed member abstraction (one memoised DAG walk). -/
def targetAbsFast (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) (e : (Expr md)) : (Expr md) :=
  (targetAbsGo names lvls holes {} e).1

@[csimp] theorem targetAbs_eq_targetAbsFast : @targetAbs = @targetAbsFast := by
  funext md names lvls holes e
  exact (targetAbsGo_spec e (fun k v h => by simp at h)).1.symm

/-- The holes of a rule frame of width `base`: member `t` is
`.fvar (base + t)` at its former's type. -/
def targetHoles (formerTys : List (Expr md)) (base : Nat) : List (Expr md) :=
  (List.range formerTys.length).map fun t => .fvar (base + t) (formerTys.getD t default)

/-! ## The major -/

/-- **A recursor's major, resolved.**  `ind.{lvls} ds ı⃗` with `ds`
the inductive's parameters at the recursor's own binders (fvars
`0 … nP-1`), `nPc` its parameter count, `nIdx` its index count at that
instantiation, `ctors` its constructors in declaration order with their
field counts, and `member` the block member it is (`none`: an outside
inductive — a nested block's container). -/
structure TargetMajor (md : Mode) where
  ind : Key md
  lvls : List Level
  ds : List (Expr md)
  nPc : Nat
  nIdx : Nat
  ctors : List ((ConstantVal md) × Nat)
  member : Option Nat
  /-- the positivity walk's recorded normal forms of this class's
  constructors (`targetMajorNfs`, node agreement) -/
  nfs : List (NestCtorNf md) := []
  /-- the recursor's prefix openers (fvars `0 … rP-1`, the parameters
  first), the context the class is compared in (`targetClassMatch`) -/
  pfvs : List (Expr md) := []
  deriving Inhabited

/-- A term with every free variable's ANNOTATION erased (the variable
kept): the comparison node agreement runs up to, which is exactly what the model's
interpretation never reads (`Expr.ErasedEq`). -/
def Expr.eraseFVarTys (e : (Expr md)) : (Expr md) :=
  e.replaceFVars fun i => some (.fvar i (.sort .zero))

/-! ### Matching a class against a node, per component

A recursor class `I.{us} D⃗` and an instantiation the positivity check
recorded (a node's key, or a constructor entry's `(lvls, ds)`, read back:
holes as their constants, the parameters at the walk's canonical
variables) MATCH when they agree PER COMPONENT: the
levels by `Level.isEquivList`, every parameter by the kernel's defeq —
the block's members abstracted to their holes on both sides
(`targetAbs`, the holes after the class's recursor prefix), every
parameter variable moved to the class's own opener of that index
(`targetCanonParams`, so both sides live over one context whatever
annotations their variables carry), both sides inferred first.  The head is
compared by the caller.  Whole-application defeq would not do: at `Prop`
two instances read alike (`P Nat`, `P Bool`: both `{pt}`) without
sharing a frame; per component, the frames agree at every value of the
holes.  The two comparisons of the recursor check against the
positivity check — the class's recorded normal forms, a call's callee
against its field (node agreement) — both run this one function, so a match
found at one is a match at the other.  (A class is a node of the walk by
construction — its seed, `classSeeds` (`GenRec.lean`) — and matches that node's key
syntactically, up to the free variables' annotations.) -/

/-- A term over the walk's canonical parameter variables, moved to the
class's openers `pfvs` (variables `0 … |pfvs|-1`, the rest kept). -/
def targetCanonParams (pfvs : List (Expr md)) (e : (Expr md)) : (Expr md) :=
  e.replaceFVars fun i => pfvs[i]?

/-- **Per-component parameter defeq** at depth `d`, each side moved to
the openers and member-abstracted by `absM`: syntactically equal, or
inferred and defeq; both sides must be closed over the parameters (no loose bound
variable, no free variable past the openers — anything else is no
parameter of an instantiation and matches nothing). -/
def targetParamsDefEq (ops : CheckerOps md m) (env : (Env md)) (d : Nat) (absM : (Expr md) → (Expr md))
    (pfvs : List (Expr md)) : List (Expr md) → List (Expr md) → m Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if a.bvarB == 0 && b.bvarB == 0 && a.fvarB ≤ pfvs.length && b.fvarB ≤ pfvs.length then
      let a' := absM (targetCanonParams pfvs a)
      let b' := absM (targetCanonParams pfvs b)
      if a' == b' then targetParamsDefEq ops env d absM pfvs as bs
      else
        let _ ← ops.inferType env d a'
        let _ ← ops.inferType env d b'
        if ← ops.isDefEq env d a' b' then targetParamsDefEq ops env d absM pfvs as bs
        else pure false
    else pure false
  | _, _ => pure false

/-- **A class matches a recorded instantiation `(lvls, ds)`** (see the
section header): levels up to `Level.isEquivList`, parameters pairwise
defeq with the members abstracted — over the class's recursor prefix
`pfvs` with the holes on top (depth `|pfvs| + k`). -/
def targetClassMatch (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md)) (lvls : List Level) (eds : List (Expr md)) :
    m Bool := do
  unless Level.isEquivList us lvls == some true do return false
  targetParamsDefEq ops env (pfvs.length + formerTys.length)
    (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length)) pfvs ds eds

/-- **The walk's recorded constructor normal forms of a class** (node
agreement):
the entries (the positivity walk's table after the seeds) of the class's constructors `ctors`
whose instantiation the class matches (`targetClassMatch`). -/
def targetMajorNfs (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md)) (ctors : List ((ConstantVal md) × Nat)) :
    List (NestCtorNf md) → m (List (NestCtorNf md))
  | [] => pure []
  | e :: es => do
    let rest ← targetMajorNfs ops env p formerTys pfvs us ds ctors es
    if ctors.any (·.1.name == e.ctor) then
      if ← targetClassMatch ops env p formerTys pfvs us ds e.lvls e.ds then pure (e :: rest)
      else pure rest
    else pure rest

/-- The constructors of a stored inductive `I` and its parameter count,
looked up by the names its stored record lists (`nestContainer`'s
reading). -/
def targetCtorsOf (fe : (FEnv md)) (I : Key md) : Option (Nat × List ((ConstantVal md) × Nat)) :=
  nestContainer ⟨[], [], 0, [], [], .zero, fe.find?⟩ I

/-- The instantiated type former of an OUTSIDE major `I.{us} ds`: its
index count and its result sort (a syntactic telescope, as
`nestInstType` reads it). -/
def targetOutsideInst (fe : (FEnv md)) (I : Key md) (us : List Level) (ds : List (Expr md)) :
    m (Nat × Level) := do
  let some (.indInfo cvI _) := fe.find? I
    | throw (.invalid "target rec: the recursor's major is not a stored inductive")
  let some ty := instPisWith ds (cvI.type.instantiateLevelParams cvI.levelParams us)
    | throw (.invalid "target rec: the major's type former does not bind its parameters \
        (official: ill-formed inductive type)")
  let (ibs, s) := ty.piBinders
  let .sort s := s
    | throw (.invalid "target rec: the major's type former is not a telescope ending in a \
        sort (official: type expected)")
  pure (ibs.length, s)

/-! ## A recursor's class, resolved -/

/-- **A recursor's major, resolved** from its opened type `mty`
(`fvs` the recursor type's openers): a MEMBER of the block at the
block's levels and parameters, or — a nested block's container — any
other stored inductive at one of the block's auxiliary types. -/
def targetMajorOf (fe : (FEnv md)) (p : (BlockShape md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs fvs : List (Expr md))
    (mty : (Expr md)) : m (TargetMajor md) := do
  let args := mty.getAppArgs
  match mty.getAppFn with
  | .const I us =>
    match p.memberNames.findIdx? (· == I) with
    | some t => do
      -- a MEMBER: at the block's levels and parameters
      let ms ← unwrapOr p.members[t]? (.internal "target rec: member")
      let ctorsA ← unwrapOr ctorsAs[t]? (.internal "target rec: member constructors")
      unless us == p.lps.map .param && args.take p.nP == fvs.take p.nP do
        throw (.invalid "target rec: the recursor's major premise is not the member at its \
          parameters and its index binders")
      pure { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
             ctors := ctorsA, member := some t, pfvs := pfvs : (TargetMajor md) }
    | none => do
      -- an OUTSIDE inductive (a nested block's container)
      if I == quotName then
        throw (.invalid "target rec: the recursor's major is Quot, which is no inductive")
      let some (nPc, ctors) := targetCtorsOf fe I
        | throw (.invalid "target rec: the recursor's major is not a stored inductive")
      unless nestCtorsResolved fe.find? I do
        throw (.invalid "target rec: the major's stored record lists a constructor that is \
          not stored as its constructor")
      let ds := args.take nPc
      unless ds.length == nPc &&
          ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) do
        throw (.invalid "target rec: the major's parameters mention more than the \
          recursor's parameters")
      -- **An auxiliary type of the block**, official's `is_nested`: some
      -- parameter `Dᵢ` names a member of the block (`inductive.cpp` v4.34.0
      -- :1033–1049: `find` over each of the `nparams` arguments for a
      -- constant of `m_new_types`; every auxiliary type is such an
      -- application, restored verbatim by `restore_nested`, and official
      -- accepts an auxiliary recursor exactly at an auxiliary type).  The
      -- calls' proof reads it: a call on a field whose walked type names no
      -- member and no hole targets no class.  Read without whnf and without
      -- entering a free variable's annotation (`nestOcc` at an empty hole
      -- range).  Every class resolved here SEEDS the positivity walk
      -- (`classSeeds`, `GenRec.lean`), so it is a node of the walk by
      -- construction: nothing ties it to a node here.
      unless ds.any (fun x => x.nestOcc p.memberNames 0 0) do
        throw (.invalid "target rec: the recursor's major is an outside inductive at an \
          instantiation that is no auxiliary type of the block (official generates no such \
          auxiliary recursor: `elim_nested_inductive`, `is_nested`)")
      let (nIdx, sI) ← targetOutsideInst fe I us ds
      -- an outside major in ANOTHER
      -- universe than the block (a Type block's family eliminating a
      -- Prop inductive, or the converse) is refused here: the
      -- elimination guard is the BLOCK's (`blockLargeElimAllowed`),
      -- and it says nothing about another universe's inductive
      unless ← liftFueled "level comparison" (Level.isEquiv sI p.resSort) do
        throw (.invalid "target rec: the recursor's major lives in another universe than \
          the block")
      pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx, ctors := ctors,
             member := none, pfvs := pfvs }
  | _ => throw (.invalid "target rec: the recursor's major premise is not an inductive's \
      application")

/-- Parameterized `targetMajorOf` using `eqLvl` for the sort comparison. -/
def targetMajorOfAt (eqLvl : Level → Level → m Bool) (fe : (FEnv md)) (p : (BlockShape md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs fvs : List (Expr md))
    (mty : (Expr md)) : m (TargetMajor md) := do
  let args := mty.getAppArgs
  match mty.getAppFn with
  | .const I us =>
    match p.memberNames.findIdx? (· == I) with
    | some t => do
      let ms ← unwrapOr p.members[t]? (.internal "target rec: member")
      let ctorsA ← unwrapOr ctorsAs[t]? (.internal "target rec: member constructors")
      unless us == p.lps.map .param && args.take p.nP == fvs.take p.nP do
        throw (.invalid "target rec: the recursor's major premise is not the member at its \
          parameters and its index binders")
      pure { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
             ctors := ctorsA, member := some t, pfvs := pfvs : (TargetMajor md) }
    | none => do
      if I == quotName then
        throw (.invalid "target rec: the recursor's major is Quot, which is no inductive")
      let some (nPc, ctors) := targetCtorsOf fe I
        | throw (.invalid "target rec: the recursor's major is not a stored inductive")
      unless nestCtorsResolved fe.find? I do
        throw (.invalid "target rec: the major's stored record lists a constructor that is \
          not stored as its constructor")
      let ds := args.take nPc
      unless ds.length == nPc &&
          ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) do
        throw (.invalid "target rec: the major's parameters mention more than the \
          recursor's parameters")
      unless ds.any (fun x => x.nestOcc p.memberNames 0 0) do
        throw (.invalid "target rec: the recursor's major is an outside inductive at an \
          instantiation that is no auxiliary type of the block (official generates no such \
          auxiliary recursor: `elim_nested_inductive`, `is_nested`)")
      let (nIdx, sI) ← targetOutsideInst fe I us ds
      unless ← eqLvl sI p.resSort do
        throw (.invalid "target rec: the recursor's major lives in another universe than \
          the block")
      pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx, ctors := ctors,
             member := none, pfvs := pfvs }
  | _ => throw (.invalid "target rec: the recursor's major premise is not an inductive's \
      application")

theorem targetMajorOf_eq_at (fe : FEnv md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md)) (mty : Expr md) :
    targetMajorOf (m := m) fe p ctorsAs pfvs fvs mty =
      targetMajorOfAt (m := m) defaultEqLvl fe p ctorsAs pfvs fvs mty := rfl

/-- **An outside major's parameters, typed at the rule prefix**:
each `D_i` of the major
`I.{us} D⃗ ı⃗`, at the depth of the rule prefix `rP` (the `D⃗` mention only
the parameter binders).  The recursor type's own check types them only
under the index binders, which may be uninhabited; the rule law of an
auxiliary recursor's `.nested` rules (`RecRuleLaw`, `EnvWF`'s pins) reads
the pins graded at the prefix itself.  It refuses nothing the recursor
type's check (`checkConstantValF`) accepted: the `D⃗` are closed over
binders below `rP`, so their typing does not depend on the index
binders.  Official types the same terms as the auxiliary constructors'
parameters (`check_constructors`, `tc().check`, `inductive.cpp`
v4.33.0 :426, after `elim_nested_inductive` instantiates the container's
constructors at them). -/
def targetPinTys (ops : CheckerOps md m) (env : (Env md)) (d : Nat) : List (Expr md) → m Unit
  | [] => pure ()
  | x :: xs => do
    let _ ← ops.inferType env d x
    targetPinTys ops env d xs

/-- The check at a resolved major: an outside major's parameters typed
at the rule prefix (`targetPinTys`), and — for the model's rows
`hdec`/`hrule` — the instantiation `I.{us} D⃗` itself
typed there, so the `D⃗` SATISFY the container's parameter telescope at
the instantiation (the application's typing checks each `D_i` against
the telescope's domain instantiated at the earlier ones).  Official checks
exactly this term: `tc.check(nested, …)` on every replaced nested
application `I Ds` in the parameters' context (`inductive.cpp` v4.33.0
:1223–1231, "the parametric arguments `Ds` do not appear in the auxiliary
declaration, so they would otherwise escape type checking"); the `D⃗`
mention only the parameter binders, below `rP`.  Nothing at a member. -/
def targetMajorPins (ops : CheckerOps md m) (env : (Env md)) (rP : Nat) (M : (TargetMajor md)) : m Unit :=
  if M.member.isNone then do
    targetPinTys ops env rP M.ds
    let _ ← ops.inferType env rP (Expr.mkAppN (.const M.ind M.lvls) M.ds)
    pure ()
  else pure ()

/-! ## The recursor records' pins -/

/-- **The recursor records' pins** (at any major).
The level parameters and the reserved keys; the KEYS: the recursors
whose major is a member are one per member, in member order
(`blockRecNameSetOk`), and the whole family's keys are pairwise distinct.
Lean's names `T_m.rec`, `T_0.rec_1 … T_0.rec_n` are compared where keys are
names (`blockRecLeanKeysOk`, Source mode); an Ixon key is an address.  The block's constructors in the stream's order are the members' in
block order (the grouping).  The rule pins need
the majors' constructors and are `targetRulePins`. -/
def targetRecPins (p : (BlockShape md)) (block : List (ConstantInfo md)) : m Unit := do
  unless blockRecLpsOk p do
    throw (.invalid "target rec: the recursor's level parameters are not the generated ones")
  unless blockRecNamesUnreserved p do
    throw (.invalid "target rec: a recursor is named for a pinned basis constant, a literal \
      guard's slot or a certified Nat operation")
  let own := p.recs.filter fun rc => rc.tgt < p.k
  unless blockRecNameSetOk { p with recs := own } do
    throw (.invalid "target rec: the block's recursor names are not the generated ones \
      (one T.rec per member)")
  -- Lean declares the member recursors in member order (IC:802-818)
  unless own.map (·.tgt) == List.range p.k do
    throw (.invalid "target rec: the member recursors do not eliminate the members one each, \
      in member order")
  unless blockRecLeanKeysOk p do
    throw (.invalid "target rec: a recursor is not named as Lean names it (T.rec, T.rec_i)")
  -- the family's keys are distinct (Lean: a duplicate declaration); the
  -- install conses the family one key at a time
  unless (p.recs.map (·.cvR.name)).Nodup do
    throw (.invalid "target rec: two recursors of the block share a name")
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    unless cvTs.length == p.k && rs.length == p.recs.length &&
        p.allCtors.map (·.1.name) == cs.map (·.1.name) do
      throw (.invalid "target rec: the recursor record is not the generated recursor \
        (constructor grouping)")
  | none => throw (.invalid "target rec: the block does not split")

/-! ## A class's constructors, and node agreement -/

/-- A constructor's type at the major's LEVELS: a member's is stored at
the block's own level parameters, which the recursor shares; an outside
inductive's is instantiated at the major's. -/
def targetCtorAt (M : (TargetMajor md)) (c : (ConstantVal md)) : (Expr md) :=
  match M.member with
  | some _ => c.type
  | none => c.type.instantiateLevelParams c.levelParams M.lvls

/-- **Node agreement at one recorded field** `f` (a walked normal form of the
called field, read back and opened at the rule's fields): its telescope is
the call's `tele` and its leaf the callee's major `majDom`, the telescope
and the major's head and indices up to the free variables' annotations,
the major's CLASS per component (`targetClassMatch` against the callee's
class `Mc`: levels up to equivalence, parameters defeq with the members
abstracted), and the leaf names a member (official's `is_nested`: the
callee's class does, and so does official's auxiliary type). -/
def targetK53 (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (Mc : (TargetMajor md)) (tele : List ((Expr md) × BinderMeta)) (majDom f : (Expr md)) : m Bool :=
  match f.stripPis tele.length with
  | none => pure false
  | some (teleW, leafW) =>
    if teleW.map (fun b => (b.1.eraseFVarTys, b.2)) != tele.map (fun b => (b.1.eraseFVarTys, b.2))
    then pure false
    else
      match leafW.getAppFn, majDom.getAppFn with
      | .const I' us', .const I _ =>
        if I' == I && leafW.getAppArgs.length == majDom.getAppArgs.length &&
            (leafW.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys
              == (majDom.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys &&
            (Expr.mkAppN (.const I' us') (leafW.getAppArgs.take Mc.nPc)).nestOcc
              p.memberNames 0 0 then
          targetClassMatch ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
            (leafW.getAppArgs.take Mc.nPc)
        else pure false
      | _, _ => pure false

/-- The domains of the first `|xs|` `∀` binders, each instantiated at the
earlier `xs` (a telescope's field types at given field variables). -/
def targetPiDomsWith : List (Expr md) → (Expr md) → Option (List (Expr md))
  | [], _ => some []
  | x :: xs, .forallE d b _ => (d :: ·) <$> targetPiDomsWith xs (b.instantiate1 x)
  | _ :: _, _ => none

/-! ## The stored family -/

/-- **The stored family, in the install's recursor-list format**: each
checked recursor, its annotated rules, its major's index count and its
major's constructors (`consBlockRecs` conses them). -/
def tgtRs (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :
    List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)) :=
  out.map fun t => (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors)

/-- **The firing mode of a rule at an OUTSIDE major**: the
syntactic reading of the recursor type's major domain
(`Expr.nestedRuleSyn`, the major's parameter count `nPc`, constants
resolving by `resolves`) — `.nested lvls pins`, with `pins` the major's
parameters lowered into the rule-prefix context, whose guards are
`EnvWF`'s `.nested` clause (`nestedRuleSyn_inv`); `.inert` when the
reading fails (a matched major then declines at fire time). -/
def auxRuleFireR (resolves : (Expr md) → Bool) (cv : (ConstantVal md)) (mI rP nPc : Nat) : (RecRuleFire md) :=
  match Expr.nestedRuleSyn resolves cv.levelParams cv.type mI rP nPc with
  | some (lvls, pins) => .nested lvls pins
  | none => .inert

/-- **One checked recursor's stored rules, at its major**: `sumRules` at the
MAJOR's parameter count and constructors;
at an OUTSIDE major (a nested block's auxiliary recursor) every rule
fires as `auxRuleFireR` reads it (`.nested` at the major's
instantiation) and carries no K bit (the official kernel gives K only to
a block of one inductive type after the nested-to-mutual translation,
`init_K_target`, so no recursor of a nested block is K), at a member
major as `sumRules` builds it. -/
def tgtStoredRules (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (cv : (ConstantVal md)) (mI rP : Nat) (M : (TargetMajor md)) (rhss : List (Expr md)) : List (RecRule md) :=
  let rules := sumRules find? cv.name M.nPc mI rP cv.type M.ctors rhss
  match M.member with
  | none => rules.map fun rl =>
    { rl with fire := auxRuleFireR resolves cv mI rP M.nPc, k := false }
  | some _ => rules

/-- **The block's container bit** (official's `m_nested`):
some field kind is not flat (the positivity function reached a
container instantiation) or some recursor's major is not a member (the
family carries an auxiliary recursor).  It feeds the elimination guard
(`blockLargeElimAllowed`). -/
def blockNestedBit (p : (BlockShape md)) (kinds : List (List (List NestFieldKind))) : Bool :=
  !nestKindsFlat kinds || p.recs.any (fun rc => !(rc.tgt < p.k))

/-- **The checked family consed through the index, at its majors**:
`consBlockRecsF` with each recursor's rules at ITS major
(`tgtStoredRules`) — the installer's recursor cons, which at member
majors is `consBlockRecsF` itself. -/
def consBlockRecsTF (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (p : (BlockShape md)) : Nat → List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) → (FEnv md) → (FEnv md)
  | _, [], fe => fe
  | m, (cv, M, rhss) :: rest, fe =>
    consBlockRecsTF find? resolves p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)))

end Ix.Kernel
