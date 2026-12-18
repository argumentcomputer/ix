module

public import IxCK.Kernel.Inductives.BlockParts

@[expose] public section

/-!
# Gate G3 & Gate G4: Lean's syntactic `elim_nested_inductive_fn` worklist (`NestedAux`)

Implements Lean `v4.34.1`'s exact syntactic auxiliary-type discovery BFS worklist
(`inductive.cpp:1023-1178`) over the stored environment (`find?`) using
`IndCaps.{all, nparams, ctors}` and Géran `Level.isEquiv` (`R30 §1, §4.5`):

* **Gate G3**: derives the exact ordered list `A_L` of auxiliary container classes
  from the block's constructors in stored order:
  - pre-order `replace` (no descent into a replaced occurrence);
  - rejects (`.invalid`) when a container's parameter arguments mention a local
    binder inside the constructor telescope (`IC:1052-1053`);
  - copies every member of the container's `IndCaps.all` in order (`IC:1100-1127`);
  - deduplicates `(I, us, ds)` modulo `Expr.resetMeta` and Géran `Level.isEquiv`;
  - compares the input recursor family's outside motive classes against `A_L` as
    an **ordered list** (declining `.notImplemented` on Gate G3 hazard 2 where
    two input classes collapse under Géran equivalence).
* **Gate G4**: maps any nested container occurrence `(I, us, ds)` to its exact
  class ordinal `k + j` in `A_L`, feeding Lean's exact recursive target classes
  directly into `GenRec` instead of defeq minor-premise matching.
-/

namespace Ix.Kernel

/-- One auxiliary class entry `(I, us, ds)` derived by Lean's syntactic worklist,
where `ds` are scoped at the block's `nP` parameter binders (as loose `bvar`s
`nP - 1, ..., 0` matching `stripPis nP` bodies). -/
structure AuxClassEntry (md : Mode) where
  ind : Key md
  lvls : List Level
  ds : List (Expr md)
  deriving Inhabited

/-- Level-list Géran equivalence (`Level.isEquiv` pairwise, `R30 §4.5`). -/
def levelListEquiv : List Level → List Level → Bool
  | [], [] => true
  | l₁ :: ls₁, l₂ :: ls₂ =>
    (Level.isEquiv l₁ l₂ == some true) && levelListEquiv ls₁ ls₂
  | _, _ => false

/-- Syntactic expression equality modulo binder/let metadata (`Expr.resetMeta`)
and Géran level equivalence (`Level.isEquiv`) on `.sort` and `.const`. -/
def exprEqGeran : Expr md → Expr md → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i _, .fvar j _ => i == j
  | .sort u, .sort v => Level.isEquiv u v == some true
  | .const n₁ us₁, .const n₂ us₂ => n₁ == n₂ && levelListEquiv us₁ us₂
  | .app f₁ a₁, .app f₂ a₂ => exprEqGeran f₁ f₂ && exprEqGeran a₁ a₂
  | .lam t₁ b₁ _, .lam t₂ b₂ _ => exprEqGeran t₁ t₂ && exprEqGeran b₁ b₂
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _ => exprEqGeran t₁ t₂ && exprEqGeran b₁ b₂
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _ =>
    exprEqGeran t₁ t₂ && exprEqGeran v₁ v₂ && exprEqGeran b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ == s₂ && i₁ == i₂ && exprEqGeran e₁ e₂
  | _, _ => false

/-- Syntactic expression equality modulo binder display / let metadata and `fvar` types,
checking `PropWhen` (`m₁.pw == m₂.pw`) and Géran level equivalence (`Level.isEquiv`). -/
def exprEqPW : Expr md → Expr md → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i _, .fvar j _ => i == j
  | .sort u, .sort v => Level.isEquiv u v == some true
  | .const n₁ us₁, .const n₂ us₂ => n₁ == n₂ && levelListEquiv us₁ us₂
  | .app f₁ a₁, .app f₂ a₂ => exprEqPW f₁ f₂ && exprEqPW a₁ a₂
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂ => m₁.pw == m₂.pw && exprEqPW t₁ t₂ && exprEqPW b₁ b₂
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂ => m₁.pw == m₂.pw && exprEqPW t₁ t₂ && exprEqPW b₁ b₂
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _ =>
    exprEqPW t₁ t₂ && exprEqPW v₁ v₂ && exprEqPW b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ == s₂ && i₁ == i₂ && exprEqPW e₁ e₂
  | _, _ => false

def exprListEqGeran : List (Expr md) → List (Expr md) → Bool
  | [], [] => true
  | x :: xs, y :: ys => exprEqGeran x y && exprListEqGeran xs ys
  | _, _ => false

/-- Equivalence of two `AuxClassEntry` values (same container key, Géran-equivalent
levels, `exprEqGeran`-equal parameter expressions). -/
def AuxClassEntry.equiv (a b : AuxClassEntry md) : Bool :=
  a.ind == b.ind && levelListEquiv a.lvls b.lvls && exprListEqGeran a.ds b.ds

/-- Check if an expression `e` is an exact-arity syntactic nested inductive
application `I.{us} p_1 ... p_{nparams}` where `I` is a stored container
inductive (`I ≠ quotName`, `I ∉ blockNames`), `args.length == caps.nparams`,
and some parameter argument mentions a block member. Returns `(us, ps, caps.all)`.
(Over-applied/indexed calls `I.{us} p⃗ idx⃗` descend structurally on `.app g a`
so `g` hits this exact-arity match first, then each `idx_j` is scanned in order!) -/
def auxNestedOcc? (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md))
    (e : Expr md) : Option (List Level × List (Expr md) × List (Key md)) :=
  match e.getAppFn with
  | .const I us =>
    if blockNames.contains I || I == quotName then none
    else
      match find? I with
      | some (.indInfo _ caps) =>
        let args := e.getAppArgs
        if !caps.all.isEmpty && args.length == caps.nparams &&
            args.any (fun x => x.mentionsAnyConstMemo blockNames) then
          some (us, args, caps.all)
        else none
      | _ => none
  | _ => none

/-- Append every member of container group `all` at `(us, ps)` to `acc`,
deduplicating modulo `AuxClassEntry.equiv` (preserving Lean's exact order). -/
def auxAddMembers (ps : List (Expr md)) (us : List Level) :
    List (Key md) → List (AuxClassEntry md) → List (AuxClassEntry md)
  | [], acc => acc
  | I :: rest, acc =>
    let entry : AuxClassEntry md := ⟨I, us, ps⟩
    let acc' := if acc.any (AuxClassEntry.equiv entry) then acc else acc ++ [entry]
    auxAddMembers ps us rest acc'

/-- Pre-order syntactic scan of expression `e` (already opened at the block's
canonical parameter fvars `params`, so any loose `bvar` is a local binder below
the `nP` parameters), matching Lean's `elim_nested_inductive_fn::replace`
(`IC:1023-1178`).
Returns `none` if a nested occurrence's parameter arguments contain any loose
bound variable (`IC:1052-1053`: rejected as `.invalid`). -/
def auxNestedScan (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    Expr md → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | _, none => none
  | .app g a, some acc =>
    if (Expr.app g a).mentionsAnyConstMemo blockNames then
      match auxNestedOcc? find? blockNames (.app g a) with
      | some (us, ps, allMembers) =>
        -- IC:1052-1053: container parameters cannot depend on local binders
        if ps.all (·.looseBVarsBounded 0) then
          some (auxAddMembers ps us allMembers acc)
        else none
      | none => auxNestedScan find? blockNames a (auxNestedScan find? blockNames g (some acc))
    else some acc
  | .lam t b _, some acc =>
    if (Expr.lam t b default).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames b (auxNestedScan find? blockNames t (some acc))
    else some acc
  | .forallE t b _, some acc =>
    if (Expr.forallE t b default).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames b (auxNestedScan find? blockNames t (some acc))
    else some acc
  | .letE t v b _, some acc =>
    if (Expr.letE t v b default).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames b
        (auxNestedScan find? blockNames v (auxNestedScan find? blockNames t (some acc)))
    else some acc
  | .proj s i x, some acc =>
    if (Expr.proj s i x).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames x (some acc)
    else some acc
  | .bvar _, some acc | .fvar _ _, some acc | .sort _, some acc
  | .const _ _, some acc | .lit _, some acc => some acc

def auxNestedScanList (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    List (Expr md) → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | [], o => o
  | x :: xs, o => auxNestedScanList find? blockNames xs (auxNestedScan find? blockNames x o)

/-- Compute the instantiated constructor bodies of auxiliary entry `e` (whose
`e.ds` are already bvar-closed expressions over the block's `params` fvars). -/
def auxEntryCtorBodies (find? : Key md → Option (ConstantInfo md)) (e : AuxClassEntry md) :
    Option (List (Expr md)) :=
  match find? e.ind with
  | some (.indInfo cvI caps) =>
    caps.ctors.mapM fun cn =>
      match find? cn with
      | some (.ctorInfo cvC _ _) =>
        instPisWith e.ds (cvC.type.instantiateLevelParams cvI.levelParams e.lvls)
      | _ => none
  | _ => none

/-- BFS worklist over derived auxiliary entries up to `fuel` iterations. -/
def auxNestedWalk (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    Nat → Nat → List (AuxClassEntry md) → Option (List (AuxClassEntry md))
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    match acc[i]? with
    | none => some acc
    | some e =>
      match auxEntryCtorBodies find? e with
      | none => none
      | some bodies =>
        match auxNestedScanList find? blockNames bodies (some acc) with
        | none => none
        | some acc' => auxNestedWalk find? blockNames fuel (i + 1) acc'

/-- **Gate G3**: compute Lean `v4.34.1`'s exact ordered list `A_L` of auxiliary
container classes from the block's declared constructors, opened at the block's
canonical parameter variables `params` (`fvar 0 .. fvar (nP-1)`).
`maxEntries` bounds the BFS worklist (set to `p.recs.length + 1` plus slack). -/
def computeAuxClasses {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md))
    (nP : Nat) (params : List (Expr md)) (rawCtors : List (ConstantVal md × Nat))
    (maxEntries : Nat) : m (List (AuxClassEntry md)) := do
  unless params.length == nP do
    throw (.internal "nested auxiliary scan: parameter count mismatch")
  let bodies ← unwrapOr
    (rawCtors.mapM fun c => instPisWith params c.1.type)
    (.invalid "nested auxiliary scan: constructor does not bind block parameters")
  let seed ← unwrapOr (auxNestedScanList find? blockNames bodies (some []))
    (.invalid "nested positivity: nested inductive datatypes parameters cannot contain \
      local variables")
  unwrapOr (auxNestedWalk find? blockNames (maxEntries + 1) 0 seed)
    (.invalid "nested auxiliary scan: auxiliary worklist exceeded recursor family or failed")

/-- **Gate G4**: look up the exact class ordinal `0 ..< k + |A_L|` of a
recursive/nested field's target application `I.{us} args` against the block's
members (`0..k-1`) and Lean's derived auxiliary list `A_L` (`k..k+|A_L|-1`). -/
def auxTargetClassIdx? (memberNames : List (Key md)) (blockLvls : List Level)
    (nP : Nat) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (I : Key md) (us : List Level) (args : List (Expr md)) : Option Nat :=
  match memberNames.findIdx? (· == I) with
  | some t =>
    if levelListEquiv us blockLvls && exprListEqGeran (args.take nP) params then some t
    else none
  | none =>
    (auxList.findIdx? fun e =>
      e.ind == I && levelListEquiv us e.lvls && exprListEqGeran (args.take e.ds.length) e.ds).map
      (memberNames.length + ·)

/-- **Gate G3 list check (with hazard-2 decline)**: verify that the input
recursor family's outside motive classes equal `A_L` as an ordered list
(modulo Géran equivalence and `Expr.resetMeta`).
If the input has MORE outside classes than `A_L` yet every input class matches
some entry of `A_L` (Gate G3 hazard 2: two Lean-distinct level spellings that
collapse under Géran equivalence), **decline** (`.notImplemented`) instead of
rejecting! -/
def checkAuxClassesMatch {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (derived : List (AuxClassEntry md)) (got : List (AuxClassEntry md)) : m Unit := do
  if got.length == derived.length &&
      (derived.zip got).all (fun p => AuxClassEntry.equiv p.1 p.2) then
    pure ()
  else if derived.length < got.length &&
      got.all (fun g => derived.any (AuxClassEntry.equiv g)) then
    throw (.notImplemented "nested auxiliary classes: two distinct level spellings \
      collapsed under level equivalence (Gate G3 hazard 2)")
  else
    throw (.invalid "nested auxiliary classes: recursor motive classes do not match \
      Lean's derived auxiliary inductive list (Gate G3)")

end Ix.Kernel
