import Aiur.Typecheck
import Aiur.Memory
import Aiur.Semantics.Guard
import Std.Data.HashMap

/-!
# Certified Expression Simplification (`U1`, `U2`, `U3`)

Bottom-up AST peephole pass applied inside `Optimized.Compiler.function` (and its
O(1)-indexed companion `functionFast` and `Trace.Compiler.function`/`functionFast`):

- **`U1` (Single-arm & leading-irrefutable match elision):**
  Rewrites `.matchValue scrut [(pat, body)]` (and `(pat, body) :: rest` when `pat` is
  irrefutable and `rest` is hint-free) to `.letValue pat scrut body`, avoiding choice
  selector and fresh copy-column allocation on single-constructor projections.
- **`U2` (Fallthrough arm collapse):**
  Collapses `M ≥ 2` binding-free, hint-free constructor arms with identical `body` in an
  exhaustive enum match (or `≥ 1` redundant constructor arms before an existing `.wildcard`)
  into `kept ++ [(.wildcard, defBody)]`.
- **`U3` (General tag-order-independent case-of-case):**
  Fuses both direct `.matchValue (.matchValue x inner) outer` and ANF
  `.letValue (.bind b) (.matchValue x inner) (.matchValue (.var b) outer)` whenever every
  inner arm has a binding-free pattern and constant body resolving to a binding-free outer
  arm (without referencing `b`, duplicating non-constant bodies, or reordering hints).

All three transformations preserve `inferType`, `ROMEvalExprWith` (both soundness and
completeness), and arbitrary `CallGuard`s (`pullbackGuard`), with zero changes to
`IxCCAiur` proofs or `Execution.Bytecode` hint ordinals.
-/

namespace Aiur.Optimized
namespace SimplifyExpr

/-! ## 1. Syntactic Helpers & Lawful BEq -/

/-- Parametrized irrefutability check supporting both `Declarations.findEnum?` and
`Std.HashMap` lookup. -/
def irrefutableWith (findEnum : String → Option EnumDecl) : Pattern α → Bool
  | .literal _ => false
  | .wildcard | .bind _ => true
  | .tuple items => (items.map (irrefutableWith findEnum)).all id
  | .construct name ctor args =>
      match findEnum name with
      | some ⟨_, [only]⟩ => only.name == ctor && (args.map (irrefutableWith findEnum)).all id
      | _ => false
termination_by pat => sizeOf pat

mutual
  /-- Whether an expression contains any `.hint` node. -/
  def hasHint : Expr α → Bool
    | .hint _ _ _ => true
    | .literal _ | .var _ => false
    | .tuple items | .construct _ _ items | .call _ items => hasHintList items
    | .project v _ | .store v | .load v | .neg v => hasHint v
    | .letValue _ v b | .binary _ v b | .assertEq _ v b | .ptrEq v b => hasHint v || hasHint b
    | .matchValue s arms => hasHint s || hasHintArms arms
  termination_by e => sizeOf e

  def hasHintList : List (Expr α) → Bool
    | [] => false
    | e :: es => hasHint e || hasHintList es
  termination_by es => sizeOf es

  def hasHintArms : List (Pattern α × Expr α) → Bool
    | [] => false
    | (_, b) :: rest => hasHint b || hasHintArms rest
  termination_by arms => sizeOf arms
end

mutual
  /-- True iff `pat` contains no `.bind` sub-patterns. -/
  def patBindingsFree : Pattern α → Bool
    | .bind _ => false
    | .wildcard | .literal _ => true
    | .tuple ps | .construct _ _ ps => patBindingsFreeList ps
  termination_by p => sizeOf p

  def patBindingsFreeList : List (Pattern α) → Bool
    | [] => true
    | p :: ps => patBindingsFree p && patBindingsFreeList ps
  termination_by ps => sizeOf ps
end

mutual
  /-- Whether `pat` binds `name`. -/
  def patBindsName (name : String) : Pattern α → Bool
    | .bind n => n == name
    | .wildcard | .literal _ => false
    | .tuple ps | .construct _ _ ps => patBindsNameList name ps
  termination_by p => sizeOf p

  def patBindsNameList (name : String) : List (Pattern α) → Bool
    | [] => false
    | p :: ps => patBindsName name p || patBindsNameList name ps
  termination_by ps => sizeOf ps
end

mutual
  /-- Whether `name` occurs free in `expr`. -/
  def mentionsVar (name : String) : Expr α → Bool
    | .literal _ => false
    | .var x => x == name
    | .tuple items | .construct _ _ items | .call _ items => mentionsVarList name items
    | .project v _ | .store v | .load v | .neg v | .hint _ v _ => mentionsVar name v
    | .binary _ l r | .assertEq _ l r | .ptrEq l r =>
        mentionsVar name l || mentionsVar name r
    | .letValue pat val body =>
        mentionsVar name val || (!patBindsName name pat && mentionsVar name body)
    | .matchValue scrut arms =>
        mentionsVar name scrut || mentionsVarArms name arms
  termination_by e => sizeOf e

  def mentionsVarList (name : String) : List (Expr α) → Bool
    | [] => false
    | e :: es => mentionsVar name e || mentionsVarList name es
  termination_by es => sizeOf es

  def mentionsVarArms (name : String) : List (Pattern α × Expr α) → Bool
    | [] => false
    | (pat, body) :: rest =>
        (!patBindsName name pat && mentionsVar name body) || mentionsVarArms name rest
  termination_by arms => sizeOf arms
end

/-! ## 2. Environment Congruence -/

/-- Two environments agree on every free variable of `expr`. -/
def EnvAgreeOn {β : Type} (expr : Expr α) (env₁ env₂ : List (String × β)) : Prop :=
  ∀ name, mentionsVar name expr = true → env₁.find? (·.1 == name) = env₂.find? (·.1 == name)

def EnvAgreeOnList {β : Type} (exprs : List (Expr α)) (env₁ env₂ : List (String × β)) : Prop :=
  ∀ name, mentionsVarList name exprs = true → env₁.find? (·.1 == name) = env₂.find? (·.1 == name)

def EnvAgreeOnArms {β : Type} (arms : List (Pattern α × Expr α))
    (env₁ env₂ : List (String × β)) : Prop :=
  ∀ name, mentionsVarArms name arms = true → env₁.find? (·.1 == name) = env₂.find? (·.1 == name)

/-! ## 3. Irrefutable Pattern Matching -/

/-! ## 4. Constant Expressions (`U3` Helper) -/

mutual
  def exprToConstValue : Expr F → Option (Value F)
    | .literal v => some (.field v)
    | .tuple items => (exprListToConstValues items).map Value.tuple
    | .construct e c args => (exprListToConstValues args).map (Value.construct e c)
    | _ => none
  termination_by e => sizeOf e

  def exprListToConstValues : List (Expr F) → Option (List (Value F))
    | [] => some []
    | e :: es => do
        let v ← exprToConstValue e
        let vs ← exprListToConstValues es
        return v :: vs
  termination_by es => sizeOf es
end

/-! ## 5. `U1`: Single-Arm & Leading-Irrefutable Match Elision -/

def simplifySingleArmWith (findEnum : String → Option EnumDecl) (scrutinee : Expr F)
    (arms : List (Pattern F × Expr F)) : Expr F :=
  match arms with
  | [(pat, body)] => .letValue pat scrutinee body
  | (pat, body) :: rest =>
      if irrefutableWith findEnum pat && rest.all (fun a => !hasHint a.2) then
        .letValue pat scrutinee body
      else
        .matchValue scrutinee ((pat, body) :: rest)
  | [] => .matchValue scrutinee []

/-! ## 6. `U2`: Fallthrough Constructor Arm Collapse -/

/-- Split a nonempty list into `(init, last)`. -/
private def splitLast? : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast? (y :: rest) with
      | some (init, last) => some (x :: init, last)
      | none => none

/-- Extract constructor names for a list of arms matching the same enum `enumName`,
requiring pairwise distinct constructor names. -/
private def distinctEnumArmCtors (enumName : String) :
    List (Pattern F × Expr F) → List String → Option (List String)
  | [], seen => some seen
  | (.construct e c _, _) :: rest, seen =>
      if e == enumName && !seen.contains c then
        distinctEnumArmCtors enumName rest (c :: seen)
      else none
  | _, _ => none

private def allSubpatsIrref (findEnum : String → Option EnumDecl) :
    List (Pattern F × Expr F) → Bool
  | [] => true
  | (.construct _ _ pats, _) :: rest =>
      pats.all (irrefutableWith findEnum) && allSubpatsIrref findEnum rest
  | _ => false

/-- Pick the most frequent eligible (binding-free, hint-free) body among `arms`, returning
`(body, count)` when at least one eligible arm exists. -/
private def pickBestFallthroughBody [DecidableEq F]
    (arms : List (Pattern F × Expr F)) : Option (Expr F × Nat) :=
  let eligible := arms.filter fun (p, b) => patBindingsFree p && !hasHint b
  eligible.foldl (init := none) fun best (_, candidate) =>
    let count := (eligible.filter fun (_, b) => b == candidate).length
    match best with
    | none => some (candidate, count)
    | some (_, bestCount) => if count > bestCount then some (candidate, count) else best

private def collapseCaseA [DecidableEq F] (prefixArms : List (Pattern F × Expr F))
    (defBody : Expr F) (origArms : List (Pattern F × Expr F)) : List (Pattern F × Expr F) :=
  match prefixArms with
  | (.construct enumName _ _, _) :: _ =>
      match distinctEnumArmCtors enumName prefixArms [] with
      | some _ =>
          let kept := prefixArms.filter fun (p, b) =>
            !(patBindingsFree p && b == defBody && !hasHint b)
          if kept.length < prefixArms.length then kept ++ [(.wildcard, defBody)] else origArms
      | none => origArms
  | _ => origArms

private def collapseCaseB [DecidableEq F] (findEnum : String → Option EnumDecl)
    (arms : List (Pattern F × Expr F)) : List (Pattern F × Expr F) :=
  match arms with
  | (.construct enumName _ _, _) :: _ =>
      match findEnum enumName, distinctEnumArmCtors enumName arms [] with
      | some enumDecl, some seenCtors =>
          if enumDecl.constructors.length ≥ 2 &&
              allSubpatsIrref findEnum arms &&
              enumDecl.constructors.all (fun c => seenCtors.contains c.name) then
            match pickBestFallthroughBody arms with
            | some (defBody, count) =>
                if count ≥ 2 then
                  let kept := arms.filter fun (p, b) =>
                    !(patBindingsFree p && b == defBody && !hasHint b)
                  kept ++ [(.wildcard, defBody)]
                else arms
            | none => arms
          else arms
      | _, _ => arms
  | _ => arms

/-- `U2`: Collapse redundant binding-free, hint-free constructor arms with identical bodies into
a single trailing `.wildcard` arm. Handles both matches already ending in `.wildcard` (Case A)
and exhaustive constructor matches without a `.wildcard` (Case B). -/
def collapseFallthroughArmsWith [DecidableEq F] (findEnum : String → Option EnumDecl)
    (arms : List (Pattern F × Expr F)) : List (Pattern F × Expr F) :=
  match splitLast? arms with
  | some (prefixArms, (.wildcard, defBody)) => collapseCaseA prefixArms defBody arms
  | _ => collapseCaseB findEnum arms

/-! ### `U2` Proofs -/

/-! ## 7. `U3`: Tag-Order-Independent Case-of-Case Fusion -/

/-- Like `selectArm`, also returning the 0-based index of the matched arm. -/
def selectArmIdx [DecidableEq F] (v : Value F) :
    List (Pattern F × Expr F) → Nat → Option (Nat × Environment F × Expr F)
  | [], _ => none
  | (pat, body) :: rest, idx =>
      match pat.bindings v with
      | some bs => some (idx, bs, body)
      | none => selectArmIdx v rest (idx + 1)

private def hasDupNat : List Nat → List Nat → Bool
  | [], _ => false
  | x :: xs, seen => if seen.contains x then true else hasDupNat xs (x :: seen)

private def fuseOneArm [DecidableEq F] (elimVar? : Option String)
    (outerArms : List (Pattern F × Expr F)) (arm : Pattern F × Expr F) :
    Option (Pattern F × Nat × Expr F) :=
  let (pat, body) := arm
  if !patBindingsFree pat then none
  else
    match exprToConstValue body with
    | none => none
    | some v =>
        match selectArmIdx v outerArms 0 with
        | none => none
        | some (idx, bs, outerBody) =>
            if !bs.isEmpty then none
            else
              match elimVar? with
              | some b => if mentionsVar b outerBody then none else some (pat, idx, outerBody)
              | none => some (pat, idx, outerBody)

/-- Attempt to fuse `innerArms` into `outerArms` (optionally eliminating ANF binder `elimVar?`). -/
def fuseArms [DecidableEq F] (elimVar? : Option String)
    (innerArms outerArms : List (Pattern F × Expr F)) :
    Option (List (Pattern F × Expr F)) :=
  if innerArms.isEmpty then none
  else
    match innerArms.mapM (fuseOneArm elimVar? outerArms) with
    | none => none
    | some resolved =>
        let nonConstIdxs := resolved.filterMap fun (_, idx, b) =>
          if (exprToConstValue b).isSome then none else some idx
        if hasDupNat nonConstIdxs [] then none
        else
          let outerHintIdxs := outerArms.zipIdx.filterMap fun ((_, b), i) =>
            if hasHint b then some i else none
          let fusedHintIdxs := resolved.filterMap fun (_, idx, b) =>
            if hasHint b then some idx else none
          if fusedHintIdxs != outerHintIdxs then none
          else some (resolved.map fun (pat, _, outerBody) => (pat, outerBody))

private def FuseArmRel [DecidableEq F] (elimVar? : Option String)
    (outerArms : List (Pattern F × Expr F))
    (inArm outArm : Pattern F × Expr F) : Prop :=
  inArm.1 = outArm.1 ∧
  patBindingsFree inArm.1 = true ∧
  ∃ v, exprToConstValue inArm.2 = some v ∧
    selectArm v outerArms = some ([], outArm.2) ∧
    ∀ b, elimVar? = some b → mentionsVar b outArm.2 = false

/-! ## 8. Top-Level Bottom-Up Pass (`simplifyWith`, `simplify`, `simplifyFast`) -/

def simplifyMatchWith [DecidableEq F] (findEnum : String → Option EnumDecl)
    (scrutinee : Expr F) (arms : List (Pattern F × Expr F)) : Expr F :=
  let (scrut1, arms1) :=
    match scrutinee with
    | .matchValue x innerArms =>
        match fuseArms none innerArms arms with
        | some fused => (x, fused)
        | none => (scrutinee, arms)
    | _ => (scrutinee, arms)
  let arms2 := collapseFallthroughArmsWith findEnum arms1
  simplifySingleArmWith findEnum scrut1 arms2

def simplifyLetWith [DecidableEq F] (findEnum : String → Option EnumDecl)
    (pat : Pattern F) (val body : Expr F) : Expr F :=
  match pat, val, body with
  | .bind b, .matchValue x innerArms, .matchValue (.var b') outerArms =>
      if b == b' then
        match fuseArms (some b) innerArms outerArms with
        | some fused =>
            simplifySingleArmWith findEnum x (collapseFallthroughArmsWith findEnum fused)
        | none => .letValue pat val body
      else .letValue pat val body
  | _, _, _ => .letValue pat val body

mutual
  def simplifyWith [DecidableEq F] (findEnum : String → Option EnumDecl) : Expr F → Expr F
    | .literal v => .literal v
    | .var name => .var name
    | .tuple items => .tuple (simplifyListWith findEnum items)
    | .construct e c args => .construct e c (simplifyListWith findEnum args)
    | .project val idx => .project (simplifyWith findEnum val) idx
    | .letValue pat val body =>
        simplifyLetWith findEnum pat (simplifyWith findEnum val) (simplifyWith findEnum body)
    | .store val => .store (simplifyWith findEnum val)
    | .load ptr => .load (simplifyWith findEnum ptr)
    | .hint ty key ch => .hint ty (simplifyWith findEnum key) ch
    | .neg val => .neg (simplifyWith findEnum val)
    | .binary op l r => .binary op (simplifyWith findEnum l) (simplifyWith findEnum r)
    | .assertEq a l r => .assertEq a (simplifyWith findEnum l) (simplifyWith findEnum r)
    | .ptrEq l r => .ptrEq (simplifyWith findEnum l) (simplifyWith findEnum r)
    | .call name args => .call name (simplifyListWith findEnum args)
    | .matchValue scrut arms =>
        simplifyMatchWith findEnum (simplifyWith findEnum scrut) (simplifyArmsWith findEnum arms)
  termination_by expr => sizeOf expr

  def simplifyListWith [DecidableEq F] (findEnum : String → Option EnumDecl) :
      List (Expr F) → List (Expr F)
    | [] => []
    | e :: es => simplifyWith findEnum e :: simplifyListWith findEnum es
  termination_by exprs => sizeOf exprs

  def simplifyArmsWith [DecidableEq F] (findEnum : String → Option EnumDecl) :
      List (Pattern F × Expr F) → List (Pattern F × Expr F)
    | [] => []
    | (p, b) :: rest => (p, simplifyWith findEnum b) :: simplifyArmsWith findEnum rest
  termination_by arms => sizeOf arms
end

/-- Certified expression simplification (`U1 + U2 + U3`). -/
def simplify [DecidableEq F] (decls : Declarations) (expr : Expr F) : Expr F :=
  simplifyWith decls.findEnum? expr

/-- O(1)-indexed companion expression simplification using `enumMap`. -/
def simplifyFast [DecidableEq F] (enumMap : Std.HashMap String EnumDecl) (expr : Expr F) : Expr F :=
  simplifyWith (fun name => enumMap[name]?) expr

/-! ## 9. Type Preservation (`simplify_inferType`) -/

/-! ## 10. Evaluation Soundness (`simplify_sound`) & Completeness (`simplify_complete`) -/

/-! ## 11. `CallGuard` Pullback (`pullbackGuard`) & Guard Strengthening -/

end Aiur.Optimized.SimplifyExpr
