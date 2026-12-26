import IxCC.Shape.Src.CheckCore

/-!
# Executable core of `synthT` (`IxCC.Shape.Src.SynthTCore`)

Executable shape synthesis reading words as their tower entries (`partsT`, `synthT`, `chkT`,
`rulesOkT`, `recrOkT`, `recrSubOkT`), separated from soundness proofs (`IxCC.Shape.Src.SynthT`)
so production binaries do not import `IxCC.Shape.Src.JudgmentT`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-- A shape's parts (`parts`), and for a word of a width with entries the width's entry. -/
def partsT (words : List (Width × Nat × Nat × Nat)) : Shape → List Shape
  | .inter a b => .inter a b :: (partsT words a ++ partsT words b)
  | .natLt b => [.natLt b, .nat]
  | .word w => .word w :: ((words.lookup w).map fun e => Shape.data e.1).toList
  | σ => [σ]

/-- `wants.reach` over `partsT` (pruning only: soundness does not read it). -/
def reachT (words : List (Width × Nat × Nat × Nat)) : Nat → Shape → Shape → Bool
  | 0, ρ, τ => decide (ρ ∈ partsT words τ)
  | n + 1, ρ, τ => (partsT words τ).any fun τ' =>
    match τ' with
    | .fn _ τ'' => reachT words n ρ τ''
    | _ => false

/-- `wants` over `partsT`. -/
def wantsT (words : List (Width × Nat × Nat × Nat)) : Exp → Shape → Bool
  | .full ρ, .fn _ τ => reachT words 0 ρ τ
  | .after n ρ, .fn _ τ => reachT words (n + 1) ρ τ
  | .full _, _ => false
  | .after _ _, _ => false
  | _, _ => true

/-- Deduplicate and drop shapes already subsumed by another entry via `partsT`
(e.g. `.data d` when `.word w` is present, or `.nat` when `.natLt b` is present),
eliminating exponential branching on `let`-chains of words and ranged naturals. -/
def letShapesT (words : List (Width × Nat × Nat × Nat)) (xs : List Shape) : List Shape :=
  let u := dedupShapes xs
  u.filter fun σ => !(u.any fun τ => τ != σ && (partsT words τ).contains σ)

/-- `appStep` over `partsT`. -/
@[noinline] def appStepT (words : List (Width × Nat × Nat × Nat)) (irrArg readsE lamA : Bool)
    (full : Exp → List Shape) (asN : List Shape) (e : Exp) (fs : List Shape) : List Shape :=
  dedupShapes (((dedupShapes (fs.filter (wantsT words e))).flatMap fun s =>
    appRes irrArg (fun σ => if readsE then chkWith full lamA σ else chkWith (fun _ => asN) false σ)
      s).flatMap (partsT words))

/-- `proj s i` of an array of elements of shape `e`: at field 0, the entry the certificate's array
lists name for `(s, e)`. -/
def projArrRes (arrs : List (CId × Shape × Nat)) (s : CId) (i : Nat) : Shape → List Shape
  | .arr e none => if i = 0 then ((arrListOf arrs s e).map Shape.data).toList else []
  | _ => []

/-- **Shape synthesis with words read as their tower entries**: `synth` over `partsT`. -/
def synthT (insts : List (CId × Levels × Shape)) (datas : List DataDecl) (lets : List Shape)
    (words : List (Width × Nat × Nat × Nat)) (str : Option Nat)
    (arrs : List (CId × Shape × Nat)) (ls : Levels) :
    List Shape → Term → Exp → List Shape
  | Γ, .var i, _ => ((Γ[i]?).toList).flatMap (partsT words)
  | _, .natLit n, e =>
    .nat :: (match e with
      | .full (.natLt b) => if n < b then [.natLt b] else []
      | _ => [])
  | _, .strLit _, _ => .any :: str.toList.map .data
  | _, .sort _, _ => [.irr]
  | _, .pi _ _ _, _ => [.irr]
  | _, .const c us, _ => (instsOf insts c (us.map (evalUniv ls))).flatMap (partsT words)
  | Γ, .app f a _ r, e =>
    let irr := r.irrAt ls
    let re := readsExp a
    let beta := isBetaLam f
    let asN := if irr || (re && !beta) then [] else synthT insts datas lets words str arrs ls Γ a .none
    appStepT words irr re (isLam a)
      (fun e => synthT insts datas lets words str arrs ls Γ a e) asN e
      (if beta then
        (if irr then [Shape.irr] else asN).flatMap fun σ =>
          synthT insts datas lets words str arrs ls Γ f (.dom σ e)
      else synthT insts datas lets words str arrs ls Γ f (fnExp e))
  | Γ, .lam b _ body, e =>
    match e with
    | .full (.fn σ τ) =>
      if b.propWhen.allowsBeta ls then
        if chkWith (fun e => synthT insts datas lets words str arrs ls (σ :: Γ) body e) (isLam body)
            τ then
          [.fn σ τ]
        else []
      else []
    | .dom σ rest =>
      if b.propWhen.allowsBeta ls then
        (synthT insts datas lets words str arrs ls (σ :: Γ) body rest).map fun τ => .fn σ τ
      else []
    | _ => []
  | Γ, .letE _ _ r _ v body, e =>
    if r.irrAt ls then synthT insts datas lets words str arrs ls (.irr :: Γ) body e
    else
      let direct := (letShapesT words (synthT insts datas lets words str arrs ls Γ v .none)).flatMap
        fun σ => synthT insts datas lets words str arrs ls (σ :: Γ) body e
      let fromLets := if isLam v then
          if hasLetLam v then
            lets.flatMap fun σ =>
              let bs := synthT insts datas lets words str arrs ls (σ :: Γ) body e
              if bs.isEmpty then []
              else if chkWith (fun e => synthT insts datas lets words str arrs ls Γ v e) true σ then bs
              else []
          else
            (letShapesT words (lets.filter fun σ =>
              chkWith (fun e => synthT insts datas lets words str arrs ls Γ v e) true σ)).flatMap
              fun σ => synthT insts datas lets words str arrs ls (σ :: Γ) body e
        else []
      dedupShapes (direct ++ fromLets)
  | Γ, .proj s i e', _ =>
    dedupShapes (((synthT insts datas lets words str arrs ls Γ e' .none).flatMap fun σ =>
      projRes datas s i σ ++ projArrRes arrs s i σ).flatMap (partsT words))

/-- The check of a term against a shape with `synthT`. -/
def chkT (cert : Cert) (ls : Levels) (Γ : List Shape) (t : Term) (σ : Shape) : Bool :=
  chkWith (fun e => synthT cert.insts cert.datas cert.lets cert.words cert.str cert.arrLists ls Γ t e)
    (isLam t) σ

/-! ## The checks that read a body, over `synthT` -/

/-- `rulesOk` over `synthT`. -/
def rulesOkT (cert : Cert) (ls : Levels) (rules : List Rule) (pre : List Shape) (τ : Shape) :
    Nat → List (List Shape) → Bool
  | _, [] => true
  | j, fl :: rest =>
    (match rules[j]? with
      | some rule =>
        match peelLams (pre.length + fl.length) rule.rhs with
        | some body =>
          decide (τ ∈ synthT cert.insts cert.datas cert.lets cert.words cert.str cert.arrLists ls
            (fl.reverse ++ pre.reverse) body (.full τ))
        | none => false
      | none => false) && rulesOkT cert ls rules pre τ (j + 1) rest

/-- `recrOkAt` over `synthT`. -/
def recrOkAtT (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) (ps ms : List Shape) (maj τ : Shape) : Bool :=
  match fldsOf p cert ind maj with
  | some (np', flds) =>
    decide (np' = np) && decide (nmot = 1) && decide (ni = 0) && decide (ps.length = np) &&
      decide (ms.length = nmin) && decide (σ = arrows ((ps ++ .irr :: ms) ++ [maj]) τ) &&
      rulesOkT cert ls rules (ps ++ .irr :: ms) τ 0 flds
  | none => false

/-- `recrOk` over `synthT`. -/
def recrOkT (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) : Bool :=
  recrOkAtT p cert ls σ ind np nmot nmin ni rules (argsUpTo np σ)
    (argsUpTo nmin (resAfter (np + 1) σ)) (argAt (np + 1 + nmin) σ) (resAfter (np + 2 + nmin) σ)

/-- `recrSubOkAt` over `synthT`. -/
def recrSubOkAtT (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) (pre idx : List Shape) (maj τ : Shape) : Bool :=
  decide (pre.length = np + nmot + nmin) && decide (idx.length = ni) &&
    decide (σ = arrows (pre ++ (idx ++ [maj])) τ) &&
    match rules[0]? with
    | some rule =>
      match peelLams (pre.length + srcs.length) rule.rhs with
      | some body => chkT cert ls ((srcs.map (srcShape idx)).reverse ++ pre.reverse) body τ
      | none => false
    | none => false

/-- `recrSubOk` over `synthT`. -/
def recrSubOkT (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) : Bool :=
  recrSubOkAtT cert ls σ np nmot nmin ni rules srcs (argsUpTo (np + nmot + nmin) σ)
    (argsUpTo ni (resAfter (np + nmot + nmin) σ)) (argAt (np + nmot + nmin + ni) σ)
    (resAfter (np + nmot + nmin + ni + 1) σ)

end IxCC.SrcShape
