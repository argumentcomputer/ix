module

public import IxCK.Kernel.Cached.Installed

public section

/-!
# Type annotation relation (`Expr.zeta`, `AnnotOf`) and `Declaration.Declares`

Extracted from `IxCK/Kernel/Verify/Cached/StreamConsts.lean` (definitions only,
without the 400-module proof tree).
-/

namespace Ix.Kernel

/-- **The ζ reduct of a term**: every `let` inlined by substituting its
value into its body (`instantiate1Lift`). -/
@[expose] def Expr.zeta : Expr md → Expr md
  | .app f a => .app (zeta f) (zeta a)
  | .lam ty b m => .lam (zeta ty) (zeta b) m
  | .forallE ty b m => .forallE (zeta ty) (zeta b) m
  | .letE _ v b _ => (zeta b).instantiate1Lift (zeta v) 0
  | .proj s i e => .proj s i (zeta e)
  | .fvar i ty => .fvar i ty
  | e => e

/-- **The annotation relation**: `stored` is an annotation of `declared` — the
same term up to binder data (`Expr.resetMeta`) once the declared side's `let`s
are inlined (`Expr.zeta`). -/
@[expose] def AnnotOf (declared stored : Expr md) : Prop :=
  stored.resetMeta = declared.zeta.resetMeta

namespace Cached

/-- **What a record of the fold's input declares**: definitions, theorems,
non-inert opaques, and installed axioms declare their `ConstantVal` header;
`basisDecl`, `indDecl`, `quotDecl`, `sorryAx`, `Quot.sound`, and the five
compiler-trust declarations declare nothing of their own. -/
@[expose] def Declaration.Declares : Declaration md → ConstantVal md → Prop
  | .defnDecl cv _ _, cv' => cv' = cv
  | .thmDecl cv _, cv' => cv' = cv
  | .opaqueDecl cv _, cv' => cv' = cv ∧ cv.name.isCompilerTrustOpaque = false
  | .axiomDecl cv, cv' =>
    cv' = cv ∧ cv.name ≠ sorryAxName ∧ cv.name ≠ quotSoundName ∧
      cv.name.isCompilerTrustAxiom = false
  | .basisDecl _, _ => False
  | .indDecl _ _, _ => False
  | .quotDecl _ _, _ => False

end Cached

end Ix.Kernel
