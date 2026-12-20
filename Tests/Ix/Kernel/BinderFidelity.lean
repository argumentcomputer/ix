import IxCK.Kernel.Verify.BinderFidelity

/-! # Verified binder data and projection keys

The datum in a polymorphic identity changes its reading when the universe
parameter changes. The leaf check computes it, and the outer lambda checks
that it agrees with the leaf. -/

open Ix.Kernel

namespace Tests.Ix.Kernel.BinderFidelity

private def datum : BinderMeta := { pw := Level.zeronessOf (.param 0) }
private def piTerm (m : BinderMeta) : Expr .anon := .forallE (.sort (.param 0)) (.bvar 0) m
private def identityTerm (m n : BinderMeta) : Expr .anon :=
  .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0) n) m

private def checksAs {md : Mode} (env : Env md) (e t : Expr md) : Bool :=
  match inferTypeCore .verified env 12 0 e with
  | .ok actual => actual == t
  | .error _ => false

private def declines {md : Mode} (env : Env md) (e : Expr md) (expected : String) : Bool :=
  match inferTypeCore .verified env 12 0 e with
  | .error (.notImplemented msg) => msg.render toString == expected
  | _ => false

#guard checksAs .empty (piTerm datum) (.sort (.imax (.succ (.param 0)) (.param 0)))
#guard declines .empty (piTerm .leanNever) "sort-annotation mismatch (forall-cod)"
#guard checksAs .empty (identityTerm datum datum)
  (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1) datum) datum)
#guard declines .empty (identityTerm .leanNever datum) "sort-annotation mismatch (lam-cod-chain)"
#guard declines .empty (identityTerm .leanNever .leanNever) "sort-annotation mismatch (lam-cod-leaf)"

example : regime (fun _ => 0) datum.pw = 0 ∧ regime (fun _ => 1) datum.pw = 1 := by
  have hr : ReadsSort datum.pw (.param 0) := readsSort_iff.mpr rfl
  rw [hr.regime_eq, hr.regime_eq]
  exact ⟨rfl, rfl⟩

private def key (s : String) : Key .source := .id (.str .anonymous s)

private def box (name : String) : List (ConstantInfo .source) :=
  let k := key name
  let ctor := key (name ++ ".mk")
  let u := Level.succ .zero
  [.indInfo ⟨k, [], .sort u⟩ {},
   .ctorInfo ⟨ctor, [], .forallE (.sort .zero) (.const k []) .leanNever⟩ 0 1,
   .projInfo { structName := k, levelParams := [], numParams := 0, ctor, numFields := 1,
               structSort := u, bodies := #[.sort .zero], guards := [u], off := 0 }]

/-- Both tables contain the same field type at slot zero. Only the key of
the subject type distinguishes the valid projection from the other one. -/
private def boxes : Env .source := ⟨box "Box" ++ box "Other"⟩
private def boxType : Expr .source := .const (key "Box") []
private def project (s : String) (i : Nat) : Expr .source :=
  .lam boxType (.proj (key s) i (.bvar 0)) .leanNever

#guard (boxes.findProj? (key "Other") 0).isSome
#guard checksAs boxes (project "Box" 0) (.forallE boxType (.sort .zero) .leanNever)
#guard declines boxes (project "Other" 0) "projection without a native entry"
#guard declines boxes (project "Box" 1) "projection without a native entry"

/-- Raw projections are validated before full inference. The annotation pass
must keep the structure key and refuse an incorrect key or field index. -/
private def projectionAnnotation (s : String) (i : Nat) : String :=
  match annotateCore .verified boxes 12 0 (project s i) with
  | .ok t => if t == project s i then "preserved" else "changed"
  | .error (.invalid msg) => msg.render toString
  | .error _ => "unexpected error"

#guard projectionAnnotation "Box" 0 == "preserved"
#guard projectionAnnotation "Other" 0 == "invalid projection: the node names another structure"
#guard projectionAnnotation "Box" 1 == "projection index out of range"

example {s : String} {i : Nat} {result : Expr .source}
    (success : inferTypeCore .verified boxes 12 0 (project s i) = .ok result) :
    ∃ t te us, inferTypeCore .verified boxes 10 1 (.fvar 0 boxType) = .ok t ∧
      whnf .verified boxes 10 1 t = .ok te ∧ te.getAppFn = .const (key s) us ∧
      (boxes.findProj? (key s) i).isSome := by
  have path : InferencePath 12 0 (project s i) 11 1 (.proj (key s) i (.fvar 0 boxType)) :=
    InferencePath.lamBody (a := boxType) (b := .proj (key s) i (.bvar 0))
      (m := .leanNever) .rootCall
  obtain ⟨_, _, _, _, hi, hw, hk, slot, _⟩ := (inferTypeCore_binderFidelity success).proj path
  exact ⟨_, _, _, hi, hw, hk, by rw [slot]; rfl⟩

end Tests.Ix.Kernel.BinderFidelity
