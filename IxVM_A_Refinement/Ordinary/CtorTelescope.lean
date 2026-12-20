import IxVM_A_Refinement.Ordinary.ConstructorTraversal
import IxCK.Kernel.Inductives.Gate.Nested

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey)
open IxVM.Refinement.Decl (RawTmExact)
open Ix.Kernel
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000

/-- A constructor telescope ends in a constant or application. A bare
bound variable would not suffice, since substituting a parameter could
then expose another outer binder. -/
inductive CtorSpine : Nat → KExpr → Prop
  | const {k us} : CtorSpine 0 (.const k us)
  | app {f x} : CtorSpine 0 (.app f x)
  | pi {n dom body bi} (rest : CtorSpine n body) : CtorSpine (n + 1) (.forallE dom body bi)

private theorem ends_app (f : KExpr) (args : List KExpr) (base : CtorSpine 0 f) :
    CtorSpine 0 (Expr.mkAppN f args) := by
  induction args generalizing f with
  | nil => exact base
  | cons _ _ ih => exact ih _ .app

theorem CtorSpine.of_strip {n : Nat} {e body : KExpr} {bs : List (KExpr × BinderMeta)}
    (strip : e.stripPis n = some (bs, body)) (fixed : CtorSpine 0 body) : CtorSpine n e := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at strip
    rw [strip.2]
    exact fixed
  | succ n ih =>
    cases e <;> simp only [Expr.stripPis] at strip <;> try cases strip
    obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.map_eq_some_iff.mp strip
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    exact .pi (ih tail)

theorem CtorSpine.erase {n : Nat} {e : KExpr} (spine : CtorSpine n e) : CtorSpine n e.eraseMeta := by
  induction spine with
  | const => exact .const
  | app => exact .app
  | pi _ ih => exact .pi ih

theorem CtorSpine.restore {n : Nat} {e : KExpr} (spine : CtorSpine n e.eraseMeta) : CtorSpine n e := by
  induction e generalizing n with
  | const _ _ => cases spine; exact .const
  | app _ _ => cases spine; exact .app
  | forallE _ _ _ _ ih => cases spine with | pi rest => exact .pi (ih rest)
  | _ => cases spine

theorem CtorSpine.count {n : Nat} {e : KExpr} (spine : CtorSpine n e) : piCount e = n := by
  induction spine with
  | const | app => rfl
  | pi _ ih => rw [piCount, ih]

theorem CtorSpine.rev {n : Nat} {e : KExpr} (spine : CtorSpine n e)
    (vs : List KExpr) (count d : Nat) : CtorSpine n (instRev vs count d e) := by
  induction spine generalizing d with
  | const => exact .const
  | app => exact .app
  | pi _ ih => exact .pi (ih (d + 1))

theorem CtorSpine.levels {n : Nat} {e : KExpr} (spine : CtorSpine n e)
    (us : List Level) : CtorSpine n (leanInstExpr us e) := by
  induction spine with
  | const => exact .const
  | app => exact .app
  | pi _ ih => exact .pi ih

theorem CtorSpine.strip {p n : Nat} {e : KExpr} (spine : CtorSpine (p + n) e) :
    ∃ body, stripPiN p e = some body ∧ CtorSpine n body := by
  induction p generalizing e with
  | zero =>
    rw [Nat.zero_add] at spine
    exact ⟨e, rfl, spine⟩
  | succ p ih =>
    rw [Nat.succ_add] at spine
    cases spine with
    | pi rest =>
      obtain ⟨tail, eq, tel⟩ := ih rest
      exact ⟨tail, eq, tel⟩

theorem CtorSpine.container {p n : Nat} {e : KExpr} (spine : CtorSpine (p + n) e)
    (nl : Nat) (us : List Level) (ds : List KExpr) :
    ∃ body, instContainer nl us p ds e = some body ∧ piCount body = n := by
  obtain ⟨body, same, tail⟩ := (spine.levels us).strip
  unfold instContainer
  rw [same]
  exact ⟨_, rfl, (tail.rev ds p 0).count⟩

theorem returned_spine {κ : _root_.Address → KKey} {k : Nat} {γ : Nat → KExpr}
    {raw ty : KExpr} {np nf : Nat} {p idx nl b i r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (small : np + nf < 18446744069414584321)
    (represented : RawTmExact κ 0 γ h k raw ty p)
    (check : ObsFn Obs.W "KernelCheck::check_ctor_return_type"
      [p, .field (np : F), idx, .field (nf : F), nl, b, i] h r h' cs) :
    CtorSpine (np + nf) raw := by
  match Obs.«KernelCheck::check_ctor_return_type».obs check with
  | .run (op37 := add) (ev14 := peel) (ev54 := view) (ld90 := head) .. =>
    rw [Decl.evalBinOp_add_nat np nf add] at peel
    obtain ⟨rfl, _, _, _, _, strip, -, -, -, body⟩ :=
      Decl.peel_n_foralls_raw_bounded_spec (np + nf) small represented peel
    obtain ⟨_, _, _, _, _, _, tup, hd, -, -, rfl, rfl⟩ :=
      Decl.collect_spine_raw_spec body view
    injection tup with xs
    injection xs with same _
    subst same
    obtain ⟨_, _, rfl, rfl, -⟩ := hd.const_of_load head
    exact CtorSpine.of_strip strip (ends_app _ _ .const)

end IxVM_A.Ordinary
