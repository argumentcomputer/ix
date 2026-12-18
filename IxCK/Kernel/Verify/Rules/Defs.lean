module

public import IxCK.Kernel.Rules.Rel
import IxCK.Kernel.TypeChecker
public import IxCK.Kernel.CoreIO
import IxCK.Kernel.Verify.Knot
import IxCK.Kernel.Verify.InferLemmas

public section

/-!
# The bridge's statements: run ⇒ derivation

One predicate per fueled entry point of the `.verified` pure knot: an
accepting run at `fuel` yields a derivation in the rules tier
(`IxCK/Kernel/Rules/Rel.lean`).  The relation has no mode index — it
describes the `.verified` checker — so the runs are stated at
`.verified` outright; the recomposition (`Model/Rules/Recompose.lean`)
cases on the mode under `hμ : μ.verifiedChecks = true`.

The five are closed by one mutual fuel induction (`Verify/Rules/Bridge.lean`),
whose step is the four `*_bridge_succ` theorems of the lane files
(`RedBridge`, `DefEqBridge`, `InferBridge`) over the shared certificate
bridges (`Certs`).  The zero cases are the checker's own zero-fuel
throws, proved here.

**Mechanical by construction** (ruling 2): every clause of every step
theorem inverts the run with the `Verify/*` inversion lemma of its
site and lands on one rule of `IxCK/Kernel/Rules/*` whose premises are
exactly the sub-runs the inversion hands back, each sub-run being at
`fuel` and bridged by an induction hypothesis.
-/

namespace Ix.Kernel.Rules

variable {env : Env md}

/-- `whnfCore` at `fuel` is bridged. -/
@[expose] def WhnfCoreBridge (env : Env md) (fuel : Nat) : Prop :=
  ∀ {c : Bool} {d : Nat} {e e' : Expr md},
    whnfCore .verified env fuel d e c = .ok e' → Red env d e e'

/-- `whnf` at `fuel` is bridged. -/
@[expose] def WhnfBridge (env : Env md) (fuel : Nat) : Prop :=
  ∀ {d : Nat} {e e' : Expr md},
    whnf .verified env fuel d e = .ok e' → Red env d e e'

/-- `isDefEqCore` at `fuel` is bridged. -/
@[expose] def DefEqBridge (env : Env md) (fuel : Nat) : Prop :=
  ∀ {d : Nat} {a b : Expr md},
    isDefEqCore .verified env fuel d a b = .ok true → DefEq env d a b

/-- `inferTypeCore` at `fuel` is bridged, at the full grade. -/
@[expose] def InferBridge (env : Env md) (fuel : Nat) : Prop :=
  ∀ {d : Nat} {e t : Expr md},
    inferTypeCore .verified env fuel d e = .ok t → Infer env .full d e t

/-- `inferTypeCoreIO` (the io leaf lane, the `InferClaimIO` subject) at
`fuel` is bridged, at the io grade. -/
@[expose] def InferIOBridge (env : Env md) (fuel : Nat) : Prop :=
  ∀ {d : Nat} {e t : Expr md},
    inferTypeCoreIO .verified env fuel d e = .ok t → Infer env .io d e t

/-- The knot's io SLOT (`inferTypeIO`, what every internal inference
call site runs) is the io lane at `.verified` (`inferTypeIO_on`), so
its bridge is the lane's. -/
theorem inferTypeIO_bridge {fuel : Nat} (hio : InferIOBridge env fuel)
    {d : Nat} {e t : Expr md}
    (h : inferTypeIO .verified env fuel d e = .ok t) : Infer env .io d e t :=
  hio (by rwa [inferTypeIO_on rfl] at h)

/-- `ensureSort` is a reduction to a sort. -/
theorem ensureSort_bridge {fuel : Nat} (hw : WhnfBridge env fuel)
    {d : Nat} {t : Expr md} {u : Level}
    (h : ensureSortCore .verified env fuel d t = .ok u) :
    Red env d t (.sort u) :=
  hw (ensureSortCore_inv h)

/-! ## The zero cases: every entry point throws at fuel `0` -/

theorem whnfCore_bridge_zero : WhnfCoreBridge env 0 := by
  intro c d e e' h
  rw [whnfCore_zero] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

theorem whnf_bridge_zero : WhnfBridge env 0 := by
  intro d e e' h
  rw [whnf_zero] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

theorem defeq_bridge_zero : DefEqBridge env 0 := by
  intro d a b h
  rw [isDefEqCore_zero] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

theorem infer_bridge_zero : InferBridge env 0 := by
  intro d e t h
  rw [inferTypeCore_zero] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

theorem inferIO_bridge_zero : InferIOBridge env 0 := by
  intro d e t h
  rw [inferTypeCoreIO_zero] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The checker's fixed-fuel zero test, read as the semantic premise the
`proofIrrel` and `Infer.proj` rules take (`Rules/Rel.lean`, "Level premises
are semantic"). -/
theorem isEquiv_zero_sound {l : Level} (h : Level.isEquiv l .zero = some true) :
    ∀ φ, Level.eval φ l = 0 := fun φ => by
  have := Level.isEquiv_sound h φ
  simpa [Level.eval] using this

/-- The checker's tower guard, read as the rules tier's `FireSem`. -/
theorem fireOk_sem {entry : ProjEntry md} {us : List Level}
    (h : entry.fireOk us = true) : FireSem entry us := by
  intro hs
  unfold ProjEntry.fireOk at h
  rw [hs] at h
  exact isEquiv_zero_sound (by simpa using h)

/-- The checker's `And` rescue slots, read as the rules tier's
`AndRescueSlotsSem`. -/
theorem andRescueSlots_sem {env : Env md} {ctor : Key md} {nP : Nat} {ust : List Level}
    (h : andRescueSlots env ctor nP ust = true) : AndRescueSlotsSem env ctor nP ust := by
  intro j hj
  obtain ⟨e, he, hc, hn, hf, hfire⟩ := andRescueSlots_inv h j hj
  exact ⟨e, he, hc, hn, hf, fireOk_sem hfire⟩

end Ix.Kernel.Rules
