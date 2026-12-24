module

public import IxCK.Kernel.Semantics.Inductives.DeclUniformRunJ
import IxCK.Kernel.Semantics.DeclWeaken
import IxCK.Kernel.Verify.EnvWF

@[expose] public section

/-!
# Uniform block weakening: the abstract extension relation (`WeakenU/Core`)

The uniform inductive record `DeclUniformRunJ J W env block nP env₂` is transported
from a leaf environment `E` to an extension `XE` along an abstract relation `R`:

* `EnvRelU R`: every stored non-theorem, non-projection-table constant of `E` is
  stored verbatim in `XE`, stored keys stay stored, and consing a common constant
  (with a fresh projection table for a new inductive) preserves `R`;
* `JudgeRelU R J W`: the six relational judgements transport along `R`;
* `NoProjFnNames env`: no constant in `env` carries a projection-function key
  `projFnName T j`.

Instances: `EnvExt` (plain weakening, `envRelU_envExt`) here, and the coherent
partition extension `EnvExtCoherent` in `Model/PartitionCoherence.lean`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level ConstantInfo ConstantVal IndCaps EnvExt projTableName
  projFnName nestCtorEntry)

/-- An environment-extension relation along which uniform block records transport. -/
structure EnvRelU (R : Env md → Env md → Prop) : Prop where
  /-- Every stored non-theorem, non-definition, non-projection-table constant is stored verbatim. -/
  find : ∀ {E XE : Env md} {k : Key md} {c : ConstantInfo md}, R E XE →
    E.find? k = some c → (∀ cv v, c ≠ .thmInfo cv v) → (∀ t, c ≠ .projInfo t) →
    (∀ cv v h, c ≠ .defnInfo cv v h) →
    XE.find? k = some c
  /-- Stored keys stay stored. -/
  isSome : ∀ {E XE : Env md} {k : Key md}, R E XE →
    (E.find? k).isSome = true → (XE.find? k).isSome = true
  /-- Consing a common constant preserves the relation when a new inductive's
  projection table is fresh in the extension. -/
  cons : ∀ {E XE : Env md} {c : ConstantInfo md}, R E XE →
    (∀ cv caps, c = .indInfo cv caps → XE.find? (projTableName cv.name) = none) →
    R ⟨c :: E.consts⟩ ⟨c :: XE.consts⟩

/-- The six relational judgements of a uniform block transport along `R`. -/
structure JudgeRelU (R : Env md → Env md → Prop) (J : Judgements md)
    (W : Env md → Nat → Expr md → Expr md → Prop) : Prop where
  annot : ∀ {E XE : Env md} {d : Nat} {e e' : Expr md}, R E XE → J.annot E d e e' → J.annot XE d e e'
  infer : ∀ {E XE : Env md} {d : Nat} {e t : Expr md}, R E XE → J.infer E d e t → J.infer XE d e t
  defeq : ∀ {E XE : Env md} {d : Nat} {a b : Expr md}, R E XE → J.defeq E d a b → J.defeq XE d a b
  sort : ∀ {E XE : Env md} {d : Nat} {t : Expr md} {u : Level}, R E XE →
    J.sort E d t u → J.sort XE d t u
  whnf : ∀ {E XE : Env md} {d : Nat} {e w : Expr md}, R E XE → W E d e w → W XE d e w

/-- No constant stored in `env` carries a projection-function name `projFnName T j`. -/
def NoProjFnNames (env : Env md) : Prop :=
  ∀ (T : Key md) (j : Nat), env.find? (projFnName T j) = none

theorem NoProjFnNames.empty : NoProjFnNames (md := md) Env.empty :=
  fun _ _ => rfl

namespace EnvRelU

variable {R : Env md → Env md → Prop}

theorem find?_eq_none_of (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {k : Key md}
    (h : XE.find? k = none) : E.find? k = none := by
  cases hE : E.find? k with
  | none => rfl
  | some c =>
    have := hR.isSome hx (by rw [hE]; rfl)
    rw [h] at this
    exact nomatch this

theorem find_indInfo (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {k : Key md}
    {cv : ConstantVal md} {caps : IndCaps md} (h : E.find? k = some (.indInfo cv caps)) :
    XE.find? k = some (.indInfo cv caps) :=
  hR.find hx h (fun _ _ hh => nomatch hh) (fun _ hh => nomatch hh) (fun _ _ _ hh => nomatch hh)

theorem find_ctorInfo (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {k : Key md}
    {cv : ConstantVal md} {nP nF : Nat} (h : E.find? k = some (.ctorInfo cv nP nF)) :
    XE.find? k = some (.ctorInfo cv nP nF) :=
  hR.find hx h (fun _ _ hh => nomatch hh) (fun _ hh => nomatch hh) (fun _ _ _ hh => nomatch hh)

theorem find_recInfo (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {k : Key md}
    {cv : ConstantVal md} {mI rP : Nat} {rules : List (Ix.Kernel.RecRule md)}
    (h : E.find? k = some (.recInfo cv mI rP rules)) :
    XE.find? k = some (.recInfo cv mI rP rules) :=
  hR.find hx h (fun _ _ hh => nomatch hh) (fun _ hh => nomatch hh) (fun _ _ _ hh => nomatch hh)

/-- Resolution transports along `R`. -/
theorem constsResolve (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {e : Expr md}
    (h : e.constsResolve E = true) : e.constsResolve XE = true :=
  Ix.Kernel.Expr.constsResolve_le (fun _ hn => hR.isSome hx hn) h

/-- A key absent from a consed environment is absent from its tail. -/
theorem _root_.Ix.Kernel.Env.find?_eq_none_of_cons {c : ConstantInfo md} {cs : List (ConstantInfo md)}
    {k : Key md} (h : (⟨c :: cs⟩ : Env md).find? k = none) : (⟨cs⟩ : Env md).find? k = none := by
  rw [Ix.Kernel.Env.find?_cons] at h
  by_cases hck : c.name = k
  · rw [if_pos hck] at h; exact nomatch h
  · rw [if_neg hck] at h; exact h

/-- Appending a common list of constants preserves `R` when every new inductive's
projection table is absent from the appended extension. -/
theorem append (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) :
    ∀ {added : List (ConstantInfo md)},
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps →
        (⟨added ++ XE.consts⟩ : Env md).find? (projTableName cv.name) = none) →
      R ⟨added ++ E.consts⟩ ⟨added ++ XE.consts⟩
  | [], _ => hx
  | c :: rest, hpt => by
    have hrest : R ⟨rest ++ E.consts⟩ ⟨rest ++ XE.consts⟩ :=
      append hR hx (fun x hx' cv caps hxe =>
        Ix.Kernel.Env.find?_eq_none_of_cons (hpt x (List.mem_cons_of_mem c hx') cv caps hxe))
    exact hR.cons hrest (fun cv caps hcEq =>
      Ix.Kernel.Env.find?_eq_none_of_cons (hpt c List.mem_cons_self cv caps hcEq))

/-- A successful `mapM` of stored constructor entries transports verbatim along `R`. -/
theorem mapM_ctorEntry (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) (C : Key md) :
    ∀ {cs : List (Key md)} {out : List (ConstantVal md × Nat × Nat)},
      cs.mapM (fun n => (E.find? n).bind (nestCtorEntry C)) = some out →
      cs.mapM (fun n => (XE.find? n).bind (nestCtorEntry C)) = some out
  | [], _, h => h
  | n :: ns, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h ⊢
    cases h1 : (E.find? n).bind (nestCtorEntry C) with
    | none => simp [h1] at h
    | some x =>
      have hX1 : (XE.find? n).bind (nestCtorEntry C) = some x := by
        cases hEn : E.find? n with
        | none => rw [hEn] at h1; exact nomatch h1
        | some ci =>
          rw [hEn] at h1
          cases ci with
          | ctorInfo cv nP nF => rw [hR.find_ctorInfo hx hEn]; exact h1
          | _ => exact nomatch h1
      rw [h1] at h
      rw [hX1]
      simp only [Option.bind_some] at h ⊢
      cases h2 : ns.mapM (fun n => (E.find? n).bind (nestCtorEntry C)) with
      | none => simp [h2] at h
      | some rest =>
        rw [h2] at h
        rw [mapM_ctorEntry hR hx C h2]
        exact h

end EnvRelU

/-- Plain weakening: `EnvExt` is an extension relation for uniform blocks. -/
theorem envRelU_envExt : EnvRelU (EnvExt (md := md)) where
  find := fun hx h _ _ _ => hx.find h
  isSome := fun hx h => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    rw [hx.find hc]; rfl
  cons := fun hx hpt => hx.cons_same hpt

end Ix.Kernel.Semantics
