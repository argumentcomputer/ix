import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Cfg.Rc.Proof.CallStep
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

/-- An ordinary checked source destination is below the original Fir bound,
even when the physical function also has reserved marker destinations. -/
theorem checked_bind_realN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Nat} {rhs : Fir.Rhs} {code : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBinding : At F P source ρ saved (.bind x rhs code) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    (ordinary : reserved P.base.size (.bind x (Own.immRhs rhs)) = false)
    (nonReuse : isReuseOp P.base.size (.bind x (Own.immRhs rhs)) = false) :
    x < funcFirst bodies source.fn sourceFunction := by
  obtain ⟨fd, scope, params, acc, next, supply, low, slotBase, lookup, range, layout, cursor,
    sub, bounded, loSlot, slotSub, names, vb, rc, joins⟩ := atBinding
  obtain ⟨terminal, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : .bind x (Own.immRhs rhs) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size supply (.bind x rhs code) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have accepted := List.all_eq_true.mp
    (functionBounds_block (checked_source_boundsN checked range sourceLookup lookup) blockLookup).2.1
    (.bind x (Own.immRhs rhs)) member
  cases heu : isEnsureUniqOp P.base.size (.bind x (Own.immRhs rhs)) with
  | false =>
    simp only [instrBound, ordinary, nonReuse, heu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact accepted.1
  | true =>
    simp only [instrBound, ordinary, nonReuse, heu, Bool.false_eq_true, ↓reduceIte] at accepted
    cases hd : decodeEnsureUniq P.base.size (.bind x (Own.immRhs rhs)) with
    | none => simp [hd] at accepted
    | some p =>
      obtain ⟨dst, src⟩ := p
      have hdst : dst = x := by
        cases hrhs : Own.immRhs rhs with
        | fir frhs =>
          cases frhs with
          | call f args =>
            simp only [hrhs, decodeEnsureUniq] at hd
            split at hd
            · cases args with
              | nil => cases hd
              | cons a rest =>
                cases a with
                | var _ =>
                  cases rest with
                  | nil => exact (Prod.mk.inj (Option.some.inj hd)).1.symm
                  | cons _ _ => cases hd
                | _ => cases hd
            · cases hd
          | _ => simp [hrhs, decodeEnsureUniq] at hd
        | _ => simp [hrhs, decodeEnsureUniq] at hd
      subst hdst
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact accepted.1

theorem checked_bind_real {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Nat} {rhs : Fir.Rhs} {code : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBinding : At F P source ρ saved (.bind x rhs code) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    (ordinary : reserved P.base.size (.bind x (Own.immRhs rhs)) = false)
    (nonReuse : isReuseOp P.base.size (.bind x (Own.immRhs rhs)) = false) :
    x < funcFirst bodies source.fn sourceFunction :=
  checked_bind_realN checked atBinding sourceLookup ordinary nonReuse

end IxCC.Cfg.Rc.Native.Spec
