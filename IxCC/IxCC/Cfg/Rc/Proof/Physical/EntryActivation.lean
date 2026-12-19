import IxCC.Cfg.Rc.Proof.Native.Activation
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Own.Plain.Proof.Admission
import IxCC.Own.Plain.Proof.Owned.Simulation

/-! Function entry over the typing context: a called function starts from its parameters, each
holding one token (`Ctx.entry`), with the body the map holds for it, which the checker accepted
from that context and which erases to the source body. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Own IxCC.Own.Rc
open IxCC.Rt.Rc.Procs IxCC.Rt.Proof
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- The body the map holds for a numbered function, its erasure, and its scope, from the program
gate alone (no signature triple). -/
theorem checked_body_shape {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} {source : Fir.Fun} (sourceLookup : F.fun? f = some source) :
    ∃ body, f < F.size ∧ bodies.get? f = some body ∧ Own.Plain.eraseCode body = source.body ∧
      Own.Plain.fresh [] (source.params.map Prod.fst) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (source.params.map Prod.fst)
        (Own.Plain.stackArities []) (Own.Plain.eraseCode body) = true := by
  have range := checkScopedProgramN_dense checked sourceLookup
  obtain ⟨domain, _, checkedBodies, _⟩ := checkScopedProgramN_ownedParts checked
  obtain ⟨body, bodyLookup, erased, _⟩ := checkedBodies f source range sourceLookup
  obtain ⟨_, fresh, scope⟩ := Own.Plain.programDomain_function domain range sourceLookup
  refine ⟨body, range, bodyLookup, erased, fresh, ?_⟩
  rw [erased]
  exact scope

/-- The body the map holds for a numbered function, checked from its parameters with its
borrow and uniqueness masks at the scalar route's own signature triple `ownSigsC` (no
deep-uniqueness signatures). -/
theorem checked_owned_bodyN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    (ownedC : Own.Plain.checkOwnedJ F bodies borrows uniqs nc
      (Own.Plain.ownSigsC F bodies borrows uniqs nc) = true) {f : Nat} {source : Fir.Fun}
    (sourceLookup : F.fun? f = some source) :
    ∃ body, f < F.size ∧ bodies.get? f = some body ∧ Own.Plain.eraseCode body = source.body ∧
      checkCode .leaf
        (Ctx.entryWith (source.params.map Prod.fst) (borrows.getD f []) (uniqs.getD f ([], false)).1)
        body borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known
        ((Own.Plain.ownSigsC F bodies borrows uniqs nc).jUniqs.getD f .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) nc = .ok () ∧
      Own.Plain.fresh [] (source.params.map Prod.fst) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (source.params.map Prod.fst)
        (Own.Plain.stackArities []) (Own.Plain.eraseCode body) = true := by
  have range := checkScopedProgramN_dense checked sourceLookup
  obtain ⟨domain, _, checkedBodies, _⟩ := Own.Plain.checkOwnedJ_parts ownedC
  obtain ⟨body, bodyLookup, erased, typed⟩ := checkedBodies f source range sourceLookup
  obtain ⟨_, fresh, scope⟩ := Own.Plain.programDomain_function domain range sourceLookup
  refine ⟨body, range, bodyLookup, erased, typed, fresh, ?_⟩
  rw [erased]
  exact scope

theorem checked_owned_body {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (ownedC : Own.Plain.checkOwnedJ F bodies borrows uniqs false
      (Own.Plain.ownSigsC F bodies borrows uniqs false) = true) {f : Nat} {source : Fir.Fun}
    (sourceLookup : F.fun? f = some source) :
    ∃ body, f < F.size ∧ bodies.get? f = some body ∧ Own.Plain.eraseCode body = source.body ∧
      checkCode .leaf
        (Ctx.entryWith (source.params.map Prod.fst) (borrows.getD f []) (uniqs.getD f ([], false)).1)
        body borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known
        ((Own.Plain.ownSigsC F bodies borrows uniqs).jUniqs.getD f .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) = .ok () ∧
      Own.Plain.fresh [] (source.params.map Prod.fst) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (source.params.map Prod.fst)
        (Own.Plain.stackArities []) (Own.Plain.eraseCode body) = true :=
  checked_owned_bodyN checked ownedC sourceLookup

end IxCC.Cfg.Rc.Native.Spec
