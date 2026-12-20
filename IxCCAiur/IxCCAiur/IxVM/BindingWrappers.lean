import IxCCAiur.IxVM.PrimEqnsBridge

/-! # Annotation wrappers installed by a successful binding verifier -/

namespace IxCCAiur.IxVM

open Ix.Kernel Wire IxonWire ClaimVerify

/-- A full binding checks each annotation wrapper even if its users never
consume the wrapper. The final-trie agreement gives its installed body. -/
theorem bindingWrapper_stored {env : Env .anon} {ctx : FinalEnv .anon}
    (agree : ∀ k, finalFind? ctx.trie k = env.find? k)
    (checked : checkBindingRoleShapesFO ctx = true)
    {r : Role} {arity : Nat} (spec : r.spec (md := .anon) = .wrapper arity) :
    ∃ cv value hint, env.find? (.role r) = some (.defnInfo cv value hint) ∧
      cv.levelParams.length = 1 ∧ Semantics.lamFirstArity value 0 = some arity := by
  have expected : r.wrapperArity? = some arity := by rw [Role.wrapperArity?_spec, spec]
  have isWrapper : r = .outParam ∨ r = .optParam ∨ r = .autoParam := by
    unfold Role.wrapperArity? at expected
    split at expected <;> simp_all
  have guard : checkBindingWrapperFO ctx r = true := by
    simp only [checkBindingRoleShapesFO, checkBindingAnchorsFinalFO, Bool.and_eq_true] at checked
    rcases isWrapper with rfl | rfl | rfl
    · exact checked.2.1.1.2
    · exact checked.2.1.2
    · exact checked.2.2
  unfold checkBindingWrapperFO at guard
  rw [expected, agree] at guard
  split at guard
  · rename_i cv v hint same found
    cases same
    obtain ⟨levels, body⟩ := (Bool.and_eq_true _ _).mp guard
    refine ⟨cv, v, hint, found, Nat.eq_of_beq_eq_true levels, ?_⟩
    split at body
    · rename_i actual eq
      rw [eq, Nat.eq_of_beq_eq_true body]
    · cases body
  · cases guard

/-- All three wrappers belong to the environment built for this exact
binding section. The table, collector and kernel share one verification run. -/
theorem verifyBindingStore_wrappers (V : Type u) [SetTheory V]
    {s : Store} {validator : Nat} {payload : ByteList}
    (accepted : verifyBindingStore s validator payload = 1) :
    let spec := parseAddrWords payload
    let binding := parseAddrWords spec.rest
    validator = 3 ∧ spec.ok = true ∧ spec.addr = specDigestWords ∧
    binding.ok = true ∧ binding.rest = .nil ∧
    ∃ rt st ds ev preOk ctx env,
      loadRoleTableStore s binding.addr = some rt ∧
      collectStoreFuel s rt false false .empty .empty claimWalkFuel
        (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
          (mkWorkItems false (collectEvProofAddrs rt.evidence))) .empty default = some st ∧
      buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
      ∀ (r : Role) (arity : Nat), r.spec (md := .anon) = .wrapper arity →
        (∃ b ∈ rt.bound, b.roleIdx = roleIdx r) ∧
        ∃ cv value hint, env.find? (.role r) = some (.defnInfo cv value hint) ∧
          cv.levelParams.length = 1 ∧ Semantics.lamFirstArity value 0 = some arity := by
  obtain ⟨valid, _, _, rt, st, ds, ev, preOk, ctx, env, rfl, ok, digest, rfl, hb, empty,
    loaded, _, bound, _, collected, built, run, _, _, _, _, agree, _, _, _, _, _, _, checks, _⟩ :=
    PrimEqnsBridge.verifyBindingStore_semantic_bridge V accepted
  exact ⟨valid, ok, digest, hb, empty, rt, st, ds, ev, preOk, ctx, env, loaded, collected, built,
    run, fun r _ spec => ⟨bound r, bindingWrapper_stored agree checks.2.2.1 spec⟩⟩

end IxCCAiur.IxVM
