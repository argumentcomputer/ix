import IxCCAiur.IxVM.OwnedMember

/-! # Full-environment theorem selection by address and physical slot

A mutual block supplies the member's type and proof even without a
separately stored projection. Its physical slot determines both the
projected address and the two consecutive expression roots.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire WireLift IxonWire ClaimVerify PartitionGlue VerifySemantics MutualMemberSemantics

universe u

def TheoremsAt (V : Type u) [SetTheory V] (env : Ixon.Env)
    (statement : _root_.Aggr.CheckEnvTrees) (p : VerifyParams) (binding : ByteArray)
    (frames : List Frame) (ss : List ShardLeafInput) : Prop :=
    ActuallyHashedCollision p binding statement.ctx.binding frames ∨
    ∃ rt X, Nonempty (Model V X) ∧ Consistent X ∧
      ∀ a c, env.consts[a]? = some c →
        ∃ j : Fin ss.length, ∃ st seeds res pc,
          ShardPreparedAt rt statement.ctx.binding ss[j] st seeds res ∧
          parseWConstantWithRefs (byteListOfByteArray c.rawBytes) = some pc ∧
          (∀ wd, pc.c.info = .defn wd → wd.kind = .thm →
            OwnerTheorem V X rt st res (digestWordsOfAddress a) pc.c wd) ∧
          ∀ ms i wd, pc.c.info = .muts ms → ms[i]? = some (.defn wd) → wd.kind = .thm →
            let block := digestWordsOfAddress a
            let member := blake3PureWords (serWProjConstant 7 i none block)
            OwnerSlots V X rt st res (keyOfAddr rt member)
              (mutsDefnRootCtx rt st.blobs block pc.c ms) (2 * i) wd

/-- Every theorem reaches the owner as a complete declaration, with the
statement interpreted in a common model of the assembled environment. -/
theorem EnvironmentResult.theorems {V : Type u} [SetTheory V] {env : Ixon.Env}
    {statement : _root_.Aggr.CheckEnvTrees} {p : VerifyParams} {binding : ByteArray}
    {frames : List Frame} {ss : List ShardLeafInput}
    (replay : EnvironmentResult V env statement p binding frames ss) :
    TheoremsAt V env statement p binding frames ss := by
  obtain ⟨_, _, _, _, _, _, _, result⟩ := replay
  rcases result with col | ⟨rt, X, model, consistent, owner⟩
  · exact .inl col
  refine .inr ⟨rt, X, model, consistent, ?_⟩
  intro a c found
  obtain ⟨_, _, j, st, seeds, res, pc, prep, _, seed, retained, read, parsed, _, tied⟩ := owner a c found
  refine ⟨j, st, seeds, res, pc, prep, parsed,
    fun _ => ownerTheorem model prep seed tied read parsed, ?_⟩
  intro ms i wd block slot kind
  obtain ⟨lc, _, _, loaded, read', same, parsed', _⟩ := tied
  rw [read] at read'
  cases read'
  rw [parsed] at parsed'
  cases parsed'
  obtain ⟨owned, _, order⟩ := prep.2.2.1 _ seed
  have ordered := order (by unfold Store.absent; rw [(readAuth_sound read).1]; rfl)
  obtain ⟨ty, proof, typeSlot, proofSlot, checked, kept⟩ :=
    ownerCheckedKept_theorem prep.2.2.2.2.1 retained ordered owned loaded
      (by rw [same, block]) slot kind
  obtain ⟨storedTy, value, ann, stored⟩ := kept
  rw [same] at typeSlot proofSlot
  exact ⟨ty, proof, storedTy, value, typeSlot, proofSlot, checked, stored, ann, model,
    fun M => M.mem _ (List.mem_of_find?_eq_some stored)⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.EnvironmentResult.theorems
  [propext, Classical.choice, Quot.sound]
