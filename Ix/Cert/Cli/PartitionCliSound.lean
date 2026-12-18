import Ix.Cli.PartitionVerdict
import Ix.Cert.Aggr.CoverageProof
import Ix.Cert.Cli.ClaimPolicySound
import Ix.Aggr.TreeOrder
import Ix.Shard.Manifest
import Ix.Cert.Aggr.ClaimMeaning

set_option autoImplicit false

/-! # Soundness of pure off-circuit partition and aggregate-root verdicts

Machine-checked soundness proofs for the pure verification verdicts in
`Ix.Cli.PartitionVerdict`, covering the post-decode checks of
`ix verify --ixe --ixes` (`Ix.Cli.FormalAiur.verifyWith`) and
`ix verify --aggregate --ixe [--ixes]` (`Ix.Cli.FormalAggregate.expectedClaimForVerify`
and `Ix.Cli.FormalAggregate.verify`):

* `checkAggregateRootWithInertPure_sound`, `checkAggregateRootPure_sound`, and
  `checkAggregateRootForEnvPure_sound`: if the pure aggregate-root verdict returns
  `.ok rep`, then `claim = .checkEnv envCtx rep.root none`, `rep.covered` is non-empty,
  and `rep.root` commits to the exact subject tree of all claimable constants of `env`
  (partitioning `env.consts` against `rep.excluded` with valid exclusion reasons, and
  equaling `Aggr.canonicalRoot rep.covered` when `manifest? = none`).
* `partitionOwnedWithInertPure_sound`, `checkShardDagWithInertPure_acyclic_and_topo`,
  and `checkShardDagPure_acyclic_and_topo`: if the pure shard-DAG verdict returns
  `.ok order`, then `order` is a valid topological order (`Ix.Shard.isValidShardTopoOrder`),
  `Ix.Shard.shardPartitionDagOk = true`, `Ix.Shard.ShardDepRel` is acyclic and
  well-founded, every constant in `env.consts` decodes within `Ixon.loadMaxDepth`,
  the shards are non-empty and partition the claimable constants without duplicates,
  and reindexing by `order` satisfies `Aggr.InorderDischarged` with empty root
  assumptions (`rootA := fun _ => False`).
* `checkPartitionClaimCoverageWithInertPure_sound` and
  `checkPartitionClaimCoveragePure_sound`: bridges prepared shard `CheckEnv` claims
  to `Aggr.coverageWithInert` / `Aggr.coverage`, establishing shared `ClaimContext`,
  canonical owned/assumption roots, duplicate-free claims and owners, exact coverage
  of `rep.covered`, acyclic topological ordering, and `Aggr.InorderDischarged` with
  empty root assumptions.
* `checkPartitionProofSetPure_sound`: establishes non-empty `expected`, exact
  bijection (`Perm` and `∃!` in both directions) between `expected` and `covered` /
  `submitted`, zero duplicates, no compressed proofs, no multi-shard shrunk `IXSTARK6`
  bypass when `deferOutput = true`, optional explicit `--binding-proof` pairing, and
  both cryptographic verification and `ClaimPolicySound.PolicyAdmits` for every shard.
* `offCircuitPartition_cut_compose_withInert_sound`,
  `offCircuitPartition_cut_compose_sound`, `offCircuitPartition_baseExtension_sound`,
  and `offCircuitPartition_baseExtension_withBinding_sound`: compose the pure
  full-partition verdict with `Aggr.cut_compose_of_inorder_closed_nonempty` and
  `Ix.Cert.Aggr.BaseExtension` / `aggrClaimMeaning_discharge_binding` to conclude that
  the entire claimable environment holds unconditionally (no remaining open typing
  assumptions; and with no user axioms, yields a consistent model containing every
  claimable constant).
* Negative controls: rejection of empty `expected`, missing shard, duplicate shard
  claim, unexpected shard claim, unverified proof, multi-shard shrunk `IXSTARK6`,
  aggregate-root mismatch, duplicate owner, self-assumption, and cyclic 2-shard
  partitions (for both `checkShardDagWithInertPure` and
  `checkPartitionClaimCoverageWithInertPure`).

## Scope notes

* `Ix.Cli.FormalAiur.verifyWith` currently loads `--ixe` inputs via
  `Ixon.deEnvVerifiedLazy` + `IxVM.ClaimHarness.withDefaultRoleBinding` rather than
  `Ix.Cli.FormalAggregate`'s `Ixon.deEnvVerifiedForVerify` +
  `IxVM.ClaimHarness.withDefaultRoleBindingVerify`.
* These theorems concern the pure verdict functions in `Ix.Cli.PartitionVerdict`
  directly; cryptographic soundness of each individual shard proof (`verified = true`)
  and of an explicit binding proof (`bindingTable? = some tbl`) are passed as explicit
  semantic premises rather than re-proved here. -/

universe u

namespace Ix.Cert.Cli.PartitionCliSound

open Ix.Cli Ix.Cli.PartitionVerdict Ix.Cli.ClaimPolicy
open Ix.Cert.Aggr Ix.Cert.Aggr.Coverage Ix.Cert.Cli.ClaimPolicySound

/-! ## Local `LawfulHashable` and `LawfulBEq` helpers -/

private instance : LawfulHashable Address where
  hash_eq _ _ h := congrArg hash (eq_of_beq h)

private instance : LawfulBEq Ix.DefKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq Ix.DefinitionSafety where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq Ix.QuotKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq Ix.ClaimContext where
  eq_of_beq {a b} h := by
    cases a; cases b
    change Ix.instBEqClaimContext.beq _ _ = true at h
    simp only [Ix.instBEqClaimContext.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  rfl {a} := by
    cases a
    change Ix.instBEqClaimContext.beq _ _ = true
    simp only [Ix.instBEqClaimContext.beq, beq_self_eq_true, Bool.and_self]

private instance : LawfulBEq Ix.CompilePolicy where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq Ix.CompileClaim where
  eq_of_beq {a b} h := by
    cases a; cases b
    change Ix.instBEqCompileClaim.beq _ _ = true at h
    simp only [Ix.instBEqCompileClaim.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  rfl {a} := by
    cases a
    change Ix.instBEqCompileClaim.beq _ _ = true
    simp only [Ix.instBEqCompileClaim.beq, beq_self_eq_true, Bool.and_self]

private instance : LawfulBEq Ixon.ElabOutputKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq Ixon.ElabClaim where
  eq_of_beq {a b} h := by
    cases a; cases b
    change Ixon.instBEqElabClaim.beq _ _ = true at h
    simp only [Ixon.instBEqElabClaim.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  rfl {a} := by
    cases a
    change Ixon.instBEqElabClaim.beq _ _ = true
    simp only [Ixon.instBEqElabClaim.beq, beq_self_eq_true, Bool.and_self]

private instance : LawfulBEq Ix.RevealConstructorInfo where
  eq_of_beq {a b} h := by
    cases a; cases b
    change Ix.instBEqRevealConstructorInfo.beq _ _ = true at h
    simp only [Ix.instBEqRevealConstructorInfo.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  rfl {a} := by
    cases a
    change Ix.instBEqRevealConstructorInfo.beq _ _ = true
    simp only [Ix.instBEqRevealConstructorInfo.beq, beq_self_eq_true, Bool.and_self]

private instance : LawfulBEq Ix.RevealRecursorRule where
  eq_of_beq {a b} h := by
    cases a; cases b
    change Ix.instBEqRevealRecursorRule.beq _ _ = true at h
    simp only [Ix.instBEqRevealRecursorRule.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  rfl {a} := by
    cases a
    change Ix.instBEqRevealRecursorRule.beq _ _ = true
    simp only [Ix.instBEqRevealRecursorRule.beq, beq_self_eq_true, Bool.and_self]

private instance : LawfulBEq Ix.RevealMutConstInfo where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      first
      | cases h
      | (change Ix.instBEqRevealMutConstInfo.beq _ _ = true at h
         simp only [Ix.instBEqRevealMutConstInfo.beq, Bool.and_eq_true, beq_iff_eq] at h
         simp [h])
  rfl {a} := by
    cases a <;>
      (change Ix.instBEqRevealMutConstInfo.beq _ _ = true
       simp only [Ix.instBEqRevealMutConstInfo.beq, beq_self_eq_true, Bool.and_self])

private instance : LawfulBEq Ix.RevealConstantInfo where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      first
      | cases h
      | (change Ix.instBEqRevealConstantInfo.beq _ _ = true at h
         simp only [Ix.instBEqRevealConstantInfo.beq, Bool.and_eq_true, beq_iff_eq] at h
         simp [h])
  rfl {a} := by
    cases a <;>
      (change Ix.instBEqRevealConstantInfo.beq _ _ = true
       simp only [Ix.instBEqRevealConstantInfo.beq, beq_self_eq_true, Bool.and_self])

private instance : LawfulBEq Ix.Claim where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      first
      | cases h
      | (change Ix.instBEqClaim.beq _ _ = true at h
         simp only [Ix.instBEqClaim.beq, Bool.and_eq_true, beq_iff_eq] at h
         simp [h])
  rfl {a} := by
    cases a <;>
      (change Ix.instBEqClaim.beq _ _ = true
       simp only [Ix.instBEqClaim.beq, beq_self_eq_true, Bool.and_self])

/-! ## Private helper lemmas for `Aggr.Coverage` and `PartitionVerdict` -/

private theorem except_mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {e : Except ε α} {a : α}
    (h : e.mapError f = .ok a) : e = .ok a := by
  cases e with
  | error err => cases h
  | ok v => simp [Except.mapError] at h; exact congrArg Except.ok h

private theorem reduceTrees_exists_some :
    ∀ (xs : List Ix.AssumptionTree), xs ≠ [] → ∃ t, Aggr.reduceTrees xs = some t
  | [], h => absurd rfl h
  | [t], _ => ⟨t, by simp [Aggr.reduceTrees]⟩
  | a :: b :: rest, _ => by
    rw [Aggr.reduceTrees]
    apply reduceTrees_exists_some
    intro hnil
    have hlen := Aggr.pairTreesAux_length (a :: b :: rest) []
    change Aggr.pairTreesAux (a :: b :: rest) [] = [] at hnil
    rw [hnil] at hlen
    simp at hlen
    omega
termination_by xs => xs.length
decreasing_by
  simp only [Aggr.pairTrees, Aggr.pairTreesAux_length, List.length_cons, List.length_nil]
  omega

private theorem canonicalRoot_eq_some_imp_pos {xs : Array Address} {r : Address}
    (h : Aggr.canonicalRoot xs = some r) : 0 < xs.size := by
  cases hsz : xs.size with
  | zero =>
    have hnil : xs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
    simp [Aggr.canonicalRoot, Aggr.canonicalTree, hnil,
      (sortDedupList_eq_nil_iff []).mpr rfl, Aggr.canonicalTreeOfSorted, Aggr.reduceTrees] at h
  | succ _ => exact Nat.zero_lt_succ _

private theorem canonicalRoot_eq_some_tree {xs : Array Address} {r : Address}
    (h : Aggr.canonicalRoot xs = some r) :
    ∃ t, Aggr.canonicalTree xs = some t ∧ Aggr.treeRoot t = r ∧
      (∀ a, a ∈ Aggr.treeLeaves t ↔ a ∈ xs.toList) ∧
      (Aggr.treeLeaves t).Nodup := by
  unfold Aggr.canonicalRoot at h
  cases ht : Aggr.canonicalTree xs with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    have hr := Option.some.inj h
    have hl := canonicalTreeOfSorted_leaves ht
    refine ⟨t, rfl, hr, fun a => by rw [hl, mem_sortDedupList], by rw [hl]; exact nodup_sortDedupList _⟩

private theorem canonicalRoot_eq_none_iff (xs : Array Address) :
    Aggr.canonicalRoot xs = none ↔ xs.toList = [] := by
  constructor
  · intro h
    cases hne : xs.toList with
    | nil => rfl
    | cons a rest =>
      have hsne : Aggr.sortDedupList xs.toList ≠ [] := by
        intro h0
        have := (sortDedupList_eq_nil_iff xs.toList).mp h0
        rw [hne] at this; cases this
      obtain ⟨t, ht⟩ := reduceTrees_exists_some
        ((Aggr.sortDedupList xs.toList).map .leaf)
        (fun h0 => hsne (List.map_eq_nil_iff.mp h0))
      have hct : Aggr.canonicalTree xs = some t := ht
      simp [Aggr.canonicalRoot, hct] at h
  · intro h
    simp [Aggr.canonicalRoot, Aggr.canonicalTree, h,
      (sortDedupList_eq_nil_iff []).mpr rfl, Aggr.canonicalTreeOfSorted, Aggr.reduceTrees]

private theorem coverageWithInert_covered_pos {env : Ixon.Env} {inert : Std.HashSet Address}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : Aggr.CoverageReport}
    (h : Aggr.coverageWithInert env inert manifest? structuralAbove = .ok rep) :
    0 < rep.covered.size := by
  unfold Aggr.coverageWithInert at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hd : Aggr.decodeAndCollectOutside env.consts.toList [] {} with
  | error _ => rw [hd] at h; cases h
  | ok decRes =>
    rw [hd] at h; dsimp only at h
    cases hp : Aggr.partitionConsts (Aggr.inertRoleMap env)
        (Ix.ClaimContext.nativeEvalAxiomAddrs env) inert decRes.2 decRes.1 [] [] with
    | mk rc re =>
      rw [hp] at h; dsimp only at h
      cases hcl : Aggr.sortDedupList (rc.map Prod.fst) with
      | nil => simp [hcl] at h
      | cons a rest =>
        simp only [hcl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : manifest? with
        | none =>
          rw [hm] at h; dsimp only at h
          cases ht : Aggr.canonicalTreeOfSorted (a :: rest) with
          | none => rw [ht] at h; cases h
          | some t =>
            rw [ht] at h
            cases Except.ok.inj h
            simp
        | some view =>
          rw [hm] at h; dsimp only at h
          cases hb : Aggr.buildManifestTree view structuralAbove rc with
          | error _ => rw [hb] at h; cases h
          | ok t =>
            rw [hb] at h
            cases Except.ok.inj h
            simp

private theorem decodeAndCollectOutside_parsed :
    ∀ (entries : List (Address × Ixon.LazyConstant))
      (acc decoded : List (Address × Ixon.Constant))
      (aside aside' : Std.HashSet Address),
      Aggr.decodeAndCollectOutside entries acc aside = .ok (decoded, aside') →
      decoded.map Prod.fst = acc.reverse.map Prod.fst ++ entries.map Prod.fst ∧
      (∀ a lc, (a, lc) ∈ entries → ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c)
  | [], acc, decoded, aside, aside', h => by
    simp only [Aggr.decodeAndCollectOutside, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | (addr, lc) :: rest, acc, decoded, aside, aside', h => by
    rw [Aggr.decodeAndCollectOutside] at h
    cases hg : lc.getWithin? Ixon.loadMaxDepth with
    | none => rw [hg] at h; cases h
    | some c =>
      rw [hg] at h
      obtain ⟨hkeys, hall⟩ := decodeAndCollectOutside_parsed rest ((addr, c) :: acc) decoded
        (if c.outsideLogic then aside.insert addr else aside) aside' h
      refine ⟨by simpa [List.append_assoc] using hkeys, fun a l hl => ?_⟩
      rcases List.mem_cons.mp hl with heq | hl
      · cases heq; exact ⟨c, hg⟩
      · exact hall a l hl

private theorem partitionConsts_nodup_cov
    (inertRoles : Std.HashMap Address Ix.Kernel.Role)
    (nativeAddrs inert aside : Std.HashSet Address) :
    ∀ (decoded : List (Address × Ixon.Constant))
      (covAcc cov : List (Address × Address))
      (exclAcc excl : List (Address × Aggr.ExclReason)),
      Aggr.partitionConsts inertRoles nativeAddrs inert aside decoded covAcc exclAcc = (cov, excl) →
      (cov.map Prod.fst).Perm (covAcc.map Prod.fst ++
        (decoded.filter (fun p => (Aggr.classifyConst inertRoles nativeAddrs inert aside p.1 p.2).isNone)).map Prod.fst)
  | [], covAcc, cov, exclAcc, excl, h => by
    simp only [Aggr.partitionConsts, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [List.map_reverse]
  | (addr, c) :: rest, covAcc, cov, exclAcc, excl, h => by
    rw [Aggr.partitionConsts] at h
    cases hc : Aggr.classifyConst inertRoles nativeAddrs inert aside addr c with
    | some why =>
      rw [hc] at h
      simpa [hc] using partitionConsts_nodup_cov inertRoles nativeAddrs inert aside rest
        covAcc cov ((addr, why) :: exclAcc) excl h
    | none =>
      rw [hc] at h
      have ih := partitionConsts_nodup_cov inertRoles nativeAddrs inert aside rest
        ((addr, c.ownerAt addr) :: covAcc) cov exclAcc excl h
      simp only [hc, Option.isNone_none, List.filter_cons, ↓reduceIte, List.map_cons,
        List.cons_append] at ih ⊢
      exact ih.trans (List.perm_middle.symm)

private theorem insertShardBlocks_spec (k n : Nat) (hk : k < n) :
    ∀ (bs : List Address) (m m' : Std.HashMap Address Nat),
      Aggr.insertShardBlocks k bs m = .ok m' →
      (∀ a j, m.get? a = some j → j < n) →
      (∀ a j, m'.get? a = some j → j < n) ∧
      (∀ a ∈ bs, m.get? a = none) ∧
      bs.Nodup ∧
      (∀ a j, m'.get? a = some j ↔ m.get? a = some j ∨ (a ∈ bs ∧ j = k))
  | [], m, m', h, hm => by
    simp only [Aggr.insertShardBlocks, Except.ok.injEq] at h
    subst h
    refine ⟨hm, by simp, List.nodup_nil, by simp⟩
  | b :: rest, m, m', h, hm => by
    rw [Aggr.insertShardBlocks] at h
    cases hg : m.get? b with
    | some prev => rw [hg] at h; cases h
    | none =>
      rw [hg] at h
      have hm1 : ∀ a j, (m.insert b k).get? a = some j → j < n := by
        intro a j hj
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
        split at hj
        · cases hj; exact hk
        · exact hm a j (by rwa [Std.HashMap.get?_eq_getElem?])
      obtain ⟨hbnd, hnone, hnd, hiff⟩ :=
        insertShardBlocks_spec k n hk rest (m.insert b k) m' h hm1
      refine ⟨hbnd, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg
        · have hn := hnone a ha
          rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hn
          split at hn
          · cases hn
          · rwa [Std.HashMap.get?_eq_getElem?]
      · rw [List.nodup_cons]
        refine ⟨fun hb => ?_, hnd⟩
        have hn := hnone b hb
        simp [Std.HashMap.get?_eq_getElem?] at hn
      · intro a j
        rw [hiff a j, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
          ← Std.HashMap.get?_eq_getElem?, List.mem_cons]
        by_cases hba : b = a
        · subst hba
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hg, reduceCtorEq,
            true_or, true_and, false_or]
          exact ⟨fun h => h.elim Eq.symm And.right, fun h => .inl h.symm⟩
        · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte,
            Ne.symm hba, false_or]

private theorem buildBlockIndexAux_spec (shards : Array (Array Address)) (k : Nat)
    (m m' : Std.HashMap Address Nat)
    (h : Aggr.buildBlockIndexAux shards k m = .ok m')
    (hm : ∀ a j, m.get? a = some j → j < shards.size) :
    (∀ a j, m'.get? a = some j → j < shards.size) ∧
    (∀ i (hi : i < shards.size), k ≤ i → shards[i].toList.Nodup) ∧
    (∀ i (hi : i < shards.size), k ≤ i → ∀ a ∈ shards[i].toList, m.get? a = none) ∧
    (∀ i₁ (h₁ : i₁ < shards.size) i₂ (h₂ : i₂ < shards.size),
      k ≤ i₁ → k ≤ i₂ → ∀ a, a ∈ shards[i₁].toList → a ∈ shards[i₂].toList → i₁ = i₂) ∧
    (∀ a j, m'.get? a = some j ↔
      m.get? a = some j ∨ (∃ hj : j < shards.size, k ≤ j ∧ a ∈ shards[j].toList)) := by
  unfold Aggr.buildBlockIndexAux at h
  split at h
  · rename_i hk
    cases hi : Aggr.insertShardBlocks k shards[k].toList m with
    | error _ => rw [hi] at h; cases h
    | ok m1 =>
      rw [hi] at h
      obtain ⟨hb1, hn1, hnd1, hiff1⟩ :=
        insertShardBlocks_spec k shards.size hk shards[k].toList m m1 hi hm
      obtain ⟨hb2, hnd2, hn2, hdisj2, hiff2⟩ :=
        buildBlockIndexAux_spec shards (k + 1) m1 m' h hb1
      have hdisj_k : ∀ i (hi' : i < shards.size), k + 1 ≤ i →
          ∀ a, a ∈ shards[k].toList → a ∈ shards[i].toList → False := by
        intro i hi' hge a hak hai
        have hnone := hn2 i hi' hge a hai
        have hsome := (hiff1 a k).mpr (.inr ⟨hak, rfl⟩)
        rw [hnone] at hsome; cases hsome
      refine ⟨hb2, ?_, ?_, ?_, ?_⟩
      · intro i hi' hki
        rcases Nat.eq_or_lt_of_le hki with rfl | hlt
        · exact hnd1
        · exact hnd2 i hi' hlt
      · intro i hi' hki a hai
        rcases Nat.eq_or_lt_of_le hki with rfl | hlt
        · exact hn1 a hai
        · have hnone := hn2 i hi' hlt a hai
          cases hma : m.get? a with
          | none => rfl
          | some j =>
            have hsome := (hiff1 a j).mpr (.inl hma)
            rw [hnone] at hsome; cases hsome
      · intro i₁ h₁ i₂ h₂ hk₁ hk₂ a ha₁ ha₂
        rcases Nat.eq_or_lt_of_le hk₁ with rfl | hlt₁
        · rcases Nat.eq_or_lt_of_le hk₂ with rfl | hlt₂
          · rfl
          · exact (hdisj_k i₂ h₂ hlt₂ a ha₁ ha₂).elim
        · rcases Nat.eq_or_lt_of_le hk₂ with rfl | hlt₂
          · exact (hdisj_k i₁ h₁ hlt₁ a ha₂ ha₁).elim
          · exact hdisj2 i₁ h₁ i₂ h₂ hlt₁ hlt₂ a ha₁ ha₂
      · intro a j
        rw [hiff2 a j, hiff1 a j]
        constructor
        · rintro ((hm_a | ⟨hak, rfl⟩) | ⟨hj, hkj, haj⟩)
          · exact .inl hm_a
          · exact .inr ⟨hk, Nat.le_refl _, hak⟩
          · exact .inr ⟨hj, Nat.le_of_succ_le hkj, haj⟩
        · rintro (hm_a | ⟨hj, hkj, haj⟩)
          · exact .inl (.inl hm_a)
          · rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
            · exact .inl (.inr ⟨haj, rfl⟩)
            · exact .inr ⟨hj, hlt, haj⟩
  · rename_i hge
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨hm, fun i hi hki => absurd hki (by omega),
      fun i hi hki => absurd hki (by omega),
      fun i₁ h₁ _ _ hki => absurd hki (by omega),
      fun a j => ⟨Or.inl, fun h0 => h0.elim id fun ⟨hj, hkj, _⟩ => by omega⟩⟩
termination_by shards.size - k

private theorem buildBlockIndex_spec {shards : Array (Array Address)}
    {m : Std.HashMap Address Nat} (h : Aggr.buildBlockIndex shards = .ok m) :
    (∀ i (hi : i < shards.size), shards[i].toList.Nodup) ∧
    (∀ i₁ (h₁ : i₁ < shards.size) i₂ (h₂ : i₂ < shards.size) a,
      a ∈ shards[i₁].toList → a ∈ shards[i₂].toList → i₁ = i₂) ∧
    (∀ a j, m.get? a = some j ↔ ∃ hj : j < shards.size, a ∈ shards[j].toList) := by
  obtain ⟨_, hnd, _, hdisj, hiff⟩ := buildBlockIndexAux_spec shards 0 {} m h (by simp)
  exact ⟨fun i hi => hnd i hi (Nat.zero_le _),
    fun i₁ h₁ i₂ h₂ a ha₁ ha₂ => hdisj i₁ h₁ i₂ h₂ (Nat.zero_le _) (Nat.zero_le _) a ha₁ ha₂,
    fun a j => by simpa [Std.HashMap.get?_eq_getElem?] using hiff a j⟩

private theorem assignCoveredToShards_spec (m : Std.HashMap Address Nat) :
    ∀ (pairs : List (Address × Address)) (acc owned : Array (List Address)),
      (∀ a j, m.get? a = some j → j < acc.size) →
      Aggr.assignCoveredToShards m pairs acc = .ok owned →
      owned.size = acc.size ∧
      (∀ a o, (a, o) ∈ pairs → ∃ k < acc.size, m.get? o = some k) ∧
      (∀ (k : Nat) (_hk : k < acc.size) (a : Address),
        a ∈ owned.getD k [] ↔
          a ∈ acc.getD k [] ∨ ∃ o, (a, o) ∈ pairs ∧ m.get? o = some k)
  | [], acc, owned, _, h => by
    simp only [Aggr.assignCoveredToShards, Except.ok.injEq] at h
    subst h; simp
  | (addr, owner) :: rest, acc, owned, hm, h => by
    rw [Aggr.assignCoveredToShards] at h
    cases hg : m.get? owner with
    | none => rw [hg] at h; cases h
    | some k0 =>
      rw [hg] at h
      have hk0 : k0 < acc.size := hm owner k0 hg
      obtain ⟨hsz, hcov, hmem⟩ := assignCoveredToShards_spec m rest
        (acc.modify k0 (addr :: ·)) owned (by simpa [Array.size_modify] using hm) h
      refine ⟨by simpa [Array.size_modify] using hsz, ?_, ?_⟩
      · intro a o hao
        rcases List.mem_cons.mp hao with heq | hao
        · cases heq; exact ⟨k0, hk0, hg⟩
        · obtain ⟨k, hk, hmk⟩ := hcov a o hao
          exact ⟨k, by simpa [Array.size_modify] using hk, hmk⟩
      · intro k hk a
        rw [hmem k (by simpa [Array.size_modify] using hk) a]
        have hmod : (acc.modify k0 (addr :: ·)).getD k [] =
            if k0 = k then addr :: acc.getD k [] else acc.getD k [] := by
          by_cases heq : k0 = k
          · subst heq; simp [Array.getD, hk, Array.getElem_modify]
          · simp [Array.getD, hk, Array.getElem_modify, heq]
        rw [hmod]
        by_cases heq : k0 = k
        · subst heq
          simp only [↓reduceIte, List.mem_cons]
          constructor
          · rintro ((rfl | ha) | ⟨o, ho, hmo⟩)
            · exact .inr ⟨owner, .inl rfl, hg⟩
            · exact .inl ha
            · exact .inr ⟨o, .inr ho, hmo⟩
          · rintro (ha | ⟨o, ho | ho, hmo⟩)
            · exact .inl (.inr ha)
            · cases ho; exact .inl (.inl rfl)
            · exact .inr ⟨o, ho, hmo⟩
        · simp only [heq, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (ha | ⟨o, ho, hmo⟩)
            · exact .inl ha
            · exact .inr ⟨o, .inr ho, hmo⟩
          · rintro (ha | ⟨o, ho | ho, hmo⟩)
            · exact .inl ha
            · cases ho; rw [hg, Option.some.injEq] at hmo; exact absurd hmo heq
            · exact .inr ⟨o, ho, hmo⟩

private theorem buildRankMapAux_spec (n : Nat) :
    ∀ (xs : List Nat) (pos : Nat) (m m' : Std.HashMap Nat Nat),
      buildRankMapAux n xs pos m = .ok m' →
      (∀ s ∈ xs, s < n) ∧
      (∀ s ∈ xs, m.get? s = none) ∧
      xs.Nodup ∧
      (∀ s r, m'.get? s = some r ↔
        m.get? s = some r ∨ ∃ (d : Nat) (hd : d < xs.length), xs[d] = s ∧ r = pos + d)
  | [], pos, m, m', h => by
    simp only [buildRankMapAux, Except.ok.injEq] at h
    subst h
    refine ⟨by simp, by simp, List.nodup_nil, by simp⟩
  | s :: rest, pos, m, m', h => by
    rw [buildRankMapAux] at h
    split at h
    · rename_i hlt
      split at h
      · cases h
      · rename_i hnc
        have hnone_s : m.get? s = none := by
          rw [Std.HashMap.get?_eq_getElem?]
          exact Std.HashMap.getElem?_eq_none (by simpa [Std.HashMap.contains_iff_mem] using hnc)
        obtain ⟨hbnd, hnone, hnd, hiff⟩ :=
          buildRankMapAux_spec n rest (pos + 1) (m.insert s pos) m' h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt
          · exact hbnd x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hnone_s
          · have hn := hnone x hx
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hn
            split at hn
            · cases hn
            · rwa [Std.HashMap.get?_eq_getElem?]
        · rw [List.nodup_cons]
          refine ⟨fun hs => ?_, hnd⟩
          have hn := hnone s hs
          simp [Std.HashMap.get?_eq_getElem?] at hn
        · intro x r
          rw [hiff x r, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
            ← Std.HashMap.get?_eq_getElem?]
          by_cases hsx : s = x
          · subst hsx
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hnone_s, reduceCtorEq,
              false_or]
            constructor
            · rintro (rfl | ⟨d, hd, hxd, rfl⟩)
              · exact ⟨0, Nat.zero_lt_succ _, rfl, by omega⟩
              · exact ⟨d + 1, Nat.succ_lt_succ hd, hxd, by omega⟩
            · rintro ⟨d, hd, hxd, rfl⟩
              cases d with
              | zero => exact .inl (by omega)
              | succ d' => exact .inr ⟨d', Nat.lt_of_succ_lt_succ hd, hxd, by omega⟩
          · simp only [beq_false_of_ne hsx, Bool.false_eq_true, ↓reduceIte]
            constructor
            · rintro (hm_x | ⟨d, hd, hxd, rfl⟩)
              · exact .inl hm_x
              · exact .inr ⟨d + 1, Nat.succ_lt_succ hd, hxd, by omega⟩
            · rintro (hm_x | ⟨d, hd, hxd, rfl⟩)
              · exact .inl hm_x
              · cases d with
                | zero => exact absurd hxd hsx
                | succ d' => exact .inr ⟨d', Nat.lt_of_succ_lt_succ hd, hxd, by omega⟩
    · cases h

private theorem checkAllRanksPresent_spec (n : Nat) (ranks : Std.HashMap Nat Nat) (k : Nat)
    (h : checkAllRanksPresent n ranks k = .ok ()) :
    ∀ s, k ≤ s → s < n → ranks.contains s = true := by
  unfold checkAllRanksPresent at h
  split at h
  · split at h
    · rename_i hlt hc
      intro s hks hsn
      rcases Nat.eq_or_lt_of_le hks with rfl | hgt
      · exact hc
      · exact checkAllRanksPresent_spec n ranks (k + 1) h s hgt hsn
    · cases h
  · rename_i hge
    intro s hks hsn; omega
termination_by n - k

private theorem buildRankMap_spec {n : Nat} {order : Array Nat} {ranks : Std.HashMap Nat Nat}
    (h : buildRankMap n order = .ok ranks) :
    order.size = n ∧
    order.toList.Nodup ∧
    (∀ s, s < n ↔ s ∈ order.toList) ∧
    (∀ s r, ranks.get? s = some r ↔ ∃ hr : r < order.size, order[r] = s) := by
  unfold buildRankMap at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hsz : order.size = n
  · simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : buildRankMapAux n order.toList 0 {} with
    | error _ => rw [hb] at h; cases h
    | ok rm =>
      rw [hb] at h; dsimp only at h
      cases hc : checkAllRanksPresent n rm 0 with
      | error _ => rw [hc] at h; cases h
      | ok u =>
        cases u
        rw [hc] at h
        cases Except.ok.inj h
        obtain ⟨hbnd, _, hnd, hiff⟩ := buildRankMapAux_spec n order.toList 0 {} ranks hb
        have hpres := checkAllRanksPresent_spec n ranks 0 hc
        have hiff' : ∀ s r, ranks.get? s = some r ↔ ∃ hr : r < order.size, order[r] = s := by
          intro s r
          rw [hiff s r]
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty,
            reduceCtorEq, false_or, Nat.zero_add, Array.length_toList, Array.getElem_toList]
          exact ⟨fun ⟨d, hd, hds, hdr⟩ => by subst hdr; exact ⟨hd, hds⟩,
            fun ⟨hr, hrs⟩ => ⟨r, hr, hrs, rfl⟩⟩
        refine ⟨hsz, hnd, fun s => ⟨fun hsn => ?_, hbnd s⟩, hiff'⟩
        have hmem : s ∈ ranks := Std.HashMap.contains_iff_mem.mp (hpres s (Nat.zero_le _) hsn)
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hmem)
        obtain ⟨hlt, heq⟩ := (hiff' s r).mp (by rwa [Std.HashMap.get?_eq_getElem?])
        rw [← heq]
        exact Array.getElem_mem_toList hlt
  · simp [bne_iff_ne.mpr hsz] at h

private theorem insertAddrSet_mem :
    ∀ (xs : List Address) (s : Std.HashSet Address) (a : Address),
      (insertAddrSet xs s).contains a = true ↔ s.contains a = true ∨ a ∈ xs
  | [], s, a => by simp [insertAddrSet]
  | x :: rest, s, a => by
    rw [insertAddrSet, insertAddrSet_mem rest (s.insert x) a, Std.HashSet.contains_insert,
      Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | hs) | hr)
      · exact .inr (.inl rfl)
      · exact .inl hs
      · exact .inr (.inr hr)
    · rintro (hs | (rfl | hr))
      · exact .inl (.inr hs)
      · exact .inl (.inl rfl)
      · exact .inr hr

private theorem checkAllInOwnerMap_spec (ownerOf : Std.HashMap Address Nat) :
    ∀ (xs : List Address),
      checkAllInOwnerMap ownerOf xs = .ok () →
      ∀ a ∈ xs, ∃ k, ownerOf.get? a = some k
  | [], _, _, ha => nomatch ha
  | x :: rest, h, a, ha => by
    rw [checkAllInOwnerMap] at h
    split at h
    · rename_i hc
      rcases List.mem_cons.mp ha with rfl | ha
      · have hm : a ∈ ownerOf := Std.HashMap.contains_iff_mem.mp hc
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hm)
        exact ⟨k, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      · exact checkAllInOwnerMap_spec ownerOf rest h a ha
    · cases h

private theorem checkAllInAddrSet_spec (idx : Nat) (allowed : Std.HashSet Address) :
    ∀ (xs : List Address),
      checkAllInAddrSet idx allowed xs = .ok () →
      ∀ a ∈ xs, allowed.contains a = true
  | [], _, _, ha => nomatch ha
  | x :: rest, h, a, ha => by
    rw [checkAllInAddrSet] at h
    split at h
    · rename_i hc
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hc
      · exact checkAllInAddrSet_spec idx allowed rest h a ha
    · cases h

private theorem claimInList_eq_true_iff (c : Ix.Claim) :
    ∀ xs : List Ix.Claim, claimInList c xs = true ↔ c ∈ xs
  | [] => by simp [claimInList]
  | x :: xs => by
    rw [claimInList, Bool.or_eq_true, beq_iff_eq, claimInList_eq_true_iff c xs, List.mem_cons]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

private theorem checkNoDupClaims_spec :
    ∀ xs : List Ix.Claim, checkNoDupClaims xs = .ok () → xs.Nodup
  | [], _ => List.nodup_nil
  | c :: rest, h => by
    rw [checkNoDupClaims] at h
    split at h
    · cases h
    · rename_i hnot
      rw [List.nodup_cons]
      exact ⟨fun hm => hnot ((claimInList_eq_true_iff c rest).mpr hm),
        checkNoDupClaims_spec rest h⟩

/-! ## 1. Aggregate-root verdict soundness -/

/-- **Soundness of `checkAggregateRootWithInertPure`:** acceptance guarantees that
`claim = .checkEnv envCtx rep.root none`, `rep.covered` is non-empty, `rep.root` is
the exact Merkle root of `Aggr.subjectTreeFor env manifest? structuralAbove rep.covered`
(and equals `Aggr.canonicalRoot rep.covered` when `manifest? = none`), and
`(rep.covered, rep.excluded)` is the exact disjoint partition of `env.consts` into
claimable constants (`IxVM.ClaimHarness.claimableConstsWithInert env inert`) and
constants with valid exclusion reasons. -/
theorem checkAggregateRootWithInertPure_sound
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {envCtx : Ix.ClaimContext} {claim : Ix.Claim}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : Aggr.CoverageReport}
    (h : checkAggregateRootWithInertPure env inert envCtx claim manifest? structuralAbove = .ok rep) :
    claim = .checkEnv envCtx rep.root none ∧
    Aggr.coverageWithInert env inert manifest? structuralAbove = .ok rep ∧
    0 < rep.covered.size ∧
    Aggr.subjectTreeFor env manifest? structuralAbove rep.covered = .ok rep.tree ∧
    rep.root = Aggr.treeRoot rep.tree ∧
    (Aggr.treeLeaves rep.tree).Nodup ∧
    (Aggr.treeLeaves rep.tree).Perm rep.covered.toList ∧
    (manifest? = none →
      Aggr.canonicalRoot rep.covered = some rep.root ∧
      Aggr.treeLeaves rep.tree = rep.covered.toList) ∧
    (∀ a, a ∈ env.consts ↔
      a ∈ rep.covered.toList ∨ ∃ why, (a, why) ∈ rep.excluded.toList) ∧
    (∀ a why, a ∈ rep.covered.toList → (a, why) ∉ rep.excluded.toList) ∧
    (∀ a why, (a, why) ∈ rep.excluded.toList → why.Valid env inert a) ∧
    (∀ a, a ∈ rep.covered.toList ↔
      a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList) := by
  unfold checkAggregateRootWithInertPure at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hc : (Aggr.coverageWithInert env inert manifest? structuralAbove).mapError
      formatCoverageError with
  | error _ => rw [hc] at h; cases h
  | ok r =>
    rw [hc] at h; dsimp only at h
    have hcov := except_mapError_eq_ok hc
    by_cases heq : claim = .checkEnv envCtx r.root none
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      obtain ⟨hsubj, hroot, hnd_t, hperm_t, hcan⟩ := coverageWithInert_root hcov
      obtain ⟨hmall, hdisj, _, _, _, _, hexcl_val, hclaim⟩ := coverageWithInert_partition hcov
      exact ⟨heq, hcov, coverageWithInert_covered_pos hcov, hsubj, hroot, hnd_t, hperm_t,
        fun hm => ⟨(hcan hm).2.1, (hcan hm).2.2⟩, hmall, hdisj, hexcl_val, hclaim⟩
    · simp [beq_false_of_ne heq] at h

/-- **Soundness of `checkAggregateRootPure`:** specialization of
`checkAggregateRootWithInertPure_sound` to `Aggr.coverage`
(`IxVM.ClaimHarness.inertUsers env`). -/
theorem checkAggregateRootPure_sound
    {env : Ixon.Env} {envCtx : Ix.ClaimContext} {claim : Ix.Claim}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : Aggr.CoverageReport}
    (h : checkAggregateRootPure env envCtx claim manifest? structuralAbove = .ok rep) :
    claim = .checkEnv envCtx rep.root none ∧
    Aggr.coverage env manifest? structuralAbove = .ok rep ∧
    0 < rep.covered.size ∧
    Aggr.coverageMatchesRoot rep rep.root = true ∧
    (manifest? = none → Aggr.canonicalRoot rep.covered = some rep.root) ∧
    (∀ a, a ∈ (Aggr.treeLeaves rep.tree) ↔
      a ∈ (IxVM.ClaimHarness.claimableConsts env).toList) ∧
    (∀ a, a ∈ env.consts ↔
      a ∈ rep.covered.toList ∨ ∃ why, (a, why) ∈ rep.excluded.toList) ∧
    (∀ a why, (a, why) ∈ rep.excluded.toList →
      why.Valid env (IxVM.ClaimHarness.inertUsers env) a) := by
  obtain ⟨hclaim, hcov, hpos, _, _, _, hperm_t, hcan, hmall, _, hexcl_val, hcl⟩ :=
    checkAggregateRootWithInertPure_sound h
  have hcov' : Aggr.coverage env manifest? structuralAbove = .ok rep := hcov
  refine ⟨hclaim, hcov', hpos, by simp [Aggr.coverageMatchesRoot], fun hm => (hcan hm).1,
    fun a => (hperm_t.mem_iff).trans (hcl a), hmall, hexcl_val⟩

/-- **Soundness of `checkAggregateRootForEnvPure`:** additionally records
`Ix.ClaimContext.ofEnv env false = .ok envCtx`. -/
theorem checkAggregateRootForEnvPure_sound
    {env : Ixon.Env} {claim : Ix.Claim}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {envCtx : Ix.ClaimContext} {rep : Aggr.CoverageReport}
    (h : checkAggregateRootForEnvPure env claim manifest? structuralAbove = .ok (envCtx, rep)) :
    Ix.ClaimContext.ofEnv env false = .ok envCtx ∧
    claim = .checkEnv envCtx rep.root none ∧
    Aggr.coverage env manifest? structuralAbove = .ok rep ∧
    0 < rep.covered.size ∧
    (manifest? = none → Aggr.canonicalRoot rep.covered = some rep.root) ∧
    (∀ a, a ∈ (Aggr.treeLeaves rep.tree) ↔
      a ∈ (IxVM.ClaimHarness.claimableConsts env).toList) := by
  unfold checkAggregateRootForEnvPure checkAggregateRootForEnvWithInertPure at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hc : (Aggr.coverageWithInert env (IxVM.ClaimHarness.inertUsers env)
      manifest? structuralAbove).mapError formatCoverageError with
  | error _ => rw [hc] at h; cases h
  | ok r =>
    rw [hc] at h; dsimp only at h
    cases hctx : Ix.ClaimContext.ofEnv env false with
    | error _ => rw [hctx] at h; cases h
    | ok c =>
      rw [hctx] at h; dsimp only at h
      by_cases heq : claim = .checkEnv c r.root none
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsub : checkAggregateRootPure env c claim manifest? structuralAbove = .ok r := by
          unfold checkAggregateRootPure checkAggregateRootWithInertPure
          simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          rw [hc]; dsimp only
          simp [heq]
        obtain ⟨hcl, hcov, hpos, _, hcan, hleaves, _, _⟩ := checkAggregateRootPure_sound hsub
        exact ⟨rfl, hcl, hcov, hpos, hcan, hleaves⟩
      · simp [beq_false_of_ne heq] at h

/-! ## 2. Manifest partition and shard-DAG soundness -/

/-- Exact in-environment outgoing frontier of shard `k` under `owned` and `edges`:
constants stored in `env.consts` reachable along one edge in `edges` from a constant
owned by shard `k`, excluding constants owned by shard `k` itself. -/
def shardFrontier (env : Ixon.Env) (owned : Array (Array Address))
    (edges : Std.HashMap Address (Array Address)) (k : Nat) (x : Address) : Prop :=
  ∃ a, a ∈ (owned.getD k #[]).toList ∧
    x ∈ (edges.getD a #[]).toList ∧
    x ∈ env.consts ∧
    x ∉ (owned.getD k #[]).toList

/-- Soundness of `partitionOwnedWithInertPure`: zero unparsed constants, non-empty
claimable set, disjoint duplicate-free per-shard ownership, and exact partition of
`IxVM.ClaimHarness.claimableConstsWithInert env inert`. -/
theorem partitionOwnedWithInertPure_sound
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {shards owned : Array (Array Address)}
    (h : partitionOwnedWithInertPure env inert shards = .ok owned) :
    0 < shards.size ∧
    owned.size = shards.size ∧
    (∃ (k : Nat) (hk : k < owned.size), 0 < owned[k].size) ∧
    (∀ a lc, (a, lc) ∈ env.consts.toList →
      ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c) ∧
    (∀ k (hk : k < owned.size), owned[k].toList.Nodup) ∧
    (∀ k₁ (h₁ : k₁ < owned.size) k₂ (h₂ : k₂ < owned.size) a,
      a ∈ owned[k₁].toList → a ∈ owned[k₂].toList → k₁ = k₂) ∧
    (∀ a, a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList ↔
      ∃ (k : Nat) (hk : k < owned.size), a ∈ owned[k].toList) := by
  unfold partitionOwnedWithInertPure at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hsh_empty : shards.isEmpty = true
  · simp [hsh_empty] at h
  · have hsh_pos : 0 < shards.size := by
      cases hs : shards.size with
      | zero => exact absurd (by simp [Array.isEmpty, hs]) hsh_empty
      | succ _ => exact Nat.zero_lt_succ _
    simp only [Bool.eq_false_iff.mpr hsh_empty, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : (Aggr.decodeAndCollectOutside env.consts.toList [] {}).mapError formatCoverageError with
    | error _ => rw [hd] at h; cases h
    | ok decRes =>
      rw [hd] at h; dsimp only at h
      have hd_ok := except_mapError_eq_ok hd
      obtain ⟨hdec_keys, hdec_parsed⟩ :=
        decodeAndCollectOutside_parsed env.consts.toList [] decRes.1 {} decRes.2 hd_ok
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hdec_keys
      cases hp : Aggr.partitionConsts (Aggr.inertRoleMap env)
          (Ix.ClaimContext.nativeEvalAxiomAddrs env) inert decRes.2 decRes.1 [] [] with
      | mk rc re =>
        rw [hp] at h; dsimp only at h
        cases hrc : rc with
        | nil => simp [hrc] at h
        | cons p0 rest0 =>
          simp only [hrc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : (Aggr.buildBlockIndex shards).mapError formatCoverageError with
          | error _ => rw [hb] at h; cases h
          | ok blockToShard =>
            rw [hb] at h; dsimp only at h
            have hb_ok := except_mapError_eq_ok hb
            obtain ⟨_, _, hblk_iff⟩ := buildBlockIndex_spec hb_ok
            have hblk_bnd : ∀ a j, blockToShard.get? a = some j →
                j < (Array.replicate shards.size ([] : List Address)).size := fun a j hj => by
              simpa [Array.size_replicate] using ((hblk_iff a j).mp hj).1
            cases ha : (Aggr.assignCoveredToShards blockToShard (p0 :: rest0)
                (Array.replicate shards.size [])).mapError formatCoverageError with
            | error _ => rw [ha] at h; cases h
            | ok ownedRaw =>
              rw [ha] at h
              cases Except.ok.inj h
              have ha_ok := except_mapError_eq_ok ha
              obtain ⟨hsz_raw, hcov_raw, hmem_raw⟩ :=
                assignCoveredToShards_spec blockToShard (p0 :: rest0)
                  (Array.replicate shards.size []) ownedRaw hblk_bnd ha_ok
              simp only [Array.size_replicate] at hsz_raw hcov_raw hmem_raw
              -- Recover `Aggr.coverageWithInert env inert none 0 = .ok rep` to reuse `coverageWithInert_partition`.
              let covList := Aggr.sortDedupList ((p0 :: rest0).map Prod.fst)
              have hcov_ne : covList ≠ [] := by
                intro h0
                have := (sortDedupList_eq_nil_iff _).mp h0
                simp at this
              have hcov_ne_b : covList.isEmpty = false := by
                cases hcl : covList with
                | nil => exact absurd hcl hcov_ne
                | cons _ _ => rfl
              obtain ⟨t0, ht0⟩ := reduceTrees_exists_some (covList.map .leaf)
                (fun h0 => hcov_ne (List.map_eq_nil_iff.mp h0))
              have hcov_ok : ∃ rep : Aggr.CoverageReport,
                  Aggr.coverageWithInert env inert none 0 = .ok rep ∧
                  rep.covered = covList.toArray := by
                refine ⟨{
                  covered := covList.toArray
                  excluded := (Aggr.sortEntriesByAddr re).toArray
                  tree := t0
                  root := Aggr.treeRoot t0
                  userAxioms := Aggr.sortDedupAddrs (Ix.ClaimContext.userAxioms env)
                  summary := Aggr.computeSummary env.consts.size covList.toArray.size
                    (Aggr.sortEntriesByAddr re)
                    (Aggr.sortDedupAddrs (Ix.ClaimContext.userAxioms env)).size
                }, ?_, rfl⟩
                unfold Aggr.coverageWithInert
                simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                rw [hd_ok]; dsimp only
                rw [hp]; dsimp only
                simp only [hrc]
                change (if covList.isEmpty = true then Except.error _
                  else match Aggr.canonicalTreeOfSorted covList with
                    | none => Except.error _
                    | some tree => Except.ok _) = Except.ok _
                have hcan0 : Aggr.canonicalTreeOfSorted covList = some t0 := ht0
                rw [hcov_ne_b, hcan0]; rfl
              obtain ⟨rep, hrep_ok, hrep_cov⟩ := hcov_ok
              have hclaim_iff := (coverageWithInert_partition hrep_ok).2.2.2.2.2.2.2
              rw [hrep_cov] at hclaim_iff
              -- `(p0 :: rest0).map Prod.fst` is `Nodup`, so each address carries a unique owner.
              have hnd_dec : (decRes.1.map Prod.fst).Nodup := by
                rw [hdec_keys, Std.HashMap.map_fst_toList_eq_keys]
                exact Std.HashMap.distinct_keys.imp fun hx => ne_of_beq_false hx
              have hperm_rc := partitionConsts_nodup_cov (Aggr.inertRoleMap env)
                (Ix.ClaimContext.nativeEvalAxiomAddrs env) inert decRes.2 decRes.1 [] (p0 :: rest0)
                [] re (by rwa [← hrc])
              simp only [List.map_nil, List.nil_append] at hperm_rc
              have hnd_rc : ((p0 :: rest0).map Prod.fst).Nodup := by
                rw [hperm_rc.nodup_iff]
                have hsub : ((decRes.1.filter fun p =>
                    (Aggr.classifyConst (Aggr.inertRoleMap env)
                      (Ix.ClaimContext.nativeEvalAxiomAddrs env) inert decRes.2 p.1 p.2).isNone).map Prod.fst).Sublist
                    (decRes.1.map Prod.fst) := (List.filter_sublist).map Prod.fst
                exact hnd_dec.sublist hsub
              have hpair_uniq : ∀ (ps : List (Address × Address)), (ps.map Prod.fst).Nodup →
                  ∀ {a o₁ o₂}, (a, o₁) ∈ ps → (a, o₂) ∈ ps → o₁ = o₂ := by
                intro ps
                induction ps with
                | nil => intro _ _ _ _ h1; cases h1
                | cons q qs ih =>
                  intro hnd a o₁ o₂ h1 h2
                  rw [List.map_cons, List.nodup_cons] at hnd
                  rcases List.mem_cons.mp h1 with h1e | h1' <;>
                    rcases List.mem_cons.mp h2 with h2e | h2'
                  · cases h1e; cases h2e; rfl
                  · cases h1e; exact absurd (List.mem_map.mpr ⟨(a, o₂), h2', rfl⟩) hnd.1
                  · cases h2e; exact absurd (List.mem_map.mpr ⟨(a, o₁), h1', rfl⟩) hnd.1
                  · exact ih hnd.2 h1' h2'
              have hsz_out : (ownedRaw.map fun xs => (Aggr.sortDedupList xs).toArray).size =
                  shards.size := by simp [hsz_raw]
              have hmem_out : ∀ (k : Nat) (hk : k < shards.size) (a : Address),
                  a ∈ (ownedRaw[k]'(by omega)) ↔ ∃ o, (a, o) ∈ p0 :: rest0 ∧ blockToShard.get? o = some k := by
                intro k hk a
                have hm := hmem_raw k hk a
                simpa [Array.getD, hsz_raw, hk] using hm
              obtain ⟨k0, hk0, hbk0⟩ := hcov_raw p0.1 p0.2 List.mem_cons_self
              refine ⟨hsh_pos, hsz_out, ?_, hdec_parsed, ?_, ?_, ?_⟩
              · refine ⟨k0, by omega, ?_⟩
                simp only [Array.getElem_map, List.size_toArray]
                have hmem0 : p0.1 ∈ Aggr.sortDedupList (ownedRaw[k0]'(by omega)) := by
                  rw [mem_sortDedupList, hmem_out k0 hk0 p0.1]
                  exact ⟨p0.2, List.mem_cons_self, hbk0⟩
                exact List.length_pos_of_mem hmem0
              · intro k hk
                simp only [Array.getElem_map, List.toList_toArray]
                exact nodup_sortDedupList _
              · intro k₁ h₁ k₂ h₂ a ha₁ ha₂
                simp only [Array.getElem_map, List.toList_toArray, mem_sortDedupList] at ha₁ ha₂
                obtain ⟨o₁, ho₁, hbo₁⟩ := (hmem_out k₁ (by omega) a).mp ha₁
                obtain ⟨o₂, ho₂, hbo₂⟩ := (hmem_out k₂ (by omega) a).mp ha₂
                cases hpair_uniq (p0 :: rest0) hnd_rc ho₁ ho₂
                rw [hbo₁, Option.some.injEq] at hbo₂
                exact hbo₂
              · intro a
                rw [← hclaim_iff a]
                simp only [covList, mem_sortDedupList, List.mem_map]
                constructor
                · rintro ⟨⟨a', o⟩, hao, rfl⟩
                  obtain ⟨k, hk, hbk⟩ := hcov_raw a' o hao
                  refine ⟨k, by omega, ?_⟩
                  simp only [Array.getElem_map, List.toList_toArray, mem_sortDedupList]
                  exact (hmem_out k hk a').mpr ⟨o, hao, hbk⟩
                · rintro ⟨k, hk, hak⟩
                  simp only [Array.getElem_map, List.toList_toArray, mem_sortDedupList] at hak
                  obtain ⟨o, hao, _⟩ := (hmem_out k (by omega) a).mp hak
                  exact ⟨(a, o), hao, rfl⟩

private theorem checkEdgeListDischarged_spec (env : Ixon.Env)
    (ownerOf : Std.HashMap Address Nat) (ranks : Std.HashMap Nat Nat)
    (shardIdx curRank : Nat) :
    ∀ (es : List Address),
      checkEdgeListDischarged env ownerOf ranks shardIdx curRank es = .ok () →
      ∀ e ∈ es, e ∈ env.consts →
        ownerOf.get? e = some shardIdx ∨
        ∃ j rj, ownerOf.get? e = some j ∧ ranks.get? j = some rj ∧ rj < curRank
  | [], _, _, he, _ => nomatch he
  | x :: rest, h, e, he, hmem => by
    rw [checkEdgeListDischarged] at h
    split at h
    · rename_i hnot
      rcases List.mem_cons.mp he with rfl | he
      · have hc : env.consts.contains e = true := Std.HashMap.contains_iff_mem.mpr hmem
        simp [hc] at hnot
      · exact checkEdgeListDischarged_spec env ownerOf ranks shardIdx curRank rest h e he hmem
    · cases ho : ownerOf.get? x with
      | none => rw [ho] at h; cases h
      | some j =>
        rw [ho] at h; dsimp only at h
        by_cases hjs : j = shardIdx
        · simp only [hjs, beq_self_eq_true, ↓reduceIte] at h
          rcases List.mem_cons.mp he with rfl | he
          · exact .inl (by rwa [hjs] at ho)
          · exact checkEdgeListDischarged_spec env ownerOf ranks shardIdx curRank rest h e he hmem
        · simp only [beq_false_of_ne hjs, Bool.false_eq_true, ↓reduceIte] at h
          cases hr : ranks.get? j with
          | none => rw [hr] at h; cases h
          | some rj =>
            rw [hr] at h; dsimp only at h
            split at h
            · rename_i hlt
              rcases List.mem_cons.mp he with rfl | he
              · exact .inr ⟨j, rj, ho, hr, hlt⟩
              · exact checkEdgeListDischarged_spec env ownerOf ranks shardIdx curRank rest h e he hmem
            · cases h

private theorem checkOwnedListEdgesDischarged_spec (env : Ixon.Env)
    (edges : Std.HashMap Address (Array Address))
    (ownerOf : Std.HashMap Address Nat) (ranks : Std.HashMap Nat Nat)
    (shardIdx curRank : Nat) :
    ∀ (xs : List Address),
      checkOwnedListEdgesDischarged env edges ownerOf ranks shardIdx curRank xs = .ok () →
      ∀ a ∈ xs, ∀ e ∈ (edges.getD a #[]).toList, e ∈ env.consts →
        ownerOf.get? e = some shardIdx ∨
        ∃ j rj, ownerOf.get? e = some j ∧ ranks.get? j = some rj ∧ rj < curRank
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: rest, h, a, ha, e, he, hmem => by
    rw [checkOwnedListEdgesDischarged] at h
    simp only [bind, Except.bind] at h
    cases hc : checkEdgeListDischarged env ownerOf ranks shardIdx curRank (edges.getD x #[]).toList with
    | error _ => rw [hc] at h; cases h
    | ok u =>
      cases u; rw [hc] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact checkEdgeListDischarged_spec env ownerOf ranks shardIdx curRank _ hc e he hmem
      · exact checkOwnedListEdgesDischarged_spec env edges ownerOf ranks shardIdx curRank
          rest h a ha e he hmem

private theorem checkAllOwnedEdgesDischarged_spec (env : Ixon.Env)
    (owned : Array (Array Address)) (edges : Std.HashMap Address (Array Address))
    (ownerOf : Std.HashMap Address Nat) (ranks : Std.HashMap Nat Nat) (k : Nat)
    (h : checkAllOwnedEdgesDischarged env owned edges ownerOf ranks k = .ok ()) :
    ∀ i (hi : i < owned.size), k ≤ i →
      ∃ ri, ranks.get? i = some ri ∧
        ∀ a ∈ owned[i].toList, ∀ e ∈ (edges.getD a #[]).toList, e ∈ env.consts →
          ownerOf.get? e = some i ∨
          ∃ j rj, ownerOf.get? e = some j ∧ ranks.get? j = some rj ∧ rj < ri := by
  unfold checkAllOwnedEdgesDischarged at h
  split at h
  · rename_i hk
    cases hr : ranks.get? k with
    | none => rw [hr] at h; cases h
    | some rk =>
      rw [hr] at h
      simp only [bind, Except.bind] at h
      cases hc : checkOwnedListEdgesDischarged env edges ownerOf ranks k rk owned[k].toList with
      | error _ => rw [hc] at h; cases h
      | ok u =>
        cases u; rw [hc] at h
        intro i hi hki
        rcases Nat.eq_or_lt_of_le hki with rfl | hgt
        · exact ⟨rk, hr, checkOwnedListEdgesDischarged_spec env edges ownerOf ranks k rk _ hc⟩
        · exact checkAllOwnedEdgesDischarged_spec env owned edges ownerOf ranks (k + 1) h i hi hgt
  · rename_i hge
    intro i hi hki; omega
termination_by owned.size - k

/-- **Soundness of `checkShardDagWithInertPure`:** acceptance guarantees:
1. `partitionOwnedWithInertPure env inert shards = .ok owned` (non-empty `shards`,
   at least one non-empty shard, zero unparsed constants within `Ixon.loadMaxDepth`,
   disjoint duplicate-free ownership partitioning `claimableConstsWithInert env inert`);
2. `Ix.Shard.isValidShardTopoOrder` and `Ix.Shard.shardPartitionDagOk = true` hold
   for `deps := Ix.Shard.shardDepsOf shards.size owned edges`, and `ShardDepRel deps`
   is both acyclic and well-founded;
3. `order` is a duplicate-free permutation of `0 .. shards.size - 1`; and
4. reindexing by `order` satisfies `Aggr.InorderDischarged` over `shardFrontier` with
   empty root assumptions (`rootA := fun _ => False`). -/
theorem checkShardDagWithInertPure_acyclic_and_topo
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {shards : Array (Array Address)}
    {edges : Std.HashMap Address (Array Address)}
    {order : Array Nat}
    (h : checkShardDagWithInertPure env inert shards edges = .ok order) :
    ∃ owned,
      partitionOwnedWithInertPure env inert shards = .ok owned ∧
      0 < shards.size ∧
      owned.size = shards.size ∧
      order.size = shards.size ∧
      (∃ (k : Nat) (hk : k < owned.size), 0 < owned[k].size) ∧
      (∀ a lc, (a, lc) ∈ env.consts.toList →
        ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c) ∧
      Ix.Shard.isValidShardTopoOrder (Ix.Shard.shardDepsOf shards.size owned edges) order = true ∧
      Ix.Shard.shardPartitionDagOk shards.size owned edges = true ∧
      (∀ i, ¬ Ix.Shard.ShardDepPath (Ix.Shard.shardDepsOf shards.size owned edges) i i) ∧
      WellFounded (fun j i => Ix.Shard.ShardDepRel (Ix.Shard.shardDepsOf shards.size owned edges) i j) ∧
      (∀ k (hk : k < owned.size), owned[k].toList.Nodup) ∧
      (∀ k₁ (h₁ : k₁ < owned.size) k₂ (h₂ : k₂ < owned.size) a,
        a ∈ owned[k₁].toList → a ∈ owned[k₂].toList → k₁ = k₂) ∧
      (∀ a, a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList ↔
        ∃ (k : Nat) (hk : k < owned.size), a ∈ owned[k].toList) ∧
      order.toList.Nodup ∧
      (∀ k, k < shards.size ↔ k ∈ order.toList) ∧
      Aggr.InorderDischarged
        (fun k a => a ∈ (owned.getD k #[]).toList)
        (shardFrontier env owned edges)
        order.toList
        (fun a => a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList)
        (fun _ => False) := by
  unfold checkShardDagWithInertPure at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hp : partitionOwnedWithInertPure env inert shards with
  | error _ => rw [hp] at h; cases h
  | ok owned =>
    rw [hp] at h; dsimp only at h
    cases ho : (Aggr.buildBlockIndex owned).mapError formatCoverageError with
    | error _ => rw [ho] at h; cases h
    | ok ownerOf =>
      rw [ho] at h; dsimp only at h
      cases hf : Ix.Shard.findShardTopoOrder (Ix.Shard.shardDepsOf shards.size owned edges) with
      | none => rw [hf] at h; cases h
      | some ord =>
        rw [hf] at h; dsimp only at h
        cases hr : buildRankMap shards.size ord with
        | error _ => rw [hr] at h; cases h
        | ok ranks =>
          rw [hr] at h; dsimp only at h
          cases he : checkAllOwnedEdgesDischarged env owned edges ownerOf ranks 0 with
          | error _ => rw [he] at h; cases h
          | ok u =>
            cases u; rw [he] at h
            cases Except.ok.inj h
            obtain ⟨hsh_pos, hsz_own, hne_own, hparsed, hnd_own, hdisj_own, hpart_own⟩ :=
              partitionOwnedWithInertPure_sound hp
            obtain ⟨_, _, hown_iff⟩ := buildBlockIndex_spec (except_mapError_eq_ok ho)
            obtain ⟨hsz_ord, hnd_ord, hperm_ord, hrank_iff⟩ := buildRankMap_spec hr
            have hedges := checkAllOwnedEdgesDischarged_spec env owned edges ownerOf ranks 0 he
            have hinorder : Aggr.InorderDischarged
                (fun k a => a ∈ (owned.getD k #[]).toList)
                (shardFrontier env owned edges)
                order.toList
                (fun a => a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList)
                (fun _ => False) := by
              refine ⟨?_, fun _ hx => hx.elim, ?_⟩
              · intro a
                rw [hpart_own a]
                constructor
                · rintro ⟨k, hk, hak⟩
                  refine ⟨k, (hperm_ord k).mp (by omega), ?_⟩
                  simpa [Array.getD, hk] using hak
                · rintro ⟨k, hk_mem, hak⟩
                  have hk : k < owned.size := by have := (hperm_ord k).mpr hk_mem; omega
                  exact ⟨k, hk, by simpa [Array.getD, hk] using hak⟩
              · intro i hi x ⟨a, ha_in, he_in, hx_env, hx_not⟩
                have hi_ord : i < order.size := by simpa using hi
                let s := order.toList[i]
                have hs_eq : order[i] = s := rfl
                have hs_lt_sh : s < shards.size := (hperm_ord s).mpr (List.getElem_mem hi)
                have hs_lt : s < owned.size := by omega
                have hgd : owned.getD s #[] = owned[s] := by simp [Array.getD, hs_lt]
                have ha_s : a ∈ owned[s].toList := by rwa [← hgd]
                obtain ⟨rs, hrs, hstep⟩ := hedges s hs_lt (Nat.zero_le _)
                have hrs_eq : rs = i := by
                  have := (hrank_iff s i).mpr ⟨hi_ord, hs_eq⟩
                  rw [hrs, Option.some.injEq] at this
                  exact this
                subst hrs_eq
                rcases hstep a ha_s x he_in hx_env with hself | ⟨t, rt, hot, hrt, hlt⟩
                · obtain ⟨_, hxs⟩ := (hown_iff x s).mp hself
                  exact (hx_not (by rwa [hgd])).elim
                · obtain ⟨ht_lt, hxt⟩ := (hown_iff x t).mp hot
                  obtain ⟨hrt_lt, hort⟩ := (hrank_iff t rt).mp hrt
                  refine .inr ⟨rt, hlt, ?_⟩
                  simpa [Array.getD, ht_lt, hort] using hxt
            exact ⟨owned, rfl, hsh_pos, hsz_own, hsz_ord, hne_own, hparsed,
              Ix.Shard.findShardTopoOrder_valid hf,
              by simp [Ix.Shard.shardPartitionDagOk, hf],
              Ix.Shard.findShardTopoOrder_acyclic hf,
              Ix.Shard.findShardTopoOrder_wellFounded hf,
              hnd_own, hdisj_own, hpart_own, hnd_ord, hperm_ord, hinorder⟩

/-- **Soundness of `checkShardDagPure`:** specialization of
`checkShardDagWithInertPure_acyclic_and_topo` to `IxVM.ClaimHarness.inertUsers env`. -/
theorem checkShardDagPure_acyclic_and_topo
    {env : Ixon.Env} {shards : Array (Array Address)}
    {edges : Std.HashMap Address (Array Address)} {order : Array Nat}
    (h : checkShardDagPure env shards edges = .ok order) :
    ∃ owned,
      partitionOwnedWithInertPure env (IxVM.ClaimHarness.inertUsers env) shards = .ok owned ∧
      0 < shards.size ∧
      owned.size = shards.size ∧
      order.size = shards.size ∧
      (∃ (k : Nat) (hk : k < owned.size), 0 < owned[k].size) ∧
      Ix.Shard.isValidShardTopoOrder (Ix.Shard.shardDepsOf shards.size owned edges) order = true ∧
      Ix.Shard.shardPartitionDagOk shards.size owned edges = true ∧
      (∀ i, ¬ Ix.Shard.ShardDepPath (Ix.Shard.shardDepsOf shards.size owned edges) i i) ∧
      WellFounded (fun j i => Ix.Shard.ShardDepRel (Ix.Shard.shardDepsOf shards.size owned edges) i j) ∧
      (∀ k (hk : k < owned.size), owned[k].toList.Nodup) ∧
      (∀ k₁ (h₁ : k₁ < owned.size) k₂ (h₂ : k₂ < owned.size) a,
        a ∈ owned[k₁].toList → a ∈ owned[k₂].toList → k₁ = k₂) ∧
      (∀ a, a ∈ (IxVM.ClaimHarness.claimableConsts env).toList ↔
        ∃ (k : Nat) (hk : k < owned.size), a ∈ owned[k].toList) ∧
      order.toList.Nodup ∧
      (∀ k, k < shards.size ↔ k ∈ order.toList) ∧
      Aggr.InorderDischarged
        (fun k a => a ∈ (owned.getD k #[]).toList)
        (shardFrontier env owned edges)
        order.toList
        (fun a => a ∈ (IxVM.ClaimHarness.claimableConsts env).toList)
        (fun _ => False) := by
  obtain ⟨owned, hp, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    checkShardDagWithInertPure_acyclic_and_topo h
  exact ⟨owned, hp, h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-! ## 3. Prepared shard-claim coverage bridge -/

private theorem checkShardEntriesList_spec (envCtx : Ix.ClaimContext)
    (coveredSet : Std.HashSet Address) :
    ∀ (xs : List ShardClaimEntry) (idx : Nat),
      checkShardEntriesList envCtx coveredSet xs idx = .ok () →
      ∀ e ∈ xs,
        e.ctx = envCtx ∧
        0 < e.owned.size ∧
        (∃ ownedRoot, Aggr.canonicalRoot e.owned = some ownedRoot ∧
          e.claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot e.asm)) ∧
        (∀ a ∈ e.owned.toList, coveredSet.contains a = true)
  | [], _, _, _, he => nomatch he
  | entry :: rest, idx, h, e, he => by
    rw [checkShardEntriesList] at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hctx : entry.ctx = envCtx
    · simp only [hctx, beq_self_eq_true, ↓reduceIte] at h
      cases hr : Aggr.canonicalRoot entry.owned with
      | none => rw [hr] at h; cases h
      | some ownedRoot =>
        rw [hr] at h; dsimp only at h
        by_cases hcl : entry.claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot entry.asm)
        · simp only [hcl, beq_self_eq_true, ↓reduceIte] at h
          cases ha : checkAllInAddrSet idx coveredSet entry.owned.toList with
          | error _ => rw [ha] at h; cases h
          | ok u =>
            cases u; rw [ha] at h
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨hctx, canonicalRoot_eq_some_imp_pos hr, ⟨ownedRoot, hr, hcl⟩,
                checkAllInAddrSet_spec idx coveredSet _ ha⟩
            · exact checkShardEntriesList_spec envCtx coveredSet rest (idx + 1) h e he
        · simp [beq_false_of_ne hcl] at h
    · simp [beq_false_of_ne hctx] at h

private theorem checkAssumptionsDischargedList_spec (ownerOf : Std.HashMap Address Nat)
    (ranks : Std.HashMap Nat Nat) (shardIdx curRank : Nat) :
    ∀ (xs : List Address),
      checkAssumptionsDischargedList ownerOf ranks shardIdx curRank xs = .ok () →
      ∀ x ∈ xs, ∃ j rj, ownerOf.get? x = some j ∧ ranks.get? j = some rj ∧ rj < curRank
  | [], _, _, hx => nomatch hx
  | a :: rest, h, x, hx => by
    rw [checkAssumptionsDischargedList] at h
    cases ho : ownerOf.get? a with
    | none => rw [ho] at h; cases h
    | some j =>
      rw [ho] at h; dsimp only at h
      cases hr : ranks.get? j with
      | none => rw [hr] at h; cases h
      | some rj =>
        rw [hr] at h; dsimp only at h
        split at h
        · rename_i hlt
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨j, rj, ho, hr, hlt⟩
          · exact checkAssumptionsDischargedList_spec ownerOf ranks shardIdx curRank rest h x hx
        · cases h

private theorem checkAllEntryAsmDischarged_spec (entries : Array ShardClaimEntry)
    (ownerOf : Std.HashMap Address Nat) (ranks : Std.HashMap Nat Nat) (k : Nat)
    (h : checkAllEntryAsmDischarged entries ownerOf ranks k = .ok ()) :
    ∀ i (hi : i < entries.size), k ≤ i →
      ∃ ri, ranks.get? i = some ri ∧
        ∀ x ∈ entries[i].asm.toList,
          ∃ j rj, ownerOf.get? x = some j ∧ ranks.get? j = some rj ∧ rj < ri := by
  unfold checkAllEntryAsmDischarged at h
  split at h
  · rename_i hk
    cases hr : ranks.get? k with
    | none => rw [hr] at h; cases h
    | some rk =>
      rw [hr] at h
      simp only [bind, Except.bind] at h
      cases hc : checkAssumptionsDischargedList ownerOf ranks k rk entries[k].asm.toList with
      | error _ => rw [hc] at h; cases h
      | ok u =>
        cases u; rw [hc] at h
        intro i hi hki
        rcases Nat.eq_or_lt_of_le hki with rfl | hgt
        · exact ⟨rk, hr, checkAssumptionsDischargedList_spec ownerOf ranks k rk _ hc⟩
        · exact checkAllEntryAsmDischarged_spec entries ownerOf ranks (k + 1) h i hi hgt
  · rename_i hge
    intro i hi hki; omega
termination_by entries.size - k

/-- **Soundness of `checkPartitionClaimCoverageWithInertPure`:** acceptance guarantees
that `entries` is non-empty, shares `envCtx`, commits to exact canonical owned and
assumption Merkle roots, has duplicate-free claims and pairwise-disjoint duplicate-free
owners, covers `rep.covered` (hence `claimableConstsWithInert env inert`) exactly, and
admits a valid acyclic topological order `order` satisfying `Aggr.InorderDischarged`
with empty root assumptions (`rootA := fun _ => False`). -/
theorem checkPartitionClaimCoverageWithInertPure_sound
    {env : Ixon.Env} {inert : Std.HashSet Address} {envCtx : Ix.ClaimContext}
    {entries : Array ShardClaimEntry} {rep : Aggr.CoverageReport} {order : Array Nat}
    (h : checkPartitionClaimCoverageWithInertPure env inert envCtx entries = .ok (rep, order)) :
    Aggr.coverageWithInert env inert none 0 = .ok rep ∧
    0 < entries.size ∧
    order.size = entries.size ∧
    (entries.map (·.claim)).toList.Nodup ∧
    (∀ i (hi : i < entries.size),
      entries[i].ctx = envCtx ∧
      0 < entries[i].owned.size ∧
      ∃ ownedRoot, Aggr.canonicalRoot entries[i].owned = some ownedRoot ∧
        entries[i].claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot entries[i].asm)) ∧
    (∀ i (hi : i < entries.size), entries[i].owned.toList.Nodup) ∧
    (∀ i₁ (h₁ : i₁ < entries.size) i₂ (h₂ : i₂ < entries.size) a,
      a ∈ entries[i₁].owned.toList → a ∈ entries[i₂].owned.toList → i₁ = i₂) ∧
    (∀ a, a ∈ rep.covered.toList ↔
      ∃ (i : Nat) (hi : i < entries.size), a ∈ entries[i].owned.toList) ∧
    (∀ a, a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList ↔
      ∃ (i : Nat) (hi : i < entries.size), a ∈ entries[i].owned.toList) ∧
    order.toList.Nodup ∧
    (∀ i, i < entries.size ↔ i ∈ order.toList) ∧
    (∃ ownerOf,
      Ix.Shard.isValidShardTopoOrder (asmDepsOf ownerOf entries) order = true ∧
      (∀ i, ¬ Ix.Shard.ShardDepPath (asmDepsOf ownerOf entries) i i) ∧
      WellFounded (fun j i => Ix.Shard.ShardDepRel (asmDepsOf ownerOf entries) i j)) ∧
    Aggr.InorderDischarged
      (fun i a => a ∈ (entries.getD i default).owned.toList)
      (fun i a => a ∈ (entries.getD i default).asm.toList)
      order.toList
      (fun a => a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList)
      (fun _ => False) := by
  unfold checkPartitionClaimCoverageWithInertPure at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hc : (Aggr.coverageWithInert env inert none 0).mapError formatCoverageError with
  | error _ => rw [hc] at h; cases h
  | ok r =>
    rw [hc] at h; dsimp only at h
    have hcov := except_mapError_eq_ok hc
    by_cases hempty : entries.isEmpty = true
    · simp [hempty] at h
    · have hpos : 0 < entries.size := by
        cases hs : entries.size with
        | zero => exact absurd (by simp [Array.isEmpty, hs]) hempty
        | succ _ => exact Nat.zero_lt_succ _
      simp only [Bool.eq_false_iff.mpr hempty, Bool.false_eq_true, ↓reduceIte] at h
      cases he : checkShardEntriesList envCtx (insertAddrSet r.covered.toList {}) entries.toList 0 with
      | error _ => rw [he] at h; cases h
      | ok u =>
        cases u; rw [he] at h; dsimp only at h
        cases hndc : checkNoDupClaims (entries.map (·.claim)).toList with
        | error _ => rw [hndc] at h; cases h
        | ok u =>
          cases u; rw [hndc] at h; dsimp only at h
          cases hb : (Aggr.buildBlockIndex (entries.map (·.owned))).mapError formatCoverageError with
          | error _ => rw [hb] at h; cases h
          | ok ownerOf =>
            rw [hb] at h; dsimp only at h
            cases hca : checkAllInOwnerMap ownerOf r.covered.toList with
            | error _ => rw [hca] at h; cases h
            | ok u =>
              cases u; rw [hca] at h; dsimp only at h
              cases hf : Ix.Shard.findShardTopoOrder (asmDepsOf ownerOf entries) with
              | none => rw [hf] at h; cases h
              | some ord =>
                rw [hf] at h; dsimp only at h
                cases hrm : buildRankMap entries.size ord with
                | error _ => rw [hrm] at h; cases h
                | ok ranks =>
                  rw [hrm] at h; dsimp only at h
                  cases hasm : checkAllEntryAsmDischarged entries ownerOf ranks 0 with
                  | error _ => rw [hasm] at h; cases h
                  | ok u =>
                    cases u; rw [hasm] at h
                    cases Except.ok.inj h
                    have hent := checkShardEntriesList_spec envCtx
                      (insertAddrSet rep.covered.toList {}) entries.toList 0 he
                    obtain ⟨hnd_own, hdisj_own, hown_iff⟩ :=
                      buildBlockIndex_spec (except_mapError_eq_ok hb)
                    have hall_in := checkAllInOwnerMap_spec ownerOf rep.covered.toList hca
                    obtain ⟨hsz_ord, hnd_ord, hperm_ord, hrank_iff⟩ := buildRankMap_spec hrm
                    have hasm_s := checkAllEntryAsmDischarged_spec entries ownerOf ranks 0 hasm
                    have hcov_iff_claim := (coverageWithInert_partition hcov).2.2.2.2.2.2.2
                    have hcov_iff_own : ∀ a, a ∈ rep.covered.toList ↔
                        ∃ (i : Nat) (hi : i < entries.size), a ∈ entries[i].owned.toList := by
                      intro a
                      constructor
                      · intro ha
                        obtain ⟨k, hk⟩ := hall_in a ha
                        obtain ⟨hk_lt, hak⟩ := (hown_iff a k).mp hk
                        exact ⟨k, by simpa using hk_lt, by simpa using hak⟩
                      · rintro ⟨i, hi, hai⟩
                        have hset := (hent entries[i] (Array.getElem_mem_toList hi)).2.2.2 a hai
                        rw [insertAddrSet_mem] at hset
                        simpa using hset
                    have hclaim_iff_own : ∀ a,
                        a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList ↔
                        ∃ (i : Nat) (hi : i < entries.size), a ∈ entries[i].owned.toList :=
                      fun a => (hcov_iff_claim a).symm.trans (hcov_iff_own a)
                    have hinorder : Aggr.InorderDischarged
                        (fun i a => a ∈ (entries.getD i default).owned.toList)
                        (fun i a => a ∈ (entries.getD i default).asm.toList)
                        order.toList
                        (fun a => a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList)
                        (fun _ => False) := by
                      refine ⟨?_, fun _ hx => hx.elim, ?_⟩
                      · intro a
                        rw [hclaim_iff_own a]
                        constructor
                        · rintro ⟨i, hi, hai⟩
                          exact ⟨i, (hperm_ord i).mp hi, by simpa [Array.getD, hi] using hai⟩
                        · rintro ⟨i, hi_mem, hai⟩
                          have hi := (hperm_ord i).mpr hi_mem
                          exact ⟨i, hi, by simpa [Array.getD, hi] using hai⟩
                      · intro p hp x hx
                        have hp_ord : p < order.size := by simpa using hp
                        let s := order.toList[p]
                        have hs_lt : s < entries.size := (hperm_ord s).mpr (List.getElem_mem hp)
                        have hgd : entries.getD s default = entries[s] := by simp [Array.getD, hs_lt]
                        have hx_s : x ∈ entries[s].asm.toList := by rwa [← hgd]
                        obtain ⟨rs, hrs, hstep⟩ := hasm_s s hs_lt (Nat.zero_le _)
                        have hrs_eq : rs = p := by
                          have := (hrank_iff s p).mpr ⟨hp_ord, rfl⟩
                          rw [hrs, Option.some.injEq] at this
                          exact this
                        subst hrs_eq
                        obtain ⟨t, rt, hot, hrt, hlt⟩ := hstep x hx_s
                        obtain ⟨ht_lt', hxt'⟩ := (hown_iff x t).mp hot
                        have ht_lt : t < entries.size := by simpa using ht_lt'
                        have hxt : x ∈ entries[t].owned.toList := by simpa using hxt'
                        obtain ⟨_, hort⟩ := (hrank_iff t rt).mp hrt
                        refine .inr ⟨rt, hlt, ?_⟩
                        simpa [Array.getD, ht_lt, hort] using hxt
                    exact ⟨hcov, hpos, hsz_ord, checkNoDupClaims_spec _ hndc,
                      fun i hi => by
                        have h' := hent entries[i] (Array.getElem_mem_toList hi)
                        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩,
                      fun i hi => by
                        have hnd' := hnd_own i (by simpa using hi)
                        rwa [Array.getElem_map] at hnd',
                      fun i₁ h₁ i₂ h₂ a ha₁ ha₂ =>
                        hdisj_own i₁ (by simpa using h₁) i₂ (by simpa using h₂) a
                          (by simpa using ha₁) (by simpa using ha₂),
                      hcov_iff_own, hclaim_iff_own, hnd_ord, hperm_ord,
                      ⟨ownerOf, Ix.Shard.findShardTopoOrder_valid hf,
                        Ix.Shard.findShardTopoOrder_acyclic hf,
                        Ix.Shard.findShardTopoOrder_wellFounded hf⟩,
                      hinorder⟩

/-- **Soundness of `checkPartitionClaimCoveragePure`:** specialization of
`checkPartitionClaimCoverageWithInertPure_sound` to `IxVM.ClaimHarness.inertUsers env`. -/
theorem checkPartitionClaimCoveragePure_sound
    {env : Ixon.Env} {envCtx : Ix.ClaimContext}
    {entries : Array ShardClaimEntry} {rep : Aggr.CoverageReport} {order : Array Nat}
    (h : checkPartitionClaimCoveragePure env envCtx entries = .ok (rep, order)) :
    Aggr.coverage env none 0 = .ok rep ∧
    0 < entries.size ∧
    order.size = entries.size ∧
    (∀ a, a ∈ (IxVM.ClaimHarness.claimableConsts env).toList ↔
      ∃ (i : Nat) (hi : i < entries.size), a ∈ entries[i].owned.toList) ∧
    (∀ i₁ (h₁ : i₁ < entries.size) i₂ (h₂ : i₂ < entries.size) a,
      a ∈ entries[i₁].owned.toList → a ∈ entries[i₂].owned.toList → i₁ = i₂) ∧
    Aggr.InorderDischarged
      (fun i a => a ∈ (entries.getD i default).owned.toList)
      (fun i a => a ∈ (entries.getD i default).asm.toList)
      order.toList
      (fun a => a ∈ (IxVM.ClaimHarness.claimableConsts env).toList)
      (fun _ => False) := by
  obtain ⟨hcov, hpos, hsz, _, _, _, hdisj, _, hpart, _, _, _, hord⟩ :=
    checkPartitionClaimCoverageWithInertPure_sound h
  exact ⟨hcov, hpos, hsz, hpart, hdisj, hord⟩

/-! ## 4. Post-decode proof-set verdict soundness -/

private theorem checkBindingPairing_spec {bindingTable? : Option Address}
    {claim : Ix.Claim} {isShrunk isCompressed : Bool}
    {admitBindingProof? : Option Address}
    (h : checkBindingPairing bindingTable? claim isShrunk isCompressed admitBindingProof? = .ok ()) :
    ∀ tbl, bindingTable? = some tbl →
      isShrunk = false ∧
      isCompressed = false ∧
      admitBindingProof? = some tbl ∧
      ∃ cctx, Ix.Claim.context? claim = some cctx ∧
        cctx.literalClass = false ∧
        cctx.binding = tbl ∧
        (∃ x a, claim = .check cctx x a ∨ claim = .checkEnv cctx x a) := by
  intro tbl htbl
  subst htbl
  unfold checkBindingPairing at h
  cases isShrunk <;> cases isCompressed
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    cases claim with
    | check ctx x a =>
      simp only at h
      cases hlit : ctx.literalClass
      · simp only [hlit, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : ctx.binding = tbl
        · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hab : admitBindingProof? = some tbl
          · exact ⟨rfl, rfl, hab, ctx, rfl, hlit, hb, x, a, .inl rfl⟩
          · simp [bne_iff_ne.mpr hab] at h
        · simp [bne_iff_ne.mpr hb] at h
      · simp [hlit] at h
    | checkEnv ctx x a =>
      simp only at h
      cases hlit : ctx.literalClass
      · simp only [hlit, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : ctx.binding = tbl
        · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hab : admitBindingProof? = some tbl
          · exact ⟨rfl, rfl, hab, ctx, rfl, hlit, hb, x, a, .inr rfl⟩
          · simp [bne_iff_ne.mpr hab] at h
        · simp [bne_iff_ne.mpr hb] at h
      · simp [hlit] at h
    | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
      cases h
  · simp at h
  · simp at h
  · simp at h

private def SubmittedValid (expectedList : List Ix.Claim) (deferOutput multiShard : Bool)
    (bindingTable? : Option Address) (s : SubmittedShardProof) (adm : Admitted) : Prop :=
  s.claim ∈ expectedList ∧
  s.verified = true ∧
  s.isCompressed = false ∧
  ¬ (deferOutput = true ∧ multiShard = true ∧ s.isShrunk = true) ∧
  s.admitCtx.claim = s.claim ∧
  s.admitCtx.assumptionsDischarged = deferOutput ∧
  ClaimPolicy.admitPure s.admitCtx = .ok adm ∧
  checkBindingPairing bindingTable? s.claim s.isShrunk s.isCompressed s.admitCtx.bindingProof = .ok ()

private theorem checkPartitionProofSetAux_spec
    (expectedList : List Ix.Claim) (deferOutput multiShard : Bool)
    (bindingTable? : Option Address) :
    ∀ (xs : List SubmittedShardProof) (covRev covOut : List Ix.Claim)
      (admRev admOut : List Admitted),
      checkPartitionProofSetAux expectedList deferOutput multiShard bindingTable?
        xs covRev admRev = .ok (covOut, admOut) →
      covRev.Nodup →
      covOut = covRev.reverse ++ xs.map (·.claim) ∧
      admOut.length = admRev.length + xs.length ∧
      covOut.Nodup ∧
      (∀ (j : Nat) (hj : j < xs.length),
        ∃ (hj' : admRev.length + j < admOut.length),
          SubmittedValid expectedList deferOutput multiShard bindingTable?
            xs[j] admOut[admRev.length + j])
  | [], covRev, covOut, admRev, admOut, h, hnd => by
    simp only [checkPartitionProofSetAux, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp, List.nodup_reverse.mpr hnd, fun _ hj => nomatch hj⟩
  | s :: rest, covRev, covOut, admRev, admOut, h, hnd => by
    rw [checkPartitionProofSetAux] at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hmem : s.claim ∈ expectedList
    · have hmemB := (claimInList_eq_true_iff s.claim expectedList).mpr hmem
      simp only [hmemB, ↓reduceIte] at h
      by_cases hdup : s.claim ∈ covRev
      · simp [(claimInList_eq_true_iff s.claim covRev).mpr hdup] at h
      · have hdupB : claimInList s.claim covRev = false :=
          Bool.eq_false_iff.mpr fun ht => hdup ((claimInList_eq_true_iff s.claim covRev).mp ht)
        simp only [hdupB, Bool.false_eq_true, ↓reduceIte] at h
        cases hcmp : s.isCompressed
        · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h
          cases hshr : (s.isShrunk && deferOutput && multiShard)
          · simp only [hshr, Bool.false_eq_true, ↓reduceIte] at h
            cases hbp : checkBindingPairing bindingTable? s.claim s.isShrunk false
                s.admitCtx.bindingProof with
            | error _ => rw [hbp] at h; cases h
            | ok u =>
              cases u; rw [hbp] at h; dsimp only at h
              by_cases hac : s.admitCtx.claim = s.claim
              · simp only [hac, beq_self_eq_true, ↓reduceIte] at h
                by_cases had : s.admitCtx.assumptionsDischarged = deferOutput
                · simp only [had, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                  cases hadm : ClaimPolicy.admitPure s.admitCtx with
                  | error _ => rw [hadm] at h; cases h
                  | ok adm =>
                    rw [hadm] at h; dsimp only at h
                    cases hver : s.verified
                    · simp [hver] at h
                    · simp only [hver, ↓reduceIte] at h
                      have hnd' : (s.claim :: covRev).Nodup := List.nodup_cons.mpr ⟨hdup, hnd⟩
                      obtain ⟨hcov, hlen, hnd_out, hall⟩ :=
                        checkPartitionProofSetAux_spec expectedList deferOutput multiShard
                          bindingTable? rest (s.claim :: covRev) covOut (adm :: admRev) admOut h hnd'
                      have hhead_adm : ∀ (ys : List SubmittedShardProof)
                          (cr co : List Ix.Claim) (ar ao : List Admitted),
                          checkPartitionProofSetAux expectedList deferOutput multiShard
                            bindingTable? ys cr ar = .ok (co, ao) →
                          ∃ suffix, ao = ar.reverse ++ suffix := by
                        intro ys
                        induction ys with
                        | nil =>
                          intro cr co ar ao hy
                          simp only [checkPartitionProofSetAux, Except.ok.injEq, Prod.mk.injEq] at hy
                          exact ⟨[], by simpa using hy.2.symm⟩
                        | cons y yt ihy =>
                          intro cr co ar ao hy
                          rw [checkPartitionProofSetAux] at hy
                          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
                          split at hy
                          · split at hy
                            · cases hy
                            · split at hy
                              · cases hy
                              · split at hy
                                · cases hy
                                · cases h1 : checkBindingPairing bindingTable? y.claim y.isShrunk
                                      y.isCompressed y.admitCtx.bindingProof with
                                  | error _ => rw [h1] at hy; cases hy
                                  | ok u1 =>
                                    cases u1; rw [h1] at hy; dsimp only at hy
                                    split at hy
                                    · split at hy
                                      · cases hy
                                      · cases h2 : ClaimPolicy.admitPure y.admitCtx with
                                        | error _ => rw [h2] at hy; cases hy
                                        | ok adm1 =>
                                          rw [h2] at hy; dsimp only at hy
                                          split at hy
                                          · obtain ⟨suf, hsuf⟩ := ihy _ _ _ _ hy
                                            exact ⟨adm1 :: suf, by simpa [List.append_assoc] using hsuf⟩
                                          · cases hy
                                    · cases hy
                          · cases hy
                      obtain ⟨suf, hsuf⟩ := hhead_adm rest _ _ _ _ h
                      have hno_shr : ¬ (deferOutput = true ∧ multiShard = true ∧ s.isShrunk = true) := by
                        rintro ⟨h1, h2, h3⟩; simp [h1, h2, h3] at hshr
                      refine ⟨by simpa [List.append_assoc] using hcov,
                        by simp only [List.length_cons] at hlen ⊢; omega, hnd_out, ?_⟩
                      intro j hj
                      cases j with
                      | zero =>
                        have hj' : admRev.length + 0 < admOut.length := by
                          simp only [List.length_cons] at hlen ⊢; omega
                        refine ⟨hj', ?_⟩
                        have hat : admOut[admRev.length + 0] = adm := by
                          have h1 : admOut = admRev.reverse ++ (adm :: suf) := by
                            simpa [List.append_assoc] using hsuf
                          simp [h1]
                        have hhead : (s :: rest)[0] = s := rfl
                        have hbp' : checkBindingPairing bindingTable? s.claim s.isShrunk
                            s.isCompressed s.admitCtx.bindingProof = .ok () := by
                          rw [hcmp]; exact hbp
                        rw [hat, hhead]
                        exact ⟨hmem, hver, hcmp, hno_shr, hac, had, hadm, hbp'⟩
                      | succ j' =>
                        obtain ⟨hjj, hval⟩ := hall j' (Nat.lt_of_succ_lt_succ hj)
                        have hidx : (adm :: admRev).length + j' = admRev.length + (j' + 1) := by
                          simp only [List.length_cons]; omega
                        have hget : admOut[(adm :: admRev).length + j'] =
                            admOut[admRev.length + (j' + 1)]'(hidx ▸ hjj) := by congr 1
                        exact ⟨hidx ▸ hjj, hget ▸ hval⟩
                · simp [bne_iff_ne.mpr had] at h
              · simp [beq_false_of_ne hac] at h
          · simp [hshr] at h
        · simp [hcmp] at h
    · have hmemB : claimInList s.claim expectedList = false :=
        Bool.eq_false_iff.mpr fun ht => hmem ((claimInList_eq_true_iff s.claim expectedList).mp ht)
      simp [hmemB] at h

/-- **Soundness of `checkPartitionProofSetPure`:** acceptance guarantees:
1. `expected` is non-empty and duplicate-free, and `res.deferOutput = isFullPartition`;
2. `res.covered = submitted.map (·.claim)` is a duplicate-free permutation of `expected`,
   inducing an exact bijection (`∃!` in both directions) between `Fin expected.size`
   and `Fin submitted.size`;
3. every submitted proof passed cryptographic verification (`verified = true`), is not
   compressed, is not a shrunk `IXSTARK6` proof when `isFullPartition = true` and
   `1 < expected.size`, passed optional explicit `--binding-proof` pairing, and passed
   `ClaimPolicy.admitPure` (hence `ClaimPolicySound.PolicyAdmits`) with matching claim
   and `assumptionsDischarged = res.deferOutput`. -/
theorem checkPartitionProofSetPure_sound
    {expected : Array Ix.Claim} {submitted : Array SubmittedShardProof}
    {isFullPartition : Bool} {bindingTable? : Option Address}
    {res : VerifiedPartitionSet}
    (h : checkPartitionProofSetPure expected submitted isFullPartition bindingTable? = .ok res) :
    0 < expected.size ∧
    res.deferOutput = isFullPartition ∧
    expected.toList.Nodup ∧
    res.covered.toList.Nodup ∧
    res.covered = submitted.map (·.claim) ∧
    res.admitted.size = submitted.size ∧
    submitted.size = expected.size ∧
    res.covered.toList.Perm expected.toList ∧
    (∀ c, c ∈ res.covered.toList ↔ c ∈ expected.toList) ∧
    (∀ i (hi : i < expected.size),
      ∃! j : Fin submitted.size, submitted[j.1].claim = expected[i]) ∧
    (∀ j (hj : j < submitted.size),
      ∃! i : Fin expected.size, expected[i.1] = submitted[j].claim) ∧
    (∀ j (hj : j < submitted.size),
      submitted[j].verified = true ∧
      submitted[j].isCompressed = false ∧
      ¬ (res.deferOutput = true ∧ 1 < expected.size ∧ submitted[j].isShrunk = true) ∧
      submitted[j].admitCtx.claim = submitted[j].claim ∧
      submitted[j].admitCtx.assumptionsDischarged = res.deferOutput ∧
      (∃ hj' : j < res.admitted.size,
        ClaimPolicy.admitPure submitted[j].admitCtx = .ok res.admitted[j]) ∧
      ClaimPolicySound.PolicyAdmits submitted[j].admitCtx ∧
      (∀ tbl, bindingTable? = some tbl →
        submitted[j].isShrunk = false ∧
        submitted[j].isCompressed = false ∧
        submitted[j].admitCtx.bindingProof = some tbl ∧
        ∃ cctx, Ix.Claim.context? submitted[j].claim = some cctx ∧
          cctx.literalClass = false ∧
          cctx.binding = tbl ∧
          (∃ x a, submitted[j].claim = .check cctx x a ∨
            submitted[j].claim = .checkEnv cctx x a))) := by
  unfold checkPartitionProofSetPure at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hempty : expected.isEmpty = true
  · simp [hempty] at h
  · have hpos : 0 < expected.size := by
      cases hs : expected.size with
      | zero => exact absurd (by simp [Array.isEmpty, hs]) hempty
      | succ _ => exact Nat.zero_lt_succ _
    have hemptyF : expected.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at h
    cases hnd : checkNoDupClaims expected.toList with
    | error _ => rw [hnd] at h; cases h
    | ok u =>
      cases u; rw [hnd] at h; dsimp only at h
      cases haux : checkPartitionProofSetAux expected.toList isFullPartition
          (decide (expected.size > 1)) bindingTable? submitted.toList [] [] with
      | error _ => rw [haux] at h; cases h
      | ok pair =>
        cases pair with | mk covList admList =>
        rw [haux] at h; dsimp only at h
        by_cases hall_cov : expected.all (fun c => claimInList c covList) = true
        · simp only [hall_cov, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hnd_exp := checkNoDupClaims_spec expected.toList hnd
          obtain ⟨hcov_eq, hadm_len, hnd_cov, hvals⟩ :=
            checkPartitionProofSetAux_spec expected.toList isFullPartition
              (decide (expected.size > 1)) bindingTable? submitted.toList [] covList [] admList
              haux List.nodup_nil
          simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at hcov_eq hadm_len hvals
          have hmem_iff : ∀ c, c ∈ covList ↔ c ∈ expected.toList := by
            intro c
            constructor
            · intro hc
              rw [hcov_eq, List.mem_map] at hc
              obtain ⟨s, hs, rfl⟩ := hc
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
              exact (hvals j hj).2.1
            · intro hc
              rw [Array.all_eq_true] at hall_cov
              obtain ⟨i, hi, hic⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hc)
              rw [← hic]
              exact (claimInList_eq_true_iff _ covList).mp (hall_cov i hi)
          have hperm : covList.Perm expected.toList :=
            (List.perm_ext_iff_of_nodup hnd_cov hnd_exp).mpr hmem_iff
          have hsz_sub : submitted.size = expected.size := by
            have hl := hperm.length_eq
            rw [hcov_eq, List.length_map, Array.length_toList, Array.length_toList] at hl
            exact hl
          have hcov_arr : covList.toArray = submitted.map (·.claim) := by
            apply Array.toList_inj.mp
            simp [hcov_eq]
          have hnd_sub : (submitted.toList.map (·.claim)).Nodup := by rwa [← hcov_eq]
          refine ⟨hpos, rfl, hnd_exp, by simpa using hnd_cov, hcov_arr,
            by simpa using hadm_len, hsz_sub, by simpa using hperm,
            by simpa using hmem_iff, ?_, ?_, ?_⟩
          · intro i hi
            have hc : expected[i] ∈ submitted.toList.map (·.claim) := by
              rw [← hcov_eq, hmem_iff]
              exact Array.getElem_mem_toList hi
            obtain ⟨s, hs, hsc⟩ := List.mem_map.mp hc
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
            have hj_s : j < submitted.size := by simpa using hj
            refine ⟨⟨j, hj_s⟩, by simpa using hsc, fun j' hj' => ?_⟩
            apply Fin.ext
            have heq : (submitted.toList.map (·.claim))[j'.1]'(by simp [j'.2]) =
                (submitted.toList.map (·.claim))[j]'(by simp [hj_s]) := by
              simpa [hj'] using hsc.symm
            exact (List.Nodup.getElem_inj_iff hnd_sub).mp heq
          · intro j hj
            have hc : submitted[j].claim ∈ expected.toList := by
              rw [← hmem_iff, hcov_eq, List.mem_map]
              exact ⟨submitted[j], Array.getElem_mem_toList hj, rfl⟩
            obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hc
            have hi_e : i < expected.size := by simpa using hi
            refine ⟨⟨i, hi_e⟩, by simpa using hic, fun i' hi' => ?_⟩
            apply Fin.ext
            have heq : expected.toList[i'.1]'(by simp [i'.2]) =
                expected.toList[i]'(by simp [hi_e]) := by
              simpa [hi'] using hic.symm
            exact (List.Nodup.getElem_inj_iff hnd_exp).mp heq
          · intro j hj
            obtain ⟨hj', hm, hver, hcmp, hnshr, hac, had, hadm, hbp⟩ :=
              hvals j (by simpa using hj)
            simp only [Array.getElem_toList] at hm hver hcmp hnshr hac had hadm hbp
            exact ⟨hver, hcmp,
              fun ⟨h1, h2, h3⟩ => hnshr ⟨h1, decide_eq_true h2, h3⟩,
              hac, had, ⟨by simpa using hj', by simpa using hadm⟩,
              (ClaimPolicySound.admitPure_sound hadm).1,
              checkBindingPairing_spec hbp⟩
        · have hf : expected.all (fun c => claimInList c covList) = false :=
            Bool.eq_false_iff.mpr hall_cov
          simp [hf] at h

/-! ## 5. End-to-end off-circuit partition composition corollaries -/

/-- **End-to-end off-circuit partition composition (with precomputed `inert`):**
combines `checkPartitionClaimCoverageWithInertPure_sound`,
`checkPartitionProofSetPure_sound`, and `Aggr.cut_compose_of_inorder_closed_nonempty`.
Given any monotonic, cut-closed conditional judgment `Holds` satisfied by every
verified, policy-admitted shard `(entries[i].owned, entries[i].asm)`, concludes that
`Holds` holds unconditionally (with empty assumption set `fun _ => False`) over the
entire claimable constant set of `env` under `inert`. -/
theorem offCircuitPartition_cut_compose_withInert_sound
    {env : Ixon.Env} {inert : Std.HashSet Address} {envCtx : Ix.ClaimContext}
    {entries : Array ShardClaimEntry} {submitted : Array SubmittedShardProof}
    {bindingTable? : Option Address} {res : PartitionVerdictResult}
    (h : checkPartitionCoverageWithInertPure env inert envCtx entries submitted bindingTable? = .ok res)
    {Holds : (Address → Prop) → (Address → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    (hShard : ∀ (i : Nat) (hi : i < entries.size) (j : Nat) (hj : j < submitted.size)
      (ownedRoot : Address),
      Aggr.canonicalRoot entries[i].owned = some ownedRoot →
      submitted[j].claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot entries[i].asm) →
      submitted[j].verified = true →
      ClaimPolicySound.PolicyAdmits submitted[j].admitCtx →
      submitted[j].admitCtx.claim = submitted[j].claim →
      (1 < entries.size → submitted[j].isShrunk = false) →
      (∀ tbl, bindingTable? = some tbl →
        submitted[j].admitCtx.bindingProof = some tbl ∧
        envCtx.literalClass = false ∧ envCtx.binding = tbl) →
      Holds (fun a => a ∈ entries[i].owned.toList) (fun a => a ∈ entries[i].asm.toList)) :
    Holds (fun a => a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList)
      (fun _ => False) ∧
    Holds (fun a => a ∈ res.report.covered.toList) (fun _ => False) ∧
    res.proofSet.deferOutput = true ∧
    0 < entries.size ∧
    submitted.size = entries.size := by
  unfold checkPartitionCoverageWithInertPure at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hc : checkPartitionClaimCoverageWithInertPure env inert envCtx entries with
  | error _ => rw [hc] at h; cases h
  | ok pair =>
    cases pair with | mk rep ord =>
    rw [hc] at h; dsimp only at h
    cases hp : checkPartitionProofSetPure (entries.map (·.claim)) submitted true bindingTable? with
    | error _ => rw [hp] at h; cases h
    | ok ps =>
      rw [hp] at h
      cases Except.ok.inj h
      obtain ⟨hcov, hpos, hsz_ord, _, hent, _, _, _, _, _, hperm_ord, _, hinorder⟩ :=
        checkPartitionClaimCoverageWithInertPure_sound hc
      obtain ⟨_, hdefer, _, _, _, _, hsz_sub, _, _, hbij, _, hvals⟩ :=
        checkPartitionProofSetPure_sound hp
      have hne_ord : ord.toList ≠ [] := by
        intro h0
        have hl : ord.size = 0 := by simpa using congrArg List.length h0
        omega
      have hleaves : ∀ i ∈ ord.toList,
          Holds (fun a => a ∈ (entries.getD i default).owned.toList)
            (fun a => a ∈ (entries.getD i default).asm.toList) := by
        intro i hi_mem
        have hi : i < entries.size := (hperm_ord i).mpr hi_mem
        have hi_m : i < (entries.map (·.claim)).size := by simpa using hi
        obtain ⟨j, hj_eq, _⟩ := hbij i hi_m
        have hj_claim : submitted[j.1].claim = entries[i].claim := by simpa using hj_eq
        obtain ⟨_, _, ownedRoot, hroot, hcl_eq⟩ := hent i hi
        obtain ⟨hver, _, hnshr, hac, _, _, hpol, hbp⟩ := hvals j.1 j.2
        have hholds := hShard i hi j.1 j.2 ownedRoot hroot (hj_claim.trans hcl_eq) hver hpol hac
          (fun hlt => by
            cases hs : submitted[j.1].isShrunk
            · rfl
            · exact (hnshr ⟨hdefer, by simpa using hlt, hs⟩).elim)
          (fun tbl htbl => by
            obtain ⟨_, _, habp, cctx, hcctx, hlit, hb, _⟩ := hbp tbl htbl
            rw [hj_claim, hcl_eq] at hcctx
            cases Option.some.inj hcctx
            exact ⟨habp, hlit, hb⟩)
        simpa [Array.getD, hi] using hholds
      have hmain := Aggr.cut_compose_of_inorder_closed_nonempty
        hMono hCut hinorder hne_ord (fun _ hf => hf) hleaves
      have hcov_iff := (coverageWithInert_partition hcov).2.2.2.2.2.2.2
      exact ⟨hmain,
        hMono (fun a ha => (hcov_iff a).mp ha) (fun _ hf => hf) hmain,
        hdefer, hpos, by simpa using hsz_sub⟩

/-- **End-to-end off-circuit partition composition (`checkPartitionCoveragePure`):**
specialization of `offCircuitPartition_cut_compose_withInert_sound` to
`IxVM.ClaimHarness.inertUsers env`. -/
theorem offCircuitPartition_cut_compose_sound
    {env : Ixon.Env} {envCtx : Ix.ClaimContext}
    {entries : Array ShardClaimEntry} {submitted : Array SubmittedShardProof}
    {bindingTable? : Option Address} {res : PartitionVerdictResult}
    (h : checkPartitionCoveragePure env envCtx entries submitted bindingTable? = .ok res)
    {Holds : (Address → Prop) → (Address → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    (hShard : ∀ (i : Nat) (hi : i < entries.size) (j : Nat) (hj : j < submitted.size)
      (ownedRoot : Address),
      Aggr.canonicalRoot entries[i].owned = some ownedRoot →
      submitted[j].claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot entries[i].asm) →
      submitted[j].verified = true →
      ClaimPolicySound.PolicyAdmits submitted[j].admitCtx →
      submitted[j].admitCtx.claim = submitted[j].claim →
      (1 < entries.size → submitted[j].isShrunk = false) →
      (∀ tbl, bindingTable? = some tbl →
        submitted[j].admitCtx.bindingProof = some tbl ∧
        envCtx.literalClass = false ∧ envCtx.binding = tbl) →
      Holds (fun a => a ∈ entries[i].owned.toList) (fun a => a ∈ entries[i].asm.toList)) :
    Holds (fun a => a ∈ (IxVM.ClaimHarness.claimableConsts env).toList)
      (fun _ => False) ∧
    Holds (fun a => a ∈ res.report.covered.toList) (fun _ => False) ∧
    res.proofSet.deferOutput = true ∧
    0 < entries.size ∧
    submitted.size = entries.size :=
  offCircuitPartition_cut_compose_withInert_sound h hMono hCut hShard

/-- **End-to-end semantic partition composition (`BaseExtension`):** instantiates
`offCircuitPartition_cut_compose_sound` on `Ix.Cert.Aggr.ClaimSemantics` /
`BaseExtension` (via `BaseExtension.pair_compose` and
`aggrClaimMeaning_discharge_binding`). When `envCtx.bindingAssumed = true`, a single
`sem.BindingValid envCtx.binding` discharges every shard's binding assumption. When
`Ax = fun _ => False` (no user axioms), `sem.hasBaseEnv` yields a consistent model
containing every claimable constant of `env`. -/
theorem offCircuitPartition_baseExtension_sound
    {Env : Type u} {β γ ι : Type}
    (sem : ClaimSemantics Env Address β γ Address ι)
    (Ax : β → Prop)
    {env : Ixon.Env} {envCtx : Ix.ClaimContext}
    {entries : Array ShardClaimEntry} {submitted : Array SubmittedShardProof}
    {bindingTable? : Option Address} {res : PartitionVerdictResult}
    (h : checkPartitionCoveragePure env envCtx entries submitted bindingTable? = .ok res)
    (hBind : envCtx.bindingAssumed = true → sem.BindingValid envCtx.binding)
    (hShard : ∀ (i : Nat) (hi : i < entries.size) (j : Nat) (hj : j < submitted.size)
      (ownedRoot : Address),
      Aggr.canonicalRoot entries[i].owned = some ownedRoot →
      submitted[j].claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot entries[i].asm) →
      submitted[j].verified = true →
      ClaimPolicySound.PolicyAdmits submitted[j].admitCtx →
      submitted[j].admitCtx.claim = submitted[j].claim →
      (1 < entries.size → submitted[j].isShrunk = false) →
      AggrClaimMeaning sem
        (if envCtx.bindingAssumed then .assumedBinding envCtx.binding else .validated envCtx.binding)
        Ax
        (fun a => a ∈ entries[i].owned.toList)
        (fun a => a ∈ entries[i].asm.toList)
        (fun _ => False) (fun _ => False)) :
    BaseExtension sem envCtx.binding Ax
      (fun a => a ∈ (IxVM.ClaimHarness.claimableConsts env).toList) (fun _ => False) ∧
    ((∀ a, ¬ Ax a) →
      ∃ X : Env, sem.Model envCtx.binding X ∧ sem.Consistent X ∧
        ∀ a, a ∈ (IxVM.ClaimHarness.claimableConsts env).toList →
          sem.Contains envCtx.binding X a) := by
  have hMono : ∀ {S S' A A' : Address → Prop},
      (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      BaseExtension sem envCtx.binding Ax S A →
      BaseExtension sem envCtx.binding Ax S' A' := by
    intro S S' A A' hS hA hB X₀ hM hAx hA'
    obtain ⟨X₁, hExt, hM₁, hCon, hS₁⟩ := hB X₀ hM hAx (fun x hx => hA' x (hA x hx))
    exact ⟨X₁, hExt, hM₁, hCon, fun x hx => hS₁ x (hS x hx)⟩
  have hCut : ∀ {SL AL SR AR : Address → Prop},
      (∀ x, AR x → AL x ∨ SL x) →
      BaseExtension sem envCtx.binding Ax SL AL →
      BaseExtension sem envCtx.binding Ax SR AR →
      BaseExtension sem envCtx.binding Ax (fun x => SL x ∨ SR x) AL :=
    fun hSub hL hR =>
      BaseExtension.pair_compose (fun _ hx => hx) (fun _ hx => hx) hSub
        (fun _ ha => ha) (fun _ ha => ha) hL hR
  have hExt := (offCircuitPartition_cut_compose_sound h
    (Holds := BaseExtension sem envCtx.binding Ax) hMono hCut fun i hi j hj r hr hc hv hp hac hns _ => by
      have hm := hShard i hi j hj r hr hc hv hp hac hns
      cases hba : envCtx.bindingAssumed with
      | false =>
        simp only [hba, Bool.false_eq_true, ↓reduceIte] at hm
        exact hm.2.2
      | true =>
        simp only [hba, ↓reduceIte] at hm
        exact (aggrClaimMeaning_discharge_binding hm (hBind hba)).2.2).1
  refine ⟨hExt, fun hNoAx => ?_⟩
  obtain ⟨X₀, hM₀⟩ := sem.hasBaseEnv envCtx.binding
  obtain ⟨X, _, hM, hCon, hCont⟩ :=
    hExt X₀ hM₀ (fun a ha => (hNoAx a ha).elim) (fun _ hf => hf.elim)
  exact ⟨X, hM, hCon, hCont⟩

/-- **End-to-end semantic partition composition with explicit `--binding-proof`:**
when `bindingTable? = some tbl`, the pure verdict itself establishes
`envCtx.literalClass = false` and `envCtx.binding = tbl`, so `sem.BindingValid tbl`
discharges every shard's assumed binding without any separate equality hypothesis. -/
theorem offCircuitPartition_baseExtension_withBinding_sound
    {Env : Type u} {β γ ι : Type}
    (sem : ClaimSemantics Env Address β γ Address ι)
    (Ax : β → Prop)
    {env : Ixon.Env} {envCtx : Ix.ClaimContext}
    {entries : Array ShardClaimEntry} {submitted : Array SubmittedShardProof}
    {tbl : Address} {res : PartitionVerdictResult}
    (h : checkPartitionCoveragePure env envCtx entries submitted (some tbl) = .ok res)
    (hBind : sem.BindingValid tbl)
    (hShard : ∀ (i : Nat) (hi : i < entries.size) (j : Nat) (hj : j < submitted.size)
      (ownedRoot : Address),
      Aggr.canonicalRoot entries[i].owned = some ownedRoot →
      submitted[j].claim = .checkEnv envCtx ownedRoot (Aggr.canonicalRoot entries[i].asm) →
      submitted[j].verified = true →
      ClaimPolicySound.PolicyAdmits submitted[j].admitCtx →
      submitted[j].admitCtx.claim = submitted[j].claim →
      (1 < entries.size → submitted[j].isShrunk = false) →
      AggrClaimMeaning sem
        (if envCtx.bindingAssumed then .assumedBinding envCtx.binding else .validated envCtx.binding)
        Ax
        (fun a => a ∈ entries[i].owned.toList)
        (fun a => a ∈ entries[i].asm.toList)
        (fun _ => False) (fun _ => False)) :
    envCtx.literalClass = false ∧
    envCtx.binding = tbl ∧
    BaseExtension sem tbl Ax
      (fun a => a ∈ (IxVM.ClaimHarness.claimableConsts env).toList) (fun _ => False) ∧
    ((∀ a, ¬ Ax a) →
      ∃ X : Env, sem.Model tbl X ∧ sem.Consistent X ∧
        ∀ a, a ∈ (IxVM.ClaimHarness.claimableConsts env).toList →
          sem.Contains tbl X a) := by
  have hctx_eq : envCtx.literalClass = false ∧ envCtx.binding = tbl := by
    have h' := h
    unfold checkPartitionCoveragePure checkPartitionCoverageWithInertPure at h'
    simp only [bind, Except.bind, pure, Except.pure] at h'
    cases hc : checkPartitionClaimCoverageWithInertPure env (IxVM.ClaimHarness.inertUsers env)
        envCtx entries with
    | error _ => rw [hc] at h'; cases h'
    | ok pair =>
      rw [hc] at h'; dsimp only at h'
      cases hp : checkPartitionProofSetPure (entries.map (·.claim)) submitted true (some tbl) with
      | error _ => rw [hp] at h'; cases h'
      | ok ps =>
        obtain ⟨_, hpos, _, _, hent, _⟩ := checkPartitionClaimCoverageWithInertPure_sound hc
        obtain ⟨_, _, _, _, _, _, _, _, _, hbij, _, hvals⟩ :=
          checkPartitionProofSetPure_sound hp
        obtain ⟨j, hj_eq, _⟩ := hbij 0 (by simpa using hpos)
        obtain ⟨_, _, ownedRoot, _, hcl_eq⟩ := hent 0 hpos
        obtain ⟨_, _, _, _, _, _, _, hbp⟩ := hvals j.1 j.2
        obtain ⟨_, _, _, cctx, hcctx, hlit, hb, _⟩ := hbp tbl rfl
        have hj_cl : submitted[j.1].claim = entries[0].claim := by simpa using hj_eq
        rw [hj_cl, hcl_eq] at hcctx
        cases Option.some.inj hcctx
        exact ⟨hlit, hb⟩
  obtain ⟨hlit, hbt⟩ := hctx_eq
  obtain ⟨hExt, hMod⟩ := offCircuitPartition_baseExtension_sound sem Ax h
    (fun _ => hbt ▸ hBind) hShard
  rw [hbt] at hExt hMod
  exact ⟨hlit, hbt, hExt, hMod⟩

/-! ## 6. Negative controls -/

/-- Empty `expected` is always rejected by `checkPartitionProofSetPure`. -/
theorem checkPartitionProofSetPure_rejects_empty_expected
    (submitted : Array SubmittedShardProof) (isFullPartition : Bool)
    (bindingTable? : Option Address) :
    ∃ err, checkPartitionProofSetPure #[] submitted isFullPartition bindingTable? = .error err := by
  cases h : checkPartitionProofSetPure #[] submitted isFullPartition bindingTable? with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    have hpos := (checkPartitionProofSetPure_sound h).1
    simp at hpos

/-- Any missing expected shard is rejected by `checkPartitionProofSetPure`. -/
theorem checkPartitionProofSetPure_rejects_missing_shard
    (expected : Array Ix.Claim) (submitted : Array SubmittedShardProof)
    (isFullPartition : Bool) (bindingTable? : Option Address)
    {c : Ix.Claim} (hc : c ∈ expected.toList)
    (hmiss : ∀ s ∈ submitted.toList, s.claim ≠ c) :
    ∃ err, checkPartitionProofSetPure expected submitted isFullPartition bindingTable? = .error err := by
  cases h : checkPartitionProofSetPure expected submitted isFullPartition bindingTable? with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    have hcov := (checkPartitionProofSetPure_sound h).2.2.2.2.1
    have hiff := (checkPartitionProofSetPure_sound h).2.2.2.2.2.2.2.2.1 c
    have hin : c ∈ (submitted.map (·.claim)).toList := by rw [← hcov]; exact hiff.mpr hc
    rw [Array.toList_map, List.mem_map] at hin
    obtain ⟨s, hs, hsc⟩ := hin
    exact (hmiss s hs hsc).elim

/-- Any duplicate claim among submitted proofs is rejected by `checkPartitionProofSetPure`. -/
theorem checkPartitionProofSetPure_rejects_duplicate_claim
    (expected : Array Ix.Claim) (submitted : Array SubmittedShardProof)
    (isFullPartition : Bool) (bindingTable? : Option Address)
    {j₁ j₂ : Nat} (h₁ : j₁ < submitted.size) (h₂ : j₂ < submitted.size)
    (hne : j₁ ≠ j₂) (heq : submitted[j₁].claim = submitted[j₂].claim) :
    ∃ err, checkPartitionProofSetPure expected submitted isFullPartition bindingTable? = .error err := by
  cases h : checkPartitionProofSetPure expected submitted isFullPartition bindingTable? with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    have hnd := (checkPartitionProofSetPure_sound h).2.2.2.1
    have hcov := (checkPartitionProofSetPure_sound h).2.2.2.2.1
    rw [hcov, Array.toList_map] at hnd
    have heq' : (submitted.toList.map (·.claim))[j₁]'(by simp [h₁]) =
        (submitted.toList.map (·.claim))[j₂]'(by simp [h₂]) := by simpa using heq
    exact (hne ((List.Nodup.getElem_inj_iff hnd).mp heq')).elim

/-- Any submitted proof whose claim is not in `expected` is rejected. -/
theorem checkPartitionProofSetPure_rejects_unexpected_claim
    (expected : Array Ix.Claim) (submitted : Array SubmittedShardProof)
    (isFullPartition : Bool) (bindingTable? : Option Address)
    {j : Nat} (hj : j < submitted.size)
    (hnot : submitted[j].claim ∉ expected.toList) :
    ∃ err, checkPartitionProofSetPure expected submitted isFullPartition bindingTable? = .error err := by
  cases h : checkPartitionProofSetPure expected submitted isFullPartition bindingTable? with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    obtain ⟨i, hi_eq, _⟩ := (checkPartitionProofSetPure_sound h).2.2.2.2.2.2.2.2.2.2.1 j hj
    exact (hnot (hi_eq ▸ Array.getElem_mem_toList i.2)).elim

/-- Any submitted proof with `verified = false` is rejected. -/
theorem checkPartitionProofSetPure_rejects_unverified
    (expected : Array Ix.Claim) (submitted : Array SubmittedShardProof)
    (isFullPartition : Bool) (bindingTable? : Option Address)
    {j : Nat} (hj : j < submitted.size) (hunv : submitted[j].verified = false) :
    ∃ err, checkPartitionProofSetPure expected submitted isFullPartition bindingTable? = .error err := by
  cases h : checkPartitionProofSetPure expected submitted isFullPartition bindingTable? with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    have hv := ((checkPartitionProofSetPure_sound h).2.2.2.2.2.2.2.2.2.2.2 j hj).1
    rw [hunv] at hv; cases hv

/-- Any shrunk `IXSTARK6` proof in a multi-shard full-partition run is rejected. -/
theorem checkPartitionProofSetPure_rejects_multiShard_shrunk
    (expected : Array Ix.Claim) (submitted : Array SubmittedShardProof)
    (bindingTable? : Option Address)
    (hmulti : 1 < expected.size)
    {j : Nat} (hj : j < submitted.size) (hshr : submitted[j].isShrunk = true) :
    ∃ err, checkPartitionProofSetPure expected submitted true bindingTable? = .error err := by
  cases h : checkPartitionProofSetPure expected submitted true bindingTable? with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    have hdefer := (checkPartitionProofSetPure_sound h).2.1
    have hnshr := ((checkPartitionProofSetPure_sound h).2.2.2.2.2.2.2.2.2.2.2 j hj).2.2.1
    exact (hnshr ⟨hdefer, hmulti, hshr⟩).elim

/-- Any claim differing from `.checkEnv envCtx rep.root none` is rejected by
`checkAggregateRootWithInertPure`. -/
theorem checkAggregateRootWithInertPure_rejects_mismatch
    (env : Ixon.Env) (inert : Std.HashSet Address)
    (envCtx : Ix.ClaimContext) (claim : Ix.Claim)
    (manifest? : Option Ix.Shard.IxesManifestView) (structuralAbove : Nat)
    (rep : Aggr.CoverageReport)
    (hcov : Aggr.coverageWithInert env inert manifest? structuralAbove = .ok rep)
    (hne : claim ≠ .checkEnv envCtx rep.root none) :
    ∃ err, checkAggregateRootWithInertPure env inert envCtx claim manifest? structuralAbove = .error err := by
  cases h : checkAggregateRootWithInertPure env inert envCtx claim manifest? structuralAbove with
  | error e => exact ⟨e, rfl⟩
  | ok rep' =>
    obtain ⟨hcl, hcov', _⟩ := checkAggregateRootWithInertPure_sound h
    rw [hcov] at hcov'
    cases Except.ok.inj hcov'
    exact (hne hcl).elim

/-- Helper: an `InorderDischarged` list with empty root assumptions rejects a
2-cycle between two leaf indices `s₀, s₁ ∈ leaves` (with `a₀` owned exclusively by
`s₀` and assumed by `s₁`, and `a₁` owned exclusively by `s₁` and assumed by `s₀`). -/
private theorem inorder_rejects_two_cycle
    {subj asm : Nat → Address → Prop} {leaves : List Nat} {rootS : Address → Prop}
    (hord : Aggr.InorderDischarged subj asm leaves rootS (fun _ => False))
    (hnd : leaves.Nodup)
    (huniq : ∀ s₁ s₂ a, subj s₁ a → subj s₂ a → s₁ = s₂)
    {s₀ s₁ : Nat} (hs₀ : s₀ ∈ leaves) (hs₁ : s₁ ∈ leaves)
    {a₀ a₁ : Address}
    (ho₀ : subj s₀ a₀) (ha₀ : asm s₀ a₁)
    (ho₁ : subj s₁ a₁) (ha₁ : asm s₁ a₀) : False := by
  obtain ⟨p₀, hp₀, hlp₀⟩ := List.mem_iff_getElem.mp hs₀
  obtain ⟨p₁, hp₁, hlp₁⟩ := List.mem_iff_getElem.mp hs₁
  rcases hord.discharged_left p₀ hp₀ a₁ (by simpa [hlp₀] using ha₀) with hf | ⟨q₁, hq₁, hsq₁⟩
  · exact hf
  have hq₁_eq : leaves[q₁]'(Nat.lt_trans hq₁ hp₀) = s₁ := huniq _ _ _ hsq₁ ho₁
  have hq₁_p₁ : q₁ = p₁ := (List.Nodup.getElem_inj_iff hnd).mp (hq₁_eq.trans hlp₁.symm)
  rcases hord.discharged_left p₁ hp₁ a₀ (by simpa [hlp₁] using ha₁) with hf | ⟨q₀, hq₀, hsq₀⟩
  · exact hf
  have hq₀_eq : leaves[q₀]'(Nat.lt_trans hq₀ hp₁) = s₀ := huniq _ _ _ hsq₀ ho₀
  have hq₀_p₀ : q₀ = p₀ := (List.Nodup.getElem_inj_iff hnd).mp (hq₀_eq.trans hlp₀.symm)
  omega

/-- A cyclic 2-shard dependency (`a₀ ∈ owned[k₀]` depends on `a₁ ∈ owned[k₁]` and
vice versa, for `k₀ ≠ k₁`) is rejected by `checkShardDagWithInertPure`. -/
theorem checkShardDagWithInertPure_rejects_two_cycle
    (env : Ixon.Env) (inert : Std.HashSet Address)
    (shards owned : Array (Array Address))
    (edges : Std.HashMap Address (Array Address))
    (hp : partitionOwnedWithInertPure env inert shards = .ok owned)
    {k₀ k₁ : Nat} (h₀ : k₀ < owned.size) (h₁ : k₁ < owned.size) (hne : k₀ ≠ k₁)
    {a₀ a₁ : Address}
    (ha₀_own : a₀ ∈ owned[k₀].toList) (ha₁_own : a₁ ∈ owned[k₁].toList)
    (ha₀_env : a₀ ∈ env.consts) (ha₁_env : a₁ ∈ env.consts)
    (he₀₁ : a₁ ∈ (edges.getD a₀ #[]).toList)
    (he₁₀ : a₀ ∈ (edges.getD a₁ #[]).toList) :
    ∃ err, checkShardDagWithInertPure env inert shards edges = .error err := by
  cases h : checkShardDagWithInertPure env inert shards edges with
  | error e => exact ⟨e, rfl⟩
  | ok order =>
    obtain ⟨owned', hp', _, hsz_own, _, _, _, _, _, _, _, _, hdisj, _, hnd_ord, hperm_ord, hinorder⟩ :=
      checkShardDagWithInertPure_acyclic_and_topo h
    rw [hp] at hp'
    cases Except.ok.inj hp'
    have huniq : ∀ s₁ s₂ a,
        a ∈ (owned.getD s₁ #[]).toList → a ∈ (owned.getD s₂ #[]).toList → s₁ = s₂ := by
      intro s₁ s₂ a hs₁ hs₂
      have hlt₁ : s₁ < owned.size := Classical.byContradiction fun hge => by
        simp [Array.getD, hge] at hs₁
      have hlt₂ : s₂ < owned.size := Classical.byContradiction fun hge => by
        simp [Array.getD, hge] at hs₂
      exact hdisj s₁ hlt₁ s₂ hlt₂ a (by simpa [Array.getD, hlt₁] using hs₁)
        (by simpa [Array.getD, hlt₂] using hs₂)
    have hf₀ : shardFrontier env owned edges k₀ a₁ :=
      ⟨a₀, by simpa [Array.getD, h₀] using ha₀_own, he₀₁, ha₁_env,
        fun hm => hne (huniq k₀ k₁ a₁ hm (by simpa [Array.getD, h₁] using ha₁_own))⟩
    have hf₁ : shardFrontier env owned edges k₁ a₀ :=
      ⟨a₁, by simpa [Array.getD, h₁] using ha₁_own, he₁₀, ha₀_env,
        fun hm => hne (huniq k₀ k₁ a₀ (by simpa [Array.getD, h₀] using ha₀_own) hm)⟩
    exact (inorder_rejects_two_cycle hinorder hnd_ord huniq
      ((hperm_ord k₀).mp (by omega)) ((hperm_ord k₁).mp (by omega))
      (by simpa [Array.getD, h₀] using ha₀_own) hf₀
      (by simpa [Array.getD, h₁] using ha₁_own) hf₁).elim

/-- A cyclic 2-shard assumption pair (or self-assumption when `i₀ = i₁`) is rejected
by `checkPartitionClaimCoverageWithInertPure`. -/
theorem checkPartitionClaimCoverageWithInertPure_rejects_two_cycle
    (env : Ixon.Env) (inert : Std.HashSet Address) (envCtx : Ix.ClaimContext)
    (entries : Array ShardClaimEntry)
    {i₀ i₁ : Nat} (h₀ : i₀ < entries.size) (h₁ : i₁ < entries.size)
    {a₀ a₁ : Address}
    (ho₀ : a₀ ∈ entries[i₀].owned.toList) (ha₀ : a₁ ∈ entries[i₀].asm.toList)
    (ho₁ : a₁ ∈ entries[i₁].owned.toList) (ha₁ : a₀ ∈ entries[i₁].asm.toList) :
    ∃ err, checkPartitionClaimCoverageWithInertPure env inert envCtx entries = .error err := by
  cases h : checkPartitionClaimCoverageWithInertPure env inert envCtx entries with
  | error e => exact ⟨e, rfl⟩
  | ok pair =>
    obtain ⟨rep, order⟩ := pair
    obtain ⟨_, _, _, _, _, _, hdisj, _, _, hnd_ord, hperm_ord, _, hinorder⟩ :=
      checkPartitionClaimCoverageWithInertPure_sound h
    have huniq : ∀ s₁ s₂ a,
        a ∈ (entries.getD s₁ default).owned.toList →
        a ∈ (entries.getD s₂ default).owned.toList → s₁ = s₂ := by
      intro s₁ s₂ a hs₁ hs₂
      have hdef_own : (default : ShardClaimEntry).owned = #[] := rfl
      have hlt₁ : s₁ < entries.size := Classical.byContradiction fun hge => by
        simp [Array.getD, hge, hdef_own] at hs₁
      have hlt₂ : s₂ < entries.size := Classical.byContradiction fun hge => by
        simp [Array.getD, hge, hdef_own] at hs₂
      exact hdisj s₁ hlt₁ s₂ hlt₂ a (by simpa [Array.getD, hlt₁] using hs₁)
        (by simpa [Array.getD, hlt₂] using hs₂)
    exact (inorder_rejects_two_cycle hinorder hnd_ord huniq
      ((hperm_ord i₀).mp h₀) ((hperm_ord i₁).mp h₁)
      (by simpa [Array.getD, h₀] using ho₀) (by simpa [Array.getD, h₀] using ha₀)
      (by simpa [Array.getD, h₁] using ho₁) (by simpa [Array.getD, h₁] using ha₁)).elim

/-- Duplicate ownership of a constant across two distinct shards is rejected by
`checkPartitionClaimCoverageWithInertPure`. -/
theorem checkPartitionClaimCoverageWithInertPure_rejects_duplicate_owner
    (env : Ixon.Env) (inert : Std.HashSet Address) (envCtx : Ix.ClaimContext)
    (entries : Array ShardClaimEntry)
    {i₀ i₁ : Nat} (h₀ : i₀ < entries.size) (h₁ : i₁ < entries.size) (hne : i₀ ≠ i₁)
    {a : Address}
    (ho₀ : a ∈ entries[i₀].owned.toList) (ho₁ : a ∈ entries[i₁].owned.toList) :
    ∃ err, checkPartitionClaimCoverageWithInertPure env inert envCtx entries = .error err := by
  cases h : checkPartitionClaimCoverageWithInertPure env inert envCtx entries with
  | error e => exact ⟨e, rfl⟩
  | ok pair =>
    obtain ⟨_, order⟩ := pair
    have hdisj := (checkPartitionClaimCoverageWithInertPure_sound h).2.2.2.2.2.2.1
    exact (hne (hdisj i₀ h₀ i₁ h₁ a ho₀ ho₁)).elim

end Ix.Cert.Cli.PartitionCliSound
