import IxCCAiur.IxVM.ShardCoverage

/-! # Replaying coherence from binding and shard inputs

The owner index starts with the binding verification's environment.
The only input to each replay is the shard itself. Its public claim chooses
the collector and the native-primitive mode. A failed preparation, plan,
kernel step or coherence check rejects the replay.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire WireLift IxonWire ClaimVerify PartitionGlue

private def prepare (s : ShardLeafInput) : Option PreparedKernelClaim :=
  let hdr := parseClaimHeader (byteListOfByteArray s.claimBytes)
  match s.claim with
  | .check .. => prepareCheckStore s.params.index hdr.validator hdr.rest
  | .checkEnv .. => prepareCheckEnvStore s.params.index hdr.validator hdr.rest
  | _ => none

private theorem prepared_build {s : ShardLeafInput} {rt st seeds ds ev pre}
    (h : prepare s = some (.selfContained rt st seeds ds ev pre)) :
    buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, pre) := by
  unfold prepare at h
  dsimp only at h
  split at h
  · unfold prepareCheckStore at h
    dsimp only at h
    repeat' first | contradiction | split at h
    all_goals cases h
    all_goals assumption
  · unfold prepareCheckEnvStore at h
    dsimp only at h
    repeat' first | contradiction | split at h
    all_goals cases h
    all_goals assumption
  · contradiction

private def evaluateSteps (rt : WRoleTable) (st : LoadedEnv) (native : Bool)
    (owners : Index) : Option Index :=
  let ev := resolveEvEntries rt blake3PureWords st rt.evidence
  match planInterleavedLoop rt blake3PureWords st ev.2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := native } [] st.order with
  | none => none
  | some (planned, plan) =>
    let final := mkFinalTrie planned
    let prim := match native with
      | true => primEnableForPlan final plan
      | false => PrimEnable.none
    steps ev.1 (mkFinalEnvWithPrim prim final 0, 0, Env.empty) owners plan

def replayShard (s : ShardLeafInput) (owners : Index) : Option Index :=
  match prepare s with
  | none => none
  | some (.selfContained _ _ _ ds ev pre) =>
    match planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
    | none => none
    | some planned =>
      match declarations pre ev (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) owners ds with
      | none => none
      | some (_, next) => some next
  | some (.compositional rt st _) =>
    let hdr := parseClaimHeader (byteListOfByteArray s.claimBytes)
    evaluateSteps rt st (validatorAllowsNativePrims hdr.validator) owners

theorem replayShard_sound {rt : WRoleTable} {s : ShardLeafInput} {st seeds res}
    {X : Env .anon} {out : Index}
    (actual : ShardCollectorExec rt s st seeds res)
    (h : replayShard s (mkFEnv X) = some out) :
    ∃ Y, out = mkFEnv Y ∧ ShardMove1Step rt st seeds res X Y := by
  let native := validatorAllowsNativePrims (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator
  unfold replayShard at h
  rcases actual with ⟨ds, ev, pre, hp, run, stored⟩ | ⟨hp, run, stored⟩
  · change prepare s = some (.selfContained rt st seeds ds ev pre) at hp
    rw [hp] at h
    dsimp only at h
    split at h
    · contradiction
    rename_i planned plan
    split at h
    · contradiction
    rename_i checked
    cases h
    obtain ⟨_, Y, eq, cover⟩ := declarations_sound checked
    exact ⟨Y, eq, .selfContained ds ev pre planned (prepared_build hp) plan run stored cover⟩
  · change prepare s = some (.compositional rt st seeds) at hp
    rw [hp] at h
    change evaluateSteps rt st native (mkFEnv X) = some out at h
    unfold evaluateSteps at h
    dsimp only at h
    split at h
    · contradiction
    rename_i planned plan build
    obtain ⟨Y, eq, cover⟩ := steps_sound h
    change runInterleavedWith native rt blake3PureWords st = some res at run
    generalize hn : native = n at run build cover
    cases n
    · exact ⟨Y, eq, .compositional false planned plan build run stored cover⟩
    · exact ⟨Y, eq, .compositional true planned plan build run stored cover⟩

def replayShards : Index → List ShardLeafInput → Option Index
  | owners, [] => some owners
  | owners, s :: rest =>
    match replayShard s owners with
    | none => none
    | some next => replayShards next rest

private theorem replayShards_sound {rt : WRoleTable} {b : Address} {shards : List ShardLeafInput}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    {X : Env .anon} {out : Index}
    (actual : List.Forall₂ (fun s ex => ShardPreparedAt rt b s ex.1 ex.2.1 ex.2.2) shards execs)
    (h : replayShards (mkFEnv X) shards = some out) :
    ∃ Y, out = mkFEnv Y ∧ PartitionMove1DAG rt X execs Y := by
  induction actual generalizing X with
  | nil => cases h; exact ⟨X, rfl, .nil _⟩
  | @cons s ex ss es h1 _ ih =>
    rcases ex with ⟨st, seeds, res⟩
    rw [replayShards] at h
    cases step : replayShard s (mkFEnv X) with
    | none => rw [step] at h; contradiction
    | some next =>
      obtain ⟨Z, eq, coverage⟩ := replayShard_sound h1.2.2.2.2.2 step
      rw [step, eq] at h
      obtain ⟨Y, eq', rest⟩ := ih h
      exact ⟨Y, eq', .cons coverage rest⟩

private def initial (p : VerifyParams) (b : Address) : Option Index := do
  let store := p.index
  let rt ← loadRoleTableStore store (digestWordsOfAddress b)
  let st ← collectStoreFuel store rt false false .empty .empty claimWalkFuel
    (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
      (mkWorkItems false (collectEvProofAddrs rt.evidence))) .empty default
  let (ds, ev, pre) ← buildDeclsFromLoaded rt blake3PureWords st
  let (_, env) ← runCertifiedKernelTrie pre ev ds
  return mkFEnv env

/-- Coherence is checked on the same frames as the Binding and typing runs.
This check complements the leaf verdicts in `VerifiedPartition`. -/
def check (p : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Bool :=
  match initial p b with
  | none => false
  | some owners => (replayShards owners shards).isSome

theorem check_sound {p : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    (h : check p b shards = true) : PartitionMove1Closed p b shards := by
  intro rt st ds ev pre res execs witness actual
  obtain ⟨loaded, _, collected, built, run, _⟩ := witness
  have init : initial p b = some (mkFEnv res.2) := by
    simp only [initial, loaded, collected, built, run, bind, Option.bind, pure]
  simp only [check, init] at h
  obtain ⟨out, he⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨Y, _, dag⟩ := replayShards_sound actual he
  exact ⟨Y, dag⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.replayShard_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.check_sound [propext, Classical.choice, Quot.sound]
