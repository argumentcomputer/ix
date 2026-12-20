import IxCCAiur.IxVM.ShardEnvironment
import IxCCAiur.IxVM.TheoremConsumer

/-! # The exact declaration checked by an owning shard

Assumption replay can forget theorem values in the common model. The
owner still checks the full proof from the record. The prefix identifies
the kernel state at that check, including all earlier assumptions.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire WireLift IxonWire ClaimVerify PartitionGlue VerifySemantics
open IxCC.AiurBackend.IxVMCertChain

universe u

abbrev Cursor := FinalEnv .anon × Nat × Env .anon

def BatchChecked (ev : Evidences .anon) (pre : Bool) (start : Cursor)
    (ds : List DeclRec) (d : Declaration .anon) : Prop :=
  ∃ before after atDecl next stop,
    ds = before ++ (d, none) :: after ∧
    checkDeclsTrieFinalLoop claimKernelFuel pre ev start before = .ok atDecl ∧
    checkDeclTrieFinal claimKernelFuel pre ev atDecl d none = .ok next ∧
    checkDeclsTrieFinalLoop claimKernelFuel pre ev next after = .ok stop

private theorem checked {ev : Evidences .anon} {pre : Bool} {start stop : Cursor}
    {ds : List DeclRec} {d : Declaration .anon}
    (ok : checkDeclsTrieFinalLoop claimKernelFuel pre ev start ds = .ok stop)
    (inside : (d, none) ∈ ds) : BatchChecked ev pre start ds d := by
  induction ds generalizing start with
  | nil => cases inside
  | cons head tail ih =>
    rcases head with ⟨cur, rs⟩
    rw [checkDeclsTrieFinalLoop] at ok
    cases h : checkDeclTrieFinal claimKernelFuel pre ev start cur rs with
    | error e => rw [h] at ok; contradiction
    | ok next =>
      rw [h] at ok
      rcases List.mem_cons.mp inside with eq | rest
      · cases eq
        exact ⟨[], tail, start, next, stop, rfl, rfl, h, ok⟩
      obtain ⟨front, back, atDecl, last, out, split, run, check, done⟩ := ih ok rest
      refine ⟨(cur, rs) :: front, back, atDecl, last, out, by rw [split]; rfl, ?_, check, done⟩
      rw [checkDeclsTrieFinalLoop, h]
      exact run

def PlanChecked (ev : Evidences .anon) (start : Cursor)
    (steps : List InterleavedStep) (d : Declaration .anon) : Prop :=
  ∃ front ds pre back atBatch,
    steps = front ++ .owned ds pre :: back ∧
    execInterleavedFinalLoop ev start front = some atBatch ∧
    BatchChecked ev pre atBatch ds d

private theorem checkedPlan {ev : Evidences .anon} {start stop : Cursor}
    {steps : List InterleavedStep} {ds : List DeclRec} {pre : Bool} {d : Declaration .anon}
    (ok : execInterleavedFinalLoop ev start steps = some stop)
    (batch : InterleavedStep.owned ds pre ∈ steps) (inside : (d, none) ∈ ds) :
    PlanChecked ev start steps d := by
  induction steps generalizing start with
  | nil => cases batch
  | cons hd tl ih =>
    rw [execInterleavedFinalLoop.eq_def] at ok
    cases hd with
    | assumed cis =>
      cases h : advanceAssumedListFinal start cis with
      | none => simp only [h] at ok; contradiction
      | some next =>
        simp only [h] at ok
        obtain ⟨front, xs, b, back, atBatch, split, run, done⟩ :=
          ih ok (by simpa using batch)
        refine ⟨.assumed cis :: front, xs, b, back, atBatch, by rw [split]; rfl, ?_, done⟩
        simp only [execInterleavedFinalLoop, h, run]
    | owned xs b =>
      cases h : checkDeclsTrieFinalLoop claimKernelFuel b ev start xs with
      | error e => simp only [h] at ok; contradiction
      | ok next =>
        simp only [h] at ok
        rcases List.mem_cons.mp batch with eq | rest
        · cases eq
          exact ⟨[], ds, pre, tl, start, rfl, rfl, checked h inside⟩
        obtain ⟨front, ys, bp, back, atBatch, split, run, done⟩ := ih ok rest
        refine ⟨.owned xs b :: front, ys, bp, back, atBatch, by rw [split]; rfl, ?_, done⟩
        simp only [execInterleavedFinalLoop, h, run]

def OwnerChecked (rt : WRoleTable) (st : LoadedEnv) (res : FinalEnv .anon × Env .anon)
    (d : Declaration .anon) : Prop :=
  (∃ ds ev pre planned,
    buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, pre) ∧
    runCertifiedKernelTrie pre ev ds = some res ∧
    planDeclsFinalFrom pre KeyTrie.empty Env.empty ds = some planned ∧
    BatchChecked ev pre (mkFinalEnvWith true (mkFinalTrieFrom Env.empty planned) 0, 0, Env.empty) ds d) ∨
  (∃ allow planned steps,
    let er := resolveEvEntries rt blake3PureWords st rt.evidence
    let trie := mkFinalTrie planned
    let prim := match allow with
      | true => primEnableForPlan trie steps
      | false => PrimEnable.none
    runInterleavedWith allow rt blake3PureWords st = some res ∧
    planInterleavedLoop rt blake3PureWords st er.2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allow } [] st.order = some (planned, steps) ∧
    PlanChecked er.1 (mkFinalEnvWithPrim prim trie 0, 0, Env.empty) steps d)


variable {rt : WRoleTable} {st : LoadedEnv} {res : FinalEnv .anon × Env .anon}
    {a : DigestWords} {lc : LoadedConst} {seeds : List DigestWords}
    {d : Declaration .anon} {flag : Bool}

theorem ownerChecked_of_emission
    (run : ShardExec rt st seeds res) (P : Declaration .anon → Prop)
    (single : ∀ ds ev pre, buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, pre) →
      ∃ d, P d ∧ (d, none) ∈ ds)
    (batch : ∀ allow planned steps,
      planInterleavedLoop rt blake3PureWords st
        (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allow } [] st.order = some (planned, steps) →
      ∃ ds pre d, InterleavedStep.owned ds pre ∈ steps ∧ P d ∧ (d, none) ∈ ds) :
    ∃ d, P d ∧ OwnerChecked rt st res d := by
  cases run with
  | selfContained ds ev pre build ran _ =>
    obtain ⟨d, hp, hd⟩ := single _ _ _ build
    have ok := ran
    unfold runCertifiedKernelTrie at ok
    split at ok <;> try contradiction
    rename_i planned plan
    refine ⟨d, hp, .inl ⟨ds, ev, pre, planned, build, ran, plan, ?_⟩⟩
    split at ok <;> try contradiction
    rename_i res' completed
    unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at completed
    dsimp only at completed
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    rename_i ctx lim env loop
    exact checked loop hd
  | compositional allow ran _ =>
    have ok := ran
    unfold runInterleavedWith at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i planned steps plan
    obtain ⟨ds, pre, d, member, hp, hd⟩ := batch allow planned steps plan
    refine ⟨d, hp, .inr ⟨allow, planned, steps, ran, plan, ?_⟩⟩
    cases allow <;> simp only at ok <;> split at ok <;> try contradiction
    all_goals exact checkedPlan (by assumption) member hd

theorem ownerChecked_singleton
    (run : ShardExec rt st seeds res)
    (ordered : a ∈ st.order) (owned : addrSetContains st.assumedSet a = false)
    (found : constTrieLookup st.consts a = some lc)
    (single : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa))
    (read : wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs = some (d, flag)) :
    OwnerChecked rt st res d := by
  suffices h : ∃ d', d' = d ∧ OwnerChecked rt st res d' by
    obtain ⟨_, rfl, done⟩ := h
    exact done
  apply ownerChecked_of_emission run
  · intro ds ev pre build
    obtain ⟨_, _, d', raw, eq, hd⟩ :=
      buildDeclsFromLoaded_emits_owned_singleton build ordered owned found single
    rw [read] at raw
    cases raw
    exact ⟨d', eq, hd⟩
  · intro allow planned steps plan
    obtain ⟨_, _, ds, pre, d', raw, batch, eq, hd⟩ :=
      planInterleavedLoop_emits_owned_singleton plan ordered owned found single
    rw [read] at raw
    cases raw
    exact ⟨ds, pre, d', batch, eq, hd⟩

/-- The exact serialized statement and proof reach the owner. In the
common environment, the theorem at that key denotes a member of the
stored statement for every model and universe assignment. -/
def OwnerSlots (V : Type u) [SetTheory V] (X : Env .anon)
    (rt : WRoleTable) (st : LoadedEnv) (res : FinalEnv .anon × Env .anon)
    (k : Key .anon) (ctx : RootConvCtx) (slot : Nat) (wd : WDef) : Prop :=
  ∃ ty proof storedTy storedProof,
    (convertRootSlotCtx ctx slot wd.typ).toExpr? = some ty ∧
    (convertRootSlotCtx ctx (slot + 1) wd.value).toExpr? = some proof ∧
    OwnerChecked rt st res (.thmDecl ⟨k, levelParamsRange wd.lvls, ty⟩ proof) ∧
    X.find? k = some (.thmInfo ⟨k, levelParamsRange wd.lvls, storedTy⟩ storedProof) ∧
    Rules.Annot 0 ty storedTy ∧ Nonempty (Model V X) ∧
    ∀ (M : Model V X) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
      ∃ T, Denotes M.cval X φ ρ storedTy T ∧ SetTheory.Mem (M.cval k φ) T

abbrev OwnerTheorem (V : Type u) [SetTheory V] (X : Env .anon)
    (rt : WRoleTable) (st : LoadedEnv) (res : FinalEnv .anon × Env .anon)
    (a : DigestWords) (c : WConstant) (wd : WDef) : Prop :=
  OwnerSlots V X rt st res (keyOfAddr rt a) (theoremRootCtx rt st a c) 0 wd

theorem ownerTheorem {V : Type u} [SetTheory V] {X : Env .anon}
    {b : Address} {s : ShardLeafInput} {raw : ByteList} {pc : ParsedWConst} {wd : WDef}
    (model : Nonempty (Model V X)) (prep : ShardPreparedAt rt b s st seeds res)
    (seed : a ∈ seeds) (tied : SeedSingletonByteTied rt st s.params X a)
    (read : s.params.index.readConst a = some raw) (parsed : parseWConstantWithRefs raw = some pc)
    (info : pc.c.info = .defn wd) (kind : wd.kind = .thm) :
    OwnerTheorem V X rt st res a pc.c wd := by
  obtain ⟨lc, _, _, found, read', same, parsed', present⟩ := tied
  rw [read] at read'
  cases read'
  rw [parsed] at parsed'
  cases parsed'
  obtain ⟨owned, _, order⟩ := prep.2.2.1 a seed
  have ordered := order (by unfold Store.absent; rw [(readAuth_sound read).1]; rfl)
  have single : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa) :=
    .inl ⟨wd, by rw [same, info]⟩
  obtain ⟨d0, flag, d, conv, equal, kept⟩ := present single
  have processed := ownerChecked_singleton prep.2.2.2.2.1 ordered owned found single conv
  unfold SingletonDeclHeaderMatch at equal
  subst d
  rw [same] at conv
  simp only [wSingletonToDeclPre, info, kind] at conv
  split at conv
  · cases conv
  split at conv
  · cases conv
  cases conv
  obtain ⟨ty, value, ann, stored⟩ := kept
  exact ⟨_, _, ty, value, by assumption, by assumption, processed, stored, ann, model,
    fun M => M.mem _ (List.mem_of_find?_eq_some stored)⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.ownerTheorem
  [propext, Classical.choice, Quot.sound]
