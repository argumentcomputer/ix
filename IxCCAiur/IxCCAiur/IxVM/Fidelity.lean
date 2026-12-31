import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.PureSoundness
import IxCCAiur.IxVM.EvalSound
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.CompositionalPrim
import IxCCAiur.IxVM.PartitionGlue
import IxCK.Kernel.Verify.Inductives.BlockRunFast
import IxCK.Kernel.SetTheory.FiniteChain

/-! # Single-Leaf Content-Fidelity Capstone (`IxCCAiur.IxVM.Fidelity`)

Establishes the advice-free single-leaf content-fidelity capstone `verify_leaf_fidelity` across
all four kernel claim kinds (`Check`, `CheckEnv`, `Eval`, `Binding`), in both self-contained and
compositional modes, covering all declarations including single, mutual, and nested uniform
inductive blocks (`IxCK.checkBlockFast`) with zero `PartitionChannelConsistent` or channel-7
advice hypotheses.

## Structure
1. **Computable `leafRun?` & `verifyClaimStore` Equivalence:**
   - `prepareBindingStore`, `leafRunOfPrepared`, `leafRun?`: computable functional extractor
     returning the exact `LeafRunSpec` (`kind`, `validator`, `rt`, `st`, `seeds`, `steps`, `fin`,
     `env`) executed by `verifyClaimStore` on every accepted kernel-kind claim.
   - `leafRun?_of_verifyClaimStore`: proves functional equality with `verifyClaimStore`'s executed
     `(fin, env)`, exact final-trie agreement `∀ k, finalFind? r.fin.trie k = r.env.find? k`,
     `LeafSeedStored`, and authenticated store invariants.
2. **Advice-Free Plain Decoders & `LoadedEnvRecsInConsts`:**
   - `LoadedEnvRecsInConsts`: every recursor record indexed in `st.recsByMajor` is hash-authenticated
     in `st.consts`.
   - `plainRecForBlock`, `PlainDecodedFrom`: 100% advice-free constant decoders depending only on
     `(rt, b2m16PureAddr64, st.consts, st.blobs)` (zero channel-7 advice, zero hints).
3. **Full Uniform Kernel Installation Fidelity (`InstallsOwned` / `OwnedStoredFromDecl`):**
   - `WhnfTeleRed`, `InstallsIndFormer`, `InstallsOwned`: exact installation relation matching
     `ConditionalSound.Installs` on singletons, mutual defs, and inductive constructors, exact
     `checkSumTele` (`Rules.Annot 0` or `WhnfTeleRed` + `Rules.Annot 0`) on inductive formers,
     and `RecTyJ` + `StreamRecsRunJ` on uniform recursors (`checkBlockFast`).
   - `checkBlockFast_ownedStoredFromDecl`, `checkDeclTrieFinal_ownedStoredFromDecl`,
     `convertMutsIndBlock_plainDecoded`, `buildDeclsFromLoaded_full_fidelity`,
     `buildOwnedDeclsAt_full_fidelity`, `stepAssumedAt_assumedFidelity`.
4. **Glued-Prim Base Extension (`LeafBase` → `installIdempSpec X₀ r.env.consts.reverse`):**
   - `LeafBase`: base-environment contract with glued-`X₀` `PrimEnableValidND` (via
     `CompositionalPrim`) and `LeafBase.empty_selfContained` (discharged unconditionally at
     `Env.empty` on every self-contained leaf).
   - `leafRun_typing_ext`: extends any valid `LeafBase V r X₀` along
     `X := installIdempSpec X₀ r.env.consts.reverse` preserving `EnvExt X₀ X`,
     `EnvModelTU V .verified X`, `EnvModelT V .verified X`, `NoProjFnNames X`,
     `AuxOwnedByInd X`, `BasisClosed X`, and `EnvExtCoherent r.env X`.
5. **Capstone `verify_leaf_fidelity`, `VSet.{u}` / `no-False` Corollaries, Non-Vacuity & Axiom Locks:**
   - `LeafEvalMeaning`, `LeafBindingMeaning`, `verify_leaf_fidelity`,
     `verify_leaf_fidelity_selfContained`, `verify_leaf_fidelity_selfContained_VSet`,
     `verify_leaf_fidelity_no_False_VSet`.
   - Concrete non-vacuity `#guard` on an accepted `Check` claim and `#guard_msgs in #print axioms`
     fences strictly in `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCCAiur.IxVM.Fidelity

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open Ix.Kernel.BlockRun
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Soundness IxCCAiur.IxVM.VerifySemantics IxCCAiur.IxVM.ConditionalSound
open IxCCAiur.IxVM.PartitionGlue

universe w u

/-! ## Section 1: Computable `leafRun?` & Exact Extraction from `verifyClaimStore` -/

/-- Computable preparation phase for `Binding` claims (`validator = 3`), mirroring
`PureVerify.verifyBindingStore` identically. -/
def prepareBindingStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match Nat.beq validator 3 with
  | false => none
  | true =>
    let pSpec := parseAddr64 payload
    match pSpec.ok && addr64Eq pSpec.addr specDigest64 with
    | false => none
    | true =>
      let pBind := parseAddr64 pSpec.rest
      match pBind.ok with
      | false => none
      | true =>
        match pBind.rest with
        | .cons _ _ => none
        | .nil =>
          match loadRoleTableStore s pBind.addr with
          | none => none
          | some rt =>
            match allRolesBoundB rt with
            | false => none
            | true =>
              let roleAddrs := bindingAddrs rt.bound
              let evAddrs := collectEvProofAddrs rt.evidence
              match collectStoreFuel s rt false false .empty .empty claimWalkFuel
                      (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs))
                      .empty default with
              | none => none
              | some st =>
                match buildDeclsFromLoaded rt b2m16PureAddr64 st with
                | none => none
                | some (ds, ev, preOk) =>
                  some (.selfContained rt st (nonInertBindingAddrs rt.bound) ds ev preOk)

/-- Execute a prepared kernel claim into its `LeafRunSpec` using the unified step driver:
- self-contained: `planDeclsFinalFrom` + `runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0)`
  (bit-for-bit equal to `runCertifiedKernelTrie` by `runCertifiedKernelTrie_eq_runStepsFrom`);
- compositional: `planInterleavedLoop` + `runSteps` (definitionally identical to
  `runInterleavedWith`). -/
def leafRunOfPrepared (kind : ClaimKind) (validator : Nat) :
    PreparedKernelClaim → Option LeafRunSpec
  | .selfContained rt st seeds ds ev preOk =>
    match planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds with
    | none => none
    | some planned =>
      match runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds preOk] with
      | none => none
      | some (fin, env) =>
        some { kind, validator, rt, st, seeds, steps := [.owned ds preOk], fin, env }
  | .compositional rt st seeds =>
    let allow := validatorAllowsNativePrims validator
    let evRes := resolveEvEntries rt b2m16PureAddr64 st rt.evidence
    match planInterleavedLoop rt b2m16PureAddr64 st evRes.2 .empty
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
              natOps := true, natAssumed := allow } [] st.order with
    | none => none
    | some (planned, steps) =>
      let prim := match allow with
        | true => primEnableForPlan (mkFinalTrie planned) steps
        | false => PrimEnable.none
      match runSteps prim evRes.1 planned steps with
      | none => none
      | some (fin, env) =>
        some { kind, validator, rt, st, seeds, steps, fin, env }

/-- Computable single-leaf run extractor covering all four kernel claim kinds
(`.check`, `.checkEnv`, `.eval`, `.binding`). -/
def leafRun? (s : Store)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Option LeafRunSpec :=
  match s.readClaim (addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
  | none => none
  | some claimBytes =>
    let hdr := parseClaimHeader claimBytes
    match hdr.ok with
    | false => none
    | true =>
      match hdr.kind with
      | .check =>
        match prepareCheckStore s hdr.validator hdr.rest with
        | none => none
        | some prep => leafRunOfPrepared .check hdr.validator prep
      | .checkEnv =>
        match prepareCheckEnvStore s hdr.validator hdr.rest with
        | none => none
        | some prep => leafRunOfPrepared .checkEnv hdr.validator prep
      | .eval =>
        match prepareEvalStore s hdr.validator hdr.rest with
        | none => none
        | some p => leafRunOfPrepared .eval hdr.validator p.kernel
      | .binding =>
        match prepareBindingStore s hdr.validator hdr.rest with
        | none => none
        | some prep => leafRunOfPrepared .binding hdr.validator prep
      | .reveal | .contains | .retired | .unknown => none

/-- Exact self-contained agreement between `runCertifiedKernelTrie` and `leafRunOfPrepared`. -/
theorem leafRunOfPrepared_selfContained_eq
    (kind : ClaimKind) (validator : Nat)
    (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64)
    (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
    {res : FinalEnv .anon × Env .anon}
    (h : runCertifiedKernelTrie preOk ev ds = some res) :
    ∃ planned,
      planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned ∧
      runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds preOk] = some res ∧
      leafRunOfPrepared kind validator (.selfContained rt st seeds ds ev preOk) =
        some { kind, validator, rt, st, seeds, steps := [.owned ds preOk], fin := res.1, env := res.2 } := by
  rw [runCertifiedKernelTrie_eq_runStepsFrom] at h
  cases hp : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds with
  | none => rw [hp] at h; exact nomatch h
  | some planned =>
    rw [hp] at h
    refine ⟨planned, rfl, h, ?_⟩
    simp only [leafRunOfPrepared, hp, h]

/-- Exact compositional agreement between `runInterleavedWith` and `leafRunOfPrepared`. -/
theorem leafRunOfPrepared_compositional_eq
    (kind : ClaimKind) (validator : Nat)
    (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64)
    {res : FinalEnv .anon × Env .anon}
    (h : runInterleavedWith (validatorAllowsNativePrims validator) rt b2m16PureAddr64 st = some res) :
    let allow := validatorAllowsNativePrims validator
    let evRes := resolveEvEntries rt b2m16PureAddr64 st rt.evidence
    ∃ planned steps,
      planInterleavedLoop rt b2m16PureAddr64 st evRes.2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allow } [] st.order = some (planned, steps) ∧
      runSteps (match allow with
        | true => primEnableForPlan (mkFinalTrie planned) steps
        | false => PrimEnable.none) evRes.1 planned steps = some res ∧
      leafRunOfPrepared kind validator (.compositional rt st seeds) =
        some { kind, validator, rt, st, seeds, steps, fin := res.1, env := res.2 } := by
  unfold runInterleavedWith at h
  dsimp only at h
  cases hp : planInterleavedLoop rt b2m16PureAddr64 st
      (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := validatorAllowsNativePrims validator } [] st.order with
  | none => rw [hp] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hp] at h; dsimp only at h
    have hrun : runSteps (match validatorAllowsNativePrims validator with
          | true => primEnableForPlan (mkFinalTrie planned) steps
          | false => PrimEnable.none)
          (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1 planned steps = some res := by
      unfold runSteps runStepsFrom
      exact h
    refine ⟨planned, steps, hp, hrun, ?_⟩
    simp only [leafRunOfPrepared, hp, hrun]

/-- Unified subject-presence predicate on `LeafRunSpec`: either `keyOfAddr r.rt a` is directly
present in `r.env` (covering `.eval` and every non-`.muts` seed), or `SeedStoredInEnvOfLoaded`
holds (covering `.muts` blocks where every member and constructor projection is present). -/
def LeafSeedStored (r : LeafRunSpec) (a : Addr64) : Prop :=
  (r.env.find? (keyOfAddr r.rt a)).isSome = true ∨
  SeedStoredInEnvOfLoaded r.rt r.st r.env a

/-- Anti-vacuity: `Env.empty` never satisfies `LeafSeedStored`. -/
theorem not_leafSeedStored_empty (r : LeafRunSpec) (a : Addr64) :
    ¬ LeafSeedStored { r with env := Env.empty } a := by
  rintro (h1 | h2)
  · simp [Env.find?, Env.empty] at h1
  · exact not_seedStoredInEnvOfLoaded_empty h2

/-- Any non-`.muts` seed satisfying `LeafSeedStored` is directly present at `keyOfAddr r.rt a`. -/
theorem leafSeedStored_nonMuts_isSome {r : LeafRunSpec} {a : Addr64}
    (hs : LeafSeedStored r a)
    (hNonMuts : ∀ lc ms, constTrieLookup r.st.consts a = some lc → lc.c.info ≠ .muts ms) :
    (r.env.find? (keyOfAddr r.rt a)).isSome = true := by
  rcases hs with h1 | ⟨lc, hlk, hst⟩
  · exact h1
  · cases hinfo : lc.c.info with
    | muts ms => exact absurd hinfo (hNonMuts lc ms hlk)
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hst
      obtain ⟨ci, hci⟩ := hst
      rw [hci]; rfl

/-- `LeafSeedStored` is monotone along `EnvExtCoherent r.env X`. -/
theorem leafSeedStored_mono_envExtCoherent {r : LeafRunSpec} {X : Env .anon} {a : Addr64}
    (hx : EnvExtCoherent r.env X) (hs : LeafSeedStored r a) :
    (X.find? (keyOfAddr r.rt a)).isSome = true ∨ SeedStoredInEnvOfLoaded r.rt r.st X a := by
  have hExtSome : ∀ k, (r.env.find? k).isSome = true → (X.find? k).isSome = true := by
    intro k hk
    cases hf : r.env.find? k with
    | none => rw [hf] at hk; exact nomatch hk
    | some ci =>
      obtain ⟨cX, hcX, _⟩ := hx.find hf
      rw [hcX]; rfl
  rcases hs with h1 | ⟨lc, hlk, hst⟩
  · exact Or.inl (hExtSome _ h1)
  · refine Or.inr ⟨lc, hlk, ?_⟩
    cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at hst
      refine ⟨hst.1, fun idx m hm => ?_⟩
      obtain ⟨⟨ci, hci⟩, hct⟩ := hst.2 idx m hm
      obtain ⟨cX, hcX, _⟩ := hx.find hci
      refine ⟨⟨cX, hcX⟩, ?_⟩
      cases m with
      | indc ind =>
        intro ct hctm
        obtain ⟨ci', hci'⟩ := hct ct hctm
        obtain ⟨cX', hcX', _⟩ := hx.find hci'
        exact ⟨cX', hcX'⟩
      | defn _ | recr _ => trivial
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hst
      obtain ⟨ci, hci⟩ := hst
      obtain ⟨cX, hcX, _⟩ := hx.find hci
      exact ⟨cX, hcX⟩

/-! ## Section 2: `LoadedEnvRecsInConsts` & Advice-Free Plain Decoders -/

/-- Every recursor record indexed in `st.recsByMajor` is also present in the hash-authenticated
`st.consts` trie under its own address `lc.addr`, and `st.consts` satisfies the radix depth bound
`ConstTrieDepthLe 6`. -/
def LoadedEnvRecsInConsts (st : LoadedEnv) : Prop :=
  ConstTrieDepthLe 6 st.consts ∧
  ∀ k lc, lc ∈ recsTrieLookup st.recsByMajor k → constTrieLookup st.consts lc.addr = some lc

theorem loadedEnvRecsInConsts_default : LoadedEnvRecsInConsts default := by
  refine ⟨trivial, fun k lc hm => nomatch hm⟩

theorem recordLoadedConst_preserves_recsInConsts {lc : LoadedConst} {st : LoadedEnv}
    (h : LoadedEnvRecsInConsts st) :
    LoadedEnvRecsInConsts (recordLoadedConst lc st) := by
  obtain ⟨hd, hmem⟩ := h
  unfold recordLoadedConst
  cases hlk : constTrieLookup st.consts lc.addr with
  | some _ => exact ⟨hd, hmem⟩
  | none =>
    dsimp only
    refine ⟨constTrieInsert_depthLe hd lc.addr lc, ?_⟩
    intro k rc hm
    have hIns : ∀ {x : LoadedConst}, constTrieLookup st.consts x.addr = some x →
        constTrieLookup (constTrieInsert st.consts lc.addr lc) x.addr = some x := by
      intro x hx
      by_cases heq : x.addr = lc.addr
      · rw [heq] at hx; rw [hlk] at hx; exact nomatch hx
      · rw [constTrieLookup_insert_ne st.consts heq lc]
        exact hx
    have hSelf : constTrieLookup (constTrieInsert st.consts lc.addr lc) lc.addr = some lc :=
      constTrieLookup_insert_self hd lc.addr lc
    cases hinfo : lc.c.info with
    | recr r =>
      rw [hinfo] at hm; dsimp only at hm
      cases hma : wRecMajorIndAddr? lc.c r with
      | none => rw [hma] at hm; exact hIns (hmem k rc hm)
      | some indAddr =>
        rw [hma] at hm
        rcases recsTrieLookup_cons_mem st.recsByMajor k indAddr lc hm with ⟨_, rfl⟩ | hold
        · exact hSelf
        · exact hIns (hmem k rc hold)
    | muts ms =>
      rw [hinfo] at hm; dsimp only at hm
      cases har : mutsAllRecr ms with
      | false => rw [har] at hm; exact hIns (hmem k rc hm)
      | true =>
        rw [har] at hm; dsimp only at hm
        cases hma : firstMutsRecMajorAddr? lc.c ms with
        | none => rw [hma] at hm; exact hIns (hmem k rc hm)
        | some indAddr =>
          rw [hma] at hm
          rcases recsTrieLookup_cons_mem st.recsByMajor k indAddr lc hm with ⟨_, rfl⟩ | hold
          · exact hSelf
          · exact hIns (hmem k rc hold)
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hm; exact hIns (hmem k rc hm)

private theorem cacheAssumedSelf_recsInConsts {alreadyCached : Bool} {addr : Addr64}
    {c : WConstant} {st : LoadedEnv} (h : LoadedEnvRecsInConsts st) :
    LoadedEnvRecsInConsts (cacheAssumedSelf alreadyCached addr c st) := by
  unfold cacheAssumedSelf
  cases alreadyCached with
  | true => exact h
  | false => exact recordLoadedConst_preserves_recsInConsts h

private theorem loadOneEvConstStore_recsInConsts {s : Store} {rt : WRoleTable} {addr : Addr64}
    {st : LoadedEnv} (h : LoadedEnvRecsInConsts st) :
    LoadedEnvRecsInConsts (loadOneEvConstStore s rt addr st).st := by
  unfold loadOneEvConstStore
  dsimp only
  split
  · exact h
  · rename_i pc alreadyCached _
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · split
          · exact h
          · rename_i cDeps _ bDeps _ blobs' _
            cases alreadyCached with
            | true =>
              have h1 : LoadedEnvRecsInConsts { st with blobs := blobs' } := h
              dsimp only
              split
              · split
                · exact h1
                · rename_i bpc blkCached _
                  split
                  · exact h1
                  · split
                    · exact h1
                    · split
                      · exact h1
                      · split
                        · exact h1
                        · rename_i blobs2 _
                          cases blkCached with
                          | true => exact h1
                          | false => exact recordLoadedConst_preserves_recsInConsts (st := { st with blobs := blobs2 }) h1
              all_goals exact h1
            | false =>
              have h1 : LoadedEnvRecsInConsts
                  (recordLoadedConst
                    { addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                      usedRefs := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c,
                      refsExact := true }
                    { st with blobs := blobs' }) :=
                recordLoadedConst_preserves_recsInConsts (st := { st with blobs := blobs' }) h
              dsimp only
              split
              · split
                · exact h1
                · rename_i bpc blkCached _
                  split
                  · exact h1
                  · split
                    · exact h1
                    · split
                      · exact h1
                      · split
                        · exact h1
                        · rename_i blobs2 _
                          cases blkCached with
                          | true => exact h1
                          | false => exact recordLoadedConst_preserves_recsInConsts h1
              all_goals exact h1

private theorem loadEvProofsStore_recsInConsts {s : Store} {rt : WRoleTable} :
    ∀ {addrs : List Addr64} {st : LoadedEnv},
      LoadedEnvRecsInConsts st →
      LoadedEnvRecsInConsts (loadEvProofsStore s rt addrs st).st
  | [], _, h => h
  | a :: rest, st, h => by
    unfold loadEvProofsStore
    dsimp only
    have h1 := loadOneEvConstStore_recsInConsts (s := s) (rt := rt) (addr := a) h
    cases hok1 : (loadOneEvConstStore s rt a st).ok with
    | false => exact h
    | true =>
      dsimp only
      have h2 := loadEvProofsStore_recsInConsts (s := s) (rt := rt) (addrs := rest) h1
      cases hok2 : (loadEvProofsStore s rt rest (loadOneEvConstStore s rt a st).st).ok with
      | false => exact h
      | true => exact h2

private theorem loadBlockCachedStore_recsInConsts {s : Store} {st st' : LoadedEnv}
    {b : Addr64} {c : WConstant}
    (h : LoadedEnvRecsInConsts st)
    (hload : loadBlockCachedStore s st b = some (c, st')) :
    LoadedEnvRecsInConsts st' := by
  unfold loadBlockCachedStore at hload
  cases hlk : constTrieLookup st.consts b with
  | some lc => rw [hlk] at hload; cases hload; exact h
  | none =>
    rw [hlk] at hload; dsimp only at hload
    cases hrc : s.readConst b with
    | none => rw [hrc] at hload; exact nomatch hload
    | some raw =>
      rw [hrc] at hload; dsimp only at hload
      cases hp : parseWConstantWithRefs raw with
      | none => rw [hp] at hload; exact nomatch hload
      | some pc =>
        rw [hp] at hload; cases hload
        exact recordLoadedConst_preserves_recsInConsts h

private theorem collectOwnedSetEnvStoreFuel_recsInConsts {s : Store} {rt : WRoleTable}
    {strictOwned : Bool} {asmSet origOwnedSet : AddrNatTrie} :
    ∀ {fuel : Nat} {work : List OwnedSetItem} {ownedSet : AddrNatTrie} {st : LoadedEnv}
      {res : AddrNatTrie × LoadedEnv},
      LoadedEnvRecsInConsts st →
      collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel work ownedSet st =
        some res →
      LoadedEnvRecsInConsts res.2
  | 0, _, _, _, _, _, h => by unfold collectOwnedSetEnvStoreFuel at h; exact nomatch h
  | _ + 1, [], _, _, _, hinv, h => by
    unfold collectOwnedSetEnvStoreFuel at h; cases h; exact hinv
  | fuel + 1, .enter addr checkStrict :: rest, ownedSet, st, res, hinv, h => by
    unfold collectOwnedSetEnvStoreFuel at h
    dsimp only at h
    split at h; · exact nomatch h
    split at h
    · exact collectOwnedSetEnvStoreFuel_recsInConsts hinv h
    · split at h; · exact nomatch h
      rename_i pc alreadyCached _
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rename_i cDeps _ bDeps _ blobs' _
      cases alreadyCached with
      | true =>
        dsimp only at h
        have h1 : LoadedEnvRecsInConsts { st with blobs := blobs' } := hinv
        have h2 := loadEvProofsStore_recsInConsts (s := s) (rt := rt) (addrs := evProofAddrsForDivMod rt addr) h1
        split at h; · exact nomatch h
        exact collectOwnedSetEnvStoreFuel_recsInConsts h2 h
      | false =>
        dsimp only at h
        have h1 : LoadedEnvRecsInConsts
            (recordLoadedConst
              { addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                usedRefs := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c,
                refsExact := true }
              { st with blobs := blobs' }) :=
          recordLoadedConst_preserves_recsInConsts (st := { st with blobs := blobs' }) hinv
        have h2 := loadEvProofsStore_recsInConsts (s := s) (rt := rt) (addrs := evProofAddrsForDivMod rt addr) h1
        split at h; · exact nomatch h
        exact collectOwnedSetEnvStoreFuel_recsInConsts h2 h

private theorem finishAssumedRefsStore_recsInConsts {s : Store} {rt : WRoleTable}
    {addr : Addr64} {c : WConstant} {alreadyCached : Bool}
    {refInfo : WConstRefs} {refs ownerDeps : List Addr64}
    {st : LoadedEnv} {todo : List WorkItem} {usedShare : Option IdxBoolTree}
    (hinv : LoadedEnvRecsInConsts st) :
    LoadedEnvRecsInConsts
      (finishAssumedRefsStore s rt addr c alreadyCached refInfo refs ownerDeps st todo usedShare).st := by
  unfold finishAssumedRefsStore
  dsimp only
  split
  · exact hinv
  · split
    · exact hinv
    · split
      · exact hinv
      · rename_i _ _ _ _ blobs' _
        dsimp only
        cases alreadyCached with
        | true =>
          cases usedShare with
          | none => exact hinv
          | some _ => exact recordLoadedConst_preserves_recsInConsts (st := { st with blobs := blobs' }) hinv
        | false =>
          exact recordLoadedConst_preserves_recsInConsts (st := { st with blobs := blobs' }) hinv

private theorem collectAssumedNodeStore_recsInConsts {s : Store} {rt : WRoleTable}
    {ownedSet : AddrNatTrie} {addr : Addr64} {pc : ParsedWConst} {alreadyCached : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hinv : LoadedEnvRecsInConsts st) :
    LoadedEnvRecsInConsts
      (collectAssumedNodeStore s rt ownedSet addr pc alreadyCached st todo).st := by
  unfold collectAssumedNodeStore
  dsimp only
  split; · exact hinv
  cases hinfo : pc.c.info with
  | quot q =>
    dsimp only
    split
    · exact hinv
    · exact cacheAssumedSelf_recsInConsts hinv
  | axio a =>
    dsimp only
    split
    · split
      · exact hinv
      · exact cacheAssumedSelf_recsInConsts hinv
    · exact finishAssumedRefsStore_recsInConsts hinv
  | iPrj _ blockAddr =>
    dsimp only
    split
    · cases hlb : loadBlockCachedStore s st blockAddr with
      | none => exact hinv
      | some p =>
        have h1 := loadBlockCachedStore_recsInConsts hinv hlb
        dsimp only
        split
        · exact hinv
        · exact cacheAssumedSelf_recsInConsts h1
    · exact cacheAssumedSelf_recsInConsts hinv
  | cPrj _ _ blockAddr =>
    dsimp only
    split
    · cases hlb : loadBlockCachedStore s st blockAddr with
      | none => exact hinv
      | some p =>
        have h1 := loadBlockCachedStore_recsInConsts hinv hlb
        dsimp only
        split
        · exact hinv
        · exact cacheAssumedSelf_recsInConsts h1
    · exact cacheAssumedSelf_recsInConsts hinv
  | rPrj idx blockAddr =>
    dsimp only
    split
    · cases hlb : loadBlockCachedStore s st blockAddr with
      | none => exact hinv
      | some p =>
        have h1 := loadBlockCachedStore_recsInConsts hinv hlb
        dsimp only
        split
        · exact hinv
        · exact cacheAssumedSelf_recsInConsts h1
    · cases hlb : loadBlockCachedStore s st blockAddr with
      | none => exact hinv
      | some p =>
        have h1 := loadBlockCachedStore_recsInConsts hinv hlb
        dsimp only
        split
        · exact hinv
        · cases p.1.info with
          | muts ms =>
            dsimp only
            split; · exact hinv
            split
            · exact cacheAssumedSelf_recsInConsts h1
            · cases nthMutConst? idx ms with
              | none => exact hinv
              | some m =>
                cases m with
                | recr r => exact finishAssumedRefsStore_recsInConsts h1
                | indc _ | defn _ => exact hinv
          | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
            exact cacheAssumedSelf_recsInConsts h1
  | dPrj idx blockAddr =>
    dsimp only
    split; · exact hinv
    split
    · exact cacheAssumedSelf_recsInConsts hinv
    · cases hlb : loadBlockCachedStore s st blockAddr with
      | none => exact hinv
      | some p =>
        have h1 := loadBlockCachedStore_recsInConsts hinv hlb
        dsimp only
        split; · exact hinv
        cases p.1.info with
        | muts ms =>
          dsimp only
          split; · exact hinv
          cases nthMutConst? idx ms with
          | none => exact hinv
          | some m =>
            cases m with
            | defn d =>
              dsimp only
              split; · exact hinv
              split; · exact hinv
              split; · exact hinv
              split; · exact hinv
              dsimp only
              cases d.kind with
              | defn => exact recordLoadedConst_preserves_recsInConsts h1
              | thm | opaq =>
                cases alreadyCached with
                | true => exact h1
                | false => exact recordLoadedConst_preserves_recsInConsts h1
            | indc _ | recr _ => exact hinv
        | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ => exact hinv
  | muts ms =>
    dsimp only
    split
    · exact finishAssumedRefsStore_recsInConsts hinv
    · split; · exact hinv
      split; · exact hinv
      split
      · split
        · exact hinv
        · exact cacheAssumedSelf_recsInConsts hinv
      · exact finishAssumedRefsStore_recsInConsts hinv
  | defn d =>
    dsimp only
    cases d.kind with
    | thm | opaq =>
      cases pc.refsExact with
      | true => exact finishAssumedRefsStore_recsInConsts hinv
      | false => exact finishAssumedRefsStore_recsInConsts hinv
    | defn => exact finishAssumedRefsStore_recsInConsts hinv
  | recr r =>
    dsimp only
    split
    · exact hinv
    · exact finishAssumedRefsStore_recsInConsts hinv

private theorem collectOwnedNodeStore_recsInConsts {s : Store} {rt : WRoleTable}
    {useAssumed : Bool} {asmSet ownedSet : AddrNatTrie} {addr : Addr64}
    {pc : ParsedWConst} {alreadyCached childEnforce : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hinv : LoadedEnvRecsInConsts st) :
    LoadedEnvRecsInConsts
      (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st todo).st := by
  unfold collectOwnedNodeStore
  dsimp only
  split; · exact hinv
  split; · exact hinv
  split; · exact hinv
  split; · exact hinv
  rename_i _ _ _ _ blobs' _
  have h1 : LoadedEnvRecsInConsts
      (match alreadyCached with
       | true => { st with blobs := blobs' }
       | false =>
         recordLoadedConst
           { addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
             usedRefs := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c,
             refsExact := true }
           { st with blobs := blobs' }) := by
    cases alreadyCached with
    | true => exact hinv
    | false => exact recordLoadedConst_preserves_recsInConsts (st := { st with blobs := blobs' }) hinv
  have h2 := loadEvProofsStore_recsInConsts (s := s) (rt := rt) (addrs := evProofAddrsForDivMod rt addr) h1
  split
  · exact hinv
  · exact h2

theorem collectStoreFuel_preserves_recsInConsts {s : Store} {rt : WRoleTable}
    {useAssumed strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} :
    ∀ {fuel : Nat} {work : List WorkItem} {visited : AddrNatTrie} {st st' : LoadedEnv},
      LoadedEnvRecsInConsts st →
      collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel work visited st = some st' →
      LoadedEnvRecsInConsts st'
  | 0, _, _, _, _, _, h => by unfold collectStoreFuel at h; exact nomatch h
  | _ + 1, [], _, _, _, hinv, h => by
    unfold collectStoreFuel at h; cases h; exact hinv
  | fuel + 1, .exit addr isAssumed :: rest, visited, st, st', hinv, h => by
    unfold collectStoreFuel at h
    dsimp only at h
    split at h
    · exact collectStoreFuel_preserves_recsInConsts hinv h
    · exact collectStoreFuel_preserves_recsInConsts (by exact hinv) h
  | fuel + 1, .enter addr enforceOwned fromAssumed :: rest, visited, st, st', hinv, h => by
    unfold collectStoreFuel at h
    dsimp only at h
    split at h; · exact nomatch h
    split at h
    · exact collectStoreFuel_preserves_recsInConsts hinv h
    · split at h
      · exact collectStoreFuel_preserves_recsInConsts hinv h
      · split at h; · exact nomatch h
        rename_i pc alreadyCached _
        split at h
        · have h1 := collectAssumedNodeStore_recsInConsts (s := s) (rt := rt) (ownedSet := ownedSet)
            (addr := addr) (pc := pc) (alreadyCached := alreadyCached) (todo := rest) hinv
          split at h; · exact nomatch h
          exact collectStoreFuel_preserves_recsInConsts h1 h
        · have h1 := collectOwnedNodeStore_recsInConsts (s := s) (rt := rt)
            (useAssumed := useAssumed) (asmSet := asmSet) (ownedSet := ownedSet)
            (addr := addr) (pc := pc) (alreadyCached := alreadyCached)
            (childEnforce := strictOwned && addrSetContains ownedSet addr) (todo := rest) hinv
          split at h; · exact nomatch h
          exact collectStoreFuel_preserves_recsInConsts h1 h

private theorem convertWRec_name_eq (rKey : Key .anon) (indLvls : Nat) (cKeys : List (Key .anon))
    (r : WRec) (sharing : List WExpr) (refsTree : IdxDigestTree)
    (rRefKeysTree rRecurKeysTree : IdxKeyTree) (univs : List WUniv) (blobs : BlobTrie)
    {ci : ConstantInfo .anon}
    (h : convertWRec rKey indLvls cKeys r sharing refsTree rRefKeysTree rRecurKeysTree univs blobs = some ci) :
    ci.name = rKey := by
  unfold convertWRec at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h; rfl

/-- Helper loop for `plainRecForBlock` over a `.muts` recursor block. -/
def plainRecForBlockGo (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (consts : ConstTrie) (blobs : BlobTrie) (recAddr : Addr64) (recC : WConstant)
    (indLvls : Nat) (refsTree : IdxDigestTree) (rRefKeysTree rRecurKeysTree : IdxKeyTree)
    (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
  | [] => some []
  | .recr r :: rest =>
    let rAddr := mutMemberProjAddr hashWordsFn recAddr j (.recr r)
    let rKey := keyOfAddr rt rAddr
    match plainCtorKeysOfRecMajor rt hashWordsFn consts recC r with
    | none => none
    | some cKeys =>
      match convertWRec rKey indLvls cKeys r recC.sharing refsTree rRefKeysTree
              rRecurKeysTree recC.univs blobs,
            plainRecForBlockGo rt hashWordsFn consts blobs recAddr recC indLvls
              refsTree rRefKeysTree rRecurKeysTree (Nat.succ j) rest with
      | some rInfo, some restRs => some (rInfo :: restRs)
      | _, _ => none
  | .indc _ :: _ | .defn _ :: _ => none

/-- Advice-free plain decoder for an external recursor record (`recAddr`) attached to a `.muts`
inductive block (`blockAddr`), reading exclusively from `(rt, hashWordsFn, consts, blobs)` with
zero channel-7 advice or hints. Coincides with `plainConstsOf` whenever the first member's `.iPrj`
is present in `consts`, and also covers standalone single-inductive recursors whose `.iPrj` was not
stored separately. -/
def plainRecForBlock (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (consts : ConstTrie) (blobs : BlobTrie) (blockAddr recAddr : Addr64) :
    List (ConstantInfo .anon) :=
  match constTrieLookup consts blockAddr, constTrieLookup consts recAddr with
  | some blkLC, some recLC =>
    match blkLC.c.info with
    | .muts ms =>
      match findFirstIndc 0 ms with
      | none => []
      | some (firstPos, firstInd) =>
        let indLvls := firstInd.lvls
        let firstIndAddr := mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)
        let firstCtorKeys := wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors
        match recLC.c.info with
        | .recr r =>
          let cKeysOpt : Option (List (Key .anon)) :=
            match plainCtorKeysOfRecMajor rt hashWordsFn consts recLC.c r with
            | some ks => some ks
            | none =>
              match wRecMajorIndAddr? recLC.c r with
              | some ma => if addr64Eq ma firstIndAddr then some firstCtorKeys else none
              | none => none
          match cKeysOpt with
          | none => []
          | some cKeys =>
            let rKey := keyOfAddr rt recAddr
            let refsTree := buildIdxDigestTree recLC.c.refs
            let rRefKeysTree := buildRefKeysTree rt recLC.c.refs
            let rRecurKeysTree := idxKeyInsert .empty 0 rKey
            match convertWRec rKey indLvls cKeys r recLC.c.sharing refsTree rRefKeysTree
                    rRecurKeysTree recLC.c.univs blobs with
            | none => []
            | some rInfo => [rInfo]
        | .muts rms =>
          let refsTree := buildIdxDigestTree recLC.c.refs
          let rRefKeysTree := buildRefKeysTree rt recLC.c.refs
          let rRecurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn recAddr 0 rms)
          match plainRecForBlockGo rt hashWordsFn consts blobs recAddr recLC.c indLvls
                  refsTree rRefKeysTree rRecurKeysTree 0 rms with
          | none => []
          | some recs => recs
        | _ => []
    | _ => []
  | _, _ => []

private theorem plainRecForBlockGo_isAux_false
    (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (consts : ConstTrie) (blobs : BlobTrie) (recAddr : Addr64)
    (recC : WConstant) (indLvls : Nat)
    (refsTree : IdxDigestTree) (rRefKeysTree rRecurKeysTree : IdxKeyTree) :
    ∀ (j : Nat) (rms : List WMutConst) (recs : List (ConstantInfo .anon)),
      plainRecForBlockGo rt hashWordsFn consts blobs recAddr recC indLvls
        refsTree rRefKeysTree rRecurKeysTree j rms = some recs →
      ∀ c₀ ∈ recs, c₀.name.isAux = false
  | _, [], _, h, _, hc => by
    unfold plainRecForBlockGo at h; cases h; exact nomatch hc
  | j, .recr r :: rest, recs, h, c₀, hc => by
    unfold plainRecForBlockGo at h
    cases hcK : plainCtorKeysOfRecMajor rt hashWordsFn consts recC r with
    | none => rw [hcK] at h; exact nomatch h
    | some cKeys =>
      rw [hcK] at h; dsimp only at h
      cases hwr : convertWRec (keyOfAddr rt (mutMemberProjAddr hashWordsFn recAddr j (.recr r)))
          indLvls cKeys r recC.sharing refsTree rRefKeysTree rRecurKeysTree recC.univs blobs with
      | none => rw [hwr] at h; exact nomatch h
      | some rInfo =>
        rw [hwr] at h
        cases htl : plainRecForBlockGo rt hashWordsFn consts blobs recAddr recC indLvls
            refsTree rRefKeysTree rRecurKeysTree (Nat.succ j) rest with
        | none => rw [htl] at h; exact nomatch h
        | some restRs =>
          rw [htl] at h; cases h
          rcases List.mem_cons.mp hc with rfl | ht
          · have hnm := convertWRec_name_eq _ _ _ _ _ _ _ _ _ _ hwr
            rw [hnm]; exact ConditionalSound.keyOfAddr_isAux_false rt _
          · exact plainRecForBlockGo_isAux_false rt hashWordsFn consts blobs recAddr recC indLvls
              refsTree rRefKeysTree rRecurKeysTree (Nat.succ j) rest restRs htl c₀ ht
  | _, .indc _ :: _, _, h, _, _ | _, .defn _ :: _, _, h, _, _ => by
    unfold plainRecForBlockGo at h; exact nomatch h

theorem plainRecForBlock_isAux_false (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (consts : ConstTrie) (blobs : BlobTrie) (blockAddr recAddr : Addr64) :
    ∀ c₀ ∈ plainRecForBlock rt hashWordsFn consts blobs blockAddr recAddr,
      c₀.name.isAux = false := by
  intro c₀ hc₀
  unfold plainRecForBlock at hc₀
  cases hblk : constTrieLookup consts blockAddr with
  | none => rw [hblk] at hc₀; exact nomatch hc₀
  | some blkLC =>
    cases hrec : constTrieLookup consts recAddr with
    | none => rw [hblk, hrec] at hc₀; exact nomatch hc₀
    | some recLC =>
      rw [hblk, hrec] at hc₀; dsimp only at hc₀
      cases hbi : blkLC.c.info with
      | muts ms =>
        rw [hbi] at hc₀; dsimp only at hc₀
        cases hfi : findFirstIndc 0 ms with
        | none => rw [hfi] at hc₀; exact nomatch hc₀
        | some fp =>
          rw [hfi] at hc₀; dsimp only at hc₀
          cases hri : recLC.c.info with
          | recr r =>
            rw [hri] at hc₀; dsimp only at hc₀
            split at hc₀
            · exact nomatch hc₀
            · split at hc₀
              · exact nomatch hc₀
              · rename_i rInfo hwr
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀
                subst hc₀
                rw [convertWRec_name_eq _ _ _ _ _ _ _ _ _ _ hwr]
                exact ConditionalSound.keyOfAddr_isAux_false rt recAddr
          | muts rms =>
            rw [hri] at hc₀; dsimp only at hc₀
            cases hgo : plainRecForBlockGo rt hashWordsFn consts blobs recAddr recLC.c fp.2.lvls
                (buildIdxDigestTree recLC.c.refs) (buildRefKeysTree rt recLC.c.refs)
                (buildIdxKeyTree (mutRecurKeys rt hashWordsFn recAddr 0 rms)) 0 rms with
            | none => rw [hgo] at hc₀; exact nomatch hc₀
            | some recs =>
              rw [hgo] at hc₀
              exact plainRecForBlockGo_isAux_false rt hashWordsFn consts blobs recAddr recLC.c
                fp.2.lvls _ _ _ 0 rms recs hgo c₀ hc₀
          | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
            rw [hri] at hc₀; exact nomatch hc₀
      | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
        rw [hbi] at hc₀; exact nomatch hc₀

/-- **Advice-free plain decoded constant predicate (`PlainDecodedFrom`)**: `c₀` is decoded purely
from the authenticated `(st.consts, st.blobs)` tries and role table `rt` via `plainConstsOf`
(at an address in `st.order` or a block referenced by a `.dPrj` in `st.order`) or
`plainRecForBlock` (for an external recursor record in `st.consts` attached to a block in
`st.order`). Zero channel-7 advice, zero hints. -/
def PlainDecodedFrom (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (st : LoadedEnv) (c₀ : ConstantInfo .anon) : Prop :=
  (∃ a ∈ st.order, c₀ ∈ plainConstsOf rt hashWordsFn st.consts st.blobs a) ∨
  (∃ blockAddr ∈ st.order, ∃ recAddr,
    (constTrieLookup st.consts recAddr).isSome = true ∧
    c₀ ∈ plainRecForBlock rt hashWordsFn st.consts st.blobs blockAddr recAddr) ∨
  (∃ a ∈ st.order, ∃ lc idx blockAddr,
    constTrieLookup st.consts a = some lc ∧
    lc.c.info = .dPrj idx blockAddr ∧
    c₀ ∈ plainConstsOf rt hashWordsFn st.consts st.blobs blockAddr)

theorem PlainDecodedFrom.isAux_false {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {c₀ : ConstantInfo .anon}
    (h : PlainDecodedFrom rt hashWordsFn st c₀) : c₀.name.isAux = false := by
  rcases h with ⟨a, _, hc⟩ | ⟨b, _, r, _, hc⟩ | ⟨_, _, _, _, b, _, _, hc⟩
  · exact plainConstsOf_isAux_false rt hashWordsFn st.consts st.blobs a c₀ hc
  · exact plainRecForBlock_isAux_false rt hashWordsFn st.consts st.blobs b r c₀ hc
  · exact plainConstsOf_isAux_false rt hashWordsFn st.consts st.blobs b c₀ hc

/-! ## Section 3: Full Uniform Kernel Installation Relation (`InstallsOwned`) -/

/-- Relational mirror of `Ix.Kernel.whnfTelescope`: peeling `n` `∀`-binders by `Rules.Red`
until reaching `.sort s`. -/
inductive WhnfTeleRed (env : Env .anon) :
    Nat → Nat → Expr .anon → List (Expr .anon × BinderMeta) → Level → Prop where
  | nil {i : Nat} {e : Expr .anon} {s : Level} :
      Rules.Red env i e (.sort s) →
      WhnfTeleRed env i 0 e [] s
  | cons {i n : Nat} {e dom body : Expr .anon} {bm : BinderMeta}
      {bs : List (Expr .anon × BinderMeta)} {s : Level} :
      Rules.Red env i e (.forallE dom body bm) →
      WhnfTeleRed env (i + 1) n (body.instantiate1 (.fvar i dom)) bs s →
      WhnfTeleRed env i (n + 1) e ((dom, bm) :: bs) s

theorem WhnfTeleRed.length_eq {env : Env .anon} {i n : Nat} {e : Expr .anon}
    {bs : List (Expr .anon × BinderMeta)} {s : Level}
    (h : WhnfTeleRed env i n e bs s) : bs.length = n := by
  induction h with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

/-- Exact owned inductive type-former installation relation (`checkBlockTele` / `checkSumTele`):
exact `Rules.Annot 0 cv.type cv'.type` on every non-aliased former, or `Rules.Annot 0` followed by
`WhnfTeleRed` + `closeTelescope` + `Rules.Annot 0` on a def-aliased former telescope. -/
def InstallsIndFormer (env : Env .anon) (cv cv' : ConstantVal .anon) : Prop :=
  cv'.name = cv.name ∧
  cv'.levelParams = cv.levelParams ∧
  (Rules.Annot 0 cv.type cv'.type ∨
    ∃ env₀ ty₀ bs s,
      EnvExt env₀ env ∧
      Rules.Annot 0 cv.type ty₀ ∧
      WhnfTeleRed env₀ 0 bs.length ty₀ bs s ∧
      Rules.Annot 0 (closeTelescope bs 0 (.sort s)) cv'.type)

theorem InstallsIndFormer.mono {env env' : Env .anon} {cv cv' : ConstantVal .anon}
    (hExt : EnvExt env env') (h : InstallsIndFormer env cv cv') :
    InstallsIndFormer env' cv cv' := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with hAn | ⟨env₀, ty₀, bs, s, hE0, h1, h2, h3⟩
  · exact Or.inl hAn
  · exact Or.inr ⟨env₀, ty₀, bs, s, hE0.trans hExt, h1, h2, h3⟩

/-- **Full uniform owned installation relation (`InstallsOwned`):**
- On `.defnInfo`, `.thmInfo`, `.axiomInfo`, `.ctorInfo`: IDENTICAL to `ConditionalSound.Installs`
  (exact `Rules.Annot 0` on every expression slot, exact name, level parameters, `nP`, `nF`,
  hint-blind).
- On `.indInfo`: `InstallsIndFormer env cv cv'` (`Rules.Annot 0` on every non-aliased former,
  or `WhnfTeleRed` + `Rules.Annot 0` on def-aliased telescopes).
- On `.recInfo`: exact name, level parameters, `mI`, `rP`, `RecTyJ` (`Rules.Annot 0` +
  `Rules.DefEq` to the generated recursor type), and `StreamRecsRunJ` (`List.Forall₂` on exact
  `ctor`, `nfields`, and `RuleAgreeJ`). -/
def InstallsOwned (env : Env .anon) : ConstantInfo .anon → ConstantInfo .anon → Prop
  | .defnInfo cv v _, .defnInfo cv' v' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .thmInfo cv v, .thmInfo cv' v' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .axiomInfo cv, .axiomInfo cv' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type
  | .indInfo cv _, .indInfo cv' _ =>
      InstallsIndFormer env cv cv'
  | .ctorInfo cv nP nF, .ctorInfo cv' nP' nF' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      nP' = nP ∧ nF' = nF ∧ Rules.Annot 0 cv.type cv'.type
  | .recInfo cv mI rP rules, .recInfo cv' mI' rP' rules' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      mI' = mI ∧ rP' = rP ∧
      ∃ (envC envR : Env .anon) (cvRi : ConstantVal .anon),
        Rules.Annot 0 cv.type cvRi.type ∧
        Rules.DefEq envC 0 cvRi.type cv'.type ∧
        List.Forall₂ (fun rl rl' =>
          rl'.ctor = rl.ctor ∧ rl'.nfields = rl.nfields ∧
          RuleAgreeJ Model.rulesJ envR cv'.levelParams rl.rhs rl'.rhs) rules rules'
  | _, _ => False

theorem InstallsOwned.of_installs {env : Env .anon} {c₀ ci : ConstantInfo .anon}
    (hNonRec : ∀ cv mI rP rs, c₀ ≠ .recInfo cv mI rP rs)
    (h : Installs c₀ ci) : InstallsOwned env c₀ ci := by
  cases c₀ with
  | defnInfo _ _ _ => cases ci <;> first | exact False.elim h | exact h
  | thmInfo _ _ => cases ci <;> first | exact False.elim h | exact h
  | axiomInfo _ => cases ci <;> first | exact False.elim h | exact h
  | indInfo _ _ =>
    cases ci with
    | indInfo _ _ => exact ⟨h.1, h.2.1, Or.inl h.2.2⟩
    | _ => exact False.elim h
  | ctorInfo _ _ _ => cases ci <;> first | exact False.elim h | exact h
  | recInfo cv mI rP rs => exact absurd rfl (hNonRec cv mI rP rs)
  | projInfo _ => cases ci <;> exact False.elim h

theorem InstallsOwned.name_eq {env : Env .anon} {c₀ ci : ConstantInfo .anon}
    (h : InstallsOwned env c₀ ci) : ci.name = c₀.name := by
  cases c₀ <;> cases ci <;> simp only [InstallsOwned, InstallsIndFormer] at h <;>
    first | exact False.elim h | exact h.1

theorem InstallsOwned.mono {env env' : Env .anon} {c₀ ci : ConstantInfo .anon}
    (hExt : EnvExt env env') (h : InstallsOwned env c₀ ci) : InstallsOwned env' c₀ ci := by
  cases c₀ with
  | indInfo _ _ =>
    cases ci with
    | indInfo _ _ => exact InstallsIndFormer.mono hExt h
    | _ => exact False.elim h
  | defnInfo _ _ _ | thmInfo _ _ | axiomInfo _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
    cases ci <;> first | exact False.elim h | exact h

/-- Exact uniform backward provenance of an owned declaration `d` checked into `env`. -/
def OwnedStoredFromDecl (env : Env .anon) (d : Declaration .anon) (ci : ConstantInfo .anon) : Prop :=
  match d with
  | .defnDecl cv val hint => InstallsOwned env (.defnInfo cv val hint) ci
  | .thmDecl cv val => InstallsOwned env (.thmInfo cv val) ci
  | .opaqueDecl cv _ => InstallsOwned env (.axiomInfo cv) ci
  | .axiomDecl cv => InstallsOwned env (.axiomInfo cv) ci
  | .basisDecl _ => PinnedBasis ci
  | .quotDecl _ _ => PinnedBasis ci
  | .indDecl block _ =>
      PinnedBasis ci ∨ ci.name.isAux = true ∨
      ∃ c₀ ∈ block, (c₀.name ∈ reservedBasisNames → False) ∧ InstallsOwned env c₀ ci

theorem OwnedStoredFromDecl.mono {env env' : Env .anon} {d : Declaration .anon}
    {ci : ConstantInfo .anon} (hExt : EnvExt env env')
    (h : OwnedStoredFromDecl env d ci) : OwnedStoredFromDecl env' d ci := by
  cases d with
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ => exact InstallsOwned.mono hExt h
  | basisDecl _ | quotDecl _ _ => exact h
  | indDecl _ _ =>
    rcases h with h1 | h2 | ⟨c₀, hm, hnr, hi⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨c₀, hm, hnr, InstallsOwned.mono hExt hi⟩)

/-! ### 3.1 Exact `checkBlockFast` / `checkBlock` Uniform Fidelity Inversion -/

private theorem whnfTelescope_red
    {ops : CheckerOps .anon (SilentM .anon)}
    (hO : OpsPackW excObsSilent ops Model.rulesJ Rules.Red StoreClosed)
    {env : Env .anon} (hSC : StoreClosed env) :
    ∀ {i n : Nat} {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {s : Level},
      whnfTelescope ops env i n e = .ok (bs, s) →
      WhnfTeleRed env i n e bs s
  | i, 0, e, bs, s, h => by
    unfold whnfTelescope at h
    obtain ⟨e', hwh, h⟩ := excObsSilent.bind_ok h
    cases e' with
    | sort s' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (excObsSilent.pure_ok h)
      exact .nil (hO.whnf env i e (.sort s') hSC hwh)
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      dsimp only at h; exact absurd h (excObsSilent.throw_ne _ _)
  | i, n + 1, e, bs, s, h => by
    unfold whnfTelescope at h
    obtain ⟨e', hwh, h⟩ := excObsSilent.bind_ok h
    cases e' with
    | forallE dom body bm =>
      obtain ⟨⟨bs', s'⟩, hrec, h⟩ := excObsSilent.bind_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (excObsSilent.pure_ok h)
      exact .cons (hO.whnf env i e (.forallE dom body bm) hSC hwh)
        (whnfTelescope_red hO hSC hrec)
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      dsimp only at h; exact absurd h (excObsSilent.throw_ne _ _)

private theorem checkSumTele_fidelity
    {ops : CheckerOps .anon (SilentM .anon)}
    (hO : OpsPackW excObsSilent ops Model.rulesJ Rules.Red StoreClosed)
    {env : Env .anon} (hSC : StoreClosed env)
    {cv cvTa₀ cvTa : ConstantVal .anon} {n : Nat} {s : Level}
    (hc0 : ConstantValCheckJ Model.rulesJ env cv cvTa₀)
    (h : checkSumTele ops env cv n cvTa₀ = .ok (cvTa, s)) :
    InstallsIndFormer env cv cvTa := by
  unfold checkSumTele at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (excObsSilent.pure_ok h)
    obtain ⟨ty₀, hty₀, rfl⟩ := hc0
    exact ⟨rfl, rfl, Or.inl hty₀.2.2.2.2.2.2.1⟩
  · obtain ⟨⟨bs, s'⟩, hwt, h⟩ := excObsSilent.bind_ok h
    obtain ⟨cvTa', hccv, h⟩ := excObsSilent.bind_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (excObsSilent.pure_ok h)
    obtain ⟨hc, _⟩ := checkConstantVal_inv hO hSC hccv
    obtain ⟨ty₀, hty₀, rfl⟩ := hc0
    obtain ⟨ty₁, hty₁, rfl⟩ := hc
    have hred := whnfTelescope_red hO hSC hwt
    have hlen := hred.length_eq
    refine ⟨rfl, rfl, Or.inr ⟨env, ty₀, bs, s', EnvExt.refl env,
      hty₀.2.2.2.2.2.2.1, hlen ▸ hred, hty₁.2.2.2.2.2.2.1⟩⟩

private theorem checkBlockTele_fidelity
    {ops : CheckerOps .anon (SilentM .anon)}
    (hO : OpsPackW excObsSilent ops Model.rulesJ Rules.Red StoreClosed)
    {env : Env .anon} (hSC : StoreClosed env)
    {nP : Nat} {ms : MemberShape .anon} {cvTa : ConstantVal .anon} {s : Level}
    (h : checkBlockTele ops env nP ms = .ok (cvTa, s)) :
    InstallsIndFormer env ms.cvT cvTa := by
  unfold checkBlockTele at h
  obtain ⟨cvTa₀, hc0, h⟩ := excObsSilent.bind_ok h
  obtain ⟨⟨cvTa', s'⟩, htele, h⟩ := excObsSilent.bind_ok h
  obtain ⟨⟨bs, tbody⟩, _, h⟩ := excObsSilent.bind_ok h
  by_cases heq : (tbody == Expr.sort s') = true
  case neg => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (excObsSilent.throw_bind_ne _ _ _)
  simp only [heq, ↓reduceIte] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (excObsSilent.pure_ok h)
  obtain ⟨hc0', _⟩ := checkConstantVal_inv hO hSC hc0
  exact checkSumTele_fidelity hO hSC hc0' htele

private theorem checkBlockTeles_fidelity
    {ops : CheckerOps .anon (SilentM .anon)}
    (hO : OpsPackW excObsSilent ops Model.rulesJ Rules.Red StoreClosed)
    {env : Env .anon} (hSC : StoreClosed env) {nP : Nat} :
    ∀ {mss : List (MemberShape .anon)} {res : List (ConstantVal .anon × Level)},
      checkBlockTeles ops env nP mss = .ok res →
      ∀ (i : Nat) (ms : MemberShape .anon) (cv : ConstantVal .anon) (s : Level),
        mss[i]? = some ms → res[i]? = some (cv, s) → InstallsIndFormer env ms.cvT cv
  | [], _, h, _, _, _, _, hm, _ => by simp at hm
  | ms :: mss, res, h, i, ms', cv, s, hm, hres => by
    unfold checkBlockTeles at h
    obtain ⟨⟨cv0, s0⟩, hr, h⟩ := excObsSilent.bind_ok h
    obtain ⟨rs, hrs, h⟩ := excObsSilent.bind_ok h
    obtain rfl := (excObsSilent.pure_ok h).symm
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm hres
      obtain ⟨rfl, rfl⟩ := hres
      subst hm
      exact checkBlockTele_fidelity hO hSC hr
    | succ i =>
      exact checkBlockTeles_fidelity hO hSC hrs i ms' cv s hm hres

private theorem checkBlockInds_fidelity
    {ops : CheckerOps .anon (SilentM .anon)}
    (hO : OpsPackW excObsSilent ops Model.rulesJ Rules.Red StoreClosed)
    {env env₁ : Env .anon} (hSC : StoreClosed env)
    {p₀ : BlockParts .anon} {isRec : Bool} {cvTas : List (ConstantVal .anon)}
    {p₁ : BlockShape .anon}
    (h : checkBlockInds ops env p₀ isRec = .ok (env₁, cvTas, p₁)) :
    ∀ (i : Nat) (ms : MemberShape .anon) (cvTa : ConstantVal .anon),
      p₀.members[i]? = some ms → cvTas[i]? = some cvTa → InstallsIndFormer env ms.cvT cvTa := by
  unfold checkBlockInds at h
  cases hm0 : p₀.members with
  | nil => rw [hm0] at h; dsimp only at h; exact absurd h (excObsSilent.throw_ne _ _)
  | cons ms0 rest =>
    rw [hm0] at h
    obtain ⟨⟨cvTa0, s0⟩, h0, h⟩ := excObsSilent.bind_ok h
    obtain ⟨cvs, hrest, h⟩ := excObsSilent.bind_ok h
    obtain ⟨⟨⟩, _, h⟩ := excObsSilent.bind_ok h
    have hp := excObsSilent.pure_ok h
    injection hp with _ hp2
    injection hp2 with hcvEq _
    subst hcvEq
    intro i ms cvTa hmi hcvi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmi hcvi
      subst hmi; subst hcvi
      exact checkBlockTele_fidelity hO hSC h0
    | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_map] at hmi hcvi
      cases hcv : cvs[i]? with
      | none => rw [hcv] at hcvi; exact nomatch hcvi
      | some p =>
        rw [hcv] at hcvi
        obtain rfl := Option.some.inj hcvi
        exact checkBlockTeles_fidelity hO hSC hrest i ms p.1 p.2 hmi hcv

private theorem blockSplit_exact_mem :
    ∀ {block : List (ConstantInfo .anon)}
      {cvTs : List (ConstantVal .anon)}
      {cs : List (ConstantVal .anon × Nat × Nat)}
      {rs : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      blockSplit block = some (cvTs, cs, rs) →
      (∀ cv ∈ cvTs, ∃ caps, .indInfo cv caps ∈ block) ∧
      (∀ c ∈ cs, .ctorInfo c.1 c.2.1 c.2.2 ∈ block) ∧
      (∀ r ∈ rs, .recInfo r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ block)
  | [], _, _, _, h => by
    unfold blockSplit at h; cases h
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | .indInfo cv caps :: rest, _, _, _, h => by
    unfold blockSplit at h
    cases hsub : blockSplit rest with
    | none => simp [hsub] at h
    | some q =>
      rcases q with ⟨ts', cs', rs'⟩
      simp [hsub] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_exact_mem hsub
      refine ⟨fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (hcs x hx),
        fun x hx => List.mem_cons_of_mem _ (hrs x hx)⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨caps, List.mem_cons_self⟩
      · obtain ⟨c', hm⟩ := hts x htl; exact ⟨c', List.mem_cons_of_mem _ hm⟩
  | .ctorInfo cv nP nF :: rest, _, _, _, h => by
    unfold blockSplit at h
    cases hsub : blockSplit rest with
    | none => simp [hsub] at h
    | some q =>
      rcases q with ⟨ts', cs', rs'⟩
      simp [hsub] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_exact_mem hsub
      refine ⟨fun x hx => let ⟨c', hm⟩ := hts x hx; ⟨c', List.mem_cons_of_mem _ hm⟩,
        fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (hrs x hx)⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hcs x htl)
  | .recInfo cv mI rP rules :: rest, _, _, _, h => by
    unfold blockSplit at h
    cases hsub : blockSplit rest with
    | none => simp [hsub] at h
    | some q =>
      rcases q with ⟨ts', cs', rs'⟩
      simp [hsub] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_exact_mem hsub
      refine ⟨fun x hx => let ⟨c', hm⟩ := hts x hx; ⟨c', List.mem_cons_of_mem _ hm⟩,
        fun x hx => List.mem_cons_of_mem _ (hcs x hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hrs x htl)
  | .axiomInfo _ :: _, _, _, _, h => nomatch h
  | .defnInfo _ _ _ :: _, _, _, _, h => nomatch h
  | .thmInfo _ _ :: _, _, _, _, h => nomatch h
  | .projInfo _ :: _, _, _, _, h => nomatch h

private theorem blockGroups_mem_f {names : List (Key .anon)} {lps : List LevelParam}
    {nP k : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {g : List (ConstantVal .anon × Nat)} {c : ConstantVal .anon × Nat}
    (hg : g ∈ blockGroups names lps nP k ctors) (hc : c ∈ g) : c ∈ ctors := by
  unfold blockGroups at hg
  split at hg
  · cases hg with
    | head => exact hc
    | tail _ hm => exact nomatch hm
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hg
    exact (List.mem_filter.mp hc).1

private theorem blockParts?_exact_mem {nP : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : BlockParts .anon} (h : blockParts? nP block = some p₀) :
    p₀.nP = nP ∧
    (∀ ms ∈ p₀.members, ms.cvT.name ∉ reservedBasisNames ∧ ∃ caps, .indInfo ms.cvT caps ∈ block) ∧
    (∀ ms ∈ p₀.members, ∀ c ∈ ms.ctors,
      c.1.name ∉ reservedBasisNames ∧ .ctorInfo c.1 nP c.2 ∈ block) ∧
    (∀ rc ∈ p₀.recs,
      rc.cvR.name ∉ reservedBasisNames ∧ .recInfo rc.cvR rc.mI rc.rP rc.rules ∈ block) := by
  unfold blockParts? at h
  cases hsh : blockShape? nP block with
  | none => rw [hsh] at h; exact nomatch h
  | some sh =>
    rw [hsh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold blockShape? at hsh
    cases hsp : blockSplit block with
    | none => rw [hsp] at hsh; exact nomatch hsh
    | some q =>
      obtain ⟨cvTs, cs, rs⟩ := q
      rw [hsp] at hsh; dsimp only at hsh
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_exact_mem hsp
      cases cvTs with
      | nil => exact nomatch hsh
      | cons cvT0 restT =>
        cases rs with
        | nil => exact nomatch hsh
        | cons r0 restR =>
          dsimp only at hsh
          cases hcnt : blockMemberCounts? nP (cvT0 :: restT).length cs.length
              ((cvT0 :: restT).map (·.name)) (r0 :: restR) 0 (cvT0 :: restT) with
          | none => rw [hcnt] at hsh; exact nomatch hsh
          | some nIdxs =>
            rw [hcnt] at hsh; dsimp only at hsh
            split at hsh
            · rename_i hcond
              simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨hTnr, hRnr⟩, _⟩, hCok⟩ := hcond
              have notMem_of_contains_false : ∀ {k : Key .anon},
                  reservedBasisNames.contains k = false → k ∉ reservedBasisNames := by
                intro k hk hm
                have hc : reservedBasisNames.contains k = true := List.contains_iff_mem.mpr hm
                rw [hc] at hk; exact nomatch hk
              split at hsh <;> (
                cases hsh
                refine ⟨rfl, ?_, ?_, ?_⟩
                · intro ms hms
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hms
                  have hcv := (List.of_mem_zip (List.of_mem_zip ha).1).1
                  exact ⟨notMem_of_contains_false (hTnr _ hcv), hts _ hcv⟩
                · intro ms hms c hc
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hms
                  have hct := blockGroups_mem_f (List.of_mem_zip ha).2 hc
                  obtain ⟨c1, hc1, hc1Eq⟩ := List.mem_map.mp hct
                  obtain ⟨⟨hnPEq, _⟩, hnr1⟩ := hCok c1 hc1
                  have h1 : c1.1 = c.1 := congrArg Prod.fst hc1Eq
                  have h2 : c1.2.2 = c.2 := congrArg Prod.snd hc1Eq
                  have hmem := hcs c1 hc1
                  rw [h1, hnPEq, h2] at hmem
                  rw [h1] at hnr1
                  exact ⟨notMem_of_contains_false hnr1, hmem⟩
                · intro rc hrc
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrc
                  exact ⟨notMem_of_contains_false (hRnr r hr), hrs r hr⟩)
            · exact nomatch hsh

private theorem blockTablesRunJ_mem_f {p : BlockShape .anon} :
    ∀ {items : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level))}
      {env env₂ : Env .anon},
      BlockTablesRunJ p items env env₂ →
      ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ci.name.isAux = true
  | _, _, _, .nil, _, hci => Or.inl hci
  | _, _, _, .cons_table _ _ _ _ _ _ hrest, ci, hci => by
    rcases blockTablesRunJ_mem_f hrest ci hci with h1 | hAux
    · cases h1 with
      | head => exact Or.inr rfl
      | tail _ htl => exact Or.inl htl
    · exact Or.inr hAux
  | _, _, _, .cons_skip _ hrest, ci, hci =>
    blockTablesRunJ_mem_f hrest ci hci

private theorem consSumCtors_mem_f {nP : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consSumCtors nP cs env).consts →
      ci ∈ env.consts ∨ ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, _, h => Or.inl h
  | c :: rest, env, ci, h => by
    unfold consSumCtors at h
    rcases consSumCtors_mem_f h with h1 | ⟨c', hc', heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', heq⟩

private theorem consBlockCtors_mem_f {nP : Nat} :
    ∀ {css : List (List (ConstantVal .anon × Nat))} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consBlockCtors nP css env).consts →
      ci ∈ env.consts ∨ ∃ cs ∈ css, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, _, h => Or.inl h
  | cs :: _, _, _, h => by
    unfold consBlockCtors at h
    rcases consBlockCtors_mem_f h with h1 | ⟨cs', hcs', c', hc', heq⟩
    · rcases consSumCtors_mem_f h1 with h2 | ⟨c', hc', heq⟩
      · exact Or.inl h2
      · exact Or.inr ⟨cs, List.mem_cons_self, c', hc', heq⟩
    · exact Or.inr ⟨cs', List.mem_cons_of_mem cs hcs', c', hc', heq⟩

private theorem consBlockInds_mem_f {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consBlockInds p₁ isRec cvTas i env).consts →
      ci ∈ env.consts ∨ ∃ cvTa ∈ cvTas, ∃ caps, ci = .indInfo cvTa caps
  | [], _, _, _, h => Or.inl h
  | cvTa :: _, _, _, _, h => by
    unfold consBlockInds at h
    rcases consBlockInds_mem_f h with h1 | ⟨cv', hcv', caps, heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨cvTa, List.mem_cons_self, _, rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨cv', List.mem_cons_of_mem cvTa hcv', caps, heq⟩

private theorem consBlockRecsT_exact_mem {find? : Key .anon → Option (ConstantInfo .anon)}
    {resolves : Expr .anon → Bool} {p : BlockShape .anon} :
    ∀ {m : Nat} {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
      {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consBlockRecsT find? resolves p m out env).consts →
      ci ∈ env.consts ∨
      ∃ j, j < out.length ∧
        ∃ entry, out[j]? = some entry ∧
          ci = .recInfo entry.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (tgtStoredRules find? resolves entry.1 (p.majorIdxAt (m + j))
              (p.rulePrefixAt (m + j)) entry.2.1 entry.2.2)
  | _, [], _, _, h => Or.inl h
  | m, entry :: rest, env, ci, h => by
    unfold consBlockRecsT at h
    rcases consBlockRecsT_exact_mem h with h1 | ⟨j, hj, e', he', hEq⟩
    · cases h1 with
      | head =>
        exact Or.inr ⟨0, Nat.zero_lt_succ _, entry, rfl, by simp⟩
      | tail _ htl => exact Or.inl htl
    · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, e', he', ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hEq

private theorem recRuleBits_fields (find? : Key .anon → Option (ConstantInfo .anon))
    (recName : Key .anon) (rl : RecRule .anon) :
    (recRuleBits find? recName rl).ctor = rl.ctor ∧
    (recRuleBits find? recName rl).nfields = rl.nfields ∧
    (recRuleBits find? recName rl).rhs = rl.rhs := by
  unfold recRuleBits
  dsimp only
  exact ⟨rfl, rfl, rfl⟩

private theorem sumRules_forall2 {find? : Key .anon → Option (ConstantInfo .anon)}
    {recName : Key .anon} {nP mI rP : Nat} {recTy : Expr .anon}
    {envR : Env .anon} {lps : List LevelParam} :
    ∀ {rls : List (RecRule .anon)} {cs : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)},
      rls.length = cs.length →
      rls.length = rhss.length →
      (∀ (j : Nat) (rl : RecRule .anon) (cA : ConstantVal .anon × Nat) (gen : Expr .anon),
        rls[j]? = some rl → cs[j]? = some cA → rhss[j]? = some gen →
        (rl.ctor == cA.1.name && rl.nfields == cA.2) = true ∧
        RuleAgreeJ Model.rulesJ envR lps rl.rhs gen) →
      List.Forall₂ (fun rl rl' =>
        rl'.ctor = rl.ctor ∧ rl'.nfields = rl.nfields ∧
        RuleAgreeJ Model.rulesJ envR lps rl.rhs rl'.rhs)
        rls (sumRules find? recName nP mI rP recTy cs rhss)
  | [], [], [], _, _, _ => .nil
  | rl :: rls, c :: cs, rhs :: rhss, h1, h2, hall => by
    unfold sumRules
    have h0 := hall 0 rl c rhs rfl rfl rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    have hbits := recRuleBits_fields find? recName
      { ctor := c.1.name, nfields := c.2, ctorParams := nP,
        fire := if Expr.recRulePlain recTy mI rP nP c.1.levelParams then .plain else .inert,
        rhs := rhs, paramsBlind := true }
    refine .cons ⟨hbits.1.trans h0.1.1.symm, hbits.2.1.trans h0.1.2.symm,
      hbits.2.2.symm ▸ h0.2⟩ ?_
    exact sumRules_forall2 (Nat.succ.inj h1) (Nat.succ.inj h2)
      (fun j rl' cA' gen' h1' h2' h3' => hall (j + 1) rl' cA' gen' h1' h2' h3')
  | [], _ :: _, _, h1, _, _ => nomatch h1
  | _ :: _, [], _, h1, _, _ => nomatch h1
  | [], [], _ :: _, _, h2, _ => nomatch h2
  | _ :: _, _ :: _, [], _, h2, _ => nomatch h2

private theorem tgtStoredRules_forall2 {find? : Key .anon → Option (ConstantInfo .anon)}
    {resolves : Expr .anon → Bool} {cv : ConstantVal .anon} {mI rP : Nat}
    {M : TargetMajor .anon} {envR : Env .anon} {lps : List LevelParam}
    {rls : List (RecRule .anon)} {rhss : List (Expr .anon)}
    (h1 : rls.length = M.ctors.length) (h2 : rls.length = rhss.length)
    (hall : ∀ (j : Nat) (rl : RecRule .anon) (cA : ConstantVal .anon × Nat) (gen : Expr .anon),
      rls[j]? = some rl → M.ctors[j]? = some cA → rhss[j]? = some gen →
      (rl.ctor == cA.1.name && rl.nfields == cA.2) = true ∧
      RuleAgreeJ Model.rulesJ envR lps rl.rhs gen) :
    List.Forall₂ (fun rl rl' =>
      rl'.ctor = rl.ctor ∧ rl'.nfields = rl.nfields ∧
      RuleAgreeJ Model.rulesJ envR lps rl.rhs rl'.rhs)
      rls (tgtStoredRules find? resolves cv mI rP M rhss) := by
  have hsum := sumRules_forall2 (find? := find?) (recName := cv.name) (nP := M.nPc)
    (mI := mI) (rP := rP) (recTy := cv.type) h1 h2 hall
  unfold tgtStoredRules
  cases M.member with
  | some _ => exact hsum
  | none =>
    exact List.forall₂_map_right_iff.mpr hsum

/-- **Uniform `checkBlockFast` fidelity theorem:** every non-aux constant newly added by an
accepted `checkBlockFast env block p₀ natOps = .ok env₂` installs an exact non-reserved member
`c₀ ∈ block` under `InstallsOwned env₂ c₀ ci`. -/
theorem checkBlockFast_ownedStoredFromDecl {natOps : Bool}
    {env env₂ : Env .anon} (hSC : StoreClosed env)
    {block : List (ConstantInfo .anon)} {nP : Nat} {p₀ : BlockParts .anon}
    (hparts : blockParts?FO nP block = some p₀)
    (h : checkBlockFast env block p₀ natOps = .ok env₂) :
    EnvExt env env₂ ∧
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨
      OwnedStoredFromDecl env₂ (.indDecl block nP) ci := by
  rw [blockParts?FO_eq] at hparts
  rw [checkBlockFast_eq env block p₀ natOps] at h
  let hO := opsPackW_fastNat_rulesJ (md := .anon) (J := Model.rulesJ) rulesPack_rulesJ natOps fastCheckFuel false
  have hObs : checkBlock (fastOpsSilentNat natOps fastCheckFuel false) env block p₀ = excObsSilent.ok env₂ := h
  obtain ⟨hRun, _⟩ := checkBlock_sound (X := excObsSilent) hO hSC hparts hObs
  have hExt : EnvExt env env₂ := hRun.envExt
  refine ⟨hExt, ?_⟩
  obtain ⟨_, _, _, _, q, hpass, htail⟩ := checkBlock_inv (X := excObsSilent) hObs
  obtain ⟨p₁, ctx, holes, pos, st, hInds, hCtors, _, hCls, _, _, hparams, htbl, hp⟩ :=
    checkBlockPass_inv hpass
  obtain ⟨_, out, _, cvRis, _, hRec, hStream, hTables⟩ := checkBlockTail_inv htail
  have hpc : (p₀.complete p₁).toBlockShape = p₁ := rfl
  rw [hp, hpc] at hRec hStream hTables
  rw [hpc] at hCtors hCls
  rw [hparams, htbl] at hRec
  obtain ⟨⟨sorts, hIR⟩, hSC₁, _⟩ := checkBlockInds_inv hO hSC hInds
  have hFormFid := checkBlockInds_fidelity hO hSC hInds
  have hmem : p₁.members = p₀.members := by rw [hIR.head_sort]; rfl
  have hrecs : p₁.recs = p₀.recs := by rw [hIR.head_sort]; rfl
  have hnP1 : p₁.nP = p₀.nP := by rw [hIR.head_sort]; rfl
  have hlen : q.cvTas.length = p₁.members.length := by rw [hmem]; exact hIR.len_eq
  obtain ⟨hCR, hcclosed⟩ := checkBlockCtors_inv hO hSC₁ hlen hCtors
  have hSCC : StoreClosed (consBlockCtors p₁.nP q.ctorsAs q.env₁) :=
    pred_consBlockCtors hO.pred p₁.nP q.ctorsAs q.env₁ hSC₁ hcclosed
  obtain ⟨g, cvGs, hUR, _, _, _⟩ := uniformRecs_inv hO hSC₁ hSCC hCls hRec hStream
  obtain ⟨hTR, _⟩ := checkBlockTables_inv (X := excObsSilent) hO.pred hTables
  obtain ⟨hnP0, hmemT, hmemCs, hmemR⟩ := blockParts?_exact_mem hparts
  intro ci hci
  rcases blockTablesRunJ_mem_f hTR ci hci with hRecs | hAux
  · rcases consBlockRecsT_exact_mem hRecs with hCtorsM | ⟨j, hjLt, entry, hentSome, rfl⟩
    · rcases consBlockCtors_mem_f hCtorsM with hIndsM | ⟨csA, hcsA, cA, hcA, rfl⟩
      · rw [hIR.env_eq] at hIndsM
        rcases consBlockInds_mem_f hIndsM with hOld | ⟨cvTa, hcvTa, caps, rfl⟩
        · exact Or.inl hOld
        · obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hcvTa
          have hcvSome : q.cvTas[i]? = some cvTa := by rw [List.getElem?_eq_getElem hiLt, hiEq]
          have hiLtM : i < p₀.members.length := by rw [← hIR.len_eq]; exact hiLt
          have hmsSome : p₀.members[i]? = some p₀.members[i] := List.getElem?_eq_getElem hiLtM
          have hIF := (hFormFid i p₀.members[i] cvTa hmsSome hcvSome).mono hExt
          obtain ⟨hnr, caps₀, hm0⟩ := hmemT p₀.members[i] (List.getElem_mem hiLtM)
          exact Or.inr (Or.inr (Or.inr ⟨.indInfo p₀.members[i].cvT caps₀, hm0, hnr, hIF⟩))
      · obtain ⟨mi, hmiLt, hmiEq⟩ := List.getElem_of_mem hcsA
        have hcsSome : q.ctorsAs[mi]? = some csA := by rw [List.getElem?_eq_getElem hmiLt, hmiEq]
        have hmiLtM1 : mi < p₁.members.length := by rw [← hCR.1]; exact hmiLt
        have hmiLtM0 : mi < p₀.members.length := by rw [← hmem]; exact hmiLtM1
        have hmiLtT : mi < q.cvTas.length := by rw [hIR.len_eq]; exact hmiLtM0
        have hmiLtS : mi < q.sortsss.length := by rw [hCR.2.1]; exact hmiLtM1
        obtain ⟨hcsLen, hssLen, hallC⟩ := hCR.2.2 mi p₁.members[mi] q.cvTas[mi] csA q.sortsss[mi]
          (List.getElem?_eq_getElem hmiLtM1) (List.getElem?_eq_getElem hmiLtT)
          hcsSome (List.getElem?_eq_getElem hmiLtS)
        obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hcA
        have hcASome : csA[j]? = some cA := by rw [List.getElem?_eq_getElem hjLt, hjEq]
        have hjLtC : j < p₁.members[mi].ctors.length := by rw [← hcsLen]; exact hjLt
        have hjLtSS : j < q.sortsss[mi].length := by rw [hssLen]; exact hjLtC
        obtain ⟨hnFEq, _, _, hBC⟩ := hallC j p₁.members[mi].ctors[j] cA q.sortsss[mi][j]
          (List.getElem?_eq_getElem hjLtC) hcASome (List.getElem?_eq_getElem hjLtSS)
        obtain ⟨tyC, htyC, hcvCEq⟩ := hBC.1
        have hmsMem0 : p₁.members[mi] ∈ p₀.members := hmem ▸ List.getElem_mem hmiLtM1
        obtain ⟨hnr, hm0⟩ := hmemCs p₁.members[mi] hmsMem0 p₁.members[mi].ctors[j] (List.getElem_mem hjLtC)
        refine Or.inr (Or.inr (Or.inr ⟨.ctorInfo p₁.members[mi].ctors[j].1 nP p₁.members[mi].ctors[j].2,
          hm0, hnr, ?_⟩))
        rw [hcvCEq]
        exact ⟨rfl, rfl, hnP1.trans hnP0, hnFEq, htyC.2.2.2.2.2.2.1⟩
    · have hgen := hUR.gen
      have hstr := hUR.stream
      have hjLtR1 : j < p₁.recs.length := by rw [← hgen.out_len]; exact hjLt
      have hjLtG : j < cvGs.length := by rw [hgen.cvGs_len]; exact hjLtR1
      have hjLtC : j < q.rd.recCls.length := by rw [hgen.recCls_len]; exact hjLtR1
      have hjLtRi : j < cvRis.length := by rw [hgen.cvRis_len]; exact hjLtR1
      have hrcSome : p₁.recs[j]? = some p₁.recs[j] := List.getElem?_eq_getElem hjLtR1
      have hcvGSome : cvGs[j]? = some cvGs[j] := List.getElem?_eq_getElem hjLtG
      have hclsSome : q.rd.recCls[j]? = some q.rd.recCls[j] := List.getElem?_eq_getElem hjLtC
      have hout1 : entry.1 = cvGs[j] :=
        (hgen.out_ok j cvGs[j] q.rd.recCls[j] entry hcvGSome hclsSome hentSome).1
      have hrecTy := hgen.recTys_ok j p₁.recs[j] cvRis[j] q.rd.recCls[j] cvGs[j]
        hrcSome (List.getElem?_eq_getElem hjLtRi) hclsSome hcvGSome
      obtain ⟨_, _, _, gty, _, hccvG, _, _, hdefeq⟩ := hrecTy
      obtain ⟨tyG, _, hcvGEq⟩ := hccvG
      have hcvRiCheck := hgen.cvRis_ok j p₁.recs[j] cvRis[j] hrcSome (List.getElem?_eq_getElem hjLtRi)
      obtain ⟨tyRi, htyRi, hcvRiEq⟩ := hcvRiCheck
      obtain ⟨hl1, hl2, _, hallR⟩ := hstr.recs_ok j p₁.recs[j] entry hrcSome hentSome
      have hrcMem0 : p₁.recs[j] ∈ p₀.recs := hrecs ▸ List.getElem_mem hjLtR1
      obtain ⟨hnr, hm0⟩ := hmemR p₁.recs[j] hrcMem0
      have hmI : p₁.majorIdxAt (0 + j) = p₁.recs[j].mI := by
        simp [BlockShape.majorIdxAt, hjLtR1]
      have hrP : p₁.rulePrefixAt (0 + j) = p₁.recs[j].rP := by
        simp [BlockShape.rulePrefixAt, hjLtR1]
      refine Or.inr (Or.inr (Or.inr ⟨.recInfo p₁.recs[j].cvR p₁.recs[j].mI p₁.recs[j].rP p₁.recs[j].rules,
        hm0, hnr, ?_⟩))
      refine ⟨?_, ?_, hmI, hrP, consBlockCtors p₁.nP q.ctorsAs q.env₁,
        genRecEnvR p₁ g.cls cvGs q.rd.recCls (consBlockCtors p₁.nP q.ctorsAs q.env₁),
        ⟨p₁.recs[j].cvR.name, p₁.recs[j].cvR.levelParams, tyRi⟩,
        htyRi.2.2.2.2.2.2.1, ?_, ?_⟩
      · rw [hout1, hcvGEq]
      · rw [hout1, hcvGEq]
      · rw [hout1]; rw [hcvRiEq] at hdefeq; exact hdefeq
      · exact tgtStoredRules_forall2 hl1 hl2 (fun l rl cA gen hrl hcA hgen' =>
          let ⟨hcn, _, hag⟩ := hallR l rl cA gen hrl hcA hgen'
          ⟨hcn, hag⟩)
  · exact Or.inr (Or.inr (Or.inl hAux))

private theorem basisInstallRun_mem_f {e1 e2 : Env .anon} {cs : List (ConstantInfo .anon)}
    (h : BasisInstallRun e1 cs e2) :
    ∀ ci ∈ e2.consts, ci ∈ e1.consts ∨ ci ∈ cs := by
  induction cs generalizing e1 with
  | nil => cases h; exact fun _ hci => Or.inl hci
  | cons c rest ih =>
    obtain ⟨_, hrest⟩ := h
    intro ci hci
    rcases ih hrest ci hci with h1 | h2
    · cases h1 with
      | head => exact Or.inr List.mem_cons_self
      | tail _ htl => exact Or.inl htl
    · exact Or.inr (List.mem_cons_of_mem c h2)

/-- **Single-declaration uniform `OwnedStoredFromDecl` theorem** directly on `checkDeclTrieFinal`,
covering ALL declarations including single, mutual, and nested uniform inductive blocks. -/
theorem checkDeclTrieFinal_ownedStoredFromDecl {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hnla : NoLateAux ctx.trie limit) (hcaps : FinalCapsMatch ctx env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    EnvExt env env' ∧
    ∀ ci ∈ env'.consts, ci ∈ env.consts ∨ OwnedStoredFromDecl env' d ci := by
  cases d with
  | indDecl block nP =>
    have hchk0 := hchk
    unfold checkDeclTrieFinal at hchk
    cases hanc : declAnchorOkFO (.indDecl block nP) with
    | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
    | true =>
      simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsh : indShapeOkIdx ctx.trie limit block with
      | false => simp only [hsh, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
      | true =>
        simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpin : basisPinHitFO block with
        | some kind =>
          rw [hpin] at hchk
          obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
            checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk0
          rcases hstep with rfl | hrun
          · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
          · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
            refine ⟨hExt, fun ci hci => ?_⟩
            dsimp only [DeclRunJ] at hrun
            rw [basisPinHitFO_eq] at hpin
            rw [hpin] at hrun
            have hmem := basisInstallRun_mem_f hrun.2 ci hci
            rcases hmem with hold | hbas
            · exact Or.inl hold
            · exact Or.inr (Or.inl ⟨kind, hbas⟩)
        | none =>
          rw [hpin] at hchk
          cases hpar : indParamsOkFO nP block with
          | false => simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
          | true =>
            simp only [hpar, ↓reduceIte] at hchk
            cases hbp : blockParts?FO nP block with
            | none => rw [hbp] at hchk; exact nomatch hchk
            | some p₀ =>
              rw [hbp] at hchk; dsimp only at hchk
              cases hcb : checkBlockFast env block p₀ ctx.natOps with
              | error _ => rw [hcb] at hchk; exact nomatch hchk
              | ok env1 =>
                rw [hcb] at hchk; dsimp only at hchk
                have heEq : env1 = env' := by
                  split at hchk; swap; · exact nomatch hchk
                  split at hchk; · exact nomatch hchk
                  cases hsl : slotAdvanceRev? ctx.trie limit (env1.consts.take (env1.consts.length - env.consts.length)) with
                  | none => rw [hsl] at hchk; exact nomatch hchk
                  | some l' =>
                    rw [hsl] at hchk; dsimp only at hchk
                    split at hchk
                    · exact congrArg (fun p => p.2.2) (SilentM.ok.inj hchk)
                    · exact nomatch hchk
                subst heEq
                exact checkBlockFast_ownedStoredFromDecl (StoreClosed.of_envWF hwf) hbp hcb
  | defnDecl cv val hint =>
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
      checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk
    rcases hstep with rfl | hrun
    · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
    · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
      obtain ⟨type', val', hcv, hvf, rfl, _, _⟩ := hrun
      refine ⟨hExt, fun ci hci => ?_⟩
      cases hci with
      | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
      | tail _ htl => exact Or.inl htl
  | thmDecl cv val =>
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
      checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk
    rcases hstep with rfl | hrun
    · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
    · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
      obtain ⟨type', val', hcv, _, hvf, rfl⟩ := hrun
      refine ⟨hExt, fun ci hci => ?_⟩
      cases hci with
      | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
      | tail _ htl => exact Or.inl htl
  | opaqueDecl cv val =>
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
      checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk
    rcases hstep with rfl | hrun
    · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
    · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
      obtain ⟨type', _, hcv, _, rfl⟩ := hrun
      refine ⟨hExt, fun ci hci => ?_⟩
      cases hci with
      | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1⟩
      | tail _ htl => exact Or.inl htl
  | axiomDecl cv =>
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
      checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk
    rcases hstep with rfl | hrun
    · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
    · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
      rcases hrun with ⟨_, rfl⟩ | ⟨type', hcv, hstd⟩
      · exact ⟨hExt, fun _ hci => Or.inl hci⟩
      · rcases hstd with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
        · refine ⟨hExt, fun ci hci => ?_⟩
          cases hci with
          | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1⟩
          | tail _ htl => exact Or.inl htl
        · exact ⟨hExt, fun _ hci => Or.inl hci⟩
  | basisDecl kind =>
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
      checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk
    rcases hstep with rfl | hrun
    · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
    · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
      refine ⟨hExt, fun ci hci => ?_⟩
      rcases basisInstallRun_mem_f hrun.2 ci hci with hold | hbas
      · exact Or.inl hold
      · exact Or.inr ⟨kind, hbas⟩
  | quotDecl k cv =>
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
      checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim hchk
    rcases hstep with rfl | hrun
    · exact ⟨EnvExt.refl env', fun _ hci => Or.inl hci⟩
    · have hExt := declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
      cases k with
      | type =>
        refine ⟨hExt, fun ci hci => ?_⟩
        rcases basisInstallRun_mem_f hrun.2 ci hci with hold | hbas
        · exact Or.inl hold
        · exact Or.inr ⟨.quotK, hbas⟩
      | ctor | lift | ind | sound =>
        cases hrun; exact ⟨EnvExt.refl env, fun _ hci => Or.inl hci⟩

/-- Loop-level uniform `OwnedStoredFromDecl` for self-contained `checkDeclsTrieFinalLoop`. -/
theorem checkDeclsTrieFinalLoop_ownedStoredFromDecl {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelTU V .verified env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      EnvExt env env' ∧
      ∀ ci ∈ env'.consts, ci ∈ env.consts ∨ ∃ d ∈ ds, OwnedStoredFromDecl env' d ci
  | [], _, _, _, _, env, env', _, _, _, _, _, _, _, h => by
    have heEq : env = env' := congrArg (fun p => p.2.2) (SilentM.ok.inj h)
    subst heEq
    exact ⟨EnvExt.refl env, fun _ hci => Or.inl hci⟩
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      have ⟨⟨mp, _⟩, _⟩ := h0.toT
      obtain ⟨hExt1, hOwn1⟩ := checkDeclTrieFinal_ownedStoredFromDecl hinv hag hnlaLim0 hcaps
        mp.base2.wf hrc mp.toEnvFacts.nat_op_guard hprim hd
      obtain ⟨_, _, _, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelTU hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨hExt2, hOwn2⟩ :=
        checkDeclsTrieFinalLoop_ownedStoredFromDecl hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 h
      refine ⟨hExt1.trans hExt2, fun ci hci => ?_⟩
      rcases hOwn2 ci hci with hIn1 | ⟨d', hd', hSt'⟩
      · rcases hOwn1 ci hIn1 with hIn0 | hSt
        · exact Or.inl hIn0
        · exact Or.inr ⟨d, List.mem_cons_self, hSt.mono hExt2⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hSt'⟩

/-- Self-contained `runCertifiedKernelTrie` uniform backward provenance. -/
theorem runCertifiedKernelTrie_ownedStoredFromDecl (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    ∀ ci ∈ env.consts, ∃ d ∈ ds, OwnedStoredFromDecl env d ci := by
  unfold runCertifiedKernelTrie at h
  cases hp : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hp] at h; exact nomatch h
  | some planned =>
    rw [hp] at h; dsimp only at h
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hc] at h; exact nomatch h
    | ok res =>
      rw [hc] at h; cases h
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hc
      dsimp only at hc
      have hlenEmpty : (Env.empty (md := .anon)).consts.length = 0 := rfl
      rw [hlenEmpty, Nat.zero_add] at hc
      split at hc; · exact nomatch hc
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts)
            (mkFinalTrieFrom Env.empty planned) 0, 0, Env.empty) ds with
      | error _ => rw [hl] at hc; exact nomatch hc
      | ok st =>
        obtain ⟨ctx1, limit1, env1⟩ := st
        rw [hl] at hc; dsimp only at hc
        split at hc; swap; · exact nomatch hc
        rename_i hlim
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hc)
        have hlimEq : limit1 = planned.length := by simpa using Nat.eq_of_beq_eq_true hlim
        have hinv := mkFinalTrieFrom_inv (Env.empty (md := .anon)) planned
        have hag0 := mkFinalTrieFrom_agree (Env.empty (md := .anon)) planned
        have hcaps0 := FinalCapsMatch.mkFinalEnvWith
          (natOps := !listHasNatOpRoleFO (Env.empty (md := .anon)).consts) hag0
        have hnlaEnd : NoLateAux (mkFinalTrieFrom (Env.empty (md := .anon)) planned) limit1 :=
          NoLateAux.of_bound (fun _ _ _ hf => by
            have := mkFinalTrieFrom_bound (Env.empty (md := .anon)) planned hf
            have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
            simpa [hlen0, hlimEq] using this)
        obtain ⟨_, hOwn⟩ := checkDeclsTrieFinalLoop_ownedStoredFromDecl (V := V)
          hinv hag0 hnlaEnd hcaps0 RecCtorsResolved.empty (PrimEnableValid.none Env.empty)
          EnvModelTU.empty hl
        intro ci hci
        rcases hOwn ci hci with hEmpty | hFound
        · exact nomatch hEmpty
        · exact hFound

/-! ## Section 4: Full Uniform Builder Fidelity (Owned + Assumed) -/

private theorem mem_listAppendConstInfo_f {xs ys : List (ConstantInfo .anon)} {c : ConstantInfo .anon} :
    c ∈ listAppendConstInfo xs ys ↔ c ∈ xs ∨ c ∈ ys := by
  induction xs with
  | nil => simp [listAppendConstInfo]
  | cons hd tl ih =>
    simp only [listAppendConstInfo, List.mem_cons, ih, or_assoc]

private theorem collectInds_convert_eq_plain
    (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (blockAddr : Addr64) (numParams indLvls : Nat)
    (ctx : ConvCtx) (shareTree : IdxExprTree) :
    ∀ (idx : Nat) (ms : List WMutConst)
      (indInfos ctorInfos : List (ConstantInfo .anon)) (ctorKeys : List (Key .anon)),
      convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls ctx shareTree idx ms =
        some (indInfos, ctorInfos, ctorKeys) →
      ∃ indLvlsOut,
        plainIndMembers.collectInds rt hashWordsFn blockAddr ctx shareTree idx ms =
          some (indInfos, ctorInfos, ctorKeys, indLvlsOut)
  | _, [], _, _, _, h => by
    unfold convertMutsIndBlock.collectInds at h; cases h
    exact ⟨0, rfl⟩
  | idx, .indc ind :: rest, indInfos, ctorInfos, ctorKeys, h => by
    unfold convertMutsIndBlock.collectInds at h
    cases hok : (!ind.isUnsafe && Nat.beq ind.params numParams && Nat.beq ind.lvls indLvls) with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      simp only [Bool.and_eq_true] at hok
      have hpEq : ind.params = numParams := (natBeq_eq_true _ _).mp hok.1.2
      have hlEq : ind.lvls = indLvls := (natBeq_eq_true _ _).mp hok.2
      cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
      | none => rw [hty] at h; exact nomatch h
      | some kty =>
        rw [hty] at h; dsimp only at h
        split at h; · exact nomatch h
        cases hct : convertWCtors rt hashWordsFn blockAddr idx indLvls numParams shareTree ctx ind.ctors with
        | none => rw [hct] at h; exact nomatch h
        | some cs =>
          rw [hct] at h; dsimp only at h
          cases hrec : convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls
              ctx shareTree (Nat.succ idx) rest with
          | none => rw [hrec] at h; exact nomatch h
          | some p =>
            obtain ⟨rI, rC, rK⟩ := p
            rw [hrec] at h; cases h
            obtain ⟨lvlsOut, hplainRec⟩ :=
              collectInds_convert_eq_plain rt hashWordsFn blockAddr numParams indLvls
                ctx shareTree (Nat.succ idx) rest rI rC rK hrec
            refine ⟨ind.lvls, ?_⟩
            unfold plainIndMembers.collectInds
            rw [hty]; dsimp only
            rw [hlEq, hpEq, hct]; dsimp only
            rw [hplainRec]
  | idx, .recr _ :: rest, indInfos, ctorInfos, ctorKeys, h => by
    unfold convertMutsIndBlock.collectInds at h
    obtain ⟨lvlsOut, hplainRec⟩ :=
      collectInds_convert_eq_plain rt hashWordsFn blockAddr numParams indLvls
        ctx shareTree (Nat.succ idx) rest indInfos ctorInfos ctorKeys h
    exact ⟨lvlsOut, by unfold plainIndMembers.collectInds; exact hplainRec⟩
  | _, .defn _ :: _, _, _, _, h => by
    unfold convertMutsIndBlock.collectInds at h; exact nomatch h

private theorem convertWCtors_names_eq_wCtorKeys
    (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (blockAddr : Addr64) (indIdx indLvls numParams : Nat)
    (shareTree : IdxExprTree) (ctx : ConvCtx) :
    ∀ (ctors : List WCtor) (pos : Nat) (ctorInfos : List (ConstantInfo .anon)),
      convertWCtors rt hashWordsFn blockAddr indIdx indLvls numParams shareTree ctx ctors pos =
        some ctorInfos →
      constantInfoNames ctorInfos = wCtorKeys rt hashWordsFn blockAddr indIdx ctors
  | [], _, _, h => by unfold convertWCtors at h; cases h; rfl
  | ct :: rest, pos, ctorInfos, h => by
    unfold convertWCtors at h
    split at h; · exact nomatch h
    cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
    | none => rw [hty] at h; exact nomatch h
    | some kty =>
      rw [hty] at h; dsimp only at h
      cases hrec : convertWCtors rt hashWordsFn blockAddr indIdx indLvls numParams shareTree ctx
          rest (Nat.succ pos) with
      | none => rw [hrec] at h; exact nomatch h
      | some restCs =>
        rw [hrec] at h; cases h
        unfold constantInfoNames wCtorKeys
        exact congrArg (List.cons _)
          (convertWCtors_names_eq_wCtorKeys rt hashWordsFn blockAddr indIdx indLvls numParams
            shareTree ctx rest (Nat.succ pos) restCs hrec)

private theorem firstCtorKeys_of_single_ind
    (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (blockAddr : Addr64) (numParams indLvls : Nat)
    (ctx : ConvCtx) (shareTree : IdxExprTree) :
    ∀ (idx : Nat) (ms : List WMutConst) (firstPos : Nat) (firstInd : WInd)
      (indInfos ctorInfos : List (ConstantInfo .anon)) (ctorKeys : List (Key .anon)),
      findFirstIndc idx ms = some (firstPos, firstInd) →
      convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls ctx shareTree idx ms =
        some (indInfos, ctorInfos, ctorKeys) →
      indInfos.length = 1 →
      ctorKeys = wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors
  | _, [], _, _, _, _, _, hfi, _, _ => by unfold findFirstIndc at hfi; exact nomatch hfi
  | idx, .indc ind :: rest, firstPos, firstInd, indInfos, ctorInfos, ctorKeys, hfi, hci, hlen => by
    unfold findFirstIndc at hfi; cases hfi
    unfold convertMutsIndBlock.collectInds at hci
    split at hci; · exact nomatch hci
    cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
    | none => rw [hty] at hci; exact nomatch hci
    | some kty =>
      rw [hty] at hci; dsimp only at hci
      split at hci; · exact nomatch hci
      cases hct : convertWCtors rt hashWordsFn blockAddr idx indLvls numParams shareTree ctx ind.ctors with
      | none => rw [hct] at hci; exact nomatch hci
      | some cs =>
        rw [hct] at hci; dsimp only at hci
        cases hrec : convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls
            ctx shareTree (Nat.succ idx) rest with
        | none => rw [hrec] at hci; exact nomatch hci
        | some p =>
          obtain ⟨rI, rC, rK⟩ := p
          rw [hrec] at hci; cases hci
          have hrI : rI = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          have hrK : rK = [] := by
            have aux : ∀ (j : Nat) (xs : List WMutConst) (a b : List (ConstantInfo .anon)) (k : List (Key .anon)),
                convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls ctx shareTree j xs =
                  some (a, b, k) → a = [] → k = [] := by
              intro j xs
              induction xs generalizing j with
              | nil => intro a b k h _; unfold convertMutsIndBlock.collectInds at h; cases h; rfl
              | cons m xs' ih =>
                intro a b k h ha
                cases m with
                | indc ind' =>
                  unfold convertMutsIndBlock.collectInds at h
                  split at h; · exact nomatch h
                  cases h1 : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind'.typ with
                  | none => rw [h1] at h; exact nomatch h
                  | some _ =>
                    rw [h1] at h; dsimp only at h
                    split at h; · exact nomatch h
                    cases h2 : convertWCtors rt hashWordsFn blockAddr j indLvls numParams shareTree ctx ind'.ctors with
                    | none => rw [h2] at h; exact nomatch h
                    | some _ =>
                      rw [h2] at h; dsimp only at h
                      cases h3 : convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls ctx shareTree (Nat.succ j) xs' with
                      | none => rw [h3] at h; exact nomatch h
                      | some _ => rw [h3] at h; cases h; exact nomatch ha
                | recr _ =>
                  unfold convertMutsIndBlock.collectInds at h
                  exact ih (Nat.succ j) a b k h ha
                | defn _ => unfold convertMutsIndBlock.collectInds at h; exact nomatch h
            exact aux (Nat.succ idx) rest rI rC rK hrec hrI
          subst hrK
          have hNilApp : ∀ ks : List (Key .anon), listAppendKey ks [] = ks := by
            intro ks; induction ks with
            | nil => rfl
            | cons _ _ ih => simp [listAppendKey, ih]
          rw [hNilApp]
          exact convertWCtors_names_eq_wCtorKeys rt hashWordsFn blockAddr idx indLvls numParams
            shareTree ctx ind.ctors 0 cs hct
  | idx, .recr _ :: rest, firstPos, firstInd, indInfos, ctorInfos, ctorKeys, hfi, hci, hlen => by
    unfold findFirstIndc at hfi
    unfold convertMutsIndBlock.collectInds at hci
    exact firstCtorKeys_of_single_ind rt hashWordsFn blockAddr numParams indLvls ctx shareTree
      (Nat.succ idx) rest firstPos firstInd indInfos ctorInfos ctorKeys hfi hci hlen
  | _, .defn _ :: _, _, _, _, _, _, _, hci, _ => by
    unfold convertMutsIndBlock.collectInds at hci; exact nomatch hci

private theorem convertLoadedRecLC_plainRecForBlock
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {blockAddr : Addr64} {blkLC : LoadedConst}
    {ms : List WMutConst} {firstPos : Nat} {firstInd : WInd}
    {numParams numInds : Nat} {kSingle? : Option Bool}
    {firstCtorKeys : List (Key .anon)} {lc : LoadedConst}
    {rInfos : List (ConstantInfo .anon)}
    (hBlk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (hFirst : findFirstIndc 0 ms = some (firstPos, firstInd))
    (hRecLk : constTrieLookup st.consts lc.addr = some lc)
    (hSingleCKeys : numInds = 1 →
      firstCtorKeys = wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors)
    (hconv : convertLoadedRecLC rt hashWordsFn st firstInd.lvls numParams numInds kSingle?
      (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)) firstCtorKeys lc =
      some rInfos) :
    ∀ c₀ ∈ rInfos,
      c₀ ∈ plainRecForBlock rt hashWordsFn st.consts st.blobs blockAddr lc.addr := by
  unfold convertLoadedRecLC at hconv
  cases hu : wConstIsUnsafe lc.c with
  | true => rw [hu] at hconv; exact nomatch hconv
  | false =>
    rw [hu] at hconv; dsimp only at hconv
    cases hinfo : lc.c.info with
    | recr r =>
      rw [hinfo] at hconv; dsimp only at hconv
      split at hconv; · exact nomatch hconv
      have hEqCK : ctorKeysOfRecMajor rt hashWordsFn st lc.c r =
          plainCtorKeysOfRecMajor rt hashWordsFn st.consts lc.c r :=
        ctorKeysOfRecMajor_eq_plainCtorKeysOfRecMajor rt hashWordsFn st lc.c r
      rw [hEqCK] at hconv
      cases hpck : plainCtorKeysOfRecMajor rt hashWordsFn st.consts lc.c r with
      | some ks =>
        rw [hpck] at hconv; dsimp only at hconv
        cases hwr : convertWRec (keyOfAddr rt lc.addr) firstInd.lvls ks r lc.c.sharing
            (buildIdxDigestTree lc.c.refs) (buildRefKeysTree rt lc.c.refs)
            (idxKeyInsert .empty 0 (keyOfAddr rt lc.addr)) lc.c.univs st.blobs with
        | none => rw [hwr] at hconv; exact nomatch hconv
        | some rInfo =>
          rw [hwr] at hconv; cases hconv
          intro c₀ hc₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀; subst hc₀
          unfold plainRecForBlock
          rw [hBlk, hRecLk]; dsimp only
          rw [hBlkInfo]; dsimp only
          rw [hFirst]; dsimp only
          rw [hinfo]; dsimp only
          rw [hpck]; dsimp only
          rw [hwr]; exact List.mem_cons_self
      | none =>
        rw [hpck] at hconv; dsimp only at hconv
        cases hn1 : Nat.beq numInds 1 with
        | false => rw [hn1] at hconv; exact nomatch hconv
        | true =>
          rw [hn1] at hconv
          have hni1 : numInds = 1 := (natBeq_eq_true _ _).mp hn1
          have hfck := hSingleCKeys hni1
          cases hma : wRecMajorIndAddr? lc.c r with
          | none => rw [hma] at hconv; exact nomatch hconv
          | some ma =>
            rw [hma] at hconv; dsimp only at hconv
            cases hdeq : addr64Eq ma (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)) with
            | false => simp only [hdeq, Bool.false_eq_true, ↓reduceIte] at hconv; exact nomatch hconv
            | true =>
              simp only [hdeq, ↓reduceIte] at hconv
              cases hwr : convertWRec (keyOfAddr rt lc.addr) firstInd.lvls firstCtorKeys r lc.c.sharing
                  (buildIdxDigestTree lc.c.refs) (buildRefKeysTree rt lc.c.refs)
                  (idxKeyInsert .empty 0 (keyOfAddr rt lc.addr)) lc.c.univs st.blobs with
              | none => rw [hwr] at hconv; exact nomatch hconv
              | some rInfo =>
                rw [hwr] at hconv; cases hconv
                intro c₀ hc₀
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀; subst hc₀
                unfold plainRecForBlock
                rw [hBlk, hRecLk]; dsimp only
                rw [hBlkInfo]; dsimp only
                rw [hFirst]; dsimp only
                rw [hinfo]; dsimp only
                simp only [hpck, hma, hdeq, ↓reduceIte]
                rw [← hfck, hwr]; exact List.mem_cons_self
    | muts rms =>
      rw [hinfo] at hconv; dsimp only at hconv
      cases rms with
      | nil => exact nomatch hconv
      | cons m0 mrest =>
        dsimp only at hconv
        cases hsum : sumWRecRulesInMuts (m0 :: mrest) with
        | none => rw [hsum] at hconv; exact nomatch hconv
        | some _ =>
          rw [hsum] at hconv; dsimp only at hconv
          split at hconv; · exact nomatch hconv
          have hgoEq : ∀ (j : Nat) (xs : List WMutConst),
              convertLoadedRecLC.go rt hashWordsFn st firstInd.lvls lc
                (buildIdxDigestTree lc.c.refs) (buildRefKeysTree rt lc.c.refs)
                (buildIdxKeyTree (mutRecurKeys rt hashWordsFn lc.addr 0 (m0 :: mrest))) j xs =
              plainRecForBlockGo rt hashWordsFn st.consts st.blobs lc.addr lc.c firstInd.lvls
                (buildIdxDigestTree lc.c.refs) (buildRefKeysTree rt lc.c.refs)
                (buildIdxKeyTree (mutRecurKeys rt hashWordsFn lc.addr 0 (m0 :: mrest))) j xs := by
            intro j xs
            induction xs generalizing j with
            | nil => rfl
            | cons m xs' ih =>
              cases m with
              | recr r =>
                unfold convertLoadedRecLC.go plainRecForBlockGo
                rw [ctorKeysOfRecMajor_eq_plainCtorKeysOfRecMajor]
                cases plainCtorKeysOfRecMajor rt hashWordsFn st.consts lc.c r with
                | none => rfl
                | some cKeys =>
                  dsimp only
                  rw [ih]
                  cases convertWRec (keyOfAddr rt (mutMemberProjAddr hashWordsFn lc.addr j (WMutConst.recr r)))
                    firstInd.lvls cKeys r lc.c.sharing (buildIdxDigestTree lc.c.refs)
                    (buildRefKeysTree rt lc.c.refs)
                    (buildIdxKeyTree (mutRecurKeys rt hashWordsFn lc.addr 0 (m0 :: mrest))) lc.c.univs st.blobs <;> rfl
              | indc _ | defn _ => rfl
          rw [hgoEq] at hconv
          intro c₀ hc₀
          unfold plainRecForBlock
          rw [hBlk, hRecLk]; dsimp only
          rw [hBlkInfo]; dsimp only
          rw [hFirst]; dsimp only
          rw [hinfo]; dsimp only
          rw [hconv]; exact hc₀
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hconv; exact nomatch hconv

private theorem collectExternalRecs_plainRecForBlock
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {blockAddr : Addr64} {blkLC : LoadedConst}
    {ms : List WMutConst} {firstPos : Nat} {firstInd : WInd}
    {numParams numInds : Nat} {kSingle? : Option Bool}
    {firstCtorKeys : List (Key .anon)}
    (hBlk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (hFirst : findFirstIndc 0 ms = some (firstPos, firstInd))
    (hSingleCKeys : numInds = 1 →
      firstCtorKeys = wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors) :
    ∀ {lcs : List LoadedConst} {extRecs : List (ConstantInfo .anon)},
      (∀ lc ∈ lcs, constTrieLookup st.consts lc.addr = some lc) →
      collectExternalRecs rt hashWordsFn st firstInd.lvls numParams numInds kSingle?
        (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)) firstCtorKeys lcs =
        some extRecs →
      ∀ c₀ ∈ extRecs, ∃ recAddr,
        (constTrieLookup st.consts recAddr).isSome = true ∧
        c₀ ∈ plainRecForBlock rt hashWordsFn st.consts st.blobs blockAddr recAddr
  | [], _, _, h, _, hc => by unfold collectExternalRecs at h; cases h; exact nomatch hc
  | lc :: rest, extRecs, hInC, h, c₀, hc => by
    unfold collectExternalRecs at h
    cases h1 : convertLoadedRecLC rt hashWordsFn st firstInd.lvls numParams numInds kSingle?
        (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)) firstCtorKeys lc with
    | none => rw [h1] at h; exact nomatch h
    | some rInfos =>
      rw [h1] at h; dsimp only at h
      cases h2 : collectExternalRecs rt hashWordsFn st firstInd.lvls numParams numInds kSingle?
          (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)) firstCtorKeys rest with
      | none => rw [h2] at h; exact nomatch h
      | some restRs =>
        rw [h2] at h; cases h
        rcases mem_listAppendConstInfo_f.mp hc with hL | hR
        · have hLk := hInC lc List.mem_cons_self
          exact ⟨lc.addr, by rw [hLk]; rfl,
            convertLoadedRecLC_plainRecForBlock hBlk hBlkInfo hFirst hLk hSingleCKeys h1 c₀ hL⟩
        · exact collectExternalRecs_plainRecForBlock hBlk hBlkInfo hFirst hSingleCKeys
            (fun x hx => hInC x (List.mem_cons_of_mem lc hx)) h2 c₀ hR

private theorem filterOwnedStandaloneRecs_subset (assumedSet : AddrNatTrie) :
    ∀ (lcs : List LoadedConst) (lc : LoadedConst),
      lc ∈ filterOwnedStandaloneRecs assumedSet lcs → lc ∈ lcs
  | [], _, h => nomatch h
  | x :: xs, lc, h => by
    unfold filterOwnedStandaloneRecs at h
    cases ha : addrSetContains assumedSet x.addr with
    | true =>
      rw [ha] at h
      exact List.mem_cons_of_mem x (filterOwnedStandaloneRecs_subset assumedSet xs lc h)
    | false =>
      rw [ha] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (filterOwnedStandaloneRecs_subset assumedSet xs lc htl)

private theorem findFirstCanonicalAssumedRec_mem (assumedSet : AddrNatTrie)
    (indLvls numParams indIndices numCtors : Nat) :
    ∀ (lcs : List LoadedConst) (lc : LoadedConst),
      findFirstCanonicalAssumedRec assumedSet indLvls numParams indIndices numCtors lcs = some lc →
      lc ∈ lcs
  | [], _, h => by unfold findFirstCanonicalAssumedRec at h; exact nomatch h
  | x :: xs, lc, h => by
    unfold findFirstCanonicalAssumedRec at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x
        (findFirstCanonicalAssumedRec_mem assumedSet indLvls numParams indIndices numCtors xs lc h)

private theorem selectRecsForInd_subset
    (assumedSet : AddrNatTrie) (hasBlockRecs : Bool)
    (numInds indLvls numParams indIndices numCtors : Nat)
    (rawExtLCs : List LoadedConst) :
    ∀ lc ∈ selectRecsForInd assumedSet hasBlockRecs numInds indLvls numParams indIndices numCtors rawExtLCs,
      lc ∈ rawExtLCs := by
  intro lc hlc
  unfold selectRecsForInd at hlc
  cases hasBlockRecs with
  | true => exact filterOwnedStandaloneRecs_subset assumedSet rawExtLCs lc hlc
  | false =>
    dsimp only at hlc
    cases hown : filterOwnedStandaloneRecs assumedSet rawExtLCs with
    | cons _ _ =>
      rw [hown] at hlc
      exact filterOwnedStandaloneRecs_subset assumedSet rawExtLCs lc (hown ▸ hlc)
    | nil =>
      rw [hown] at hlc; dsimp only at hlc
      cases hn1 : Nat.beq numInds 1 with
      | false => rw [hn1] at hlc; exact nomatch hlc
      | true =>
        rw [hn1] at hlc; dsimp only at hlc
        cases hf : findFirstCanonicalAssumedRec assumedSet indLvls numParams indIndices numCtors rawExtLCs with
        | none => rw [hf] at hlc; exact nomatch hlc
        | some rc =>
          rw [hf] at hlc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
          subst hlc
          exact findFirstCanonicalAssumedRec_mem assumedSet indLvls numParams indIndices numCtors rawExtLCs lc hf

private theorem basisRecFallback?_reserved {k : Key .anon} {ci : ConstantInfo .anon}
    (h : basisRecFallback? k = some ci) : ci.name ∈ reservedBasisNames := by
  unfold basisRecFallback? at h
  cases k with
  | id _ | aux _ _ => exact nomatch h
  | role r =>
    dsimp only at h
    repeat (split at h; · cases h; decide)
    exact nomatch h

private theorem buildSynthRecRules_isAux :
    ∀ {T : Key .anon} {lps : List LevelParam} {elim : LevelParam}
      {large kFlag : Bool} {nP nIdx : Nat} {tty : Expr .anon}
      {ctors4 : List (Key .anon × Nat × Expr .anon × List Nat)}
      {recKey : Key .anon} {rlvls : List Level} {j : Nat}
      {xs : List (Key .anon × Nat × Expr .anon × List Nat)} {rs : List (RecRule .anon)},
      buildSynthRecRules T lps elim large kFlag nP nIdx tty ctors4 recKey rlvls j xs = some rs →
      True
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial

private theorem synthRecCVs_names_aux (g : ClassGen .anon) (firstKey : Key .anon)
    (rlps : List LevelParam) :
    ∀ (c rem : Nat) (cvs : List (ConstantVal .anon)),
      synthRecCVs g firstKey rlps c rem = some cvs →
      ∀ cv ∈ cvs, cv.name.isAux = true
  | _, 0, _, h, _, hc => by unfold synthRecCVs at h; cases h; exact nomatch hc
  | c, rem + 1, cvs, h, cv, hc => by
    unfold synthRecCVs at h
    cases h1 : classGenRecTyFO g c with
    | none => rw [h1] at h; exact nomatch h
    | some gty =>
      rw [h1] at h; dsimp only at h
      cases h2 : synthRecCVs g firstKey rlps (Nat.succ c) rem with
      | none => rw [h2] at h; exact nomatch h
      | some more =>
        rw [h2] at h; cases h
        rcases List.mem_cons.mp hc with rfl | htl
        · cases c <;> rfl
        · exact synthRecCVs_names_aux g firstKey rlps (Nat.succ c) rem more h2 cv htl

private theorem synthRecInfos_names_aux (p : BlockShape .anon) (auxCount : Nat)
    (g : ClassGen .anon) (recCls : List Nat) (cvGsAll : List (ConstantVal .anon))
    (rlvls : List Level) (rulePrefix : Nat) :
    ∀ (c : Nat) (cvGs : List (ConstantVal .anon)) (Ms : List (TargetMajor .anon))
      (out : List (ConstantInfo .anon)),
      (∀ cv ∈ cvGs, cv.name.isAux = true) →
      synthRecInfos p auxCount g recCls cvGsAll rlvls rulePrefix c cvGs Ms = some out →
      ∀ ci ∈ out, ci.name.isAux = true
  | _, [], _, _, _, h, _, hc => by unfold synthRecInfos at h; cases h; exact nomatch hc
  | c, cvG :: restCV, Ms, out, hall, h, ci, hc => by
    unfold synthRecInfos at h
    cases Ms with
    | nil => exact nomatch h
    | cons M restM =>
      dsimp only at h
      cases h1 : synthClassRecRules g recCls cvGsAll rlvls c (recKExpectedFO p auxCount M.member)
          (g.ctors.getD c []) with
      | none => rw [h1] at h; exact nomatch h
      | some rules =>
        rw [h1] at h; dsimp only at h
        cases h2 : synthRecInfos p auxCount g recCls cvGsAll rlvls rulePrefix
            (Nat.succ c) restCV restM with
        | none => rw [h2] at h; exact nomatch h
        | some more =>
          rw [h2] at h; cases h
          rcases List.mem_cons.mp hc with rfl | htl
          · exact hall cvG List.mem_cons_self
          · exact synthRecInfos_names_aux p auxCount g recCls cvGsAll rlvls rulePrefix
              (Nat.succ c) restCV restM more (fun x hx => hall x (List.mem_cons_of_mem _ hx))
              h2 ci htl

private theorem synthBlockRecsGeneral_isAux {trie : FinalTrie .anon}
    {indInfos ctorInfos sRecs : List (ConstantInfo .anon)} {numParams : Nat} {natOps : Bool}
    (h : synthBlockRecsGeneral trie indInfos ctorInfos numParams natOps = some sRecs) :
    ∀ ci ∈ sRecs, ci.name.isAux = true := by
  unfold synthBlockRecsGeneral at h
  cases h1 : extractIndCVs indInfos with
  | none => rw [h1] at h; exact nomatch h
  | some cvTs =>
    rw [h1] at h; cases cvTs with
    | nil => exact nomatch h
    | cons cvT0 restCVT =>
      dsimp only at h
      cases h2 : extractCtorListChecked numParams ctorInfos with
      | none => rw [h2] at h; exact nomatch h
      | some cs =>
        rw [h2] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        rename_i cvGs hcvs
        exact synthRecInfos_names_aux _ _ _ _ _ _ _ _ _ _ sRecs
          (synthRecCVs_names_aux _ _ _ _ _ _ hcvs) h

private theorem synthRecFromParts_isAux {cvT : ConstantVal .anon} {tty : Expr .anon}
    {numParams indIndices : Nat} {large kFlag : Bool}
    {cs : List (ConstantVal .anon × Nat)} {sRecs : List (ConstantInfo .anon)}
    (h : synthRecFromParts cvT tty numParams indIndices large kFlag cs = some sRecs) :
    ∀ ci ∈ sRecs, ci.name.isAux = true := by
  unfold synthRecFromParts at h
  cases h1 : classifyCtors4 cvT.name cvT.levelParams numParams indIndices cs with
  | none => rw [h1] at h; exact nomatch h
  | some ctors4 =>
    rw [h1] at h; dsimp only at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    cases h
    intro ci hci
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci; subst hci
    rfl

private theorem synthBlockRecs_aux_or_reserved {trieOpt : Option (FinalTrie .anon)}
    {indInfos ctorInfos sRecs : List (ConstantInfo .anon)} {numParams indIndices : Nat}
    {natOps : Bool}
    (h : synthBlockRecs trieOpt indInfos ctorInfos numParams indIndices natOps = some sRecs) :
    ∀ ci ∈ sRecs, ci.name.isAux = true ∨ ci.name ∈ reservedBasisNames := by
  unfold synthBlockRecs at h
  dsimp only at h
  split at h
  · rename_i recs hfast
    cases h
    cases indInfos with
    | nil => exact nomatch hfast
    | cons ind0 rest =>
      cases rest with
      | cons _ _ => cases ind0 <;> exact nomatch hfast
      | nil =>
        cases ind0 with
        | indInfo cvT _ =>
          dsimp only at hfast
          cases hbf : basisRecFallback? cvT.name with
          | some bRec =>
            rw [hbf] at hfast; cases hfast
            intro ci hci
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci; subst hci
            exact Or.inr (basisRecFallback?_reserved hbf)
          | none =>
            rw [hbf] at hfast; dsimp only at hfast
            cases hlet : hasLetFO cvT.type with
            | true => rw [hlet] at hfast; exact nomatch hfast
            | false =>
              rw [hlet] at hfast; dsimp only at hfast
              cases hpb : (piBindersFO cvT.type).2 with
              | sort resSort =>
                rw [hpb] at hfast; dsimp only at hfast
                cases hnz : resSort.isNeverZero with
                | true =>
                  simp only [hnz] at hfast
                  exact fun ci hci => Or.inl (synthRecFromParts_isAux hfast ci hci)
                | false =>
                  simp only [hnz] at hfast
                  cases hcs : extractCtorList ctorInfos with
                  | nil =>
                    simp only [hcs] at hfast
                    exact fun ci hci => Or.inl (synthRecFromParts_isAux hfast ci hci)
                  | cons c0 restC =>
                    cases restC with
                    | cons _ _ =>
                      simp only [hcs] at hfast
                      exact fun ci hci => Or.inl (synthRecFromParts_isAux hfast ci hci)
                    | nil =>
                      cases c0 with
                      | mk _ nf =>
                        cases nf with
                        | zero =>
                          simp only [hcs] at hfast
                          exact fun ci hci => Or.inl (synthRecFromParts_isAux hfast ci hci)
                        | succ _ =>
                          simp only [hcs] at hfast; exact nomatch hfast
              | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ =>
                rw [hpb] at hfast; exact nomatch hfast
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
        | recInfo _ _ _ _ | projInfo _ => dsimp only at hfast; exact nomatch hfast
  · cases trieOpt with
    | none => exact nomatch h
    | some trie =>
      exact fun ci hci => Or.inl (synthBlockRecsGeneral_isAux h ci hci)

/-- **Uniform `.muts` inductive block builder fidelity (`convertMutsIndBlock_plainDecoded`):**
every non-aux, non-reserved constant in the `.indDecl block nP` produced by `convertMutsIndBlock`
satisfies advice-free `PlainDecodedFrom`! Covers single, mutual, and nested inductive blocks. -/
theorem convertMutsIndBlock_plainDecoded
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {trieOpt : Option (FinalTrie .anon)}
    {blockAddr : Addr64} {blkLC : LoadedConst} {ms : List WMutConst}
    {natOps : Bool} {d : Declaration .anon}
    (hRecsIn : LoadedEnvRecsInConsts st)
    (hMem : blockAddr ∈ st.order)
    (hBlk : constTrieLookup st.consts blockAddr = some blkLC)
    (hInfo : blkLC.c.info = .muts ms)
    (hHasInd : mutsHasIndc ms = true)
    (hconv : convertMutsIndBlock rt hashWordsFn st trieOpt blockAddr blkLC.c ms natOps = some d) :
    ∃ block nP, d = .indDecl block nP ∧
      ∀ c₀ ∈ block, c₀.name.isAux = false → c₀.name ∉ reservedBasisNames →
        PlainDecodedFrom rt hashWordsFn st c₀ := by
  unfold convertMutsIndBlock at hconv
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at hconv; exact nomatch hconv
  | true =>
    rw [hnd] at hconv; dsimp only at hconv
    cases hmr : mutsHasRecr ms with
    | true => rw [hmr] at hconv; exact nomatch hconv
    | false =>
      rw [hmr] at hconv; dsimp only at hconv
      cases hfi : findFirstIndc 0 ms with
      | none => rw [hfi] at hconv; exact nomatch hconv
      | some fp =>
        obtain ⟨firstPos, firstInd⟩ := fp
        rw [hfi] at hconv; dsimp only at hconv
        cases hci : convertMutsIndBlock.collectInds rt hashWordsFn blockAddr firstInd.params firstInd.lvls
            _ _ 0 ms with
        | none => rw [hci] at hconv; exact nomatch hconv
        | some ic =>
          obtain ⟨indInfos, ctorInfos, ctorKeys⟩ := ic
          rw [hci] at hconv; dsimp only at hconv
          have hNoBlockRecs : ∀ (rtTree : IdxDigestTree) (rkTree rrTree : IdxKeyTree)
              (cnt sumR : Nat) (inlineK? : Option Bool) (idx : Nat) (xs : List WMutConst),
              mutsHasRecr xs = false → wMutConstsNoDefn xs = true →
              convertMutsIndBlock.collectBlockRecs rt hashWordsFn st blockAddr blkLC.c
                firstInd.params firstInd.lvls rtTree rkTree rrTree ctorKeys cnt sumR inlineK? idx xs = some [] := by
            intro rtTree rkTree rrTree cnt sumR inlineK? idx xs
            induction xs generalizing idx with
            | nil => intros; rfl
            | cons m xs' ih =>
              intro hmr' hnd'
              cases m with
              | indc _ =>
                unfold convertMutsIndBlock.collectBlockRecs
                exact ih (Nat.succ idx) hmr' hnd'
              | recr _ => unfold mutsHasRecr at hmr'; exact nomatch hmr'
              | defn _ => unfold wMutConstsNoDefn at hnd'; exact nomatch hnd'
          rw [hNoBlockRecs _ _ _ _ _ _ 0 ms hmr hnd] at hconv; dsimp only at hconv
          obtain ⟨indLvlsOut, hPlainCI⟩ :=
            collectInds_convert_eq_plain rt hashWordsFn blockAddr firstInd.params firstInd.lvls
              _ _ 0 ms indInfos ctorInfos ctorKeys hci
          have hIndCtorInPlain : ∀ c₀, (c₀ ∈ indInfos ∨ c₀ ∈ ctorInfos) →
              c₀ ∈ plainConstsOf rt hashWordsFn st.consts st.blobs blockAddr := by
            intro c₀ hmemIC
            unfold plainConstsOf
            rw [hBlk]; dsimp only; rw [hInfo]; dsimp only; rw [hHasInd]; dsimp only
            unfold plainIndMembers
            rw [hnd]; dsimp only; rw [hPlainCI]; dsimp only
            cases plainIndMembers.collectInlineRecs rt hashWordsFn st.blobs blockAddr blkLC.c
                _ _ _ ctorKeys indLvlsOut 0 ms with
            | none => exact mem_listAppendConstInfo_f.mpr hmemIC
            | some inlineRecs =>
              rcases hmemIC with hI | hC
              · exact mem_listAppendConstInfo_f.mpr (Or.inl hI)
              · exact mem_listAppendConstInfo_f.mpr (Or.inr (mem_listAppendConstInfo_f.mpr (Or.inl hC)))
          have hSingleCKeys : indInfos.length = 1 →
              ctorKeys = wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors :=
            firstCtorKeys_of_single_ind rt hashWordsFn blockAddr firstInd.params firstInd.lvls
              _ _ 0 ms firstPos firstInd indInfos ctorInfos ctorKeys hfi hci
          cases hext : collectExternalRecs rt hashWordsFn st firstInd.lvls firstInd.params indInfos.length _
              (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)) ctorKeys
              (selectRecsForInd st.assumedSet false indInfos.length firstInd.lvls firstInd.params
                firstInd.indices ctorKeys.length
                (recsTrieLookup st.recsByMajor
                  (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)))) with
          | none => rw [hext] at hconv; exact nomatch hconv
          | some extRecs =>
            rw [hext] at hconv; dsimp only [listAppendConstInfo] at hconv
            cases extRecs with
            | nil =>
              cases hsy : synthBlockRecs trieOpt indInfos ctorInfos firstInd.params firstInd.indices natOps with
              | none => rw [hsy] at hconv; exact nomatch hconv
              | some sRecs =>
                rw [hsy] at hconv; cases hconv
                refine ⟨_, firstInd.params, rfl, fun c₀ hc₀ hNotAux hNotRes => ?_⟩
                rcases mem_listAppendConstInfo_f.mp hc₀ with hI | hCS
                · exact Or.inl ⟨blockAddr, hMem, hIndCtorInPlain c₀ (Or.inl hI)⟩
                · rcases mem_listAppendConstInfo_f.mp hCS with hC | hS
                  · exact Or.inl ⟨blockAddr, hMem, hIndCtorInPlain c₀ (Or.inr hC)⟩
                  · rcases synthBlockRecs_aux_or_reserved hsy c₀ hS with hA | hR
                    · rw [hA] at hNotAux; exact nomatch hNotAux
                    · exact absurd hR hNotRes
            | cons r0 rs =>
              cases hconv
              refine ⟨_, firstInd.params, rfl, fun c₀ hc₀ _ _ => ?_⟩
              rcases mem_listAppendConstInfo_f.mp hc₀ with hI | hCR
              · exact Or.inl ⟨blockAddr, hMem, hIndCtorInPlain c₀ (Or.inl hI)⟩
              · rcases mem_listAppendConstInfo_f.mp hCR with hC | hR
                · exact Or.inl ⟨blockAddr, hMem, hIndCtorInPlain c₀ (Or.inr hC)⟩
                · have hInC : ∀ lc ∈ selectRecsForInd st.assumedSet false indInfos.length
                      firstInd.lvls firstInd.params firstInd.indices ctorKeys.length
                      (recsTrieLookup st.recsByMajor
                        (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))),
                      constTrieLookup st.consts lc.addr = some lc := fun lc hlc =>
                    hRecsIn.2 _ lc (selectRecsForInd_subset _ _ _ _ _ _ _ _ lc hlc)
                  obtain ⟨recAddr, hRecSome, hRecPlain⟩ :=
                    collectExternalRecs_plainRecForBlock hBlk hInfo hfi hSingleCKeys hInC hext c₀ hR
                  exact Or.inr (Or.inl ⟨blockAddr, hMem, recAddr, hRecSome, hRecPlain⟩)

/-- **Full uniform per-declaration advice-free fidelity invariant (NO `NonIndLoaded` restriction!).** -/
def DeclFullFidelity (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (st : LoadedEnv) (env : Env .anon) (d : Declaration .anon) : Prop :=
  ∀ ci, OwnedStoredFromDecl env d ci → ci.name.isAux = false →
    PinnedBasis ci ∨
    ∃ c₀, PlainDecodedFrom rt hashWordsFn st c₀ ∧ c₀.name = ci.name ∧ InstallsOwned env c₀ ci

private theorem declFullFidelity_of_singleton
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {env : Env .anon} {addr : Addr64} {lc : LoadedConst}
    {d : Declaration .anon} {pre1 : Bool}
    (hMem : addr ∈ st.order)
    (hLk : constTrieLookup st.consts addr = some lc)
    (hw : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs = some (d, pre1)) :
    DeclFullFidelity rt hashWordsFn st env d := by
  have hInPlain : ∀ c₀ ∈ plainSingleton rt st.blobs addr lc.c,
      c₀ ∈ plainConstsOf rt hashWordsFn st.consts st.blobs addr := by
    intro c₀ hc₀
    unfold plainConstsOf; rw [hLk]; dsimp only
    unfold plainSingleton at hc₀
    cases hinfo : lc.c.info with
    | defn _ => exact hc₀
    | axio _ => exact hc₀
    | quot _ => exact hc₀
    | recr _ | muts _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      unfold wSingletonToDeclPre at hc₀; dsimp only at hc₀; rw [hinfo] at hc₀; exact nomatch hc₀
  intro ci hOwn _
  rcases lc with ⟨_, c, _, _⟩
  cases c with
  | mk info sharing refs univs binders =>
    unfold wSingletonToDeclPre at hw; dsimp only at hw
    cases info with
    | defn wd =>
      dsimp only at hw
      cases hk : wd.kind with
      | defn =>
        rw [hk] at hw; dsimp only at hw
        cases hs : wd.safety with
        | safe =>
          rw [hs] at hw; dsimp only at hw
          cases h1 : (convertRootSlotCtx _ 0 wd.typ).toExpr? with
          | none => rw [h1] at hw; exact nomatch hw
          | some tyE =>
            rw [h1] at hw; dsimp only at hw
            cases h2 : (convertRootSlotCtx _ 1 wd.value).toExpr? with
            | none => rw [h2] at hw; exact nomatch hw
            | some valE =>
              rw [h2] at hw; cases hw
              have hC0 : ConstantInfo.defnInfo ⟨keyOfAddr rt addr, levelParamsRange wd.lvls, tyE⟩ valE .opaque ∈
                  plainSingleton rt st.blobs addr ⟨.defn wd, sharing, refs, univs, binders⟩ := by
                unfold plainSingleton wSingletonToDeclPre; dsimp only; rw [hk, hs]; dsimp only
                rw [h1, h2]; exact List.mem_cons_self
              refine Or.inr ⟨_, Or.inl ⟨addr, hMem, hInPlain _ hC0⟩, ?_, ?_⟩
              · cases ci <;> first | exact False.elim hOwn | exact hOwn.1.symm
              · cases ci <;> exact hOwn
        | unsaf | part => rw [hs] at hw; exact nomatch hw
      | thm =>
        rw [hk] at hw; dsimp only at hw
        cases h1 : (convertRootSlotCtx _ 0 wd.typ).toExpr? with
        | none => rw [h1] at hw; exact nomatch hw
        | some tyE =>
          rw [h1] at hw; dsimp only at hw
          cases h2 : (convertRootSlotCtx _ 1 wd.value).toExpr? with
          | none => rw [h2] at hw; exact nomatch hw
          | some valE =>
            rw [h2] at hw; cases hw
            have hC0 : ConstantInfo.thmInfo ⟨keyOfAddr rt addr, levelParamsRange wd.lvls, tyE⟩ valE ∈
                plainSingleton rt st.blobs addr ⟨.defn wd, sharing, refs, univs, binders⟩ := by
              unfold plainSingleton wSingletonToDeclPre; dsimp only; rw [hk]; dsimp only
              rw [h1, h2]; exact List.mem_cons_self
            refine Or.inr ⟨_, Or.inl ⟨addr, hMem, hInPlain _ hC0⟩, ?_, ?_⟩
            · cases ci <;> first | exact False.elim hOwn | exact hOwn.1.symm
            · cases ci <;> exact hOwn
      | opaq =>
        rw [hk] at hw; dsimp only at hw
        cases hs : wd.safety with
        | unsaf => rw [hs] at hw; exact nomatch hw
        | safe | part =>
          rw [hs] at hw; dsimp only at hw
          cases h1 : (convertRootSlotCtx _ 0 wd.typ).toExpr? with
          | none => rw [h1] at hw; exact nomatch hw
          | some tyE =>
            rw [h1] at hw; dsimp only at hw
            cases h2 : (convertRootSlotCtx _ 1 wd.value).toExpr? with
            | none => rw [h2] at hw; exact nomatch hw
            | some valE =>
              rw [h2] at hw; cases hw
              have hC0 : ConstantInfo.axiomInfo ⟨keyOfAddr rt addr, levelParamsRange wd.lvls, tyE⟩ ∈
                  plainSingleton rt st.blobs addr ⟨.defn wd, sharing, refs, univs, binders⟩ := by
                unfold plainSingleton wSingletonToDeclPre; dsimp only; rw [hk, hs]; dsimp only
                rw [h1, h2]; exact List.mem_cons_self
              refine Or.inr ⟨_, Or.inl ⟨addr, hMem, hInPlain _ hC0⟩, ?_, ?_⟩
              · cases ci <;> first | exact False.elim hOwn | exact hOwn.1.symm
              · cases ci <;> exact hOwn
    | axio ax =>
      dsimp only at hw
      cases hu : ax.isUnsafe with
      | true => rw [hu] at hw; exact nomatch hw
      | false =>
        rw [hu] at hw; dsimp only at hw
        cases h1 : convertRootSlotCtx _ 0 ax.typ with
        | fail => rw [h1] at hw; exact nomatch hw
        | okPre tyE =>
          rw [h1] at hw; cases hw
          have hC0 : ConstantInfo.axiomInfo ⟨keyOfAddr rt addr, levelParamsRange ax.lvls, tyE⟩ ∈
              plainSingleton rt st.blobs addr ⟨.axio ax, sharing, refs, univs, binders⟩ := by
            unfold plainSingleton wSingletonToDeclPre; dsimp only; rw [hu]; dsimp only
            rw [h1]; exact List.mem_cons_self
          refine Or.inr ⟨_, Or.inl ⟨addr, hMem, hInPlain _ hC0⟩, ?_, ?_⟩
          · cases ci <;> first | exact False.elim hOwn | exact hOwn.1.symm
          · cases ci <;> exact hOwn
        | okUnannot tyE =>
          rw [h1] at hw; cases hw
          have hC0 : ConstantInfo.axiomInfo ⟨keyOfAddr rt addr, levelParamsRange ax.lvls, tyE⟩ ∈
              plainSingleton rt st.blobs addr ⟨.axio ax, sharing, refs, univs, binders⟩ := by
            unfold plainSingleton wSingletonToDeclPre; dsimp only; rw [hu]; dsimp only
            rw [h1]; exact List.mem_cons_self
          refine Or.inr ⟨_, Or.inl ⟨addr, hMem, hInPlain _ hC0⟩, ?_, ?_⟩
          · cases ci <;> first | exact False.elim hOwn | exact hOwn.1.symm
          · cases ci <;> exact hOwn
    | quot q =>
      dsimp only at hw
      cases h1 : convertRootSlotCtx _ 0 q.typ with
      | fail => rw [h1] at hw; exact nomatch hw
      | okPre _ | okUnannot _ =>
        rw [h1] at hw; cases hw
        exact Or.inl hOwn
    | recr _ | muts _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ => exact nomatch hw


private theorem declFullFidelity_of_mutsDefn
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {env : Env .anon} {addr : Addr64} {lc : LoadedConst}
    {ms : List WMutConst} {ds : List (Declaration .anon)} {pOk : Bool}
    (hMem : addr ∈ st.order)
    (hLk : constTrieLookup st.consts addr = some lc)
    (hInfo : lc.c.info = .muts ms)
    (hNoInd : mutsHasIndc ms = false)
    (hNotAllRec : mutsAllRecr ms = false)
    (hconv : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms = some (ds, pOk)) :
    ∀ d ∈ ds, DeclFullFidelity rt hashWordsFn st env d := by
  have hNonRecDecl : ∀ d ∈ ds,
      (∃ cv v h, d = .defnDecl cv v h) ∨ (∃ cv v, d = .thmDecl cv v) ∨ (∃ cv v, d = .opaqueDecl cv v) := by
    have aux : ∀ (rctx : RootConvCtx) (idx rootOff : Nat) (xs : List WMutConst)
        (out : List (Declaration .anon)) (b : Bool),
        convertMutsDefnBlock.go rt hashWordsFn st addr rctx idx rootOff xs = some (out, b) →
        ∀ d ∈ out, (∃ cv v h, d = .defnDecl cv v h) ∨ (∃ cv v, d = .thmDecl cv v) ∨ (∃ cv v, d = .opaqueDecl cv v) := by
      intro rctx idx rootOff xs
      induction xs generalizing idx rootOff with
      | nil => intro out b h d hd; unfold convertMutsDefnBlock.go at h; cases h; exact nomatch hd
      | cons m rest ih =>
        intro out b h d hd
        unfold convertMutsDefnBlock.go at h
        cases m with
        | defn wd =>
          dsimp only at h
          cases h1 : convertRootSlotCtx rctx rootOff wd.typ with
          | fail => rw [h1] at h; exact nomatch h
          | okPre _ | okUnannot _ =>
            rw [h1] at h
            cases h2 : convertRootSlotCtx rctx (Nat.succ rootOff) wd.value with
            | fail => rw [h2] at h; exact nomatch h
            | okPre _ | okUnannot _ =>
              rw [h2] at h
              cases hk : wd.kind with
              | defn =>
                rw [hk] at h
                cases hs : wd.safety with
                | safe =>
                  rw [hs] at h; dsimp only at h
                  cases htl : convertMutsDefnBlock.go rt hashWordsFn st addr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
                  | none => rw [htl] at h; exact nomatch h
                  | some q =>
                    rw [htl] at h; cases h
                    rcases List.mem_cons.mp hd with rfl | ht
                    · exact Or.inl ⟨_, _, _, rfl⟩
                    · exact ih (Nat.succ idx) (Nat.add rootOff 2) q.1 q.2 htl d ht
                | unsaf | part => rw [hs] at h; exact nomatch h
              | thm =>
                rw [hk] at h; dsimp only at h
                cases htl : convertMutsDefnBlock.go rt hashWordsFn st addr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
                | none => rw [htl] at h; exact nomatch h
                | some q =>
                  rw [htl] at h; cases h
                  rcases List.mem_cons.mp hd with rfl | ht
                  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
                  · exact ih (Nat.succ idx) (Nat.add rootOff 2) q.1 q.2 htl d ht
              | opaq =>
                rw [hk] at h
                cases hs : wd.safety with
                | unsaf => rw [hs] at h; exact nomatch h
                | safe | part =>
                  rw [hs] at h; dsimp only at h
                  cases htl : convertMutsDefnBlock.go rt hashWordsFn st addr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
                  | none => rw [htl] at h; exact nomatch h
                  | some q =>
                    rw [htl] at h; cases h
                    rcases List.mem_cons.mp hd with rfl | ht
                    · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
                    · exact ih (Nat.succ idx) (Nat.add rootOff 2) q.1 q.2 htl d ht
        | indc _ | recr _ => exact nomatch h
    unfold convertMutsDefnBlock at hconv
    exact aux _ 0 0 ms ds pOk hconv
  intro d hd ci hOwn _
  have hNonRec : ∀ {c₀ : ConstantInfo .anon} {ci' : ConstantInfo .anon},
      Installs c₀ ci' → (∀ cv mI rP rs, ci' ≠ .recInfo cv mI rP rs) →
      ∀ cv mI rP rs, c₀ ≠ .recInfo cv mI rP rs := by
    intro c₀ ci' hins hciNR cv mI rP rs heq
    subst heq
    cases ci' with
    | recInfo cv' mI' rP' rs' => exact absurd rfl (hciNR cv' mI' rP' rs')
    | _ => exact False.elim hins
  rcases hNonRecDecl d hd with ⟨cv, v, h, rfl⟩ | ⟨cv, v, rfl⟩ | ⟨cv, v, rfl⟩
  · cases ci with
    | defnInfo cv' v' h' =>
      obtain ⟨hn, hl, ht, hv⟩ := hOwn
      cases cv' with
      | mk _ _ ty' =>
        dsimp only at hn hl ht hv; subst hn; subst hl
        have hSt : StoredFromDecl (.defnDecl cv v h) (.defnInfo ⟨cv.name, cv.levelParams, ty'⟩ v' h) :=
          ⟨_, _, rfl, ht, hv⟩
        obtain ⟨c₀, hc₀, hnm, hins⟩ := plainDefnMembers_of_convertMutsDefnBlock_noModel hconv _ hd _ hSt
        have hInsO : InstallsOwned env c₀ (.defnInfo ⟨cv.name, cv.levelParams, ty'⟩ v' h') := by
          cases c₀ with
          | defnInfo cv0 v0 h0 => exact hins
          | _ => exact False.elim hins
        refine Or.inr ⟨c₀, Or.inl ⟨addr, hMem, ?_⟩, hnm, hInsO⟩
        unfold plainConstsOf; rw [hLk]; dsimp only; rw [hInfo]; dsimp only; rw [hNoInd, hNotAllRec]; exact hc₀
    | _ => exact False.elim hOwn
  · cases ci with
    | thmInfo cv' v' =>
      obtain ⟨hn, hl, ht, hv⟩ := hOwn
      cases cv'; dsimp only at hn hl ht hv; subst hn; subst hl
      have hSt : StoredFromDecl (.thmDecl cv v) (.thmInfo ⟨cv.name, cv.levelParams, _⟩ v') :=
        ⟨_, _, rfl, ht, hv⟩
      obtain ⟨c₀, hc₀, hnm, hins⟩ := plainDefnMembers_of_convertMutsDefnBlock_noModel hconv _ hd _ hSt
      refine Or.inr ⟨c₀, Or.inl ⟨addr, hMem, ?_⟩, hnm,
        InstallsOwned.of_installs (hNonRec hins (fun _ _ _ _ h0 => nomatch h0)) hins⟩
      unfold plainConstsOf; rw [hLk]; dsimp only; rw [hInfo]; dsimp only; rw [hNoInd, hNotAllRec]; exact hc₀
    | _ => exact False.elim hOwn
  · cases ci with
    | axiomInfo cv' =>
      obtain ⟨hn, hl, ht⟩ := hOwn
      cases cv'; dsimp only at hn hl ht; subst hn; subst hl
      have hSt : StoredFromDecl (.opaqueDecl cv v) (.axiomInfo ⟨cv.name, cv.levelParams, _⟩) :=
        ⟨_, rfl, ht⟩
      obtain ⟨c₀, hc₀, hnm, hins⟩ := plainDefnMembers_of_convertMutsDefnBlock_noModel hconv _ hd _ hSt
      refine Or.inr ⟨c₀, Or.inl ⟨addr, hMem, ?_⟩, hnm,
        InstallsOwned.of_installs (hNonRec hins (fun _ _ _ _ h0 => nomatch h0)) hins⟩
      unfold plainConstsOf; rw [hLk]; dsimp only; rw [hInfo]; dsimp only; rw [hNoInd, hNotAllRec]; exact hc₀
    | _ => exact False.elim hOwn

private theorem mem_listRevPrependDecl_f {xs acc : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons hd tl ih =>
    unfold listRevPrependDecl
    rw [ih]
    simp only [List.mem_cons]
    tauto

private theorem mem_listReverseDecl_f {xs : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [mem_listRevPrependDecl_f]
  simp

private theorem buildDeclsFromLoaded_buildList_full_fidelity
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {env : Env .anon}
    (hRecsIn : LoadedEnvRecsInConsts st) :
    ∀ (addrs : List Addr64) (emitted : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk : Bool) (ds : List (Declaration .anon)) (preOut : Bool),
      (∀ a ∈ addrs, a ∈ st.order) →
      (∀ d ∈ revDs, DeclFullFidelity rt hashWordsFn st env d) →
      buildDeclsFromLoaded.buildList rt hashWordsFn st emitted revDs preOk addrs =
        some (ds, preOut) →
      ∀ d ∈ ds, DeclFullFidelity rt hashWordsFn st env d
  | [], _, revDs, _, ds, _, _, hRev, hbl => by
    unfold buildDeclsFromLoaded.buildList at hbl; cases hbl
    intro d hd; exact hRev d (mem_listReverseDecl_f.mp hd)
  | addr :: rest, emitted, revDs, preOk, ds, preOut, hSub, hRev, hbl => by
    unfold buildDeclsFromLoaded.buildList at hbl
    have hMem : addr ∈ st.order := hSub addr List.mem_cons_self
    have hSub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hSub a (List.mem_cons_of_mem addr ha)
    cases hasm : addrSetContains st.assumedSet addr with
    | true =>
      rw [hasm] at hbl
      exact buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest emitted revDs preOk ds preOut hSub' hRev hbl
    | false =>
      rw [hasm] at hbl
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at hbl; exact nomatch hbl
      | some lc =>
        rw [hlk] at hbl; dsimp only at hbl
        cases hinfo : lc.c.info with
        | defn _ | axio _ | quot _ =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hw : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at hbl; exact nomatch hbl
          | some res =>
            rw [hw] at hbl; dsimp only at hbl
            refine buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest emitted
              (res.1 :: revDs) (preOk && res.2) ds preOut hSub' ?_ hbl
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hOld
            · exact declFullFidelity_of_singleton hMem hlk hw
            · exact hRev d hOld
        | recr r =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hm : majorIndInfo rt hashWordsFn st lc.c r with
          | none => rw [hm] at hbl; exact nomatch hbl
          | some _ =>
            rw [hm] at hbl; dsimp only at hbl
            split at hbl
            · exact buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest emitted revDs preOk ds preOut hSub' hRev hbl
            · exact nomatch hbl
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at hbl; dsimp only at hbl
          exact buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest emitted revDs preOk ds preOut hSub' hRev hbl
        | muts ms =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hem : addrSetContains emitted addr with
          | true =>
            rw [hem] at hbl
            exact buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest emitted revDs preOk ds preOut hSub' hRev hbl
          | false =>
            rw [hem] at hbl; dsimp only at hbl
            cases hmi : mutsHasIndc ms with
            | true =>
              rw [hmi] at hbl; dsimp only at hbl
              split at hbl; · exact nomatch hbl
              have hStepInd : ∀ {trieOpt : Option (FinalTrie .anon)} {dInd : Declaration .anon} {preB : Bool},
                  convertMutsIndBlock rt hashWordsFn st trieOpt addr lc.c ms = some dInd →
                  buildDeclsFromLoaded.buildList rt hashWordsFn st (addrSetInsert emitted addr)
                    (dInd :: revDs) preB rest = some (ds, preOut) →
                  ∀ d ∈ ds, DeclFullFidelity rt hashWordsFn st env d := by
                intro trieOpt dInd preB hconv hnext
                obtain ⟨block, nP, rfl, hBlkPlain⟩ :=
                  convertMutsIndBlock_plainDecoded hRecsIn hMem hlk hinfo hmi hconv
                refine buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest _
                  (.indDecl block nP :: revDs) preB ds preOut hSub' ?_ hnext
                intro d hd
                rcases List.mem_cons.mp hd with rfl | hOld
                · intro ci hOwn hNotAux
                  rcases hOwn with hPin | hAux | ⟨c₀, hc₀, hnr, hIns⟩
                  · exact Or.inl hPin
                  · rw [hAux] at hNotAux; exact nomatch hNotAux
                  · have hc0NotAux : c₀.name.isAux = false := by
                      rw [← hIns.name_eq]; exact hNotAux
                    exact Or.inr ⟨c₀, hBlkPlain c₀ hc₀ hc0NotAux hnr, hIns.name_eq.symm, hIns⟩
                · exact hRev d hOld
              cases hc1 : convertMutsIndBlock rt hashWordsFn st none addr lc.c ms with
              | some dInd =>
                rw [hc1] at hbl; dsimp only at hbl
                exact hStepInd hc1 hbl
              | none =>
                rw [hc1] at hbl; dsimp only at hbl
                cases hpl : planDeclsFinalLoop false
                    { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                    (listReverseDecl revDs) with
                | none => rw [hpl] at hbl; exact nomatch hbl
                | some acc =>
                  rw [hpl] at hbl; dsimp only at hbl
                  cases hc2 : convertMutsIndBlock rt hashWordsFn st (some acc.trie) addr lc.c ms with
                  | none => rw [hc2] at hbl; exact nomatch hbl
                  | some dInd =>
                    rw [hc2] at hbl; dsimp only at hbl
                    exact hStepInd hc2 hbl
            | false =>
              rw [hmi] at hbl; dsimp only at hbl
              cases hmr : mutsAllRecr ms with
              | true =>
                rw [hmr] at hbl; dsimp only at hbl
                split at hbl
                · exact buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest _ revDs preOk ds preOut hSub' hRev hbl
                · exact nomatch hbl
              | false =>
                rw [hmr] at hbl; dsimp only at hbl
                cases hconv : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                | none => rw [hconv] at hbl; exact nomatch hbl
                | some res =>
                  rw [hconv] at hbl; dsimp only at hbl
                  refine buildDeclsFromLoaded_buildList_full_fidelity hRecsIn rest _
                    (listRevPrependDecl res.1 revDs) (preOk && res.2) ds preOut hSub' ?_ hbl
                  intro d hd
                  rcases mem_listRevPrependDecl_f.mp hd with hNew | hOld
                  · exact declFullFidelity_of_mutsDefn hMem hlk hinfo hmi hmr hconv d hNew
                  · exact hRev d hOld

/-- **Full uniform self-contained builder fidelity (NO `NonIndLoaded` restriction!)**:
every declaration produced by `buildDeclsFromLoaded` satisfies `DeclFullFidelity`. -/
theorem buildDeclsFromLoaded_full_fidelity
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {env : Env .anon}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {effPre : Bool}
    (hRecsIn : LoadedEnvRecsInConsts st)
    (h : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, effPre)) :
    ∀ d ∈ ds, DeclFullFidelity rt hashWordsFn st env d := by
  unfold buildDeclsFromLoaded at h
  cases hbl : buildDeclsFromLoaded.buildList rt hashWordsFn st .empty [] true st.order with
  | none => rw [hbl] at h; exact nomatch h
  | some p =>
    obtain ⟨ds0, pre0⟩ := p
    rw [hbl] at h; dsimp only at h
    have hdsEq : ds0 = ds := by
      split at h
      · cases h; rfl
      · cases hp : planDeclsFinalLoop false
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } ds0 with
        | none => rw [hp] at h; exact nomatch h
        | some acc =>
          rw [hp] at h; dsimp only at h
          cases hv : verifyPreSlotsSelfContained rt hashWordsFn st acc.trie st.order with
          | false => rw [hv] at h; exact nomatch h
          | true => rw [hv] at h; cases h; rfl
    subst hdsEq
    exact buildDeclsFromLoaded_buildList_full_fidelity hRecsIn st.order .empty [] true
      ds0 pre0 (fun _ ha => ha) (fun _ hd => nomatch hd) hbl

/-- **Full uniform compositional owned-declaration builder fidelity (NO `NonIndLoaded` restriction!)**:
every declaration produced by `buildOwnedDeclsAt` at `addr ∈ st.order` satisfies `DeclFullFidelity`. -/
theorem buildOwnedDeclsAt_full_fidelity
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {env : Env .anon} {emitted emitted' : AddrNatTrie}
    {addr : Addr64} {planTrie : FinalTrie .anon} {natOps preOk : Bool}
    {ds : List (Declaration .anon)}
    (hRecsIn : LoadedEnvRecsInConsts st)
    (hMem : addr ∈ st.order)
    (h : buildOwnedDeclsAt rt hashWordsFn st emitted addr planTrie natOps = some (emitted', ds, preOk)) :
    ∀ d ∈ ds, DeclFullFidelity rt hashWordsFn st env d := by
  unfold buildOwnedDeclsAt at h
  cases hlk : constTrieLookup st.consts addr with
  | none => rw [hlk] at h; exact nomatch h
  | some lc =>
    rw [hlk] at h; dsimp only at h
    cases hinfo : lc.c.info with
    | defn _ | axio _ | quot _ =>
      rw [hinfo] at h; dsimp only at h
      cases hw : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | none => rw [hw] at h; exact nomatch h
      | some res =>
        rw [hw] at h; cases h
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
        exact declFullFidelity_of_singleton hMem hlk hw
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      cases hm : majorIndInfo rt hashWordsFn st lc.c r with
      | none => rw [hm] at h; exact nomatch h
      | some _ =>
        rw [hm] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h
        · cases h; exact fun _ hd => nomatch hd
        · split at h
          · cases h; exact fun _ hd => nomatch hd
          · exact nomatch h
    | cPrj _ _ b | rPrj _ b | iPrj _ b | dPrj _ b =>
      rw [hinfo] at h; dsimp only at h
      cases hlb : constTrieLookup st.consts b with
      | none => rw [hlb] at h; exact nomatch h
      | some blkLC =>
        rw [hlb] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h
        · cases h; exact fun _ hd => nomatch hd
        · split at h
          · cases h; exact fun _ hd => nomatch hd
          · exact nomatch h
    | muts ms =>
      rw [hinfo] at h; dsimp only at h
      cases hem : addrSetContains emitted addr with
      | true => rw [hem] at h; cases h; exact fun _ hd => nomatch hd
      | false =>
        rw [hem] at h; dsimp only at h
        cases hmi : mutsHasIndc ms with
        | true =>
          rw [hmi] at h; dsimp only at h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          cases hconv : convertMutsIndBlock rt hashWordsFn st (some planTrie) addr lc.c ms natOps with
          | none => rw [hconv] at h; exact nomatch h
          | some dInd =>
            rw [hconv] at h; cases h
            obtain ⟨block, nP, rfl, hBlkPlain⟩ :=
              convertMutsIndBlock_plainDecoded hRecsIn hMem hlk hinfo hmi hconv
            intro d hd ci hOwn hNotAux
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
            rcases hOwn with hPin | hAux | ⟨c₀, hc₀, hnr, hIns⟩
            · exact Or.inl hPin
            · rw [hAux] at hNotAux; exact nomatch hNotAux
            · have hc0NotAux : c₀.name.isAux = false := by
                rw [← hIns.name_eq]; exact hNotAux
              exact Or.inr ⟨c₀, hBlkPlain c₀ hc₀ hc0NotAux hnr, hIns.name_eq.symm, hIns⟩
        | false =>
          rw [hmi] at h; dsimp only at h
          cases hmr : mutsAllRecr ms with
          | true =>
            rw [hmr] at h; dsimp only at h
            split at h
            · cases h; exact fun _ hd => nomatch hd
            · exact nomatch h
          | false =>
            rw [hmr] at h; dsimp only at h
            cases hconv : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
            | none => rw [hconv] at h; exact nomatch h
            | some res =>
              rw [hconv] at h; cases h
              exact declFullFidelity_of_mutsDefn hMem hlk hinfo hmi hmr hconv

/-- **Owned-only advice-free public fidelity (`OwnedPublicFidelity`):**
every non-aux constant in `r.env` is either a pinned basis constant or an exact uniform
`InstallsOwned` installation of a constant decoded purely from `(r.rt, b2m16PureAddr64, r.st.consts,
r.st.blobs)` via `PlainDecodedFrom`. Holds unconditionally on EVERY self-contained leaf (including
all single, mutual, and nested inductive blocks). -/
def OwnedPublicFidelity (r : LeafRunSpec) : Prop :=
  ∀ k ci, r.env.find? k = some ci → k.isAux = false →
    PinnedBasis ci ∨
    ∃ c₀, PlainDecodedFrom r.rt b2m16PureAddr64 r.st c₀ ∧
      c₀.name = k ∧ InstallsOwned r.env c₀ ci

/-- Advice-free assumed-step witness: `ci` was emitted by `stepAssumedAt` at some address
`addr ∈ st.order` reading only `(rt, b2m16PureAddr64, st.consts, st.blobs)` (zero channel-7 advice). -/
def AssumedStepOrigin (r : LeafRunSpec) (ci : ConstantInfo .anon) : Prop :=
  ci ∈ r.assumedConsts ∧
  ∃ addr ∈ r.st.order, ∃ emitted emitted' planTrie natOps natAssumed cis,
    stepAssumedAt r.rt b2m16PureAddr64 r.st emitted addr planTrie natOps natAssumed =
      some (emitted', cis) ∧
    ci ∈ cis

/-- **Full advice-free public fidelity across both self-contained and compositional leaves
(`PublicFidelityFull`):**
every non-aux constant in `r.env` is either:
- a pinned basis constant (`PinnedBasis ci`),
- an exact uniform `InstallsOwned` installation of a plain-decoded constant (`PlainDecodedFrom`), OR
- an assumed constant (`ci ∈ r.assumedConsts`) witnessed by an advice-free `stepAssumedAt` call
  at `addr ∈ r.st.order` (absent on self-contained leaves where `r.assumedConsts = []`, and
  discharged by an earlier owner leaf under `LeafBase` / `aggregate_fidelity`). -/
def PublicFidelityFull (r : LeafRunSpec) : Prop :=
  ∀ k ci, r.env.find? k = some ci → k.isAux = false →
    PinnedBasis ci ∨
    (∃ c₀, PlainDecodedFrom r.rt b2m16PureAddr64 r.st c₀ ∧
      c₀.name = k ∧ InstallsOwned r.env c₀ ci) ∨
    AssumedStepOrigin r ci

theorem publicFidelityFull_to_owned {r : LeafRunSpec}
    (hNoAsm : r.assumedConsts = []) (h : PublicFidelityFull r) :
    OwnedPublicFidelity r := by
  intro k ci hf hna
  rcases h k ci hf hna with hPin | hOwn | ⟨hAsm, _⟩
  · exact Or.inl hPin
  · exact Or.inr hOwn
  · rw [hNoAsm] at hAsm; exact nomatch hAsm

private theorem env_find?_mem_and_name_f {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : env.find? k = some ci) : ci ∈ env.consts ∧ ci.name = k := by
  cases env with
  | mk cs =>
    induction cs with
    | nil => simp [Env.find?] at hf
    | cons c rest ih =>
      rw [Env.find?_cons] at hf
      by_cases heq : c.name = k
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hf
        subst hf; exact ⟨List.mem_cons_self, heq⟩
      · simp only [heq, ↓reduceIte] at hf
        obtain ⟨hm, hn⟩ := ih hf
        exact ⟨List.mem_cons_of_mem c hm, hn⟩

/-- **Full uniform self-contained fidelity theorem (NO `NonIndLoaded` restriction!)**:
every accepted self-contained `runCertifiedKernelTrie` built by `buildDeclsFromLoaded` satisfies
strict `OwnedPublicFidelity` across all declarations including single, mutual, and nested
uniform inductive blocks. -/
theorem runCertifiedKernelTrie_ownedPublicFidelity (V : Type w) [SetTheory V]
    {kind : ClaimKind} {validator : Nat} {rt : WRoleTable} {st : LoadedEnv}
    {seeds : List Addr64} {ds : List (Declaration .anon)} {ev : Evidences .anon}
    {preOk : Bool} {ctx : FinalEnv .anon} {env : Env .anon}
    (hRecsIn : LoadedEnvRecsInConsts st)
    (hBuild : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk))
    (hRun : runCertifiedKernelTrie preOk ev ds = some (ctx, env)) :
    OwnedPublicFidelity { kind, validator, rt, st, seeds, steps := [.owned ds preOk], fin := ctx, env } := by
  have hOwn := runCertifiedKernelTrie_ownedStoredFromDecl V hRun
  have hDecl := buildDeclsFromLoaded_full_fidelity (env := env) hRecsIn hBuild
  intro k ci hf hNotAux
  obtain ⟨hmem, hnm⟩ := env_find?_mem_and_name_f hf
  obtain ⟨d, hd, hSt⟩ := hOwn ci hmem
  rw [← hnm] at hNotAux ⊢
  exact hDecl d hd ci hSt hNotAux

/-! ## Section 5: Glued-Prim Base Contract (`LeafBase`) & Chronological `installIdempSpec` Extension -/

/-- Chronological `installIdempSpec` distributes over list append. -/
theorem installIdempSpec_append (X : Env .anon) (xs ys : List (ConstantInfo .anon)) :
    installIdempSpec X (xs ++ ys) = installIdempSpec (installIdempSpec X xs) ys := by
  induction xs generalizing X with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, installIdempSpec]
    cases X.find? c.name <;> exact ih _

/-- If every constant in `xs` is already present in `X`, `installIdempSpec X xs = X`. -/
theorem installIdempSpec_eq_self_of_all_present {X : Env .anon} :
    ∀ {xs : List (ConstantInfo .anon)},
      (∀ c ∈ xs, (X.find? c.name).isSome = true) →
      installIdempSpec X xs = X
  | [], _ => rfl
  | c :: rest, hall => by
    unfold installIdempSpec
    have h0 := hall c List.mem_cons_self
    cases hf : X.find? c.name with
    | none => rw [hf] at h0; exact nomatch h0
    | some _ => exact installIdempSpec_eq_self_of_all_present (fun x hx => hall x (List.mem_cons_of_mem c hx))

/-- If `added` has distinct names and none of its names are present in `X`, then
`installIdempSpec X added.reverse = ⟨added ++ X.consts⟩`. -/
theorem installIdempSpec_reverse_of_fresh_nodup :
    ∀ {added : List (ConstantInfo .anon)} {X : Env .anon},
      (added.map ConstantInfo.name).Nodup →
      (∀ c ∈ added, X.find? c.name = none) →
      installIdempSpec X added.reverse = ⟨added ++ X.consts⟩
  | [], _, _, _ => rfl
  | c :: rest, X, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hNotInRest, hndRest⟩ := hnd
    simp only [List.reverse_cons]
    rw [installIdempSpec_append]
    rw [installIdempSpec_reverse_of_fresh_nodup hndRest (fun x hx => hfr x (List.mem_cons_of_mem c hx))]
    unfold installIdempSpec
    have hFindNone : (⟨rest ++ X.consts⟩ : Env .anon).find? c.name = none := by
      have hNotMem : ∀ x ∈ rest, x.name ≠ c.name := fun x hx heq =>
        hNotInRest (List.mem_map.mpr ⟨x, hx, heq⟩)
      have hFrC : X.find? c.name = none := hfr c List.mem_cons_self
      clear hNotInRest hndRest hfr
      induction rest with
      | nil => exact hFrC
      | cons r rs ih =>
        rw [List.cons_append, Env.find?_cons]
        simp only [hNotMem r List.mem_cons_self, ↓reduceIte]
        exact ih (fun x hx => hNotMem x (List.mem_cons_of_mem r hx))
    rw [hFindNone]; rfl

/-- Exact chronological identity on `Env.empty`: any nodup environment `env` satisfies
`installIdempSpec Env.empty env.consts.reverse = env`. -/
theorem installIdempSpec_empty_reverse {env : Env .anon}
    (hnd : (env.consts.map ConstantInfo.name).Nodup) :
    installIdempSpec Env.empty env.consts.reverse = env := by
  have h := installIdempSpec_reverse_of_fresh_nodup (added := env.consts) (X := Env.empty)
    hnd (fun _ _ => rfl)
  simpa [Env.empty] using h

private theorem env_find?_isSome_of_mem {env : Env .anon} {c : ConstantInfo .anon}
    (h : c ∈ env.consts) : (env.find? c.name).isSome = true := by
  cases env with
  | mk cs =>
    dsimp only at h ⊢
    induction cs with
    | nil => exact nomatch h
    | cons y ys ih =>
      rw [Env.find?_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · simp only [↓reduceIte]; rfl
      · by_cases hy : y.name = c.name
        · simp only [hy, ↓reduceIte]; rfl
        · simp only [hy, ↓reduceIte]; exact ih htl

private theorem envWF_preserves_nodup_append {env : Env .anon} {added : List (ConstantInfo .anon)}
    (hnd0 : (env.consts.map ConstantInfo.name).Nodup)
    (hndA : (added.map ConstantInfo.name).Nodup)
    (hdisj : ∀ c ∈ added, env.find? c.name = none) :
    ((added ++ env.consts).map ConstantInfo.name).Nodup := by
  induction added with
  | nil => exact hnd0
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hndA
    simp only [List.cons_append, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hndA.2 (fun c hc => hdisj c (List.mem_cons_of_mem a hc))⟩
    intro hm
    rw [List.map_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact hndA.1 h1
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp h2
      have hnone := hdisj a List.mem_cons_self
      have hsome : (env.find? a.name).isSome = true := hce ▸ env_find?_isSome_of_mem hc
      rw [hnone] at hsome; exact nomatch hsome

private theorem installIdempSpec_preserves_nodup {env : Env .anon} :
    ∀ {cis : List (ConstantInfo .anon)},
      (env.consts.map ConstantInfo.name).Nodup →
      ((installIdempSpec env cis).consts.map ConstantInfo.name).Nodup
  | [], hnd => hnd
  | c :: rest, hnd => by
    unfold installIdempSpec
    cases hf : env.find? c.name with
    | some _ => exact installIdempSpec_preserves_nodup hnd
    | none =>
      refine installIdempSpec_preserves_nodup ?_
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hm
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      have hsome : (env.find? c.name).isSome = true := hxe ▸ env_find?_isSome_of_mem hx
      rw [hf] at hsome; exact nomatch hsome

/-- **Base environment contract (`LeafBase`) for compositional single-leaf extension (`D8 §1.1`):**
parameterizes `verify_leaf_fidelity`'s typing extension `(T)` over an arbitrary valid base `X₀`
with glued-`X₀` primitive validity (`CompositionalPrim`). Every field is trivially satisfied at
`X₀ = Env.empty` for every self-contained leaf (`LeafBase.empty_selfContained`). -/
structure LeafBase (V : Type w) [SetTheory V] (r : LeafRunSpec) (X₀ : Env .anon) : Prop where
  model       : EnvModelTU V .verified X₀
  noProjFn    : NoProjFnNames X₀
  auxOwned    : AuxOwnedByInd X₀
  basisClosed : BasisClosed X₀
  assumed     : ∀ ci ∈ r.assumedConsts, ∃ cX, X₀.find? ci.name = some cX ∧ ConstCoherent ci cX
  agree       : ∀ k ciX ciL, X₀.find? k = some ciX → r.env.find? k = some ciL → ConstCoherent ciL ciX
  prim        : r.fin.prim.any = true → PrimEnableValidND r.fin.prim X₀
  /-- Atomic non-basis inductive blocks: no non-basis `.indDecl` checked by `r` is half-installed in `X₀`. -/
  blockAtomic : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ r.steps →
    ∀ block nP, Declaration.indDecl block nP ∈ ds → basisPinHit block = none →
      (∀ c ∈ block, X₀.find? c.name = none) ∨
      (∀ c ∈ block, (X₀.find? c.name).isSome = true ∧
        ((r.env.find? (projTableName c.name)).isSome = true ↔
         (X₀.find? (projTableName c.name)).isSome = true))
  /-- Leaf-local invariants on assumed batches (100% vacuous when `r.assumedConsts = []`). -/
  assumedStep : ∀ (ctx0 ctx1 : FinalEnv .anon) (limit0 limit1 : Nat)
    (env0 env1 : Env .anon) (cis : List (ConstantInfo .anon)),
    InterleavedStep.assumed cis ∈ r.steps →
    advanceAssumedListFinal (ctx0, limit0, env0) cis = some (ctx1, limit1, env1) →
    (∀ c ∈ cis, ConstResolvesIn env1 c) ∧
    (∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
      env0.find? tbl.structName = none ∧
      (env1.find? tbl.structName).isSome = true ∧
      (env1.find? tbl.ctor).isSome = true ∧
      (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields → (env1.find? (projChainKey tbl.structName i)).isSome = true)) ∧
    (∀ c ∈ cis, ∀ cv caps, c = .indInfo cv caps →
      (env1.find? (projTableName cv.name)).map ConstantInfo.canonCoherent =
        (X₀.find? (projTableName cv.name)).map ConstantInfo.canonCoherent) ∧
    (ctx1.natOps = true →
      ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
        natOpStored env1 c.name = true → natOpGuard env1 c.name = true)

/-- **Self-contained base discharge:** ANY leaf with no assumed steps (`∀ cis, .assumed cis ∉ r.steps`)
and `r.fin.prim = PrimEnable.none` satisfies `LeafBase V r Env.empty` with ZERO extra hypotheses! -/
theorem LeafBase.empty_selfContained (V : Type w) [SetTheory V] {r : LeafRunSpec}
    (hNoAsmSteps : ∀ cis, InterleavedStep.assumed cis ∉ r.steps)
    (hPrim : r.fin.prim = PrimEnable.none) :
    LeafBase V r (Env.empty (md := .anon)) where
  model := EnvModelTU.empty
  noProjFn := NoProjFnNames.empty
  auxOwned := auxOwnedByInd_empty
  basisClosed := basisClosed_empty
  assumed := fun ci hci => by
    unfold LeafRunSpec.assumedConsts at hci
    rw [List.mem_flatMap] at hci
    obtain ⟨s, hs, hmem⟩ := hci
    cases s with
    | assumed cis => exact absurd hs (hNoAsmSteps cis)
    | owned _ _ => exact nomatch hmem
  agree := fun _ _ _ hE _ => by simp [Env.find?, Env.empty] at hE
  prim := fun hp => by rw [hPrim] at hp; exact nomatch hp
  blockAtomic := fun _ _ _ _ _ _ _ => Or.inl (fun _ _ => rfl)
  assumedStep := fun _ _ _ _ _ _ cis hmem _ => absurd hmem (hNoAsmSteps cis)

private theorem slotAdvance?_spec {final : FinalTrie .anon} {limit limit' : Nat}
    {ci : ConstantInfo .anon} (h : slotAdvance? final limit ci = some limit') :
    limit' = limit + 1 ∧ final.find? ci.name = some (limit + 1, ci) := by
  unfold slotAdvance? at h
  cases hf : final.find? ci.name with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    rw [hf] at h; dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have h1 : p.1 = limit + 1 := (natBeq_eq_true _ _).mp hc.1
      have h2 : p.2 = ci := by
        have hEq := constantInfoEqFO_eq p.2 ci
        rw [hc.2] at hEq
        exact beq_iff_eq.mp hEq.symm
      obtain rfl := Option.some.inj h
      cases p; dsimp only at h1 h2; subst h1; subst h2
      exact ⟨rfl, rfl⟩
    · exact nomatch h

private theorem slotAdvanceList?_nodup_slots {final : FinalTrie .anon} :
    ∀ {limit limit' : Nat} {xs : List (ConstantInfo .anon)},
      slotAdvanceList? final limit xs = some limit' →
      (xs.map ConstantInfo.name).Nodup ∧
      ∀ c ∈ xs, ∃ s, final.find? c.name = some (s, c) ∧ limit < s ∧ s ≤ limit'
  | limit, limit', [], h => by
    unfold slotAdvanceList? at h; obtain rfl := Option.some.inj h
    exact ⟨List.nodup_nil, fun _ hc => nomatch hc⟩
  | limit, limit', c :: rest, h => by
    unfold slotAdvanceList? at h
    cases hs : slotAdvance? final limit c with
    | none => rw [hs] at h; exact nomatch h
    | some l1 =>
      rw [hs] at h
      obtain ⟨rfl, hfc⟩ := slotAdvance?_spec hs
      obtain ⟨hndR, hallR⟩ := slotAdvanceList?_nodup_slots h
      have hle : limit + 1 ≤ limit' := by
        cases rest with
        | nil => unfold slotAdvanceList? at h; obtain rfl := Option.some.inj h; exact Nat.le_refl _
        | cons x xs =>
          obtain ⟨s, _, hlt, hle'⟩ := hallR x List.mem_cons_self
          omega
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hndR⟩
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
        obtain ⟨s, hfx, hlt, _⟩ := hallR x hx
        rw [hxe, hfc] at hfx
        have hEq := Prod.mk.inj (Option.some.inj hfx)
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨limit + 1, hfc, Nat.lt_succ_self limit, hle⟩
        · obtain ⟨s, hfx, hlt, hle'⟩ := hallR x htl
          exact ⟨s, hfx, Nat.lt_trans (Nat.lt_succ_self limit) hlt, hle'⟩

private theorem slotAdvanceRev?_nodup_fresh {final : FinalTrie .anon} {limit limit' : Nat}
    {env : Env .anon} {added : List (ConstantInfo .anon)}
    (hag : EnvAgree final limit env)
    (h : slotAdvanceRev? final limit added = some limit') :
    (added.map ConstantInfo.name).Nodup ∧
    ∀ c ∈ added, env.find? c.name = none := by
  unfold slotAdvanceRev? at h
  obtain ⟨hndRev, hallRev⟩ := slotAdvanceList?_nodup_slots h
  have hnd : (added.map ConstantInfo.name).Nodup := by
    rw [List.map_reverse, List.nodup_reverse] at hndRev; exact hndRev
  refine ⟨hnd, fun c hc => ?_⟩
  obtain ⟨s, hfc, hlt, _⟩ := hallRev c (List.mem_reverse.mpr hc)
  rw [← hag c.name]
  unfold indexedFind?
  rw [hfc]; dsimp only
  have hnotle : ¬ (s ≤ limit) := by omega
  simp [hnotle]

private theorem checkDeclTrieFinal_preserves_nodup {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
    {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnd : (envLeaf.consts.map ConstantInfo.name).Nodup)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1)) :
    (env1.consts.map ConstantInfo.name).Nodup ∧
    ∃ added, env1 = ⟨added ++ envLeaf.consts⟩ ∧
      (added.map ConstantInfo.name).Nodup ∧
      ∀ c ∈ added, envLeaf.find? c.name = none := by
  have hStepND : ∀ (added : List (ConstantInfo .anon)),
      env1 = ⟨added ++ envLeaf.consts⟩ →
      (added.map ConstantInfo.name).Nodup →
      (∀ c ∈ added, envLeaf.find? c.name = none) →
      (env1.consts.map ConstantInfo.name).Nodup ∧
        ∃ a, env1 = ⟨a ++ envLeaf.consts⟩ ∧ (a.map ConstantInfo.name).Nodup ∧
          ∀ c ∈ a, envLeaf.find? c.name = none :=
    fun a he h1 h2 => ⟨he ▸ envWF_preserves_nodup_append hnd h1 h2, a, he, h1, h2⟩
  rcases checkDeclTrieFinal_added_characterization hag hchk with
    ⟨rfl⟩
    | ⟨bk, hEnv, hDecl⟩
    | ⟨cv, ci, hEnv, hName, _, _, hFrL, _, _, _⟩
    | ⟨block, nP, rfl, hNoPin, hEnv, _, _, _⟩
  · exact hStepND [] rfl List.nodup_nil (fun _ hc => nomatch hc)
  · have hndB : (((bk.declsA (md := .anon)).reverse).map ConstantInfo.name).Nodup := by
      simp only [List.map_reverse, List.nodup_reverse]; exact basisKind_declsA_nodup bk
    have hFrB : ∀ c ∈ (bk.declsA (md := .anon)).reverse, envLeaf.find? c.name = none := by
      intro c hc
      have hBasisFr : ∀ kind : BasisKind,
          checkBasisDeclFinal (ctx, limit, envLeaf) kind = .ok (ctx1, limit1, env1) →
          ∀ b ∈ kind.declsA (md := .anon), envLeaf.find? b.name = none := by
        intro kind hbc
        have aux : ∀ (bs : List (ConstantInfo .anon)) (l l' : Nat) (e e' : Env .anon),
            installBasisListFinal ctx.trie (l, e) bs = .ok (l', e') →
            ∀ x ∈ bs, ∃ s, ctx.trie.find? x.name = some (s, x) ∧ l < s := by
          intro bs
          induction bs with
          | nil => intro _ _ _ _ _ _ hx; exact nomatch hx
          | cons x xs ih =>
            intro l l' e e' hl y hy
            unfold installBasisListFinal at hl
            cases h1 : installBasisDeclFinal ctx.trie (l, e) x with
            | error _ => rw [h1] at hl; exact nomatch hl
            | ok st1 =>
              rw [h1] at hl
              unfold installBasisDeclFinal at h1; dsimp only at h1
              split at h1
              · cases hsl : slotAdvance? ctx.trie l x with
                | none => rw [hsl] at h1; exact nomatch h1
                | some l1 =>
                  rw [hsl] at h1
                  obtain rfl := SilentM.ok.inj h1
                  obtain ⟨rfl, hfx⟩ := slotAdvance?_spec hsl
                  rcases List.mem_cons.mp hy with rfl | htl
                  · exact ⟨l + 1, hfx, Nat.lt_succ_self l⟩
                  · obtain ⟨s, hfy, hlt⟩ := ih (l + 1) l' _ e' hl y htl
                    exact ⟨s, hfy, Nat.lt_trans (Nat.lt_succ_self l) hlt⟩
              · exact nomatch h1
        have hloop : installBasisListFinal ctx.trie (limit, envLeaf) kind.declsA = .ok (limit1, env1) := by
          unfold checkBasisDeclFinal at hbc
          dsimp only at hbc
          cases hq : basisKindIsQuotFO kind with
          | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at hbc
            cases hl : installBasisListFinal ctx.trie (limit, envLeaf) kind.declsA with
            | error _ => rw [hl] at hbc; exact nomatch hbc
            | ok res =>
              obtain ⟨l1, e1⟩ := res
              rw [hl] at hbc
              have hinj := SilentM.ok.inj hbc
              have h1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
              have h2 : e1 = env1 := congrArg (fun p => p.2.2) hinj
              subst h1; subst h2; rfl
          | true =>
            simp only [hq, ↓reduceIte] at hbc
            cases heq : optIsEqAFO (indexedFind? ctx.trie limit eqName) with
            | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbc; exact nomatch hbc
            | true =>
              simp only [heq, ↓reduceIte] at hbc
              cases hl : installBasisListFinal ctx.trie (limit, envLeaf) kind.declsA with
              | error _ => rw [hl] at hbc; exact nomatch hbc
              | ok res =>
                obtain ⟨l1, e1⟩ := res
                rw [hl] at hbc
                have hinj := SilentM.ok.inj hbc
                have h1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
                have h2 : e1 = env1 := congrArg (fun p => p.2.2) hinj
                subst h1; subst h2; rfl
        intro b hb
        obtain ⟨s, hfb, hlt⟩ := aux kind.declsA limit limit1 envLeaf env1 hloop b hb
        rw [← hag b.name]; unfold indexedFind?; rw [hfb]; dsimp only
        have hnotle : ¬ (s ≤ limit) := by omega
        simp [hnotle]
      have hcb : checkBasisDeclFinal (ctx, limit, envLeaf) bk = .ok (ctx1, limit1, env1) := by
        unfold checkDeclTrieFinal at hchk
        split at hchk; · exact nomatch hchk
        rcases hDecl with rfl | ⟨rfl, cv0, rfl⟩ | ⟨block, nP, rfl, hpin⟩
        · exact hchk
        · dsimp only at hchk
          split at hchk
          · exact hchk
          · exact nomatch hchk
        · dsimp only at hchk
          split at hchk; · exact nomatch hchk
          rw [basisPinHitFO_eq, hpin] at hchk
          exact hchk
      exact hBasisFr bk hcb c (List.mem_reverse.mp hc)
    exact hStepND _ hEnv hndB hFrB
  · exact hStepND [ci] hEnv (by simp) (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rw [hName]; exact hFrL)
  · -- Non-basis `.indDecl`: directly from `slotAdvanceRev?` inside `checkDeclTrieFinal`!
    unfold checkDeclTrieFinal at hchk
    cases hanc : declAnchorOkFO (.indDecl block nP) with
    | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
    | true =>
      simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsh : indShapeOkIdx ctx.trie limit block with
      | false => simp only [hsh, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
      | true =>
        simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        rw [basisPinHitFO_eq, hNoPin] at hchk
        cases hpar : indParamsOkFO nP block with
        | false => simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
        | true =>
          simp only [hpar, ↓reduceIte] at hchk
          cases hbp : blockParts?FO nP block with
          | none => rw [hbp] at hchk; exact nomatch hchk
          | some p₀ =>
            rw [hbp] at hchk; dsimp only at hchk
            cases hcb : checkBlockFast envLeaf block p₀ ctx.natOps with
            | error _ => rw [hcb] at hchk; exact nomatch hchk
            | ok env' =>
              rw [hcb] at hchk; dsimp only at hchk
              split at hchk; swap; · exact nomatch hchk
              rename_i hdrop
              split at hchk; · exact nomatch hchk
              cases hsl : slotAdvanceRev? ctx.trie limit (env'.consts.take (env'.consts.length - envLeaf.consts.length)) with
              | none => rw [hsl] at hchk; exact nomatch hchk
              | some l' =>
                rw [hsl] at hchk; dsimp only at hchk
                split at hchk; swap; · exact nomatch hchk
                have he : env' = env1 := congrArg (fun p => p.2.2) (SilentM.ok.inj hchk)
                subst he
                have hDropEq : env'.consts.drop (env'.consts.length - envLeaf.consts.length) = envLeaf.consts := by
                  have hEq := constantInfoListEqFO_eq (env'.consts.drop (env'.consts.length - envLeaf.consts.length)) envLeaf.consts
                  rw [hdrop] at hEq; exact beq_iff_eq.mp hEq.symm
                have hApp : env' = ⟨env'.consts.take (env'.consts.length - envLeaf.consts.length) ++ envLeaf.consts⟩ := by
                  cases env' with
                  | mk cs =>
                    dsimp only at hDropEq ⊢
                    exact congrArg Env.mk (by conv_lhs => rw [← List.take_append_drop (cs.length - envLeaf.consts.length) cs, hDropEq])
                obtain ⟨hndA, hfrA⟩ := slotAdvanceRev?_nodup_fresh hag hsl
                exact hStepND _ hApp hndA hfrA


private theorem env_find?_append_eq_right_f {added : List (ConstantInfo .anon)} {X : Env .anon}
    {k : Key .anon} (h : ∀ c ∈ added, c.name ≠ k) :
    (⟨added ++ X.consts⟩ : Env .anon).find? k = X.find? k := by
  induction added with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append, Env.find?_cons]
    simp only [h a List.mem_cons_self, ↓reduceIte]
    exact ih (fun c hc => h c (List.mem_cons_of_mem a hc))

private theorem env_find?_append_of_mem_left_nodup_f {added : List (ConstantInfo .anon)}
    {X : Env .anon} {c : ConstantInfo .anon}
    (hnd : (added.map ConstantInfo.name).Nodup) (hm : c ∈ added) :
    (⟨added ++ X.consts⟩ : Env .anon).find? c.name = some c := by
  induction added with
  | nil => exact nomatch hm
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.cons_append, Env.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [↓reduceIte]
    · have hne : a.name ≠ c.name := fun heq => hnd.1 (List.mem_map.mpr ⟨c, htl, heq.symm⟩)
      simp only [hne, ↓reduceIte]
      exact ih hnd.2 htl

private theorem env_find?_mono_of_finalAgree {final : FinalTrie .anon} {l1 l2 : Nat}
    {e1 e2 : Env .anon} (hle : l1 ≤ l2)
    (hag1 : EnvAgree final l1 e1) (hag2 : EnvAgree final l2 e2)
    {k : Key .anon} {ci : ConstantInfo .anon} (hf : e1.find? k = some ci) :
    e2.find? k = some ci := by
  rw [← hag1 k] at hf
  rw [← hag2 k]
  unfold indexedFind? at hf ⊢
  cases htk : final.find? k with
  | none => rw [htk] at hf; exact nomatch hf
  | some p =>
    rw [htk] at hf; dsimp only at hf ⊢
    split at hf
    · rename_i h1
      have h2 : p.1 ≤ l2 := Nat.le_trans h1 hle
      simp [h2]; exact Option.some.inj hf
    · exact nomatch hf

private theorem env_find?_append_cases_f {added : List (ConstantInfo .anon)} {e : Env .anon}
    {k : Key .anon} {c : ConstantInfo .anon}
    (hf : (⟨added ++ e.consts⟩ : Env .anon).find? k = some c) :
    (c ∈ added ∧ c.name = k) ∨ e.find? k = some c := by
  induction added with
  | nil => exact Or.inr hf
  | cons a rest ih =>
    rw [List.cons_append, Env.find?_cons] at hf
    by_cases ha : a.name = k
    · simp only [ha, ↓reduceIte] at hf; obtain rfl := Option.some.inj hf
      exact Or.inl ⟨List.mem_cons_self, ha⟩
    · simp only [ha, ↓reduceIte] at hf
      rcases ih hf with ⟨hm, hn⟩ | hR
      · exact Or.inl ⟨List.mem_cons_of_mem a hm, hn⟩
      · exact Or.inr hR

private theorem basisKind_declsA_ne_projInfo (bk : BasisKind) (c : ConstantInfo .anon)
    (hc : c ∈ bk.declsA (md := .anon)) (tbl : ProjTable .anon) : c ≠ .projInfo tbl := by
  cases bk <;> simp [BasisKind.declsA, emptyA, emptyRecA, falseA, falseRecA,
    punitA, punitUnitA, punitRecA, natA, natZeroA, natSuccA, natRecA,
    eqA, eqReflA, eqRecA, quotA, quotMkA, quotLiftA, quotIndA, quotSoundA] at hc
  all_goals rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact fun h => nomatch h

private theorem checkDeclTrieFinal_nonTwin {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
    {d : Declaration .anon}
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1)) :
    NonTwinDecl d := by
  cases d with
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ => trivial
  | indDecl block nP =>
    unfold NonTwinDecl
    cases hpin : basisPinHit block with
    | some bk => exact Or.inl (by simp [hpin])
    | none =>
      right
      unfold checkDeclTrieFinal at hchk
      cases hanc : declAnchorOkFO (.indDecl block nP) with
      | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
      | true =>
        simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hsh : indShapeOkIdx ctx.trie limit block with
        | false => simp only [hsh, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
        | true =>
          simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          rw [basisPinHitFO_eq, hpin] at hchk
          cases hpar : indParamsOkFO nP block with
          | false => simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
          | true =>
            simp only [hpar, ↓reduceIte] at hchk
            cases hbp : blockParts?FO nP block with
            | none => rw [hbp] at hchk; exact nomatch hchk
            | some p₀ =>
              rw [blockParts?FO_eq] at hbp
              unfold blockParts? blockShape? at hbp
              cases hsp : blockSplit block with
              | none => rw [hsp] at hbp; exact nomatch hbp
              | some q =>
                obtain ⟨cvTs, cs, rs⟩ := q
                rw [hsp] at hbp; dsimp only at hbp
                cases cvTs with
                | nil => exact nomatch hbp
                | cons cvT0 restT =>
                  obtain ⟨hts, _, _⟩ := blockSplit_exact_mem hsp
                  obtain ⟨caps, hmem⟩ := hts cvT0 List.mem_cons_self
                  exact ⟨cvT0, caps, hmem⟩

private theorem checkDeclTrieFinal_ownedStoredFromDecl_glued
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' X : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hx : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ∀ ci ∈ env'.consts, ci ∈ env.consts ∨ OwnedStoredFromDecl env' d ci := by
  have hstep := (checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
    hx hSCX hprimX hchk).2.2.2.2.2.2.2.2
  cases d with
  | indDecl block nP =>
    unfold checkDeclTrieFinal at hchk
    cases hanc : declAnchorOkFO (.indDecl block nP) with
    | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
    | true =>
      simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsh : indShapeOkIdx ctx.trie limit block with
      | false => simp only [hsh, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
      | true =>
        simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpin : basisPinHitFO block with
        | some kind =>
          rcases hstep with rfl | hrun
          · exact fun _ hci => Or.inl hci
          · dsimp only [DeclRunJ] at hrun
            rw [basisPinHitFO_eq] at hpin
            rw [hpin] at hrun
            intro ci hci
            rcases basisInstallRun_mem_f hrun.2 ci hci with hold | hbas
            · exact Or.inl hold
            · exact Or.inr (Or.inl ⟨kind, hbas⟩)
        | none =>
          rw [hpin] at hchk
          cases hpar : indParamsOkFO nP block with
          | false => simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
          | true =>
            simp only [hpar, ↓reduceIte] at hchk
            cases hbp : blockParts?FO nP block with
            | none => rw [hbp] at hchk; exact nomatch hchk
            | some p₀ =>
              rw [hbp] at hchk; dsimp only at hchk
              cases hcb : checkBlockFast env block p₀ ctx.natOps with
              | error _ => rw [hcb] at hchk; exact nomatch hchk
              | ok env1 =>
                rw [hcb] at hchk; dsimp only at hchk
                have heEq : env1 = env' := by
                  split at hchk; swap; · exact nomatch hchk
                  split at hchk; · exact nomatch hchk
                  cases hsl : slotAdvanceRev? ctx.trie limit (env1.consts.take (env1.consts.length - env.consts.length)) with
                  | none => rw [hsl] at hchk; exact nomatch hchk
                  | some l' =>
                    rw [hsl] at hchk; dsimp only at hchk
                    split at hchk
                    · exact congrArg (fun p => p.2.2) (SilentM.ok.inj hchk)
                    · exact nomatch hchk
                subst heEq
                exact (checkBlockFast_ownedStoredFromDecl (StoreClosed.of_envWF hwf) hbp hcb).2
  | defnDecl cv val hint =>
    rcases hstep with rfl | hrun
    · exact fun _ hci => Or.inl hci
    · obtain ⟨type', val', hcv, hvf, rfl, _, _⟩ := hrun
      intro ci hci
      cases hci with
      | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
      | tail _ htl => exact Or.inl htl
  | thmDecl cv val =>
    rcases hstep with rfl | hrun
    · exact fun _ hci => Or.inl hci
    · obtain ⟨type', val', hcv, _, hvf, rfl⟩ := hrun
      intro ci hci
      cases hci with
      | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
      | tail _ htl => exact Or.inl htl
  | opaqueDecl cv val =>
    rcases hstep with rfl | hrun
    · exact fun _ hci => Or.inl hci
    · obtain ⟨type', _, hcv, _, rfl⟩ := hrun
      intro ci hci
      cases hci with
      | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1⟩
      | tail _ htl => exact Or.inl htl
  | axiomDecl cv =>
    rcases hstep with rfl | hrun
    · exact fun _ hci => Or.inl hci
    · rcases hrun with ⟨_, rfl⟩ | ⟨type', hcv, hstd⟩
      · exact fun _ hci => Or.inl hci
      · rcases hstd with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
        · intro ci hci
          cases hci with
          | head => exact Or.inr ⟨rfl, rfl, hcv.2.2.2.2.2.2.1⟩
          | tail _ htl => exact Or.inl htl
        · exact fun _ hci => Or.inl hci
  | basisDecl kind =>
    rcases hstep with rfl | hrun
    · exact fun _ hci => Or.inl hci
    · intro ci hci
      rcases basisInstallRun_mem_f hrun.2 ci hci with hold | hbas
      · exact Or.inl hold
      · exact Or.inr ⟨kind, hbas⟩
  | quotDecl k cv =>
    rcases hstep with rfl | hrun
    · exact fun _ hci => Or.inl hci
    · cases k with
      | type =>
        intro ci hci
        rcases basisInstallRun_mem_f hrun.2 ci hci with hold | hbas
        · exact Or.inl hold
        · exact Or.inr ⟨.quotK, hbas⟩
      | ctor | lift | ind | sound =>
        cases hrun; exact fun _ hci => Or.inl hci

/-- Single declaration extension under `LeafBase` using `CompositionalPrim`'s glued-`X` primitive
validity (`partition_owned_step_envModelT_gluedPrim_natOpt` and
`partition_owned_idemp_step_envModelT_gluedPrim_natOpt`). -/
private theorem checkDeclTrieFinal_leafBase_step {V : Type w} [SetTheory V]
    {r : LeafRunSpec} {X₀ : Env .anon} (hBase : LeafBase V r X₀)
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 limitEnd : Nat}
    {envLeaf env1 X : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hnla1 : NoLateAux ctx.trie limit1)
    (hcaps : FinalCapsMatch ctx envLeaf) (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hnd : (envLeaf.consts.map ConstantInfo.name).Nodup)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X)
    (hAux : AuxOwnedByInd X) (hBas : BasisClosed X)
    (hx : EnvExtCoherent envLeaf X)
    (hXeq : X = installIdempSpec X₀ envLeaf.consts.reverse)
    (hX₀same : ∀ k, envLeaf.find? k = none → X.find? k = X₀.find? k)
    (hFinalAgree : EnvAgree ctx.trie limitEnd r.env)
    (hLimLe : limit1 ≤ limitEnd)
    (hDeclMem : ∃ ds effPre, InterleavedStep.owned ds effPre ∈ r.steps ∧ d ∈ ds)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1)) :
    let X1 := installIdempSpec X₀ env1.consts.reverse
    ctx1.trie = ctx.trie ∧
    ctx1.prim = ctx.prim ∧
    ctx1.natOps = ctx.natOps ∧
    limit ≤ limit1 ∧
    EnvAgree ctx.trie limit1 env1 ∧
    FinalCapsMatch ctx1 env1 ∧
    StoreInv env1 ∧
    RecCtorsResolved env1 ∧
    (ctx1.natOps = true → NatOpGuardInv env1) ∧
    (env1.consts.map ConstantInfo.name).Nodup ∧
    PrimEnableValidND ctx1.prim X1 ∧
    EnvExt X X1 ∧
    EnvModelTU V .verified X1 ∧
    NoProjFnNames X1 ∧
    AuxOwnedByInd X1 ∧
    BasisClosed X1 ∧
    EnvExtCoherent env1 X1 ∧
    (∀ k, env1.find? k = none → X1.find? k = X₀.find? k) ∧
    EnvExt envLeaf env1 ∧
    (∀ k c, X1.find? k = some c → X.find? k = none →
      ∀ tbl, c = .projInfo tbl → X.find? tbl.structName = none) ∧
    (∀ ci ∈ env1.consts, ci ∈ envLeaf.consts ∨ OwnedStoredFromDecl env1 d ci) := by
  have hnatEq : ctx1.natOps = ctx.natOps := checkDeclTrieFinal_natOps hchk
  obtain ⟨hnd1, added, hEnv1, hndA, hfrLeaf⟩ := checkDeclTrieFinal_preserves_nodup hag hnd hchk
  have hSl : addedSlice envLeaf env1 = added := by rw [hEnv1, addedSlice_append]
  have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
  obtain ⟨ht1, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hS.wf hrc hnop
      (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
  have hExtLeaf : EnvExt envLeaf env1 := by
    rcases hstep with rfl | hrun
    · exact EnvExt.refl env1
    · exact declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
  have hOwnDecl : ∀ ci ∈ env1.consts, ci ∈ envLeaf.consts ∨ OwnedStoredFromDecl env1 d ci :=
    checkDeclTrieFinal_ownedStoredFromDecl_glued hinv hwfT hag hnla hcaps hS.wf hrc hnop
      (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
  have hFindR : ∀ c ∈ added, r.env.find? c.name = some c := by
    intro c hc
    have h1 : env1.find? c.name = some c := by
      rw [hEnv1]; exact env_find?_append_of_mem_left_nodup_f hndA hc
    exact env_find?_mono_of_finalAgree hLimLe hag1 hFinalAgree h1
  have hX1Eq : installIdempSpec X₀ env1.consts.reverse = installIdempSpec X added.reverse := by
    rw [hEnv1, List.reverse_append, installIdempSpec_append, ← hXeq]
  have closeIdemp : CoherentAdded envLeaf X added →
      (∀ c ∈ added, (X.find? c.name).isSome = true) →
      let X1 := installIdempSpec X₀ env1.consts.reverse
      ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ ctx1.natOps = ctx.natOps ∧ limit ≤ limit1 ∧
      EnvAgree ctx.trie limit1 env1 ∧ FinalCapsMatch ctx1 env1 ∧ StoreInv env1 ∧
      RecCtorsResolved env1 ∧ (ctx1.natOps = true → NatOpGuardInv env1) ∧
      (env1.consts.map ConstantInfo.name).Nodup ∧ PrimEnableValidND ctx1.prim X1 ∧
      EnvExt X X1 ∧ EnvModelTU V .verified X1 ∧ NoProjFnNames X1 ∧ AuxOwnedByInd X1 ∧
      BasisClosed X1 ∧ EnvExtCoherent env1 X1 ∧ (∀ k, env1.find? k = none → X1.find? k = X₀.find? k) ∧
      EnvExt envLeaf env1 ∧
      (∀ k c, X1.find? k = some c → X.find? k = none →
        ∀ tbl, c = .projInfo tbl → X.find? tbl.structName = none) ∧
      (∀ ci ∈ env1.consts, ci ∈ envLeaf.consts ∨ OwnedStoredFromDecl env1 d ci) := by
    intro hcoh hallP
    have hXsame : installIdempSpec X₀ env1.consts.reverse = X := by
      rw [hX1Eq]
      exact installIdempSpec_eq_self_of_all_present (fun c hc => hallP c (List.mem_reverse.mp hc))
    obtain ⟨_, _, _, _, _, _, _, hx1, hM1⟩ :=
      partition_owned_idemp_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hS.wf hrc hnop
        hprimX hchk hx hEnv1 hcoh hM
    have hS1 : StoreInv env1 := by
      rcases hstep with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS (EnvModelT.storeInv hM1.toT) hx1 hrc1 hrun
    have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := by
      intro hn1
      have hn0 : ctx.natOps = true := hnatEq ▸ hn1
      rcases hstep with rfl | hrun
      · exact hnop hn0
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv (hnop hn0) hrun
    have hX0' : ∀ k, env1.find? k = none → X.find? k = X₀.find? k := by
      intro k hk
      apply hX₀same k
      cases hf : envLeaf.find? k with
      | none => rfl
      | some ci =>
        have h1 := env_find?_mono_of_finalAgree hle1 hag hag1 hf
        rw [hk] at h1; exact nomatch h1
    rw [hXsame]
    exact ⟨ht1, hp1, hnatEq, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hnd1,
      hp1 ▸ hprimX, EnvExt.refl X, hM1, hnpf, hAux, hBas, hx1, hX0',
      hExtLeaf, (fun _ _ h1 h0 => by rw [h0] at h1; exact nomatch h1), hOwnDecl⟩
  have closeFresh :
      (OwnedDeclFreshMove1 X d added ∧
       EnvExt X ⟨added ++ X.consts⟩ ∧
       EnvExtCoherent env1 ⟨added ++ X.consts⟩ ∧
       AuxOwnedByInd ⟨added ++ X.consts⟩ ∧
       BasisClosed ⟨added ++ X.consts⟩) →
      (∀ c ∈ added, X.find? c.name = none) →
      (∀ c ∈ added, ∀ tbl, c = .projInfo tbl → X.find? tbl.structName = none) →
      let X1 := installIdempSpec X₀ env1.consts.reverse
      ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ ctx1.natOps = ctx.natOps ∧ limit ≤ limit1 ∧
      EnvAgree ctx.trie limit1 env1 ∧ FinalCapsMatch ctx1 env1 ∧ StoreInv env1 ∧
      RecCtorsResolved env1 ∧ (ctx1.natOps = true → NatOpGuardInv env1) ∧
      (env1.consts.map ConstantInfo.name).Nodup ∧ PrimEnableValidND ctx1.prim X1 ∧
      EnvExt X X1 ∧ EnvModelTU V .verified X1 ∧ NoProjFnNames X1 ∧ AuxOwnedByInd X1 ∧
      BasisClosed X1 ∧ EnvExtCoherent env1 X1 ∧ (∀ k, env1.find? k = none → X1.find? k = X₀.find? k) ∧
      EnvExt envLeaf env1 ∧
      (∀ k c, X1.find? k = some c → X.find? k = none →
        ∀ tbl, c = .projInfo tbl → X.find? tbl.structName = none) ∧
      (∀ ci ∈ env1.consts, ci ∈ envLeaf.consts ∨ OwnedStoredFromDecl env1 d ci) := by
    intro ⟨hFrM, _, _, hAux', hBas'⟩ hallNone hNoBackA
    have hXapp : installIdempSpec X₀ env1.consts.reverse = ⟨added ++ X.consts⟩ := by
      rw [hX1Eq]
      exact installIdempSpec_reverse_of_fresh_nodup hndA hallNone
    obtain ⟨X', hXX', hx', hM', hnpf', hprim', hrel⟩ :=
      partition_owned_step_envModelT_move1 hinv hwfT hag hnla hcaps hS.wf hrc hnop
        hprimX hchk hx (Or.inl ⟨checkDeclTrieFinal_nonTwin hchk, hFrM.2.1⟩) hFrM.1
        (fun a ha => by
          have haEq : a = added := List.append_cancel_right (congrArg Env.consts (ha.symm.trans hEnv1))
          subst haEq; exact hFrM.2.2)
        hnpf hM
    have hX'Eq : X' = ⟨added ++ X.consts⟩ := by
      rcases hrel with ⟨heq, rfl⟩ | ⟨a2, ha2, rfl⟩
      · have haNil : added = [] := by simpa using congrArg Env.consts (hEnv1.symm.trans heq)
        subst haNil; rfl
      · have haEq : a2 = added := List.append_cancel_right (congrArg Env.consts (ha2.symm.trans hEnv1))
        subst haEq; rfl
    subst hX'Eq
    have hS1 : StoreInv env1 := by
      rcases hstep with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS (EnvModelT.storeInv hM'.toT) hx' hrc1 hrun
    have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := by
      intro hn1
      have hn0 : ctx.natOps = true := hnatEq ▸ hn1
      rcases hstep with rfl | hrun
      · exact hnop hn0
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv (hnop hn0) hrun
    have hX0' : ∀ k, env1.find? k = none → (⟨added ++ X.consts⟩ : Env .anon).find? k = X₀.find? k := by
      intro k hk
      have hNotA : ∀ c ∈ added, c.name ≠ k := by
        intro c hc heq
        have h1 : env1.find? k = some c := by
          rw [hEnv1, ← heq]; exact env_find?_append_of_mem_left_nodup_f hndA hc
        rw [hk] at h1; exact nomatch h1
      rw [env_find?_append_eq_right_f hNotA]
      apply hX₀same k
      rw [hEnv1, env_find?_append_eq_right_f hNotA] at hk
      exact hk
    have hNoBack1 : ∀ k c, (⟨added ++ X.consts⟩ : Env .anon).find? k = some c →
        X.find? k = none → ∀ tbl, c = .projInfo tbl → X.find? tbl.structName = none := by
      intro k c hf1 hf0 tbl hEq
      rcases env_find?_append_cases_f hf1 with ⟨hcMem, _⟩ | hfOld
      · exact hNoBackA c hcMem tbl hEq
      · rw [hf0] at hfOld; exact nomatch hfOld
    rw [hXapp]
    exact ⟨ht1, hp1, hnatEq, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hnd1,
      hp1 ▸ hprim', hXX', hM', hnpf', hAux', hBas', hx', hX0',
      hExtLeaf, hNoBack1, hOwnDecl⟩
  have mkCohAdded : (∀ c ∈ added, (X.find? c.name).isSome = true) →
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps →
        (X.find? (projTableName cv.name)).isSome = true →
        (env1.find? (projTableName cv.name)).isSome = true) →
      (∀ c ∈ added, ∀ T cv caps, envLeaf.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) →
      CoherentAdded envLeaf X added := by
    intro hallP hptSync hnoBack
    refine ⟨fun c hc => ?_, fun c hc cv caps hEq => ?_, hnoBack⟩
    · have hX0Eq : X.find? c.name = X₀.find? c.name := hX₀same c.name (hfrLeaf c hc)
      have hS0 := hallP c hc
      cases hfX : X.find? c.name with
      | none => rw [hfX] at hS0; exact nomatch hS0
      | some cX =>
        rw [hfX] at hX0Eq
        exact ⟨cX, rfl, hBase.agree c.name cX c hX0Eq.symm (hFindR c hc)⟩
    · rw [← hEnv1]
      cases hfE : env1.find? (projTableName cv.name) with
      | none =>
        cases hfX : X.find? (projTableName cv.name) with
        | none => rfl
        | some _ =>
          have h1 := hptSync c hc cv caps hEq (by rw [hfX]; rfl)
          rw [hfE] at h1; exact nomatch h1
      | some cE =>
        have hfRE : r.env.find? (projTableName cv.name) = some cE :=
          env_find?_mono_of_finalAgree hLimLe hag1 hFinalAgree hfE
        cases hfX : X.find? (projTableName cv.name) with
        | none =>
          exfalso
          rw [hEnv1] at hfE
          rcases env_find?_append_cases_f hfE with ⟨hcEm, hcEn⟩ | hfL
          · have hP := hallP cE hcEm
            rw [hcEn, hfX] at hP; exact nomatch hP
          · obtain ⟨cX, hfX', _⟩ := hx.find hfL
            rw [hfX'] at hfX; exact nomatch hfX
        | some cX =>
          cases hfL : envLeaf.find? (projTableName cv.name) with
          | some cL =>
            have hEeqL : cE = cL := by
              have h1 := env_find?_mono_of_finalAgree hle1 hag hag1 hfL
              rw [hfE] at h1; exact Option.some.inj h1
            subst hEeqL
            obtain ⟨cX', hfX', hcc⟩ := hx.find hfL
            rw [hfX] at hfX'; obtain rfl := Option.some.inj hfX'
            rw [Option.map_some, Option.map_some]; exact congrArg some hcc
          | none =>
            have hfX0 : X₀.find? (projTableName cv.name) = some cX :=
              (hX₀same _ hfL).symm.trans hfX
            have hcc := hBase.agree _ cX cE hfX0 hfRE
            rw [Option.map_some, Option.map_some]; exact congrArg some hcc
  rcases checkDeclTrieFinal_added_characterization hag hchk with
    ⟨rfl⟩
    | ⟨bk, hEnvB, hDeclB⟩
    | ⟨cv, ci, hEnvS, hName, _, hNotAuxS, _, hNoInd, hNoProj, hDeclS⟩
    | ⟨block, nP, rfl, hNoPin, hEnvI, hFrBlk, hAddedI, hIndMem⟩
  · have haNil : added = [] := by simpa using congrArg Env.consts hEnv1.symm
    subst haNil
    exact closeIdemp ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      (fun _ h => nomatch h)
  · have haEq : added = (bk.declsA (md := .anon)).reverse :=
      List.append_cancel_right (congrArg Env.consts (hEnv1.symm.trans hEnvB))
    subst haEq
    rcases hBas.allOrNone bk with hIn | hOut
    · refine closeIdemp (basisKind_declsA_coherentAdded bk hx hIn (hBas.noProjTable bk)) (fun c hc => ?_)
      rw [hIn c (List.mem_reverse.mp hc)]; rfl
    · obtain ⟨hExtB, hCohB, hAuxB, hBasB⟩ := basis_fresh_preserves_invariants hx hAux hBas hOut
      rw [← hEnv1] at hCohB
      have hFrM : OwnedDeclFreshMove1 X d (bk.declsA (md := .anon)).reverse := by
        refine ⟨?_, ?_, ?_⟩
        · rcases hDeclB with rfl | ⟨rfl, cv0, rfl⟩ | ⟨blk, nP0, rfl, hpin0⟩
          · exact hOut
          · exact hOut
          · unfold DeclFresh; rw [hpin0]; exact hOut
        · intro blk nP0 hEq hnp
          subst hEq
          rcases hDeclB with h0 | ⟨_, _, h0⟩ | ⟨blk', nP', h0, hpin0⟩
          · exact nomatch h0
          · exact nomatch h0
          · cases h0; rw [hpin0] at hnp; exact nomatch hnp
        · intro c hc cv0 caps hEq
          have hNone := hBas.noProjTable bk c (List.mem_reverse.mp hc)
          rw [hEq] at hNone; exact hNone
      exact closeFresh ⟨hFrM, hExtB, hCohB, hAuxB, hBasB⟩ (fun c hc => hOut c (List.mem_reverse.mp hc))
        (fun c hc tbl hEq => absurd hEq (basisKind_declsA_ne_projInfo bk c (List.mem_reverse.mp hc) tbl))
  · have haEq : added = [ci] :=
      List.append_cancel_right (congrArg Env.consts (hEnv1.symm.trans hEnvS))
    subst haEq
    cases hfX : X.find? ci.name with
    | some cX =>
      refine closeIdemp (mkCohAdded (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rw [hfX]; rfl)
        (fun c hc cv' caps hEq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          exact absurd hEq (hNoInd cv' caps))
        (fun c hc T cv' caps _ hEq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName] at hEq
          rw [hEq] at hNotAuxS
          exact nomatch hNotAuxS))
        (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rw [hfX]; rfl)
    | none =>
      have hFrNB : env1 ≠ envLeaf →
          (∀ cv' v h, d = .defnDecl cv' v h → X.find? cv'.name = none) ∧
          (∀ cv' v, d = .thmDecl cv' v → X.find? cv'.name = none) ∧
          (∀ cv' v, d = .opaqueDecl cv' v → X.find? cv'.name = none) ∧
          (∀ cv', d = .axiomDecl cv' → X.find? cv'.name = none) ∧
          (∀ b n, d = .indDecl b n → basisPinHit b = none → ∀ x ∈ b, X.find? x.name = none) := by
        intro _
        rcases hDeclS with ⟨v, h, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
        · exact ⟨(fun _ _ _ h0 => by cases h0; rw [← hName]; exact hfX),
                 (fun _ _ h0 => nomatch h0), (fun _ _ h0 => nomatch h0),
                 (fun _ h0 => nomatch h0), (fun _ _ h0 _ => nomatch h0)⟩
        · exact ⟨(fun _ _ _ h0 => nomatch h0),
                 (fun _ _ h0 => by cases h0; rw [← hName]; exact hfX),
                 (fun _ _ h0 => nomatch h0),
                 (fun _ h0 => nomatch h0), (fun _ _ h0 _ => nomatch h0)⟩
        · exact ⟨(fun _ _ _ h0 => nomatch h0), (fun _ _ h0 => nomatch h0),
                 (fun _ _ h0 => by cases h0; rw [← hName]; exact hfX),
                 (fun _ h0 => nomatch h0), (fun _ _ h0 _ => nomatch h0)⟩
        · exact ⟨(fun _ _ _ h0 => nomatch h0), (fun _ _ h0 => nomatch h0),
                 (fun _ _ h0 => nomatch h0),
                 (fun _ h0 => by cases h0; rw [← hName]; exact hfX),
                 (fun _ _ h0 _ => nomatch h0)⟩
      rcases nonBasis_fresh_preserves_invariants hag hx hAux hBas hchk hFrNB with
        ⟨hEq, _⟩ | ⟨bk', hSl', _⟩ | ⟨hFrM, hExtX, hCohX, hAuxX, hBasX⟩
      · rw [hEnvS] at hEq
        have := congrArg (fun e : Env .anon => e.consts.length) hEq; simp at this
      · rw [hSl] at hSl'; cases bk' <;> simp [BasisKind.declsA] at hSl'
      · rw [hSl] at hFrM hExtX hCohX hAuxX hBasX
        exact closeFresh ⟨hFrM, hExtX, hCohX, hAuxX, hBasX⟩
          (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hfX)
          (fun c hc tbl hEq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            exact absurd hEq (hNoProj tbl))
  · rw [hSl] at hAddedI hIndMem
    obtain ⟨ds, effPre, hdsMem, hdMem⟩ := hDeclMem
    rcases hBase.blockAtomic ds effPre hdsMem block nP hdMem hNoPin with hAllNone | hAllSome
    · have hNoneX : ∀ c ∈ block, X.find? c.name = none := fun c hc => by
        rw [hX₀same c.name (hFrBlk c hc)]; exact hAllNone c hc
      have hFrNB : env1 ≠ envLeaf →
          (∀ cv' v h, Declaration.indDecl block nP = .defnDecl cv' v h → X.find? cv'.name = none) ∧
          (∀ cv' v, Declaration.indDecl block nP = .thmDecl cv' v → X.find? cv'.name = none) ∧
          (∀ cv' v, Declaration.indDecl block nP = .opaqueDecl cv' v → X.find? cv'.name = none) ∧
          (∀ cv', Declaration.indDecl block nP = .axiomDecl cv' → X.find? cv'.name = none) ∧
          (∀ b n, Declaration.indDecl block nP = .indDecl b n → basisPinHit b = none → ∀ x ∈ b, X.find? x.name = none) :=
        fun _ => ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
                  (fun _ h => nomatch h), (fun _ _ h _ x hx => by cases h; exact hNoneX x hx)⟩
      rcases nonBasis_fresh_preserves_invariants hag hx hAux hBas hchk hFrNB with
        ⟨hEq, hCoh⟩ | ⟨bk', _, hCoh⟩ | ⟨hFrM, hExtX, hCohX, hAuxX, hBasX⟩
      · rw [hSl] at hCoh
        have haNil : added = [] := by simpa using congrArg Env.consts (hEnv1.symm.trans hEq)
        subst haNil; exact closeIdemp hCoh (fun _ h => nomatch h)
      · rw [hSl] at hCoh
        exact closeIdemp hCoh (fun c hc => by obtain ⟨cX, hfX, _⟩ := hCoh.coherent c hc; rw [hfX]; rfl)
      · rw [hSl] at hFrM hExtX hCohX hAuxX hBasX
        have hallNoneA : ∀ c ∈ added, X.find? c.name = none := by
          intro c hc
          rcases hAddedI c hc with ⟨hmemB, _, _⟩ | ⟨T, hTmem, _, hPt, _, _⟩
          · obtain ⟨b, hb, hbn⟩ := List.mem_map.mp hmemB
            rw [← hbn]; exact hNoneX b hb
          · rw [hPt]
            obtain ⟨b, hb, hbn⟩ := List.mem_map.mp hTmem
            exact hAux.projTable T (by rw [← hbn]; exact hNoneX b hb)
        exact closeFresh ⟨hFrM, hExtX, hCohX, hAuxX, hBasX⟩ hallNoneA (fun c hc tbl hEq => by
          rcases hAddedI c hc with ⟨_, _, hna⟩ | ⟨T, hTmem, _, hPt, _, _⟩
          · have hnm : c.name = projTableName tbl.structName := by rw [hEq]; rfl
            exact absurd hnm (ne_projTableName_of_keyIsProjFnShapeFO_false hna tbl.structName)
          · have hnm : projTableName tbl.structName = projTableName T := by rw [← hPt, hEq]; rfl
            have hsn : tbl.structName = T := projTableName_inj hnm
            rw [hsn]
            obtain ⟨b, hb, hbn⟩ := List.mem_map.mp hTmem
            rw [← hbn]; exact hNoneX b hb)
    · have hallPA : ∀ c ∈ added, (X.find? c.name).isSome = true := by
        intro c hc
        rw [hX₀same c.name (hfrLeaf c hc)]
        rcases hAddedI c hc with ⟨hmemB, _, _⟩ | ⟨T, hTmem, _, hPt, _, _⟩
        · obtain ⟨b, hb, hbn⟩ := List.mem_map.mp hmemB
          rw [← hbn]; exact (hAllSome b hb).1
        · rw [hPt]
          obtain ⟨b, hb, hbn⟩ := List.mem_map.mp hTmem
          rw [← hbn]
          exact (hAllSome b hb).2.mp (by rw [hbn, ← hPt, hFindR c hc]; rfl)
      have hptSync : ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps →
          (X.find? (projTableName cv.name)).isSome = true →
          (env1.find? (projTableName cv.name)).isSome = true := by
        intro c hc cv caps hEq hXpt
        have hcvMem := hIndMem c hc cv caps hEq
        obtain ⟨b, hb, hbn⟩ := List.mem_map.mp hcvMem
        cases hfL : envLeaf.find? (projTableName cv.name) with
        | some pt =>
          rw [env_find?_mono_of_finalAgree hle1 hag hag1 hfL]; rfl
        | none =>
          rw [hX₀same _ hfL] at hXpt
          have hrPt : (r.env.find? (projTableName cv.name)).isSome = true := by
            rw [← hbn]; exact (hAllSome b hb).2.mpr (by rw [hbn]; exact hXpt)
          cases hfE : env1.find? (projTableName cv.name) with
          | some _ => rfl
          | none =>
            exfalso
            cases hfX0 : X₀.find? (projTableName cv.name) with
            | none => rw [hfX0] at hXpt; exact nomatch hXpt
            | some cXpt =>
              obtain ⟨tblX, rfl⟩ := hBase.auxOwned.onlyProj cv.name cXpt hfX0
              have hTblName : tblX.structName = cv.name := by
                have hnm := (env_find?_mem_and_name_f hfX0).2
                exact projTableName_inj hnm
              cases hfR : r.env.find? (projTableName cv.name) with
              | none => rw [hfR] at hrPt; exact nomatch hrPt
              | some cPt =>
                have hCohPt := hBase.agree (projTableName cv.name) (.projInfo tblX) cPt hfX0 hfR
                have hIsProj : ∃ tbl, cPt = .projInfo tbl ∧ tbl.structName = cv.name := by
                  cases cPt with
                  | projInfo tbl =>
                    unfold ConstCoherent ConstantInfo.canonCoherent at hCohPt
                    have hcg := ConstantInfo.projInfo.inj hCohPt
                    have hsn := (ProjTable.canonNonPropGuards_eq_fields hcg).1
                    exact ⟨tbl, rfl, hsn.trans hTblName⟩
                  | _ => unfold ConstCoherent ConstantInfo.canonCoherent at hCohPt; exact nomatch hCohPt
                obtain ⟨tbl, rfl, hsn⟩ := hIsProj
                rw [← hFinalAgree] at hfR
                rw [← hag1] at hfE
                unfold indexedFind? at hfR hfE
                cases htk : ctx.trie.find? (projTableName cv.name) with
                | none => rw [htk] at hfR; exact nomatch hfR
                | some p =>
                  rw [htk] at hfR hfE; dsimp only at hfR hfE
                  split at hfE
                  · exact nomatch hfE
                  · rename_i hnotle
                    split at hfR; swap; · exact nomatch hfR
                    have hp2 : p.2 = .projInfo tbl := Option.some.inj hfR
                    cases p with
                    | mk sl p2 =>
                      dsimp only at hp2 htk hnotle ⊢; subst hp2
                      have hlt : limit1 < sl := by omega
                      have hNone := (hnla1 (projTableName cv.name) sl (.projInfo tbl) htk hlt).1 tbl rfl
                      rw [hsn, hag1 cv.name] at hNone
                      have hIn1 : env1.find? cv.name = some c := by
                        rw [hEnv1, ← (by rw [hEq]; rfl : c.name = cv.name)]
                        exact env_find?_append_of_mem_left_nodup_f hndA hc
                      rw [hIn1] at hNone; exact nomatch hNone
      have hnoBack : ∀ c ∈ added, ∀ T cv caps, envLeaf.find? T = some (.indInfo cv caps) →
          c.name ≠ projTableName T := by
        intro c hc T cv caps hLT hEq
        rcases hAddedI c hc with ⟨_, _, hna⟩ | ⟨T', _, _, hPt, _, ⟨cT, hcTm, hcTn⟩⟩
        · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna T hEq
        · have hTeq : T' = T := projTableName_inj (hPt.symm.trans hEq)
          subst hTeq
          have hfr := hfrLeaf cT hcTm
          rw [hcTn, hLT] at hfr; exact nomatch hfr
      exact closeIdemp (mkCohAdded hallPA hptSync hnoBack) hallPA


/-- Loop-level declaration extension under `LeafBase` (`checkDeclsTrieFinalLoop`). -/
private theorem checkDeclsTrieFinalLoop_leafBase_ext {V : Type w} [SetTheory V]
    {r : LeafRunSpec} {X₀ : Env .anon} (hBase : LeafBase V r X₀)
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon} {limitEnd : Nat}
    (hFinalAgree : EnvAgree r.fin.trie limitEnd r.env) :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon}
      {limit limit' : Nat} {envLeaf env' X : Env .anon},
      ctx.trie = r.fin.trie →
      FinalTrieInv ctx.trie → ctx.trie.WF →
      EnvAgree ctx.trie limit envLeaf → NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx envLeaf → StoreInv envLeaf →
      RecCtorsResolved envLeaf → (ctx.natOps = true → NatOpGuardInv envLeaf) →
      (envLeaf.consts.map ConstantInfo.name).Nodup →
      PrimEnableValidND ctx.prim X →
      EnvModelTU V .verified X → NoProjFnNames X →
      AuxOwnedByInd X → BasisClosed X →
      EnvExtCoherent envLeaf X →
      X = installIdempSpec X₀ envLeaf.consts.reverse →
      (∀ k, envLeaf.find? k = none → X.find? k = X₀.find? k) →
      limit' ≤ limitEnd →
      (∀ d ∈ ds, ∃ ds0 eff0, InterleavedStep.owned ds0 eff0 ∈ r.steps ∧ d ∈ ds0) →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', env') →
      let X' := installIdempSpec X₀ env'.consts.reverse
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      ctx'.natOps = ctx.natOps ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      StoreInv env' ∧
      RecCtorsResolved env' ∧
      (ctx'.natOps = true → NatOpGuardInv env') ∧
      (env'.consts.map ConstantInfo.name).Nodup ∧
      PrimEnableValidND ctx'.prim X' ∧
      EnvExt X X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      AuxOwnedByInd X' ∧
      BasisClosed X' ∧
      EnvExtCoherent env' X' ∧
      (∀ k, env'.find? k = none → X'.find? k = X₀.find? k) ∧
      EnvExt envLeaf env' ∧
      (∀ k c, X'.find? k = some c → X.find? k = none →
        ∀ tbl, c = .projInfo tbl → X.find? tbl.structName = none) ∧
      (∀ ci ∈ env'.consts, ci ∈ envLeaf.consts ∨ ∃ d ∈ ds, OwnedStoredFromDecl env' d ci)
  | [], ctx, ctx', limit, limit', envLeaf, env', X, _, _, _, hag, _, hcaps, hS, hrc, hnop, hnd,
      hprimX, hM, hnpf, hAux, hBas, hx, hXeq, hX0s, _, _, h => by
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    rw [← hXeq]
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnop, hnd, hprimX,
      EnvExt.refl X, hM, hnpf, hAux, hBas, hx, hX0s, EnvExt.refl envLeaf,
      (fun _ _ h1 h0 => by rw [h0] at h1; exact nomatch h1), fun _ hci => Or.inl hci⟩
  | d :: rest, ctx, ctx', limit, limit', envLeaf, env', X, htrEq, hinv, hwfT, hag, hnlaEnd,
      hcaps, hS, hrc, hnop, hnd, hprimX, hM, hnpf, hAux, hBas, hx, hXeq, hX0s, hLimEnd, hMem, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, hle1, hnlaStep⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, hleRest, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnlaStep hnlaLim1
      have hLim1Le : limit1 ≤ limitEnd := Nat.le_trans hleRest hLimEnd
      obtain ⟨_, hp1, hnat1, _, hag1, hcaps1, hS1, hrc1, hnop1, hnd1, hprim1, hXX1,
        hM1, hnpf1, hAux1, hBas1, hx1, hX01, hExtLeaf1, hNoBack1, hOwn1⟩ :=
        checkDeclTrieFinal_leafBase_step hBase hinv hwfT hag hnlaLim0 hnlaLim1 hcaps hS hrc hnop
          hnd hprimX hM hnpf hAux hBas hx hXeq hX0s (htrEq ▸ hFinalAgree) hLim1Le
          (hMem d List.mem_cons_self) hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨ht2, hp2, hnat2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hnd2, hprim2, hX12,
        hM2, hnpf2, hAux2, hBas2, hx2, hX02, hExtLeaf2, hNoBack2, hOwn2⟩ :=
        checkDeclsTrieFinalLoop_leafBase_ext hBase hFinalAgree (ht1.trans htrEq) hinv1 hwfT1
          hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hnd1 hprim1 hM1 hnpf1 hAux1 hBas1 hx1 rfl hX01
          hLimEnd (fun d' hd' => hMem d' (List.mem_cons_of_mem d hd')) h
      refine ⟨ht2.trans ht1, hp2.trans hp1, hnat2.trans hnat1, Nat.le_trans hle1 hle2,
        ht1 ▸ hag2, hcaps2, hS2, hrc2, hnop2, hnd2, hprim2, hXX1.trans hX12,
        hM2, hnpf2, hAux2, hBas2, hx2, hX02, hExtLeaf1.trans hExtLeaf2, ?_, ?_⟩
      · intro k c hf2 hf0 tbl hEq
        cases hf1 : (installIdempSpec X₀ env1.consts.reverse).find? k with
        | some c1 =>
          have heq := hX12.find hf1
          rw [hf2] at heq; obtain rfl := Option.some.inj heq
          exact hNoBack1 k c hf1 hf0 tbl hEq
        | none =>
          have hNone1 := hNoBack2 k c hf2 hf1 tbl hEq
          cases hXsn : X.find? tbl.structName with
          | none => rfl
          | some csn =>
            have hIn1 := hXX1.find hXsn
            rw [hNone1] at hIn1; exact nomatch hIn1
      · intro ci hci
        rcases hOwn2 ci hci with hIn1 | ⟨d', hd', hSt'⟩
        · rcases hOwn1 ci hIn1 with hIn0 | hSt
          · exact Or.inl hIn0
          · exact Or.inr ⟨d, List.mem_cons_self, hSt.mono hExtLeaf2⟩
        · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hSt'⟩

private theorem installIdempSpec_consts_append (env : Env .anon) (cis : List (ConstantInfo .anon)) :
    ∃ added, installIdempSpec env cis = ⟨added ++ env.consts⟩ ∧ ∀ c ∈ added, c ∈ cis := by
  induction cis generalizing env with
  | nil => exact ⟨[], rfl, fun _ hc => nomatch hc⟩
  | cons c rest ih =>
    unfold installIdempSpec
    cases hf : env.find? c.name with
    | some _ =>
      obtain ⟨added, heq, hsub⟩ := ih env
      exact ⟨added, heq, fun x hx => List.mem_cons_of_mem c (hsub x hx)⟩
    | none =>
      obtain ⟨added, heq, hsub⟩ := ih ⟨c :: env.consts⟩
      refine ⟨added ++ [c], ?_, fun x hx => ?_⟩
      · simpa [List.append_assoc] using heq
      · rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_cons_of_mem c (hsub x h1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          subst h2; exact List.mem_cons_self

private theorem envExt_noNewBackProj {X₀ X₁ : Env .anon}
    (_hAux₀ : AuxOwnedByInd X₀) (hAux₁ : AuxOwnedByInd X₁)
    (hExt : EnvExt X₀ X₁)
    {T : Key .anon} {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (hT : X₀.find? T = some (.indInfo cv caps))
    (hNoNew : ∀ k c, X₁.find? k = some c → X₀.find? k = none →
      ∀ tbl, c = .projInfo tbl → X₀.find? tbl.structName = none) :
    X₁.find? (projTableName T) = X₀.find? (projTableName T) := by
  cases hf0 : X₀.find? (projTableName T) with
  | some c0 => exact hExt.find hf0
  | none =>
    cases hf1 : X₁.find? (projTableName T) with
    | none => rfl
    | some c1 =>
      exfalso
      obtain ⟨tbl, rfl⟩ := hAux₁.onlyProj T c1 hf1
      have hsn : tbl.structName = T := projTableName_inj (env_find?_mem_and_name_f hf1).2
      have hnone := hNoNew (projTableName T) (.projInfo tbl) hf1 hf0 tbl rfl
      rw [hsn, hT] at hnone; exact nomatch hnone

/-- Step-list extension under `LeafBase` across `execInterleavedFinalLoop` (covering both
`.assumed cis` and `.owned ds effPre` steps), simultaneously proving:
- typing & model extension (`EnvExt X X'`, `EnvModelTU V .verified X'`, `EnvExtCoherent env' X'`),
- full leaf provenance (every constant in `env'` came from an `.owned` `OwnedStoredFromDecl` or
  `.assumed` batch), AND
- strict owned-only new-constant provenance on `X'` (every constant newly added to `X'` came
  exclusively from an `.owned` step in `steps`, never from an `.assumed` step). -/
private theorem execInterleavedFinalLoop_leafBase_ext {V : Type w} [SetTheory V]
    {r : LeafRunSpec} {X₀ : Env .anon} (hBase : LeafBase V r X₀)
    {ev : Evidences .anon} {limitEnd : Nat}
    (hFinalAgree : EnvAgree r.fin.trie limitEnd r.env) :
    ∀ {steps : List InterleavedStep} {ctx ctx' : FinalEnv .anon}
      {limit limit' : Nat} {envLeaf env' X : Env .anon},
      ctx.trie = r.fin.trie →
      FinalTrieInv ctx.trie → ctx.trie.WF →
      EnvAgree ctx.trie limit envLeaf → NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx envLeaf → StoreInv envLeaf →
      RecCtorsResolved envLeaf → (ctx.natOps = true → NatOpGuardInv envLeaf) →
      (envLeaf.consts.map ConstantInfo.name).Nodup →
      PrimEnableValidND ctx.prim X →
      EnvExt X₀ X →
      (∀ k c, X.find? k = some c → X₀.find? k = none →
        ∀ tbl, c = .projInfo tbl → X₀.find? tbl.structName = none) →
      EnvModelTU V .verified X → NoProjFnNames X →
      AuxOwnedByInd X → BasisClosed X →
      EnvExtCoherent envLeaf X →
      X = installIdempSpec X₀ envLeaf.consts.reverse →
      (∀ k, envLeaf.find? k = none → X.find? k = X₀.find? k) →
      limit' ≤ limitEnd →
      (∀ s ∈ steps, s ∈ r.steps) →
      execInterleavedFinalLoop ev (ctx, limit, envLeaf) steps = some (ctx', limit', env') →
      let X' := installIdempSpec X₀ env'.consts.reverse
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      StoreInv env' ∧
      RecCtorsResolved env' ∧
      (env'.consts.map ConstantInfo.name).Nodup ∧
      EnvExt X X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      AuxOwnedByInd X' ∧
      BasisClosed X' ∧
      EnvExtCoherent env' X' ∧
      EnvExt envLeaf env' ∧
      (∀ ci ∈ env'.consts, ci ∈ envLeaf.consts ∨
        (∃ ds effPre, InterleavedStep.owned ds effPre ∈ steps ∧ ∃ d ∈ ds, OwnedStoredFromDecl env' d ci) ∨
        (∃ cis, InterleavedStep.assumed cis ∈ steps ∧ ci ∈ cis)) ∧
      (∀ k ci, X'.find? k = some ci → X.find? k = none →
        ∃ ds effPre, InterleavedStep.owned ds effPre ∈ steps ∧ ∃ d ∈ ds, OwnedStoredFromDecl env' d ci)
  | [], ctx, ctx', limit, limit', envLeaf, env', X, _, _, _, hag, _, hcaps, hS, hrc, _, hnd,
      _, _, _, hM, hnpf, hAux, hBas, hx, hXeq, _, _, _, h => by
    unfold execInterleavedFinalLoop at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [← hXeq]
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnd, EnvExt.refl X, hM, hnpf, hAux, hBas, hx,
      EnvExt.refl envLeaf, (fun _ hci => Or.inl hci),
      fun _ _ h1 h0 => by rw [h0] at h1; exact nomatch h1⟩
  | .assumed cis :: rest, ctx, ctx', limit, limit', envLeaf, env', X, htrEq, hinv, hwfT, hag,
      hnlaEnd, hcaps, hS, hrc, hnop, hnd, hprimX, hExt0, hNoNewP, hM, hnpf, hAux, hBas, hx, hXeq,
      hX0s, hLimEnd, hSub, h => by
    unfold execInterleavedFinalLoop at h; dsimp only at h
    cases hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis with
    | none => rw [hadv] at h; exact nomatch h
    | some s1 =>
      obtain ⟨ctx1, limit1, env1⟩ := s1
      rw [hadv] at h
      have hStepMem : InterleavedStep.assumed cis ∈ r.steps := hSub _ List.mem_cons_self
      obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, hEnv1Eq, _⟩ :=
        advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
      have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨hRes, hProjS, hTabS, hNatS⟩ :=
        hBase.assumedStep ctx ctx1 limit limit1 envLeaf env1 cis hStepMem hadv
      have hMemAsm : ∀ c ∈ cis, c ∈ r.assumedConsts := fun c hc => by
        unfold LeafRunSpec.assumedConsts
        exact List.mem_flatMap.mpr ⟨.assumed cis, hStepMem, hc⟩
      have hCohAsm : CoherentAssumed envLeaf X cis := by
        refine ⟨fun c hc => ?_, fun c hc cv caps hEq => ?_, fun c hc T cv caps hLT hNm => ?_⟩
        · obtain ⟨cX, hfX0, hcc⟩ := hBase.assumed c (hMemAsm c hc)
          exact ⟨cX, hExt0.find hfX0, hcc⟩
        · obtain ⟨cX, hfX0, hcc⟩ := hBase.assumed c (hMemAsm c hc)
          have hIndX0 : ∃ cvX capsX, X₀.find? cv.name = some (.indInfo cvX capsX) := by
            rw [hEq] at hfX0 hcc
            cases cX with
            | indInfo cvX capsX => exact ⟨cvX, capsX, hfX0⟩
            | _ => unfold ConstCoherent ConstantInfo.canonCoherent at hcc; exact nomatch hcc
          obtain ⟨cvX, capsX, hTX0⟩ := hIndX0
          have hPtEq := envExt_noNewBackProj hBase.auxOwned hAux hExt0 hTX0 hNoNewP
          rw [hPtEq, ← hEnv1Eq]
          exact hTabS c hc cv caps hEq
        · obtain ⟨cX, hfX0, hcc⟩ := hBase.assumed c (hMemAsm c hc)
          rw [hNm] at hfX0
          obtain ⟨tblX, rfl⟩ := hBase.auxOwned.onlyProj T cX hfX0
          have hIsProj : ∃ tbl, c = .projInfo tbl ∧ tbl.structName = T := by
            cases c with
            | projInfo tbl =>
              unfold ConstCoherent ConstantInfo.canonCoherent at hcc
              have hcg := ConstantInfo.projInfo.inj hcc
              have hsn := (ProjTable.canonNonPropGuards_eq_fields hcg).1
              have hsnX : tblX.structName = T := projTableName_inj (env_find?_mem_and_name_f hfX0).2
              exact ⟨tbl, rfl, hsn.trans hsnX⟩
            | _ => unfold ConstCoherent ConstantInfo.canonCoherent at hcc; exact nomatch hcc
          obtain ⟨tbl, rfl, hsn⟩ := hIsProj
          have hNone := (hProjS _ hc tbl rfl).1
          rw [hsn, hLT] at hNone; exact nomatch hNone
      obtain ⟨_, _, _, _, _, hx1⟩ :=
        advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv hx hCohAsm
      have hS1 : StoreInv env1 := by
        rw [hEnv1Eq]
        exact storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM.toT) hx hCohAsm
          (hEnv1Eq ▸ hrc1) (fun c hc => hEnv1Eq ▸ hRes c hc)
          (fun c hc tbl hEq => by
            have hp := hProjS c hc tbl hEq
            rw [← hEnv1Eq]; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩)
      have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := by
        intro hn1
        have hn0 := (advanceAssumedListFinal_natOps_of_true hadv hn1).1
        rw [hEnv1Eq]
        exact natOpGuardInv_installIdempSpec (hnop hn0)
          (fun c hc hnm hst => hEnv1Eq ▸ hNatS hn1 c hc hnm (hEnv1Eq ▸ hst))
      have hnd1 : (env1.consts.map ConstantInfo.name).Nodup :=
        hEnv1Eq ▸ installIdempSpec_preserves_nodup hnd
      obtain ⟨addedA, hEnv1App, hSubCis⟩ := installIdempSpec_consts_append envLeaf cis
      have hEnv1A : env1 = ⟨addedA ++ envLeaf.consts⟩ := hEnv1Eq.trans hEnv1App
      have hExtLeaf1 : EnvExt envLeaf env1 := by
        refine ⟨fun hf => env_find?_mono_of_finalAgree hle1 hag hag1 hf, fun hT => ?_⟩
        rw [hEnv1A]
        exact env_find?_append_eq_right_f (fun c hc => hCohAsm.noBackTable c (hSubCis c hc) _ _ _ hT)
      have hXsame : installIdempSpec X₀ env1.consts.reverse = X := by
        rw [hEnv1A, List.reverse_append, installIdempSpec_append, ← hXeq]
        refine installIdempSpec_eq_self_of_all_present (fun c hc => ?_)
        obtain ⟨cX, hfX0, _⟩ := hBase.assumed c (hMemAsm c (hSubCis c (List.mem_reverse.mp hc)))
        rw [hExt0.find hfX0]; rfl
      have hX01 : ∀ k, env1.find? k = none → X.find? k = X₀.find? k := by
        intro k hk
        apply hX0s k
        cases hf : envLeaf.find? k with
        | none => rfl
        | some ci =>
          have h1 := env_find?_mono_of_finalAgree hle1 hag hag1 hf
          rw [hk] at h1; exact nomatch h1
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnd2, hX12, hM2, hnpf2, hAux2, hBas2, hx2,
        hExtLeaf2, hProv2, hNewX2⟩ :=
        execInterleavedFinalLoop_leafBase_ext hBase hFinalAgree (ht1.trans htrEq) hinv1 hwfT1
          hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hnd1 (hp1 ▸ hprimX) hExt0 hNoNewP hM hnpf hAux
          hBas hx1 hXsame.symm hX01 hLimEnd (fun s hs => hSub s (List.mem_cons_of_mem _ hs)) h
      refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
        hS2, hrc2, hnd2, hX12, hM2, hnpf2, hAux2, hBas2, hx2, hExtLeaf1.trans hExtLeaf2, ?_, ?_⟩
      · intro ci hci
        rcases hProv2 ci hci with hIn1 | ⟨ds', eff', hs', hOwn'⟩ | ⟨cis', hs', hc'⟩
        · rw [hEnv1A] at hIn1
          rcases List.mem_append.mp hIn1 with hAdd | hOld
          · exact Or.inr (Or.inr ⟨cis, List.mem_cons_self, hSubCis ci hAdd⟩)
          · exact Or.inl hOld
        · exact Or.inr (Or.inl ⟨ds', eff', List.mem_cons_of_mem _ hs', hOwn'⟩)
        · exact Or.inr (Or.inr ⟨cis', List.mem_cons_of_mem _ hs', hc'⟩)
      · intro k ci hf' hf0
        obtain ⟨ds', eff', hs', hOwn'⟩ := hNewX2 k ci hf' hf0
        exact ⟨ds', eff', List.mem_cons_of_mem _ hs', hOwn'⟩
  | .owned ds effPre :: rest, ctx, ctx', limit, limit', envLeaf, env', X, htrEq, hinv, hwfT, hag,
      hnlaEnd, hcaps, hS, hrc, hnop, hnd, hprimX, hExt0, hNoNewP, hM, hnpf, hAux, hBas, hx, hXeq,
      hX0s, hLimEnd, hSub, h => by
    unfold execInterleavedFinalLoop at h; dsimp only at h
    cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds with
    | error _ => rw [hchk] at h; exact nomatch h
    | ok s1 =>
      obtain ⟨ctx1, limit1, env1⟩ := s1
      rw [hchk] at h
      obtain ⟨ht1, hle1, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, hleRest, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hLim1Le : limit1 ≤ limitEnd := Nat.le_trans hleRest hLimEnd
      obtain ⟨_, hp1, _, _, hag1, hcaps1, hS1, hrc1, hnop1, hnd1, hprim1, hXX1,
        hM1, hnpf1, hAux1, hBas1, hx1, hX01, hExtLeaf1, hNoBack1, hOwn1⟩ :=
        checkDeclsTrieFinalLoop_leafBase_ext hBase hFinalAgree htrEq hinv hwfT hag hnlaLim1
          hcaps hS hrc hnop hnd hprimX hM hnpf hAux hBas hx hXeq hX0s hLim1Le
          (fun d hd => ⟨ds, effPre, hSub _ List.mem_cons_self, hd⟩) hchk
      have hNoNewP1 : ∀ k c, (installIdempSpec X₀ env1.consts.reverse).find? k = some c →
          X₀.find? k = none → ∀ tbl, c = .projInfo tbl → X₀.find? tbl.structName = none := by
        intro k c hf1 hf0 tbl hEq
        cases hfOld : X.find? k with
        | some cOld =>
          have heq := hXX1.find hfOld
          rw [hf1] at heq; obtain rfl := Option.some.inj heq
          exact hNoNewP k c hfOld hf0 tbl hEq
        | none =>
          have hNoneX := hNoBack1 k c hf1 hfOld tbl hEq
          cases hfT0 : X₀.find? tbl.structName with
          | none => rfl
          | some cT0 =>
            have hTInX := hExt0.find hfT0
            rw [hNoneX] at hTInX; exact nomatch hTInX
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnd2, hX12, hM2, hnpf2, hAux2, hBas2, hx2,
        hExtLeaf2, hProv2, hNewX2⟩ :=
        execInterleavedFinalLoop_leafBase_ext hBase hFinalAgree (ht1.trans htrEq) hinv1 hwfT1
          hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hnd1 hprim1 (hExt0.trans hXX1) hNoNewP1
          hM1 hnpf1 hAux1 hBas1 hx1 rfl hX01 hLimEnd
          (fun s hs => hSub s (List.mem_cons_of_mem _ hs)) h
      refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
        hS2, hrc2, hnd2, hXX1.trans hX12, hM2, hnpf2, hAux2, hBas2, hx2,
        hExtLeaf1.trans hExtLeaf2, ?_, ?_⟩
      · intro ci hci
        rcases hProv2 ci hci with hIn1 | ⟨ds', eff', hs', hOwn'⟩ | ⟨cis', hs', hc'⟩
        · rcases hOwn1 ci hIn1 with hIn0 | ⟨d, hd, hSt⟩
          · exact Or.inl hIn0
          · exact Or.inr (Or.inl ⟨ds, effPre, List.mem_cons_self, d, hd, hSt.mono hExtLeaf2⟩)
        · exact Or.inr (Or.inl ⟨ds', eff', List.mem_cons_of_mem _ hs', hOwn'⟩)
        · exact Or.inr (Or.inr ⟨cis', List.mem_cons_of_mem _ hs', hc'⟩)
      · intro k ci hf' hf0
        cases hf1 : (installIdempSpec X₀ env1.consts.reverse).find? k with
        | none =>
          obtain ⟨ds', eff', hs', hOwn'⟩ := hNewX2 k ci hf' hf1
          exact ⟨ds', eff', List.mem_cons_of_mem _ hs', hOwn'⟩
        | some ci1 =>
          have heq := hX12.find hf1
          rw [hf'] at heq; obtain rfl := Option.some.inj heq
          have hEnvLeafNone : envLeaf.find? k = none := by
            cases hfL : envLeaf.find? k with
            | none => rfl
            | some cL =>
              obtain ⟨cX, hcX, _⟩ := hx.find hfL
              rw [hf0] at hcX; exact nomatch hcX
          have hEnv1Some : env1.find? k ≠ none := by
            intro hNone1
            have h1 := hX01 k hNone1
            have h0 := hX0s k hEnvLeafNone
            rw [hf1] at h1; rw [hf0] at h0; rw [← h0] at h1; exact nomatch h1
          have hInX0None : X₀.find? k = none := by
            have h0 := hX0s k hEnvLeafNone; rw [hf0] at h0; exact h0.symm
          obtain ⟨added1, hX1App, hSub1⟩ := installIdempSpec_consts_append X₀ env1.consts.reverse
          rw [hX1App] at hf1
          rcases env_find?_append_cases_f hf1 with ⟨hcMem, hcNm⟩ | hfX0
          · have hInEnv1 : ci ∈ env1.consts := List.mem_reverse.mp (hSub1 ci hcMem)
            have hNotLeaf : ci ∉ envLeaf.consts := by
              intro hMemL
              have hSomeL : (envLeaf.find? ci.name).isSome = true := env_find?_isSome_of_mem hMemL
              rw [hcNm, hEnvLeafNone] at hSomeL; exact nomatch hSomeL
            rcases hOwn1 ci hInEnv1 with hInL | ⟨d, hd, hSt⟩
            · exact absurd hInL hNotLeaf
            · exact ⟨ds, effPre, List.mem_cons_self, d, hd, hSt.mono hExtLeaf2⟩
          · rw [hInX0None] at hfX0; exact nomatch hfX0


private theorem primEnableValidND_of_any_false {p : PrimEnable} {env : Env .anon}
    (h : p.any = false) : PrimEnableValidND p env := by
  unfold PrimEnable.any at h
  simp only [Bool.or_eq_false_iff] at h
  refine ⟨fun hi => ?_, fun hb => ?_, fun hs => ?_⟩
  · rw [h.1.1.1] at hi; exact nomatch hi
  · rw [h.1.1.2] at hb; exact nomatch hb
  · rw [h.1.2] at hs; exact nomatch hs

private theorem installBasisListFinal_agree_f {trie : FinalTrie .anon} (hinv : FinalTrieInv trie) :
    ∀ (bs : List (ConstantInfo .anon)) {l l' : Nat} {e e' : Env .anon},
      EnvAgree trie l e →
      installBasisListFinal trie (l, e) bs = .ok (l', e') →
      l ≤ l' ∧ EnvAgree trie l' e'
  | [], l, l', e, e', hag, h => by
    unfold installBasisListFinal at h
    cases SilentM.ok.inj h
    exact ⟨Nat.le_refl _, hag⟩
  | b :: rest, l, l', e, e', hag, h => by
    unfold installBasisListFinal at h
    cases h1 : installBasisDeclFinal trie (l, e) b with
    | error _ => rw [h1] at h; exact nomatch h
    | ok st1 =>
      rw [h1] at h
      unfold installBasisDeclFinal at h1; dsimp only at h1
      split at h1
      · cases hs : slotAdvance? trie l b with
        | none => rw [hs] at h1; exact nomatch h1
        | some l1 =>
          rw [hs] at h1
          obtain rfl := SilentM.ok.inj h1
          obtain ⟨hl1, hag1⟩ := hag.step_slot hinv hs
          obtain ⟨hle, hag2⟩ := installBasisListFinal_agree_f hinv rest hag1 h
          exact ⟨Nat.le_trans (by omega) hle, hag2⟩
      · exact nomatch h1

private theorem checkBasisDeclFinal_trie_prim_agree_f {ctx ctx1 : FinalEnv .anon}
    {limit limit1 : Nat} {env env1 : Env .anon} {bk : BasisKind}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (h : checkBasisDeclFinal (ctx, limit, env) bk = .ok (ctx1, limit1, env1)) :
    ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  cases hq : basisKindIsQuotFO bk with
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
    | error _ => rw [hi] at h; exact nomatch h
    | ok pr =>
      obtain ⟨l1, e1⟩ := pr
      rw [hi] at h
      have hinj := SilentM.ok.inj h
      have hc1 : refreshFinalEnvCaps ctx l1 = ctx1 := congrArg Prod.fst hinj
      have hl1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
      have he1 : e1 = env1 := congrArg (fun p => p.2.2) hinj
      subst hc1; subst hl1; subst he1
      obtain ⟨hle1, hag1⟩ := installBasisListFinal_agree_f hinv bk.declsA hag hi
      exact ⟨refreshFinalEnvCaps_trie ctx l1, refreshFinalEnvCaps_prim ctx l1, hle1, hag1⟩
  | true =>
    simp only [hq, ↓reduceIte] at h
    cases heq : optIsEqAFO (indexedFind? ctx.trie limit eqName) with
    | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [heq, ↓reduceIte] at h
      cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
      | error _ => rw [hi] at h; exact nomatch h
      | ok pr =>
        obtain ⟨l1, e1⟩ := pr
        rw [hi] at h
        have hinj := SilentM.ok.inj h
        have hc1 : refreshFinalEnvCaps ctx l1 = ctx1 := congrArg Prod.fst hinj
        have hl1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
        have he1 : e1 = env1 := congrArg (fun p => p.2.2) hinj
        subst hc1; subst hl1; subst he1
        obtain ⟨hle1, hag1⟩ := installBasisListFinal_agree_f hinv bk.declsA hag hi
        exact ⟨refreshFinalEnvCaps_trie ctx l1, refreshFinalEnvCaps_prim ctx l1, hle1, hag1⟩

private theorem checkDeclTrieFinal_trie_prim_agree_f {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx1, limit1, env1)) :
    ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
  unfold checkDeclTrieFinal at hchk
  cases hanc : declAnchorOkFO d with
  | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
  | true =>
    simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases d with
    | defnDecl cv value hint =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        cases hdv : checkDefnValFinal fuel pre ctx limit env cvA value hint with
        | error _ => rw [hdv] at hchk; exact nomatch hchk
        | ok res =>
          obtain ⟨c0, l0, e0, v0⟩ := res
          rw [hdv] at hchk; dsimp only at hchk
          have hOutEq : (c0, l0, e0) = (ctx1, limit1, env1) := by
            split at hchk; · exact nomatch hchk
            split at hchk
            · cases hce : checkDivModEvidenceFinal fuel pre ev ctx limit l0 cvA.name v0 with
              | error _ => rw [hce] at hchk; exact nomatch hchk
              | ok _ => rw [hce] at hchk; exact SilentM.ok.inj hchk
            · exact SilentM.ok.inj hchk
          have hcE : c0 = ctx1 := congrArg Prod.fst hOutEq
          have hlE : l0 = limit1 := congrArg (fun p => p.2.1) hOutEq
          have heE : e0 = env1 := congrArg (fun p => p.2.2) hOutEq
          subst hcE; subst hlE; subst heE
          unfold checkDefnValFinal at hdv
          split at hdv; · exact nomatch hdv
          split at hdv; · exact nomatch hdv
          split at hdv; · exact nomatch hdv
          cases han : annotateFinal fuel ctx pre 0 value with
          | error _ => rw [han] at hdv; exact nomatch hdv
          | ok val' =>
            rw [han] at hdv; dsimp only at hdv
            split at hdv; · exact nomatch hdv
            cases hinf : inferFinal fuel ctx 0 val' with
            | error _ => rw [hinf] at hdv; exact nomatch hdv
            | ok vty =>
              rw [hinf] at hdv; dsimp only at hdv
              cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
              | error _ => rw [hdeq] at hdv; exact nomatch hdv
              | ok okB =>
                rw [hdeq] at hdv; dsimp only at hdv
                cases okB with
                | false => exact nomatch hdv
                | true =>
                  dsimp only at hdv
                  cases hsl : slotAdvance? ctx.trie limit (.defnInfo cvA val' hint) with
                  | none => rw [hsl] at hdv; exact nomatch hdv
                  | some l' =>
                    rw [hsl] at hdv
                    have hinj := SilentM.ok.inj hdv
                    have hc1 : refreshFinalEnvCaps ctx l' = c0 := congrArg Prod.fst hinj
                    have hl1 : l' = l0 := congrArg (fun p => p.2.1) hinj
                    have he1 : (⟨.defnInfo cvA val' hint :: env.consts⟩ : Env .anon) = e0 :=
                      congrArg (fun p => p.2.2.1) hinj
                    subst hc1; subst hl1; subst he1
                    obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                    exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
    | thmDecl cv value =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        unfold checkThmValFinal at hchk
        cases hinfT : inferFinal fuel ctx 0 cvA.type with
        | error _ => rw [hinfT] at hchk; exact nomatch hchk
        | ok sty =>
          rw [hinfT] at hchk; dsimp only at hchk
          cases hens : ensureSortFinal fuel ctx 0 sty with
          | error _ => rw [hens] at hchk; exact nomatch hchk
          | ok u =>
            rw [hens] at hchk; dsimp only at hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            cases han : annotateFinal fuel ctx pre 0 value with
            | error _ => rw [han] at hchk; exact nomatch hchk
            | ok val' =>
              rw [han] at hchk; dsimp only at hchk
              split at hchk; · exact nomatch hchk
              cases hinfV : inferFinal fuel ctx 0 val' with
              | error _ => rw [hinfV] at hchk; exact nomatch hchk
              | ok vty =>
                rw [hinfV] at hchk; dsimp only at hchk
                cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
                | error _ => rw [hdeq] at hchk; exact nomatch hchk
                | ok okB =>
                  rw [hdeq] at hchk; dsimp only at hchk
                  cases okB with
                  | false => exact nomatch hchk
                  | true =>
                    dsimp only at hchk
                    cases hsl : slotAdvance? ctx.trie limit (.thmInfo cvA val') with
                    | none => rw [hsl] at hchk; exact nomatch hchk
                    | some l' =>
                      rw [hsl] at hchk
                      have hinj := SilentM.ok.inj hchk
                      have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                      have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                      have he1 : (⟨.thmInfo cvA val' :: env.consts⟩ : Env .anon) = env1 :=
                        congrArg (fun p => p.2.2) hinj
                      subst hc1; subst hl1; subst he1
                      obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                      exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
    | opaqueDecl cv value =>
      dsimp only at hchk
      split at hchk
      · split at hchk; swap; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok _ =>
          rw [hcv] at hchk
          have hinj := SilentM.ok.inj hchk
          have hc1 : ctx = ctx1 := congrArg Prod.fst hinj
          have hl1 : limit = limit1 := congrArg (fun p => p.2.1) hinj
          have he1 : env = env1 := congrArg (fun p => p.2.2) hinj
          subst hc1; subst hl1; subst he1
          exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
      · split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok cvA =>
          rw [hcv] at hchk; dsimp only at hchk
          unfold checkOpaqueValFinal at hchk
          split at hchk; · exact nomatch hchk
          split at hchk; · exact nomatch hchk
          split at hchk; · exact nomatch hchk
          cases han : annotateFinal fuel ctx pre 0 value with
          | error _ => rw [han] at hchk; exact nomatch hchk
          | ok val' =>
            rw [han] at hchk; dsimp only at hchk
            split at hchk; · exact nomatch hchk
            cases hinfV : inferFinal fuel ctx 0 val' with
            | error _ => rw [hinfV] at hchk; exact nomatch hchk
            | ok vty =>
              rw [hinfV] at hchk; dsimp only at hchk
              cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
              | error _ => rw [hdeq] at hchk; exact nomatch hchk
              | ok okB =>
                rw [hdeq] at hchk; dsimp only at hchk
                cases okB with
                | false => exact nomatch hchk
                | true =>
                  dsimp only at hchk
                  cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
                  | none => rw [hsl] at hchk; exact nomatch hchk
                  | some l' =>
                    rw [hsl] at hchk
                    have hinj := SilentM.ok.inj hchk
                    have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                    have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                    have he1 : (⟨.axiomInfo cvA :: env.consts⟩ : Env .anon) = env1 :=
                      congrArg (fun p => p.2.2) hinj
                    subst hc1; subst hl1; subst he1
                    obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                    exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
    | axiomDecl cv =>
      dsimp only at hchk
      have hSame : SilentM.ok (ctx, limit, env) = (SilentM.ok (ctx1, limit1, env1) : SilentM .anon _) →
          ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
        intro hEq
        have hinj := SilentM.ok.inj hEq
        have hc1 : ctx = ctx1 := congrArg Prod.fst hinj
        have hl1 : limit = limit1 := congrArg (fun p => p.2.1) hinj
        have he1 : env = env1 := congrArg (fun p => p.2.2) hinj
        subst hc1; subst hl1; subst he1
        exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
      split at hchk
      · split at hchk
        · exact hSame hchk
        · exact nomatch hchk
      · split at hchk
        · split at hchk
          · split at hchk; · exact nomatch hchk
            split at hchk
            · cases hcv : checkConstantValFinal fuel pre ctx limit cv with
              | error _ => rw [hcv] at hchk; exact nomatch hchk
              | ok _ => rw [hcv] at hchk; exact hSame hchk
            · split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              exact hSame hchk
          · exact nomatch hchk
        · split at hchk; · exact nomatch hchk
          cases hcv : checkConstantValFinal fuel pre ctx limit cv with
          | error _ => rw [hcv] at hchk; exact nomatch hchk
          | ok cvA =>
            rw [hcv] at hchk; dsimp only at hchk
            split at hchk
            · cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
              | none => rw [hsl] at hchk; exact nomatch hchk
              | some l' =>
                rw [hsl] at hchk
                have hinj := SilentM.ok.inj hchk
                have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                have he1 : (⟨.axiomInfo cvA :: env.consts⟩ : Env .anon) = env1 :=
                  congrArg (fun p => p.2.2) hinj
                subst hc1; subst hl1; subst he1
                obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
            · split at hchk; · exact nomatch hchk
              split at hchk
              · exact hSame hchk
              · exact nomatch hchk
    | basisDecl bk => exact checkBasisDeclFinal_trie_prim_agree_f hinv hag hchk
    | quotDecl k cv =>
      dsimp only at hchk
      split at hchk
      · cases k with
        | type => exact checkBasisDeclFinal_trie_prim_agree_f hinv hag hchk
        | ctor | lift | ind | sound =>
          have hinj := SilentM.ok.inj hchk
          have hc1 : ctx = ctx1 := congrArg Prod.fst hinj
          have hl1 : limit = limit1 := congrArg (fun p => p.2.1) hinj
          have he1 : env = env1 := congrArg (fun p => p.2.2) hinj
          subst hc1; subst hl1; subst he1
          exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
      · exact nomatch hchk
    | indDecl block nP =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hpin : basisPinHitFO block with
      | some bk =>
        rw [hpin] at hchk
        exact checkBasisDeclFinal_trie_prim_agree_f hinv hag hchk
      | none =>
        rw [hpin] at hchk; dsimp only at hchk
        cases hpar : indParamsOkFO nP block with
        | false => simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
        | true =>
          simp only [hpar, ↓reduceIte] at hchk
          cases hbp : blockParts?FO nP block with
          | none => rw [hbp] at hchk; exact nomatch hchk
          | some p₀ =>
            rw [hbp] at hchk; dsimp only at hchk
            cases hcb : checkBlockFast env block p₀ ctx.natOps with
            | error _ => rw [hcb] at hchk; exact nomatch hchk
            | ok envP =>
              rw [hcb] at hchk; dsimp only at hchk
              split at hchk; swap; · exact nomatch hchk
              rename_i hdrop
              split at hchk; · exact nomatch hchk
              cases hsl : slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - env.consts.length)) with
              | none => rw [hsl] at hchk; exact nomatch hchk
              | some l' =>
                rw [hsl] at hchk; dsimp only at hchk
                split at hchk; swap; · exact nomatch hchk
                have hinj := SilentM.ok.inj hchk
                have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                have he1 : envP = env1 := congrArg (fun p => p.2.2) hinj
                subst hc1; subst hl1; subst he1
                have hDropEq : envP.consts.drop (envP.consts.length - env.consts.length) = env.consts := by
                  have hEq := constantInfoListEqFO_eq (envP.consts.drop (envP.consts.length - env.consts.length)) env.consts
                  rw [hdrop] at hEq; exact beq_iff_eq.mp hEq.symm
                have hApp : envP = ⟨envP.consts.take (envP.consts.length - env.consts.length) ++ env.consts⟩ := by
                  cases envP with
                  | mk cs =>
                    dsimp only at hDropEq ⊢
                    exact congrArg Env.mk (by conv_lhs => rw [← List.take_append_drop (cs.length - env.consts.length) cs, hDropEq])
                have hag1 : EnvAgree ctx.trie l' envP := by
                  have hA := hag.step_slots_rev hinv hsl
                  rwa [← hApp] at hA
                exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l',
                  slotAdvanceList?_le hsl, hag1⟩

private theorem checkDeclsTrieFinalLoop_trie_prim_agree_f {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv ctx.trie → EnvAgree ctx.trie limit env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ ctx'.prim = ctx.prim ∧ limit ≤ limit' ∧ EnvAgree ctx.trie limit' env'
  | [], _, _, _, _, _, _, _, hag, h => by
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
  | d :: rest, ctx, ctx', limit, limit', env, env', hinv, hag, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok s1 =>
      obtain ⟨ctx1, limit1, env1⟩ := s1
      simp only [hd] at h
      obtain ⟨ht1, hp1, hle1, hag1⟩ := checkDeclTrieFinal_trie_prim_agree_f hinv hag hd
      obtain ⟨ht2, hp2, hle2, hag2⟩ :=
        checkDeclsTrieFinalLoop_trie_prim_agree_f (ht1 ▸ hinv) (ht1.symm ▸ hag1) h
      exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2⟩

private theorem advanceAssumedIdempLoop_agree_f {trie : FinalTrie .anon} (hinv : FinalTrieInv trie) :
    ∀ (xs : List (ConstantInfo .anon)) {l0 l l' : Nat} {e e' : Env .anon},
      EnvAgree trie l e →
      advanceAssumedIdempLoop trie l0 l e xs = some (l', e') →
      l ≤ l' ∧ EnvAgree trie l' e'
  | [], _, l, l', e, e', hag, h => by
    unfold advanceAssumedIdempLoop at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨Nat.le_refl _, hag⟩
  | ci :: rest, l0, l, l', e, e', hag, h => by
    unfold advanceAssumedIdempLoop at h
    cases hf : indexedFind? trie l ci.name with
    | some _ =>
      rw [hf] at h; dsimp only at h
      exact advanceAssumedIdempLoop_agree_f hinv rest hag h
    | none =>
      rw [hf] at h; dsimp only at h
      split at h; swap; · exact nomatch h
      cases hs : slotAdvance? trie l ci with
      | none => rw [hs] at h; exact nomatch h
      | some l1 =>
        rw [hs] at h; dsimp only at h
        obtain ⟨hl1, hag1⟩ := hag.step_slot hinv hs
        obtain ⟨hle2, hag2⟩ := advanceAssumedIdempLoop_agree_f hinv rest hag1 h
        exact ⟨Nat.le_trans (by omega) hle2, hag2⟩

private theorem advanceAssumedListFinal_trie_prim_agree_f {ctx ctx1 : FinalEnv .anon}
    {limit limit1 : Nat} {env env1 : Env .anon} {cis : List (ConstantInfo .anon)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx1, limit1, env1)) :
    ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
  have hp1 := advanceAssumedListFinal_prim hadv
  unfold advanceAssumedListFinal at hadv; dsimp only at hadv
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => rw [hl] at hadv; exact nomatch hadv
  | some p =>
    obtain ⟨l1, e1⟩ := p
    rw [hl] at hadv; dsimp only at hadv
    split at hadv; swap; · exact nomatch hadv
    have hinj := Option.some.inj hadv
    have hlE : l1 = limit1 := congrArg (fun q => q.2.1) hinj
    have heE : e1 = env1 := congrArg (fun q => q.2.2) hinj
    have hcE := congrArg Prod.fst hinj
    dsimp only at hcE
    subst hlE; subst heE
    obtain ⟨hle, hag1⟩ := advanceAssumedIdempLoop_agree_f hinv cis hag hl
    have ht1 : ctx1.trie = ctx.trie := by
      rw [← hcE]
      have hDis : ∀ c : FinalEnv .anon, (disableNatOpsFinalEnv c).trie = c.trie := fun c => by
        unfold disableNatOpsFinalEnv
        cases c.caps with
        | basic _ _ b => cases b <;> rfl
        | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl
      split
      · rw [hDis]; exact refreshFinalEnvCaps_trie ctx l1
      · exact refreshFinalEnvCaps_trie ctx l1
    exact ⟨ht1, hp1, hle, hag1⟩

private theorem execInterleavedFinalLoop_trie_prim_agree_f {ev : Evidences .anon} :
    ∀ {steps : List InterleavedStep} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv ctx.trie → EnvAgree ctx.trie limit env →
      execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ ctx'.prim = ctx.prim ∧ limit ≤ limit' ∧ EnvAgree ctx.trie limit' env'
  | [], _, _, _, _, _, _, _, hag, h => by
    unfold execInterleavedFinalLoop at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
  | .assumed cis :: rest, ctx, ctx', limit, limit', env, env', hinv, hag, h => by
    unfold execInterleavedFinalLoop at h; dsimp only at h
    cases hadv : advanceAssumedListFinal (ctx, limit, env) cis with
    | none => rw [hadv] at h; exact nomatch h
    | some s1 =>
      obtain ⟨ctx1, limit1, env1⟩ := s1
      rw [hadv] at h
      obtain ⟨ht1, hp1, hle1, hag1⟩ := advanceAssumedListFinal_trie_prim_agree_f hinv hag hadv
      obtain ⟨ht2, hp2, hle2, hag2⟩ :=
        execInterleavedFinalLoop_trie_prim_agree_f (ht1 ▸ hinv) (ht1.symm ▸ hag1) h
      exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2⟩
  | .owned ds effPre :: rest, ctx, ctx', limit, limit', env, env', hinv, hag, h => by
    unfold execInterleavedFinalLoop at h; dsimp only at h
    cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, env) ds with
    | error _ => rw [hchk] at h; exact nomatch h
    | ok s1 =>
      obtain ⟨ctx1, limit1, env1⟩ := s1
      rw [hchk] at h
      obtain ⟨ht1, hp1, hle1, hag1⟩ := checkDeclsTrieFinalLoop_trie_prim_agree_f hinv hag hchk
      obtain ⟨ht2, hp2, hle2, hag2⟩ :=
        execInterleavedFinalLoop_trie_prim_agree_f (ht1 ▸ hinv) (ht1.symm ▸ hag1) h
      exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2⟩

private theorem finalFind?_eq_of_mkFinalTrie_agree {planned : List (ConstantInfo .anon)}
    {env : Env .anon} (hag : EnvAgree (mkFinalTrie planned) planned.length env) (k : Key .anon) :
    finalFind? (mkFinalTrie planned) k = env.find? k := by
  rw [← hag k]
  unfold finalFind? indexedFind?
  cases hf : (mkFinalTrie planned).find? k with
  | none => rfl
  | some p =>
    dsimp only
    have hbd := mkFinalTrie_bound planned hf
    simp [hbd]

/-- Unified single-leaf base extension + provenance + strict owned-only new-constant fidelity
over `leafRunOfPrepared` (covering both `.selfContained` and `.compositional` prepared claims). -/
theorem leafRun_typing_ext (V : Type w) [SetTheory V]
    {kind : ClaimKind} {validator : Nat} {prep : PreparedKernelClaim} {r : LeafRunSpec}
    (hRecsIn : LoadedEnvRecsInConsts r.st)
    (hBuilt : match prep with
      | .selfContained rt st _ ds ev preOk => buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)
      | .compositional .. => True)
    (hRun : leafRunOfPrepared kind validator prep = some r) :
    FinalTrieInv r.fin.trie ∧
    r.fin.trie.WF ∧
    (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
    (∀ X₀, LeafBase V r X₀ →
      let X := installIdempSpec X₀ r.env.consts.reverse
      (r.env.consts.map ConstantInfo.name).Nodup ∧
      EnvExt X₀ X ∧
      EnvModelTU V .verified X ∧
      EnvModelT V .verified X ∧
      NoProjFnNames X ∧
      AuxOwnedByInd X ∧
      BasisClosed X ∧
      EnvExtCoherent r.env X ∧
      PublicFidelityFull r ∧
      (∀ k ci, X.find? k = some ci → X₀.find? k = none → k.isAux = false →
        PinnedBasis ci ∨
        ∃ c₀, PlainDecodedFrom r.rt b2m16PureAddr64 r.st c₀ ∧
          c₀.name = k ∧ InstallsOwned r.env c₀ ci)) := by
  cases prep with
  | selfContained rt st seeds ds ev preOk =>
    dsimp only at hBuilt
    unfold leafRunOfPrepared at hRun; dsimp only at hRun
    cases hpl : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds with
    | none => rw [hpl] at hRun; exact nomatch hRun
    | some planned =>
      rw [hpl] at hRun; dsimp only at hRun
      cases hrs : runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds preOk] with
      | none => rw [hrs] at hRun; exact nomatch hRun
      | some res =>
        obtain ⟨fin, env⟩ := res
        rw [hrs] at hRun; obtain rfl := Option.some.inj hRun
        unfold runStepsFrom at hrs
        cases hex : execInterleavedFinalLoop ev (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty)
            [.owned ds preOk] with
        | none => rw [hex] at hrs; exact nomatch hrs
        | some sEnd =>
          obtain ⟨ctx', limit', env'⟩ := sEnd
          rw [hex] at hrs; dsimp only at hrs
          cases hlim : Nat.beq limit' planned.length with
          | false => rw [hlim] at hrs; exact nomatch hrs
          | true =>
            rw [hlim] at hrs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrs)
            have hLimEq : limit' = planned.length := (natBeq_eq_true _ _).mp hlim
            have hinv0 : FinalTrieInv (mkFinalTrie planned) := mkFinalTrie_inv planned
            have hwf0 : (mkFinalTrie planned).WF := mkFinalTrie_wf planned
            have hag0 : EnvAgree (mkFinalTrie planned) 0 Env.empty := mkFinalTrie_agree planned
            obtain ⟨htEq, hpEq, _, hagEnd⟩ := execInterleavedFinalLoop_trie_prim_agree_f hinv0 hag0 hex
            have hinvEnd : FinalTrieInv ctx'.trie := htEq ▸ hinv0
            have hwfEnd : ctx'.trie.WF := htEq ▸ hwf0
            have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
              rw [htEq]; exact finalFind?_eq_of_mkFinalTrie_agree (hLimEq ▸ hagEnd) k
            refine ⟨hinvEnd, hwfEnd, hFindEq, fun X₀ hBase => ?_⟩
            have hnlaEnd : NoLateAux (mkFinalTrie planned) limit' :=
              NoLateAux.of_bound (fun _ _ _ hf => by
                have := mkFinalTrie_bound planned hf; omega)
            have hcaps0 : FinalCapsMatch (mkFinalEnv (mkFinalTrie planned) 0) Env.empty :=
              FinalCapsMatch.mkFinalEnv hag0
            have hprim0 : PrimEnableValidND (mkFinalEnv (mkFinalTrie planned) 0).prim X₀ :=
              PrimEnableValidND.none X₀
            obtain ⟨_, _, _, _, _, _, _, hndEnd, hExtX, hM, hnpf, hAux, hBas, hx, _, hProv, hNewX⟩ :=
              execInterleavedFinalLoop_leafBase_ext hBase (htEq.symm ▸ hagEnd) htEq.symm hinv0 hwf0
                hag0 hnlaEnd hcaps0 StoreInv.empty RecCtorsResolved.empty (fun _ => NatOpGuardInv.empty)
                List.nodup_nil hprim0 (EnvExt.refl X₀)
                (fun _ _ h1 h0 => by rw [h0] at h1; exact nomatch h1)
                hBase.model hBase.noProjFn hBase.auxOwned hBase.basisClosed
                (EnvExtCoherent.of_envExt (envExt_empty X₀)) rfl (fun _ _ => rfl)
                (Nat.le_refl _) (fun _ hm => hm) hex
            have hDeclF := buildDeclsFromLoaded_full_fidelity (env := env') hRecsIn hBuilt
            have hPub : PublicFidelityFull
                { kind, validator, rt, st, seeds, steps := [.owned ds preOk], fin := ctx', env := env' } := by
              intro k ci hf hna
              obtain ⟨hmem, hnm⟩ := env_find?_mem_and_name_f hf
              rcases hProv ci hmem with hEmpty | ⟨ds', eff', hs', d, hd, hOwn⟩ | ⟨cis', hs', _⟩
              · exact nomatch hEmpty
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
                cases hs'
                rcases hDeclF d hd ci hOwn (hnm ▸ hna) with hPin | ⟨c₀, hPl, hc0nm, hIns⟩
                · exact Or.inl hPin
                · exact Or.inr (Or.inl ⟨c₀, hPl, hc0nm.trans hnm, hIns⟩)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
                exact nomatch hs'
            refine ⟨hndEnd, hExtX, hM, hM.toT, hnpf, hAux, hBas, hx, hPub, fun k ci hfX hfX0 hna => ?_⟩
            have hnm : ci.name = k := (env_find?_mem_and_name_f hfX).2
            obtain ⟨ds', eff', hs', d, hd, hOwn⟩ := hNewX k ci hfX hfX0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
            cases hs'
            rcases hDeclF d hd ci hOwn (hnm ▸ hna) with hPin | ⟨c₀, hPl, hc0nm, hIns⟩
            · exact Or.inl hPin
            · exact Or.inr ⟨c₀, hPl, hc0nm.trans hnm, hIns⟩
  | compositional rt st seeds =>
    unfold leafRunOfPrepared at hRun
    dsimp only at hRun
    let allow := validatorAllowsNativePrims validator
    let evRes := resolveEvEntries rt b2m16PureAddr64 st rt.evidence
    cases hpl : planInterleavedLoop rt b2m16PureAddr64 st evRes.2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allow } [] st.order with
    | none => rw [hpl] at hRun; exact nomatch hRun
    | some ps =>
      obtain ⟨planned, steps⟩ := ps
      rw [hpl] at hRun; dsimp only at hRun
      let prim := match allow with
        | true => primEnableForPlan (mkFinalTrie planned) steps
        | false => PrimEnable.none
      cases hrs : runSteps prim evRes.1 planned steps with
      | none => rw [hrs] at hRun; exact nomatch hRun
      | some res =>
        obtain ⟨fin, env⟩ := res
        rw [hrs] at hRun; obtain rfl := Option.some.inj hRun
        unfold runSteps runStepsFrom at hrs
        cases hex : execInterleavedFinalLoop evRes.1
            (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => rw [hex] at hrs; exact nomatch hrs
        | some sEnd =>
          obtain ⟨ctx', limit', env'⟩ := sEnd
          rw [hex] at hrs; dsimp only at hrs
          cases hlim : Nat.beq limit' planned.length with
          | false => rw [hlim] at hrs; exact nomatch hrs
          | true =>
            rw [hlim] at hrs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrs)
            have hLimEq : limit' = planned.length := (natBeq_eq_true _ _).mp hlim
            have hinv0 : FinalTrieInv (mkFinalTrie planned) := mkFinalTrie_inv planned
            have hwf0 : (mkFinalTrie planned).WF := mkFinalTrie_wf planned
            have hag0 : EnvAgree (mkFinalTrie planned) 0 Env.empty := mkFinalTrie_agree planned
            obtain ⟨htEq, hpEq, _, hagEnd⟩ := execInterleavedFinalLoop_trie_prim_agree_f hinv0 hag0 hex
            have hinvEnd : FinalTrieInv ctx'.trie := htEq ▸ hinv0
            have hwfEnd : ctx'.trie.WF := htEq ▸ hwf0
            have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
              rw [htEq]; exact finalFind?_eq_of_mkFinalTrie_agree (hLimEq ▸ hagEnd) k
            refine ⟨hinvEnd, hwfEnd, hFindEq, fun X₀ hBase => ?_⟩
            have hnlaEnd : NoLateAux (mkFinalTrie planned) limit' :=
              NoLateAux.of_bound (fun _ _ _ hf => by
                have := mkFinalTrie_bound planned hf; omega)
            have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0) Env.empty :=
              FinalCapsMatch.mkFinalEnvWithPrim hag0
            have hprim0 : PrimEnableValidND (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0).prim X₀ := by
              cases hany : (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0).prim.any with
              | false => exact primEnableValidND_of_any_false hany
              | true =>
                have hctxPrim := hBase.prim (hpEq.symm ▸ hany)
                rwa [hpEq] at hctxPrim
            obtain ⟨_, _, _, _, _, _, _, hndEnd, hExtX, hM, hnpf, hAux, hBas, hx, _, hProv, hNewX⟩ :=
              execInterleavedFinalLoop_leafBase_ext hBase (htEq.symm ▸ hagEnd) htEq.symm hinv0 hwf0
                hag0 hnlaEnd hcaps0 StoreInv.empty RecCtorsResolved.empty (fun _ => NatOpGuardInv.empty)
                List.nodup_nil hprim0 (EnvExt.refl X₀)
                (fun _ _ h1 h0 => by rw [h0] at h1; exact nomatch h1)
                hBase.model hBase.noProjFn hBase.auxOwned hBase.basisClosed
                (EnvExtCoherent.of_envExt (envExt_empty X₀)) rfl (fun _ _ => rfl)
                (Nat.le_refl _) (fun _ hm => hm) hex
            obtain ⟨hAsmWit, hOwnWit⟩ := planInterleavedLoop_steps_witnessed st.order .empty
              _ [] planned steps (fun _ hm => hm) (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm) hpl
            have hOwnDeclF : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
                ∀ d ∈ ds, DeclFullFidelity rt b2m16PureAddr64 st env' d := by
              intro ds effPre hsm d hd
              obtain ⟨addr, hAddrMem, emitted, planTrie, natOps, emitted', effOut, hbuild⟩ :=
                hOwnWit ds effPre hsm
              exact buildOwnedDeclsAt_full_fidelity hRecsIn hAddrMem hbuild d hd
            have hPub : PublicFidelityFull { kind, validator, rt, st, seeds, steps, fin := ctx', env := env' } := by
              intro k ci hf hna
              obtain ⟨hmem, hnm⟩ := env_find?_mem_and_name_f hf
              rcases hProv ci hmem with hEmpty | ⟨ds', eff', hs', d, hd, hOwn⟩ | ⟨cis', hs', hci'⟩
              · exact nomatch hEmpty
              · rcases hOwnDeclF ds' eff' hs' d hd ci hOwn (hnm ▸ hna) with hPin | ⟨c₀, hPl, hc0nm, hIns⟩
                · exact Or.inl hPin
                · exact Or.inr (Or.inl ⟨c₀, hPl, hc0nm.trans hnm, hIns⟩)
              · obtain ⟨addr, hAddrMem, emitted, emitted', planTrie, natOps, natAssumed, hstepA⟩ :=
                  hAsmWit cis' hs'
                refine Or.inr (Or.inr ⟨?_, addr, hAddrMem, emitted, emitted', planTrie, natOps, natAssumed, cis', hstepA, hci'⟩)
                unfold LeafRunSpec.assumedConsts
                exact List.mem_flatMap.mpr ⟨.assumed cis', hs', hci'⟩
            refine ⟨hndEnd, hExtX, hM, hM.toT, hnpf, hAux, hBas, hx, hPub, fun k ci hfX hfX0 hna => ?_⟩
            have hnm : ci.name = k := (env_find?_mem_and_name_f hfX).2
            obtain ⟨ds', eff', hs', d, hd, hOwn⟩ := hNewX k ci hfX hfX0
            rcases hOwnDeclF ds' eff' hs' d hd ci hOwn (hnm ▸ hna) with hPin | ⟨c₀, hPl, hc0nm, hIns⟩
            · exact Or.inl hPin
            · exact Or.inr ⟨c₀, hPl, hc0nm.trans hnm, hIns⟩

/-! ### `LoadedEnvRecsInConsts` Discharge for All Four Prepared Claim Kinds -/

private theorem loadedEnvRecsInConsts_of_init {stPre : LoadedEnv} (h : LoadedEnvRecsInConsts stPre) :
    LoadedEnvRecsInConsts
      { (default : LoadedEnv) with
        consts := stPre.consts
        blobs := stPre.blobs
        recsByMajor := stPre.recsByMajor } := h

private theorem prepareCheckStore_recsInConsts {s : Store} {v : Nat} {payload : ByteList}
    {prep : PreparedKernelClaim} (h : prepareCheckStore s v payload = some prep) :
    match prep with
    | .selfContained rt st _ ds ev preOk =>
      LoadedEnvRecsInConsts st ∧ buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)
    | .compositional _ st _ => LoadedEnvRecsInConsts st := by
  unfold prepareCheckStore at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases hhas : (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).hasAddr with
  | false =>
    simp only [hhas] at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i st hcol
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i ds ev preOk hbd
    obtain rfl := Option.some.inj h
    exact ⟨collectStoreFuel_preserves_recsInConsts
      (loadedEnvRecsInConsts_of_init loadedEnvRecsInConsts_default) hcol, hbd⟩
  | true =>
    simp only [hhas] at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i ownedSet stPre hpre
    split at h; · exact nomatch h
    rename_i st hcol
    split at h; · exact nomatch h
    obtain rfl := Option.some.inj h
    exact collectStoreFuel_preserves_recsInConsts
      (loadedEnvRecsInConsts_of_init
        (collectOwnedSetEnvStoreFuel_recsInConsts loadedEnvRecsInConsts_default hpre)) hcol

private theorem prepareCheckEnvStore_recsInConsts {s : Store} {v : Nat} {payload : ByteList}
    {prep : PreparedKernelClaim} (h : prepareCheckEnvStore s v payload = some prep) :
    match prep with
    | .selfContained rt st _ ds ev preOk =>
      LoadedEnvRecsInConsts st ∧ buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)
    | .compositional _ st _ => LoadedEnvRecsInConsts st := by
  unfold prepareCheckEnvStore at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases hhas : (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).hasAddr with
  | false =>
    simp only [hhas] at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i st hcol
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i ds ev preOk hbd
    obtain rfl := Option.some.inj h
    exact ⟨collectStoreFuel_preserves_recsInConsts
      (loadedEnvRecsInConsts_of_init loadedEnvRecsInConsts_default) hcol, hbd⟩
  | true =>
    simp only [hhas] at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i ownedSet stPre hpre
    split at h; · exact nomatch h
    rename_i st hcol
    split at h; · exact nomatch h
    obtain rfl := Option.some.inj h
    exact collectStoreFuel_preserves_recsInConsts
      (loadedEnvRecsInConsts_of_init
        (collectOwnedSetEnvStoreFuel_recsInConsts loadedEnvRecsInConsts_default hpre)) hcol

private theorem prepareEvalStore_recsInConsts {s : Store} {v : Nat} {payload : ByteList}
    {pe : PreparedEvalClaim} (h : prepareEvalStore s v payload = some pe) :
    v = 3 ∧
    (∃ inAddr outAddr,
      pe.inKey = keyOfAddr (match pe.kernel with | .selfContained rt .. => rt | .compositional rt .. => rt) inAddr ∧
      pe.outKey = keyOfAddr (match pe.kernel with | .selfContained rt .. => rt | .compositional rt .. => rt) outAddr ∧
      (match pe.kernel with | .selfContained _ _ seeds .. => seeds | .compositional _ _ seeds => seeds) = [inAddr, outAddr]) ∧
    match pe.kernel with
    | .selfContained rt st _ ds ev preOk =>
      LoadedEnvRecsInConsts st ∧ buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)
    | .compositional _ st _ => LoadedEnvRecsInConsts st := by
  unfold prepareEvalStore at h
  dsimp only at h
  cases hv : Nat.beq v 3 with
  | false => rw [hv] at h; exact nomatch h
  | true =>
    rw [hv] at h; dsimp only at h
    have hv3 : v = 3 := (natBeq_eq_true _ _).mp hv
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    cases hhas : (parseOptAddr64 (parseAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).rest).hasAddr with
    | false =>
      simp only [hhas] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rename_i st hcol
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rename_i ds ev preOk hbd
      obtain rfl := Option.some.inj h
      exact ⟨hv3, ⟨_, _, rfl, rfl, rfl⟩,
        collectStoreFuel_preserves_recsInConsts
          (loadedEnvRecsInConsts_of_init loadedEnvRecsInConsts_default) hcol, hbd⟩
    | true =>
      simp only [hhas] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rename_i ownedSet stPre hpre
      split at h; · exact nomatch h
      rename_i st hcol
      split at h; · exact nomatch h
      obtain rfl := Option.some.inj h
      exact ⟨hv3, ⟨_, _, rfl, rfl, rfl⟩,
        collectStoreFuel_preserves_recsInConsts
          (loadedEnvRecsInConsts_of_init
            (collectOwnedSetEnvStoreFuel_recsInConsts loadedEnvRecsInConsts_default hpre)) hcol⟩

/-! ## Section 6: Single-Leaf Capstone `verify_leaf_fidelity`, `VSet.{u}` & `no-False` Corollaries -/

/-- Semantic meaning attached to an accepted `.eval` leaf (`validator = 3`). -/
def LeafEvalMeaning (V : Type w) [SetTheory V] (r : LeafRunSpec) : Prop :=
  r.validator = 3 ∧
  ∃ inAddr outAddr,
    r.seeds = [inAddr, outAddr] ∧
    checkEvalEnvPair r.fin (keyOfAddr r.rt inAddr) (keyOfAddr r.rt outAddr) = 1 ∧
    LeafSeedStored r inAddr ∧
    LeafSeedStored r outAddr ∧
    ((∀ cis, InterleavedStep.assumed cis ∉ r.steps) →
      Nonempty (EvalSound.EvalPairSemantic r.env (keyOfAddr r.rt inAddr) (keyOfAddr r.rt outAddr))) ∧
    (EnvModelT V .verified r.env →
      FinalEnvAgree r.env r.fin →
      RecCtorsResolved r.env →
      PrimEnableValid r.fin.prim r.env →
      (∀ cv v, r.env.find? (keyOfAddr r.rt inAddr) = some (.thmInfo cv v) →
        v.hasFvar = false ∧ v.looseBVarsBounded 0 = true) →
      Nonempty (EvalSound.EvalPairSemantic r.env (keyOfAddr r.rt inAddr) (keyOfAddr r.rt outAddr)))

/-- Semantic meaning attached to an accepted `.binding` leaf (`validator = 3`, `PrimEqnsBridge`). -/
def LeafBindingMeaning (V : Type w) [SetTheory V] (r : LeafRunSpec) : Prop :=
  r.validator = 3 ∧
  (∀ cis, InterleavedStep.assumed cis ∉ r.steps) ∧
  r.assumedConsts = [] ∧
  r.fin.prim = PrimEnable.none ∧
  allRolesBoundB r.rt = true ∧
  PrimEqnsBridge.AllEqnsBound r.rt ∧
  PrimEqnsBridge.BindingRoleShapes r.env ∧
  Ix.Kernel.Binding.PrimEqnEnv r.env ∧
  Ix.Kernel.Binding.PrimEqnEnv r.env.eraseThmVals ∧
  NatOpGuardInv r.env ∧
  (∀ pe : PrimEnable, PrimEnableValid pe r.env ∧ PrimEnableValidND pe r.env) ∧
  EnvModelT V .verified r.env

private theorem execInterleavedFinalLoop_noLateAux_owned
    {ev : Evidences .anon} :
    ∀ {steps : List InterleavedStep} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      (∀ cis, InterleavedStep.assumed cis ∉ steps) →
      execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
      (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit)
  | [], ctx, ctx', limit, limit', env, env', _, _, h => by
    unfold execInterleavedFinalLoop at h
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    subst hcEq; subst hlEq
    exact ⟨rfl, Nat.le_refl _, id⟩
  | s :: rest, ctx, ctx', limit, limit', env, env', hinv, hNoAsm, h => by
    cases s with
    | assumed cis => exact absurd List.mem_cons_self (hNoAsm cis)
    | owned ds pre =>
      unfold execInterleavedFinalLoop at h; dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel pre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok s1 =>
        obtain ⟨ctx1, limit1, env1⟩ := s1
        rw [hchk] at h
        obtain ⟨ht1, hle1, hnla1⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨ht2, hle2, hnla2⟩ := execInterleavedFinalLoop_noLateAux_owned hinv1
          (fun cis hm => hNoAsm cis (List.mem_cons_of_mem _ hm)) h
        exact ⟨ht2.trans ht1, Nat.le_trans hle1 hle2,
          fun hn => hnla1 (ht1 ▸ hnla2 (ht1.symm ▸ hn))⟩

private theorem execInterleavedFinalLoop_owned_full (V : Type w) [SetTheory V]
    {ev : Evidences .anon} :
    ∀ {steps : List InterleavedStep} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelTU V .verified env →
      Ix.Kernel.Model.ThmTyped env →
      (∀ cis, InterleavedStep.assumed cis ∉ steps) →
      execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      PrimEnableValid ctx'.prim env' ∧
      EnvModelTU V .verified env' ∧
      Ix.Kernel.Model.ThmTyped env'
  | [], ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, hTT, _, h => by
    unfold execInterleavedFinalLoop at h
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprim, h0, hTT⟩
  | s :: rest, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, hTT, hNoAsm, h => by
    cases s with
    | assumed cis => exact absurd List.mem_cons_self (hNoAsm cis)
    | owned ds pre =>
      unfold execInterleavedFinalLoop at h; dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel pre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok s1 =>
        obtain ⟨ctx1, limit1, env1⟩ := s1
        rw [hchk] at h
        obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hNoAsmRest : ∀ cis, InterleavedStep.assumed cis ∉ rest :=
          fun cis hm => hNoAsm cis (List.mem_cons_of_mem _ hm)
        obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux_owned hinv1 hNoAsmRest h
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
        obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, hprim1, hm1, hTT1⟩ :=
          EvalSound.checkDeclsTrieFinalLoop_full hinv hag hnlaLim1 hcaps hrc hprim h0 hTT hchk
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2, hTT2⟩ :=
          execInterleavedFinalLoop_owned_full V hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 hTT1 hNoAsmRest h
        exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hprim2, hm2, hTT2⟩

private theorem runSteps_owned_multi_full (V : Type w) [SetTheory V]
    {ev : Evidences .anon} {planned : List (ConstantInfo .anon)}
    {steps : List InterleavedStep} {ctx : FinalEnv .anon} {env : Env .anon}
    (hNoAsm : ∀ cis, InterleavedStep.assumed cis ∉ steps)
    (h : runSteps PrimEnable.none ev planned steps = some (ctx, env)) :
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    PrimEnableValid ctx.prim env ∧
    EnvModelT V .verified env ∧
    Ix.Kernel.Model.ThmTyped env := by
  have hce := runStepsFrom_capsEquiv
    (FinalEnvCapsEquiv.mkFinalEnv_mkFinalEnvWithPrim_none (mkFinalTrie planned) 0)
    ev planned steps
  unfold runSteps at h
  rw [h] at hce
  cases h0 : runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned steps with
  | none => rw [h0] at hce; exact False.elim hce
  | some p0 =>
    obtain ⟨ctx₀, env₀⟩ := p0
    rw [h0] at hce
    obtain ⟨hEq, hEnvEq⟩ := hce
    subst hEnvEq
    unfold runStepsFrom at h0
    cases hex : execInterleavedFinalLoop ev (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) steps with
    | none => rw [hex] at h0; exact nomatch h0
    | some sE =>
      obtain ⟨cE, lE, eE⟩ := sE
      rw [hex] at h0; dsimp only at h0
      cases hbeq : Nat.beq lE planned.length with
      | false => rw [hbeq] at h0; exact nomatch h0
      | true =>
        rw [hbeq] at h0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
        have hlimEq : lE = planned.length := Nat.eq_of_beq_eq_true hbeq
        have hinv := mkFinalTrie_inv planned
        have hag0 := mkFinalTrie_agree planned
        have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := true) hag0
        have hnlaEnd : NoLateAux (mkFinalTrie planned) lE :=
          NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
        obtain ⟨htrie, _, _, hag', _, hrc', hfa', hprim', hm', hTT'⟩ :=
          execInterleavedFinalLoop_owned_full V hinv hag0 hnlaEnd hcaps0 RecCtorsResolved.empty
            (PrimEnableValid.none Env.empty) EnvModelTU.empty Ix.Kernel.Model.ThmTyped.empty hNoAsm hex
        have hfindEq : ∀ k, finalFind? cE.trie k = eE.find? k := fun k => by
          rw [htrie]; exact finalFind?_eq_of_mkFinalTrie_agree (hlimEq ▸ hag') k
        exact ⟨hEq.finalEnvAgree hfa', fun k => hEq.trie ▸ hfindEq k, hrc',
          hEq.prim ▸ hprim', hm'.toT, hTT'⟩

/-- **Single-Leaf Content-Fidelity Capstone (`verify_leaf_fidelity`):**
every accepted kernel-kind claim (`.check`, `.checkEnv`, `.eval`, or `.binding`) verified by
`IxCCAiur.IxVM.verify` produces a unique computable `LeafRunSpec` `r` (`leafRun? p.index d = some r`)
with:
1. Exact claim digest authentication `b2m16PureAddr64 p.claim = d`.
2. Exact final-trie agreement `∀ k, finalFind? r.fin.trie k = r.env.find? k`.
3. `LoadedEnvRecsInConsts r.st` and `∀ a ∈ r.seeds, LeafSeedStored r a`.
4. **Glued-Prim Base Extension & Full Uniform Advice-Free Fidelity** over EVERY valid `LeafBase V r X₀`:
   at `X := installIdempSpec X₀ r.env.consts.reverse`, proves `EnvExt X₀ X`, `EnvModelTU V .verified X`,
   `EnvModelT V .verified X`, `NoProjFnNames X`, `AuxOwnedByInd X`, `BasisClosed X`,
   `EnvExtCoherent r.env X`, `PublicFidelityFull r`, AND strict owned-only new-constant fidelity
   (every non-aux constant newly added to `X` is either `PinnedBasis` or `InstallsOwned r.env c₀ ci`
   for an advice-free `PlainDecodedFrom` constant `c₀`, covering singletons, mutual defs, and
   uniform single/mutual/nested inductive blocks with zero `PartitionChannelConsistent`!).
5. Exact kind-specific semantics for `.eval` (`LeafEvalMeaning V r`) and `.binding`
   (`LeafBindingMeaning V r`). -/
theorem verify_leaf_fidelity (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : Addr64}
    (hver : verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1)
    (hKind : let hdr := parseClaimHeader p.claim
      hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding) :
    ∃ r : LeafRunSpec,
      leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r ∧
      b2m16PureAddr64 p.claim = d ∧
      r.kind = (parseClaimHeader p.claim).kind ∧
      r.validator = (parseClaimHeader p.claim).validator ∧
      FinalTrieInv r.fin.trie ∧
      r.fin.trie.WF ∧
      (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
      LoadedEnvRecsInConsts r.st ∧
      (∀ a ∈ r.seeds, LeafSeedStored r a) ∧
      (∀ X₀, LeafBase V r X₀ →
        let X := installIdempSpec X₀ r.env.consts.reverse
        (r.env.consts.map ConstantInfo.name).Nodup ∧
        EnvExt X₀ X ∧
        EnvModelTU V .verified X ∧
        EnvModelT V .verified X ∧
        NoProjFnNames X ∧
        AuxOwnedByInd X ∧
        BasisClosed X ∧
        EnvExtCoherent r.env X ∧
        PublicFidelityFull r ∧
        (∀ k ci, X.find? k = some ci → X₀.find? k = none → k.isAux = false →
          PinnedBasis ci ∨
          ∃ c₀, PlainDecodedFrom r.rt b2m16PureAddr64 r.st c₀ ∧
            c₀.name = k ∧ InstallsOwned r.env c₀ ci)) ∧
      (r.kind = .eval → LeafEvalMeaning V r) ∧
      (r.kind = .binding → LeafBindingMeaning V r) := by
  unfold verify verifyClaimStore at hver
  cases hrc : p.index.readClaim (addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
  | none => rw [hrc] at hver; exact nomatch hver
  | some claimBytes =>
    rw [hrc] at hver; dsimp only at hver
    obtain ⟨rfl, hHash⟩ := readClaim_sound hrc
    rw [addr64OfWords16_eta] at hHash
    cases hok : (parseClaimHeader p.index.claim).ok with
    | false => rw [hok] at hver; exact nomatch hver
    | true =>
      rw [hok] at hver; dsimp only at hver
      have hClaimEq : p.index.claim = p.claim := rfl
      cases hk : (parseClaimHeader p.index.claim).kind with
      | reveal | contains | retired | unknown =>
        dsimp only at hKind
        rw [← hClaimEq, hk] at hKind
        rcases hKind with h | h | h | h <;> exact nomatch h
      | check =>
        rw [hk] at hver
        unfold verifyCheckStore at hver
        cases hprep : prepareCheckStore p.index (parseClaimHeader p.index.claim).validator
            (parseClaimHeader p.index.claim).rest with
        | none => rw [hprep] at hver; exact nomatch hver
        | some prep =>
          rw [hprep] at hver
          have hRecsB := prepareCheckStore_recsInConsts hprep
          cases prep with
          | selfContained rt st seeds ds ev preOk =>
            dsimp only at hver hRecsB
            cases hrun : runCertifiedKernelTrie preOk ev ds with
            | none => rw [hrun] at hver; exact nomatch hver
            | some res =>
              rw [hrun] at hver; dsimp only at hver
              cases hsd : seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
              | false => rw [hsd] at hver; exact nomatch hver
              | true =>
                obtain ⟨_, _, _, hLeaf⟩ :=
                  leafRunOfPrepared_selfContained_eq .check (parseClaimHeader p.index.claim).validator
                    rt st seeds ds ev preOk hrun
                obtain ⟨hinv, hwf, hFindEq, hExt⟩ :=
                  leafRun_typing_ext V hRecsB.1 hRecsB.2 hLeaf
                refine ⟨_, ?_, hHash, hk.symm, rfl, hinv, hwf, hFindEq, hRecsB.1, ?_, hExt,
                  (fun h => nomatch h), (fun h => nomatch h)⟩
                · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
                  rw [hprep]; exact hLeaf
                · intro a ha; exact Or.inr (seedsStored_sound_loaded hFindEq hsd a ha)
          | compositional rt st seeds =>
            dsimp only at hver hRecsB
            cases hrun : runInterleavedWith (validatorAllowsNativePrims (parseClaimHeader p.index.claim).validator)
                rt b2m16PureAddr64 st with
            | none => rw [hrun] at hver; exact nomatch hver
            | some res =>
              rw [hrun] at hver; dsimp only at hver
              cases hsd : seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
              | false => rw [hsd] at hver; exact nomatch hver
              | true =>
                obtain ⟨_, _, _, _, hLeaf⟩ :=
                  leafRunOfPrepared_compositional_eq .check (parseClaimHeader p.index.claim).validator
                    rt st seeds hrun
                obtain ⟨hinv, hwf, hFindEq, hExt⟩ :=
                  leafRun_typing_ext V hRecsB trivial hLeaf
                refine ⟨_, ?_, hHash, hk.symm, rfl, hinv, hwf, hFindEq, hRecsB, ?_, hExt,
                  (fun h => nomatch h), (fun h => nomatch h)⟩
                · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
                  rw [hprep]; exact hLeaf
                · intro a ha; exact Or.inr (seedsStored_sound_loaded hFindEq hsd a ha)
      | checkEnv =>
        rw [hk] at hver
        unfold verifyCheckEnvStore at hver
        cases hprep : prepareCheckEnvStore p.index (parseClaimHeader p.index.claim).validator
            (parseClaimHeader p.index.claim).rest with
        | none => rw [hprep] at hver; exact nomatch hver
        | some prep =>
          rw [hprep] at hver
          have hRecsB := prepareCheckEnvStore_recsInConsts hprep
          cases prep with
          | selfContained rt st seeds ds ev preOk =>
            dsimp only at hver hRecsB
            cases hrun : runCertifiedKernelTrie preOk ev ds with
            | none => rw [hrun] at hver; exact nomatch hver
            | some res =>
              rw [hrun] at hver; dsimp only at hver
              cases hsd : seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
              | false => rw [hsd] at hver; exact nomatch hver
              | true =>
                obtain ⟨_, _, _, hLeaf⟩ :=
                  leafRunOfPrepared_selfContained_eq .checkEnv (parseClaimHeader p.index.claim).validator
                    rt st seeds ds ev preOk hrun
                obtain ⟨hinv, hwf, hFindEq, hExt⟩ :=
                  leafRun_typing_ext V hRecsB.1 hRecsB.2 hLeaf
                refine ⟨_, ?_, hHash, hk.symm, rfl, hinv, hwf, hFindEq, hRecsB.1, ?_, hExt,
                  (fun h => nomatch h), (fun h => nomatch h)⟩
                · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
                  rw [hprep]; exact hLeaf
                · intro a ha; exact Or.inr (seedsStored_sound_loaded hFindEq hsd a ha)
          | compositional rt st seeds =>
            dsimp only at hver hRecsB
            cases hrun : runInterleavedWith (validatorAllowsNativePrims (parseClaimHeader p.index.claim).validator)
                rt b2m16PureAddr64 st with
            | none => rw [hrun] at hver; exact nomatch hver
            | some res =>
              rw [hrun] at hver; dsimp only at hver
              cases hsd : seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
              | false => rw [hsd] at hver; exact nomatch hver
              | true =>
                obtain ⟨_, _, _, _, hLeaf⟩ :=
                  leafRunOfPrepared_compositional_eq .checkEnv (parseClaimHeader p.index.claim).validator
                    rt st seeds hrun
                obtain ⟨hinv, hwf, hFindEq, hExt⟩ :=
                  leafRun_typing_ext V hRecsB trivial hLeaf
                refine ⟨_, ?_, hHash, hk.symm, rfl, hinv, hwf, hFindEq, hRecsB, ?_, hExt,
                  (fun h => nomatch h), (fun h => nomatch h)⟩
                · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
                  rw [hprep]; exact hLeaf
                · intro a ha; exact Or.inr (seedsStored_sound_loaded hFindEq hsd a ha)
      | eval =>
        rw [hk] at hver; dsimp only at hver
        unfold verifyEvalStore at hver
        cases hprep : prepareEvalStore p.index (parseClaimHeader p.index.claim).validator
            (parseClaimHeader p.index.claim).rest with
        | none => rw [hprep] at hver; exact nomatch hver
        | some pe =>
          rw [hprep] at hver; dsimp only at hver
          obtain ⟨hv3, ⟨inAddr, outAddr, hInK, hOutK, hSeedsEq⟩, hRecsB⟩ :=
            prepareEvalStore_recsInConsts hprep
          cases hpk : pe.kernel with
          | selfContained rt st seeds ds ev preOk =>
            rw [hpk] at hver hInK hOutK hSeedsEq hRecsB
            dsimp only at hver hInK hOutK hSeedsEq hRecsB
            cases hrun : runCertifiedKernelTrie preOk ev ds with
            | none => rw [hrun] at hver; exact nomatch hver
            | some res =>
              rw [hrun] at hver
              obtain ⟨_, _, _, hLeaf⟩ :=
                leafRunOfPrepared_selfContained_eq .eval (parseClaimHeader p.index.claim).validator
                  rt st seeds ds ev preOk hrun
              obtain ⟨hinv, hwf, hFindEq, hExt⟩ :=
                leafRun_typing_ext V hRecsB.1 hRecsB.2 hLeaf
              obtain ⟨⟨ciIn, hInF⟩, ⟨ciOut, hOutF⟩, _⟩ :=
                checkEvalEnvPair_keys_present hFindEq hver
              rw [hInK] at hInF hver
              rw [hOutK] at hOutF hver
              have hSeedIn : LeafSeedStored
                  { kind := .eval, validator := (parseClaimHeader p.index.claim).validator,
                    rt, st, seeds, steps := [.owned ds preOk], fin := res.1, env := res.2 } inAddr :=
                Or.inl (by dsimp only; rw [hInF]; rfl)
              have hSeedOut : LeafSeedStored
                  { kind := .eval, validator := (parseClaimHeader p.index.claim).validator,
                    rt, st, seeds, steps := [.owned ds preOk], fin := res.1, env := res.2 } outAddr :=
                Or.inl (by dsimp only; rw [hOutF]; rfl)
              obtain ⟨hfaFull, _, hrcFull, hPrimFull, hMFull, hThmFull⟩ :=
                EvalSound.runCertifiedKernelTrie_full V hrun
              have hSemSC : Nonempty (EvalSound.EvalPairSemantic res.2 (keyOfAddr rt inAddr) (keyOfAddr rt outAddr)) :=
                EvalSound.checkEvalEnvPair_sound_semantic hMFull hfaFull hFindEq hrcFull hPrimFull
                  (fun cv v hf =>
                    have hT := hThmFull _ cv v hf
                    ⟨hT.1, hT.2.1⟩)
                  hver
              refine ⟨_, ?_, hHash, hk.symm, rfl, hinv, hwf, hFindEq, hRecsB.1, ?_, hExt,
                (fun _ => ⟨hv3, inAddr, outAddr, hSeedsEq, hver, hSeedIn, hSeedOut,
                  (fun _ => hSemSC),
                  (fun hM hfa hrc hpr htc =>
                    EvalSound.checkEvalEnvPair_sound_semantic hM hfa hFindEq hrc hpr htc hver)⟩),
                (fun h => nomatch h)⟩
              · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
                rw [hprep]; dsimp only; rw [hpk]; exact hLeaf
              · intro a ha
                rw [hSeedsEq] at ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl
                · exact hSeedIn
                · exact hSeedOut
          | compositional rt st seeds =>
            rw [hpk] at hver hInK hOutK hSeedsEq hRecsB
            dsimp only at hver hInK hOutK hSeedsEq hRecsB
            cases hrun : runInterleavedWith (validatorAllowsNativePrims (parseClaimHeader p.index.claim).validator)
                rt b2m16PureAddr64 st with
            | none => rw [hrun] at hver; exact nomatch hver
            | some res =>
              rw [hrun] at hver
              obtain ⟨planned, steps, _, _, hLeaf⟩ :=
                leafRunOfPrepared_compositional_eq .eval (parseClaimHeader p.index.claim).validator
                  rt st seeds hrun
              obtain ⟨hinv, hwf, hFindEq, hExt⟩ :=
                leafRun_typing_ext V hRecsB trivial hLeaf
              obtain ⟨⟨ciIn, hInF⟩, ⟨ciOut, hOutF⟩, _⟩ :=
                checkEvalEnvPair_keys_present hFindEq hver
              rw [hInK] at hInF hver
              rw [hOutK] at hOutF hver
              have hSeedIn : LeafSeedStored
                  { kind := .eval, validator := (parseClaimHeader p.index.claim).validator,
                    rt, st, seeds, steps, fin := res.1, env := res.2 } inAddr :=
                Or.inl (by dsimp only; rw [hInF]; rfl)
              have hSeedOut : LeafSeedStored
                  { kind := .eval, validator := (parseClaimHeader p.index.claim).validator,
                    rt, st, seeds, steps, fin := res.1, env := res.2 } outAddr :=
                Or.inl (by dsimp only; rw [hOutF]; rfl)
              have hSemIfNoAsm : (∀ cis, InterleavedStep.assumed cis ∉ steps) →
                  Nonempty (EvalSound.EvalPairSemantic res.2 (keyOfAddr rt inAddr) (keyOfAddr rt outAddr)) := by
                intro hNoAsm
                have hallow : validatorAllowsNativePrims (parseClaimHeader p.index.claim).validator = false := by
                  rw [hv3]; rfl
                unfold runInterleavedWith at hrun; dsimp only at hrun
                rw [hallow] at hrun; dsimp only at hrun
                cases hpl2 : planInterleavedLoop rt b2m16PureAddr64 st
                    (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).2 .empty
                    { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                      natOps := true, natAssumed := false } [] st.order with
                | none => rw [hpl2] at hrun; exact nomatch hrun
                | some ps2 =>
                  obtain ⟨pl2, st2⟩ := ps2; rw [hpl2] at hrun; dsimp only at hrun
                  have hrunS : runSteps PrimEnable.none (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
                      pl2 st2 = some res := hrun
                  have hst2Eq : st2 = steps := by
                    have hEq := (leafRunOfPrepared_compositional_eq .eval
                      (parseClaimHeader p.index.claim).validator rt st seeds
                      (by unfold runInterleavedWith; dsimp only; rw [hallow]; dsimp only; rw [hpl2]; exact hrun))
                    obtain ⟨_, st3, hpl3, _, hL3⟩ := hEq
                    rw [hLeaf] at hL3
                    have hS3 : st3 = steps := (congrArg LeafRunSpec.steps (Option.some.inj hL3)).symm
                    rw [hallow] at hpl3; rw [hpl2] at hpl3
                    exact (Prod.mk.inj (Option.some.inj hpl3)).2.trans hS3
                  subst hst2Eq
                  obtain ⟨hfaFull, _, hrcFull, hPrimFull, hMFull, hThmFull⟩ :=
                    runSteps_owned_multi_full V hNoAsm hrunS
                  exact EvalSound.checkEvalEnvPair_sound_semantic hMFull hfaFull hFindEq hrcFull hPrimFull
                    (fun cv v hf =>
                      have hT := hThmFull _ cv v hf
                      ⟨hT.1, hT.2.1⟩)
                    hver
              refine ⟨_, ?_, hHash, hk.symm, rfl, hinv, hwf, hFindEq, hRecsB, ?_, hExt,
                (fun _ => ⟨hv3, inAddr, outAddr, hSeedsEq, hver, hSeedIn, hSeedOut, hSemIfNoAsm,
                  (fun hM hfa hrc hpr htc =>
                    EvalSound.checkEvalEnvPair_sound_semantic hM hfa hFindEq hrc hpr htc hver)⟩),
                (fun h => nomatch h)⟩
              · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
                rw [hprep]; dsimp only; rw [hpk]; exact hLeaf
              · intro a ha
                rw [hSeedsEq] at ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl
                · exact hSeedIn
                · exact hSeedOut
      | binding =>
        rw [hk] at hver
        obtain ⟨hv3, pSpec, pBind, rt, st, ds, ev, preOk, ctx, env,
          hpSpec, hpSpecOk, hpSpecEq, hpBind, hpBindOk, hpBindRest, hLoadRt, hAllBound, _,
          hAllEqns, hCol, hBuild, hRun, hinv, hwf, hPrimNone, _, hFindEq, _, _, _, hNatOp,
          hModel, _, _, hSeeds, hShapes, hPE, hPEND, hPrV, hPrND⟩ :=
          PrimEqnsBridge.verifyBindingStore_semantic_bridge V hver
        have hRecsIn : LoadedEnvRecsInConsts st :=
          collectStoreFuel_preserves_recsInConsts loadedEnvRecsInConsts_default hCol
        have hPrepB : prepareBindingStore p.index (parseClaimHeader p.index.claim).validator
            (parseClaimHeader p.index.claim).rest =
            some (.selfContained rt st (nonInertBindingAddrs rt.bound) ds ev preOk) := by
          unfold prepareBindingStore
          rw [hv3]; dsimp only
          rw [hpSpec, hpSpecOk, hpSpecEq, addr64Eq_refl]
          rw [hpBind, hpBindOk, hpBindRest]; dsimp only
          rw [hLoadRt]; dsimp only
          rw [hAllBound]; dsimp only
          rw [hCol]; dsimp only
          rw [hBuild]; rfl
        obtain ⟨_, _, _, hLeaf⟩ :=
          leafRunOfPrepared_selfContained_eq .binding (parseClaimHeader p.index.claim).validator
            rt st (nonInertBindingAddrs rt.bound) ds ev preOk hRun
        obtain ⟨hinv', hwf', hFindEq', hExt⟩ :=
          leafRun_typing_ext V hRecsIn hBuild hLeaf
        refine ⟨_, ?_, hHash, hk.symm, rfl, hinv', hwf', hFindEq', hRecsIn, ?_, hExt,
          (fun h => nomatch h), fun _ => ?_⟩
        · unfold leafRun?; rw [hrc]; dsimp only; rw [hok]; dsimp only; rw [hk]; dsimp only
          rw [hPrepB]; exact hLeaf
        · intro a ha; exact Or.inr (seedsStored_sound_loaded hFindEq' hSeeds a ha)
        · exact ⟨hv3, (fun cis hm => by simp at hm), rfl, hPrimNone, hAllBound, hAllEqns,
            hShapes, hPE, hPEND, hNatOp, (fun pe => ⟨hPrV pe, hPrND pe⟩), hModel⟩
where
  addr64Eq_refl (w : Addr64) : addr64Eq w w = true := by
    rcases w with ⟨lo, hi⟩; cases lo; cases hi; simp [addr64Eq, digestWordsEq]

/-- **Self-contained specialization (`verify_leaf_fidelity_selfContained`):**
discharges `LeafBase V r Env.empty` unconditionally via `LeafBase.empty_selfContained`, yielding
`EnvModelTU V .verified r.env`, `EnvModelT V .verified r.env`, `Nonempty (Model V r.env)`,
`no_constant_of_False` / `no_constant_of_Empty`, strict `OwnedPublicFidelity r` (including uniform
single/mutual/nested inductive blocks), and all seed/eval/binding semantics with ZERO base-environment
hypotheses! -/
theorem verify_leaf_fidelity_selfContained (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : Addr64} {r : LeafRunSpec}
    (hver : verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1)
    (hRun : leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r)
    (hNoAsmSteps : ∀ cis, InterleavedStep.assumed cis ∉ r.steps)
    (hPrim : r.fin.prim = PrimEnable.none) :
    b2m16PureAddr64 p.claim = d ∧
    (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
    (∀ a ∈ r.seeds, LeafSeedStored r a) ∧
    OwnedPublicFidelity r ∧
    EnvModelTU V .verified r.env ∧
    EnvModelT V .verified r.env ∧
    Nonempty (Ix.Kernel.Model V r.env) ∧
    ((∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
     (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
    NoProjFnNames r.env ∧
    AuxOwnedByInd r.env ∧
    BasisClosed r.env ∧
    (r.kind = .eval → LeafEvalMeaning V r) ∧
    (r.kind = .binding → LeafBindingMeaning V r) := by
  have hKind : let hdr := parseClaimHeader p.claim
      hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding := by
    unfold leafRun? at hRun
    cases hrc : p.index.readClaim (addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
    | none => rw [hrc] at hRun; exact nomatch hRun
    | some bs =>
      rw [hrc] at hRun; dsimp only at hRun
      obtain ⟨rfl, _⟩ := readClaim_sound hrc
      cases hok : (parseClaimHeader p.index.claim).ok with
      | false => rw [hok] at hRun; exact nomatch hRun
      | true =>
        rw [hok] at hRun; dsimp only at hRun
        cases hk : (parseClaimHeader p.index.claim).kind with
        | check => exact Or.inl hk
        | checkEnv => exact Or.inr (Or.inl hk)
        | eval => exact Or.inr (Or.inr (Or.inl hk))
        | binding => exact Or.inr (Or.inr (Or.inr hk))
        | reveal | contains | retired | unknown => rw [hk] at hRun; exact nomatch hRun
  obtain ⟨r', hRun', hHash, _, _, _, _, hFindEq, _, hSeeds, hExtAll, hEval, hBind⟩ :=
    verify_leaf_fidelity V hver hKind
  rw [hRun'] at hRun; obtain rfl := Option.some.inj hRun
  have hBase := LeafBase.empty_selfContained V hNoAsmSteps hPrim
  obtain ⟨hNodup, _, hMU, hMT, hnpf, hAux, hBas, _, hPub, _⟩ := hExtAll Env.empty hBase
  have hNoAsm : r'.assumedConsts = [] := by
    unfold LeafRunSpec.assumedConsts
    have hNil : ∀ ss : List InterleavedStep,
        (∀ cis, InterleavedStep.assumed cis ∉ ss) →
        ss.flatMap (fun | .assumed cis => cis | .owned _ _ => []) = [] := by
      intro ss hss
      induction ss with
      | nil => rfl
      | cons s rest ih =>
        cases s with
        | assumed cis => exact absurd List.mem_cons_self (hss cis)
        | owned _ _ => exact ih (fun cis hm => hss cis (List.mem_cons_of_mem _ hm))
    exact hNil r'.steps hNoAsmSteps
  have hXeq : installIdempSpec (Env.empty (md := .anon)) r'.env.consts.reverse = r'.env :=
    installIdempSpec_empty_reverse hNodup
  rw [hXeq] at hMU hMT hnpf hAux hBas
  have ⟨⟨mp, _⟩, _⟩ := hMT
  exact ⟨hHash, hFindEq, hSeeds, publicFidelityFull_to_owned hNoAsm hPub, hMU, hMT,
    ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    ⟨fun ci hci hty => no_constant_of_False mp ci hci hty,
     fun ci hci hty => no_constant_of_Empty mp ci hci hty⟩,
    hnpf, hAux, hBas, hEval, hBind⟩

/-- **Concrete `VSet.{u}` self-contained leaf fidelity capstone (`verify_leaf_fidelity_selfContained_VSet`):**
instantiates `V := Ix.Kernel.VSet.{u}` via `Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`, eliminating
the abstract `[SetTheory V]` typeclass parameter. -/
theorem verify_leaf_fidelity_selfContained_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d : Addr64} {r : LeafRunSpec}
    (hver : verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1)
    (hRun : leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r)
    (hNoAsmSteps : ∀ cis, InterleavedStep.assumed cis ∉ r.steps)
    (hPrim : r.fin.prim = PrimEnable.none) :
    letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    b2m16PureAddr64 p.claim = d ∧
    (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
    (∀ a ∈ r.seeds, LeafSeedStored r a) ∧
    OwnedPublicFidelity r ∧
    EnvModelTU Ix.Kernel.VSet.{u} .verified r.env ∧
    EnvModelT Ix.Kernel.VSet.{u} .verified r.env ∧
    Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} r.env) ∧
    ((∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
     (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
    NoProjFnNames r.env ∧
    AuxOwnedByInd r.env ∧
    BasisClosed r.env ∧
    (r.kind = .eval → LeafEvalMeaning Ix.Kernel.VSet.{u} r) ∧
    (r.kind = .binding → LeafBindingMeaning Ix.Kernel.VSet.{u} r) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact verify_leaf_fidelity_selfContained Ix.Kernel.VSet.{u} hver hRun hNoAsmSteps hPrim

/-- **Concrete `VSet.{u}` `no-False` / `no-Empty` / `no-alias-False` fidelity corollary
(`verify_leaf_fidelity_no_False_VSet`):**
no accepted self-contained leaf (any kernel kind, arbitrary retired `p.advice`) can store a constant
inhabiting `False`, inhabiting `Empty`, or inhabiting an alias `P := False`. -/
theorem verify_leaf_fidelity_no_False_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d : Addr64} {r : LeafRunSpec}
    (hver : verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1)
    (hRun : leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r)
    (hNoAsmSteps : ∀ cis, InterleavedStep.assumed cis ∉ r.steps)
    (hPrim : r.fin.prim = PrimEnable.none) :
    (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
    (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const emptyName [] → False) ∧
    (∀ pName cvP hint ciT,
      r.env.find? pName = some (.defnInfo cvP (.const falseName []) hint) →
      cvP.levelParams = [] →
      ciT ∈ r.env.consts →
      ciT.toConstantVal.type = .const pName [] → False) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, _, _, ⟨⟨mp, _⟩, _⟩, ⟨hM⟩, _, _, _, _, _, _⟩ :=
    verify_leaf_fidelity_selfContained_VSet hΩ hver hRun hNoAsmSteps hPrim
  refine ⟨fun ci hci hty => no_constant_of_False mp ci hci hty,
          fun ci hci hty => no_constant_of_Empty mp ci hci hty,
          fun pName cvP hint ciT hfp hlps hciT htyT =>
            (no_model_of_alias_False Ix.Kernel.VSet.{u} hfp hlps hciT htyT).elim hM⟩

/-! ## Positive Non-Vacuity Control & Axiom Hygiene Fences -/

private def smokeEmptyRoleBytes : ByteList :=
  byteListOfNatList [0xE8, 0x03, 0x04, 0x00, 0x00]

private def smokePropDefBytes : ByteList :=
  byteListOfNatList [0xD0, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01, 0x00, 0x00]

private def smokeCheckParams : VerifyParams :=
  let roleAddr := b2m16PureAddr64 smokeEmptyRoleBytes
  let constAddr := b2m16PureAddr64 smokePropDefBytes
  let claim :=
    byteListAppend (byteListOfNatList [228, 4, 3])
      (prependAddr64 specDigest64
        (prependAddr64 roleAddr
          (.cons 0 (prependAddr64 constAddr (.cons 0 .nil)))))
  { claim
    consts := [(constAddr.lo, smokePropDefBytes)]
    roles := [(roleAddr.lo, smokeEmptyRoleBytes)] }

private def smokeCheckDigest : Addr64 :=
  b2m16PureAddr64 smokeCheckParams.claim

#guard verify smokeCheckParams
  smokeCheckDigest.lo.w0 smokeCheckDigest.lo.w1 smokeCheckDigest.lo.w2 smokeCheckDigest.lo.w3
  smokeCheckDigest.lo.w4 smokeCheckDigest.lo.w5 smokeCheckDigest.lo.w6 smokeCheckDigest.lo.w7
  smokeCheckDigest.hi.w0 smokeCheckDigest.hi.w1 smokeCheckDigest.hi.w2 smokeCheckDigest.hi.w3
  smokeCheckDigest.hi.w4 smokeCheckDigest.hi.w5 smokeCheckDigest.hi.w6 smokeCheckDigest.hi.w7 == 1

-- Negative control: tampering with the upper 256-bit half (`hi.w0 + 1`) is rejected!
#guard verify smokeCheckParams
  smokeCheckDigest.lo.w0 smokeCheckDigest.lo.w1 smokeCheckDigest.lo.w2 smokeCheckDigest.lo.w3
  smokeCheckDigest.lo.w4 smokeCheckDigest.lo.w5 smokeCheckDigest.lo.w6 smokeCheckDigest.lo.w7
  (smokeCheckDigest.hi.w0 + 1) smokeCheckDigest.hi.w1 smokeCheckDigest.hi.w2 smokeCheckDigest.hi.w3
  smokeCheckDigest.hi.w4 smokeCheckDigest.hi.w5 smokeCheckDigest.hi.w6 smokeCheckDigest.hi.w7 == 0

#guard (leafRun? smokeCheckParams.index
  smokeCheckDigest.lo.w0 smokeCheckDigest.lo.w1 smokeCheckDigest.lo.w2 smokeCheckDigest.lo.w3
  smokeCheckDigest.lo.w4 smokeCheckDigest.lo.w5 smokeCheckDigest.lo.w6 smokeCheckDigest.lo.w7
  smokeCheckDigest.hi.w0 smokeCheckDigest.hi.w1 smokeCheckDigest.hi.w2 smokeCheckDigest.hi.w3
  smokeCheckDigest.hi.w4 smokeCheckDigest.hi.w5 smokeCheckDigest.hi.w6 smokeCheckDigest.hi.w7).isSome == true

end IxCCAiur.IxVM.Fidelity

/-- info: 'IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity

/-- info: 'IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_selfContained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_selfContained

/-- info: 'IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_selfContained_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_selfContained_VSet

/-- info: 'IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_no_False_VSet
