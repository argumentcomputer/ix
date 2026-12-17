import IxCCAiur.IxVM.ConditionalSound

/-! # The verifier's modeled-block decision and the kernel's modeled route

The verifier consumes a channel-7 payload for a block, and the kernel checks an inductive
declaration with `checkModeledFO` exactly when `auxKey T .model` is installed for its type `T`
(`checkDeclTrieFinal`'s `.indDecl` arm). This file proves the direction that the executed
prior-model scan enforces: a type key the verifier collected from a block with a consumed payload
(`collectModeledTypeKeysLoop` over `st.modelRecBlocks`) has its model definition installed in
the kernel state at which any inductive declaration containing that type is checked
(`runCertifiedKernelTrie_modeled_of_consumed`).

- `declsHavePriorModelsLoop_prior`: the executed `allModeledBlocksHavePriorModels` scan puts a
  `.defnDecl` named `auxKey T .model` before every inductive declaration with a modeled type `T`.
- `checkDeclsTrieFinalLoop_defn_installed`: a kernel fold that accepts a `.defnDecl` keeps its
  name installed, and the trie agrees with the environment at every intermediate ceiling.

For the converse, the kernel's route test reduces to the declarations: the kernel never installs
a name of shape `auxKey _ .model` by itself, so a hit at a block names a declaration before it
(`runCertifiedKernelTrie_modelRoute_declared`). On the verifier side such a name is a
`modelKeys` override, and the loader creates `auxKey X .model` overrides only for the type,
constructor and recursor keys of a block whose payload it consumes
(`loadModelAdviceStore_modelEntry`). `route_agrees_on_accept` combines both directions, with the
step from "a declaration of `dsPre` declares `auxKey T .model`" to "the verifier collected `T`"
as its premise.
-/

namespace IxCCAiur.IxVM.RouteAgree

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify

/-! ## Verifier side -/

theorem indBlockHasPriorModelsInSeen_spec {mt seen : KeyTrie .anon Bool} :
    ∀ {block : List (ConstantInfo .anon)},
      indBlockHasPriorModelsInSeen mt seen block = true →
      ∀ cv caps, ConstantInfo.indInfo cv caps ∈ block → mt.contains cv.name = true →
        seen.contains (auxKey cv.name .model) = true
  | [], _, _, _, hm, _ => nomatch hm
  | ci :: rest, h, cv, caps, hm, hc => by
    cases ci
    case indInfo cv' caps' =>
      simp only [indBlockHasPriorModelsInSeen] at h
      rcases List.mem_cons.mp hm with he | hm'
      · cases he
        rw [hc] at h
        dsimp only at h
        split at h
        · assumption
        · exact nomatch h
      · cases hmt : mt.contains cv'.name with
        | false =>
          rw [hmt] at h
          exact indBlockHasPriorModelsInSeen_spec h cv caps hm' hc
        | true =>
          rw [hmt] at h
          dsimp only at h
          split at h
          · exact indBlockHasPriorModelsInSeen_spec h cv caps hm' hc
          · exact nomatch h
    all_goals
      simp only [indBlockHasPriorModelsInSeen] at h
      rcases List.mem_cons.mp hm with he | hm'
      · exact nomatch he
      · exact indBlockHasPriorModelsInSeen_spec h cv caps hm' hc

/-- **Models precede modeled blocks.** If the executed scan accepts `dsPre ++ .indDecl block nP
:: dsPost`, every type of `block` that the scan treats as modeled has a `.defnDecl` named
`auxKey T .model` in `dsPre`, or the name was already seen. -/
theorem declsHavePriorModelsLoop_prior {mt : KeyTrie .anon Bool} {block : List (ConstantInfo .anon)}
    {nP : Nat} {dsPost : List (Declaration .anon)} :
    ∀ (dsPre : List (Declaration .anon)) {seen : KeyTrie .anon Bool}, seen.WF →
      declsHavePriorModelsLoop mt seen (dsPre ++ .indDecl block nP :: dsPost) = true →
      ∀ cv caps, ConstantInfo.indInfo cv caps ∈ block → mt.contains cv.name = true →
        seen.contains (auxKey cv.name .model) = true ∨
        ∃ cvD v h, Declaration.defnDecl cvD v h ∈ dsPre ∧ cvD.name = auxKey cv.name .model
  | [], _, _, h, cv, caps, hm, hc => by
    simp only [List.nil_append, declsHavePriorModelsLoop] at h
    split at h
    · exact Or.inl (indBlockHasPriorModelsInSeen_spec ‹_› cv caps hm hc)
    · exact nomatch h
  | d :: dsPre, seen, hwf, h, cv, caps, hm, hc => by
    simp only [List.cons_append, declsHavePriorModelsLoop] at h
    cases d
    case defnDecl cvD v hint =>
      dsimp only at h
      rcases declsHavePriorModelsLoop_prior dsPre (KeyTrie.WF_insert hwf cvD.name true) h
          cv caps hm hc with hs | ⟨cvD', v', h', hmem, hn⟩
      · rw [KeyTrie.contains_insert hwf] at hs
        rcases Bool.or_eq_true_iff.mp hs with he | hs'
        · exact Or.inr ⟨cvD, v, hint, List.mem_cons_self, (beq_iff_eq.mp he).symm⟩
        · exact Or.inl hs'
      · exact Or.inr ⟨cvD', v', h', List.mem_cons_of_mem _ hmem, hn⟩
    case indDecl blk nP' =>
      dsimp only at h
      split at h
      · rcases declsHavePriorModelsLoop_prior dsPre hwf h cv caps hm hc with hs | ⟨cvD', v', h', hmem, hn⟩
        · exact Or.inl hs
        · exact Or.inr ⟨cvD', v', h', List.mem_cons_of_mem _ hmem, hn⟩
      · exact nomatch h
    all_goals
      dsimp only at h
      rcases declsHavePriorModelsLoop_prior dsPre hwf h cv caps hm hc with hs | ⟨cvD', v', h', hmem, hn⟩
      · exact Or.inl hs
      · exact Or.inr ⟨cvD', v', h', List.mem_cons_of_mem _ hmem, hn⟩

theorem collectModeledTypeKeysLoop_empty (rt : WRoleTable) (H : ByteList → DigestWords)
    (st : LoadedEnv) (hE : st.modelRecBlocks = .empty) :
    ∀ (acc : KeyTrie .anon Bool) (order : List DigestWords),
      collectModeledTypeKeysLoop rt H st acc order = acc
  | _, [] => rfl
  | acc, a :: rest => by
    have hlk : addrDigestLookup st.modelRecBlocks a = none := by rw [hE]; rfl
    simp only [collectModeledTypeKeysLoop, hlk]
    exact collectModeledTypeKeysLoop_empty rt H st hE acc rest

theorem buildDeclsFromLoaded_priorModels {rt : WRoleTable} {H : ByteList → DigestWords}
    {st : LoadedEnv} {ds : List (Declaration .anon)} {ev : Evidences .anon} {pre : Bool}
    (h : buildDeclsFromLoaded rt H st = some (ds, ev, pre)) :
    allModeledBlocksHavePriorModels rt H st ds = true := by
  unfold buildDeclsFromLoaded at h
  cases hb : buildDeclsFromLoaded.buildList rt H st .empty [] true false st.order with
  | none => rw [hb] at h; exact nomatch h
  | some r =>
    obtain ⟨restDs, pRest⟩ := r
    rw [hb] at h
    dsimp only at h
    cases ha : allModeledBlocksHavePriorModels rt H st restDs with
    | false => rw [ha] at h; exact nomatch h
    | true =>
      rw [ha] at h
      dsimp only at h
      suffices hds : ds = restDs by rw [hds]; exact ha
      revert h
      generalize (!effPreForDecls pRest (resolveEvEntries rt H st rt.evidence).2 restDs &&
        anyOwnedHasBinders st st.order) = b
      intro h
      cases b with
      | false => cases h; rfl
      | true =>
        dsimp only at h
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (cases h; rfl)

/-- A type key the verifier collected as modeled has a `.defnDecl` named `auxKey T .model`
before every inductive declaration of `buildDeclsFromLoaded` that contains `T`. -/
theorem buildDeclsFromLoaded_model_before {rt : WRoleTable} {H : ByteList → DigestWords}
    {st : LoadedEnv} {ds : List (Declaration .anon)} {ev : Evidences .anon} {pre : Bool}
    (hBuild : buildDeclsFromLoaded rt H st = some (ds, ev, pre))
    {dsPre dsPost : List (Declaration .anon)} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hSplit : ds = dsPre ++ .indDecl block nP :: dsPost)
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} (hT : ConstantInfo.indInfo cvT caps ∈ block)
    (hMod : (collectModeledTypeKeysLoop rt H st KeyTrie.empty st.order).contains cvT.name = true) :
    ∃ cvD v h, Declaration.defnDecl cvD v h ∈ dsPre ∧ cvD.name = auxKey cvT.name .model := by
  have hPrior := buildDeclsFromLoaded_priorModels hBuild
  unfold allModeledBlocksHavePriorModels at hPrior
  cases hE : addrDigestTrieIsEmpty st.modelRecBlocks with
  | true =>
    have hEmpty : st.modelRecBlocks = .empty := by
      cases hm : st.modelRecBlocks <;> rw [hm] at hE <;> first | rfl | exact nomatch hE
    rw [collectModeledTypeKeysLoop_empty rt H st hEmpty, KeyTrie.contains_empty] at hMod
    exact nomatch hMod
  | false =>
    rw [hE] at hPrior
    dsimp only at hPrior
    rw [hSplit] at hPrior
    rcases declsHavePriorModelsLoop_prior dsPre KeyTrie.WF_empty hPrior cvT caps hT hMod with
      hs | hd
    · rw [KeyTrie.contains_empty] at hs
      exact nomatch hs
    · exact hd

/-! ## Verifier side: the model-name overrides channel 7 creates

`modelKeys` entries are created only by the channel-7 insert functions. Among them, only
`insertSimpleModels` (types and constructors) and the recursor step of `insertRecAndIotaModels`
create a key of shape `auxKey X .model`; the ι, projection and projection-ι entries carry other
derived shapes. -/

/-- An entry of `insertSimpleModels acc ks as` is an entry of `acc` or keys the model name of
one of `ks`. -/
theorem insertSimpleModels_entry :
    ∀ {acc acc' : AddrModelTrie} {ks : List (Key .anon)} {as : List DigestWords},
      insertSimpleModels acc ks as = some acc' →
      ∀ a e, addrModelLookup acc' a = some e →
        addrModelLookup acc a = some e ∨ ∃ k ∈ ks, e.key = auxKey k .model
  | _, _, [], [], h, _, _, he => by cases h; exact Or.inl he
  | _, _, [], _ :: _, h, _, _, _ => nomatch h
  | _, _, _ :: _, [], h, _, _, _ => nomatch h
  | acc, _, k :: _, b :: _, h, a, e, he => by
    unfold insertSimpleModels at h
    dsimp only at h
    split at h
    · exact nomatch h
    rcases insertSimpleModels_entry h a e he with h1 | ⟨k', hk', hkey⟩
    · rcases VerifySemantics.addrModelLookup_insert_mem acc a b _ h1 with ⟨-, rfl⟩ | h2
      · exact Or.inr ⟨k, List.mem_cons_self, rfl⟩
      · exact Or.inl h2
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hkey⟩

theorem insertOneRecIotas_entry {rKey : Key .anon} {isLarge : Bool} {indLvls : Nat} :
    ∀ {j rem : Nat} {acc acc' : AddrModelTrie} {iotas rest : List DigestWords},
      insertOneRecIotas acc rKey isLarge indLvls j rem iotas = some (acc', rest) →
      ∀ a e, addrModelLookup acc' a = some e →
        addrModelLookup acc a = some e ∨ e.key.isModelSuffix = false
  | _, 0, _, _, _, _, h, _, _, he => by cases h; exact Or.inl he
  | _, _ + 1, _, _, [], _, h, _, _, _ => nomatch h
  | _, _ + 1, acc, _, b :: _, _, h, a, e, he => by
    unfold insertOneRecIotas at h
    split at h
    · exact nomatch h
    rcases insertOneRecIotas_entry h a e he with h1 | h1
    · rcases VerifySemantics.addrModelLookup_insert_mem acc a b _ h1 with ⟨-, rfl⟩ | h2
      · exact Or.inr rfl
      · exact Or.inl h2
    · exact Or.inr h1

/-- An entry of `insertRecAndIotaModels` is an entry of `acc`, keys the model name of one of
the recursor keys `ms`, or has no model shape. -/
theorem insertRecAndIotaModels_entry {indLvls : Nat} :
    ∀ {acc acc' : AddrModelTrie} {ms : List ModelRecMeta} {rms iotas : List DigestWords},
      insertRecAndIotaModels acc indLvls ms rms iotas = some acc' →
      ∀ a e, addrModelLookup acc' a = some e →
        addrModelLookup acc a = some e ∨ (∃ m ∈ ms, e.key = auxKey m.key .model) ∨
          e.key.isModelSuffix = false
  | _, _, [], [], [], h, _, _, he => by cases h; exact Or.inl he
  | _, _, [], _ :: _, _, h, _, _, _ => nomatch h
  | _, _, [], [], _ :: _, h, _, _, _ => nomatch h
  | _, _, _ :: _, [], _, h, _, _, _ => nomatch h
  | acc, _, m :: _, rm :: _, iotas, h, a, e, he => by
    unfold insertRecAndIotaModels at h
    dsimp only at h
    split at h
    · exact nomatch h
    cases h1 : insertOneRecIotas
        (addrModelInsert acc rm { key := auxKey m.key .model, remapLarge := m.isLarge, indLvls := indLvls })
        m.key m.isLarge indLvls 0 m.numRules iotas with
    | none => rw [h1] at h; exact nomatch h
    | some q =>
      obtain ⟨acc2, restIotas⟩ := q
      rw [h1] at h
      dsimp only at h
      rcases insertRecAndIotaModels_entry h a e he with h2 | ⟨m', hm', hkey⟩ | h2
      · rcases insertOneRecIotas_entry h1 a e h2 with h3 | h3
        · rcases VerifySemantics.addrModelLookup_insert_mem acc a rm _ h3 with ⟨-, rfl⟩ | h4
          · exact Or.inr (Or.inl ⟨m, List.mem_cons_self, rfl⟩)
          · exact Or.inl h4
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl ⟨m', List.mem_cons_of_mem _ hm', hkey⟩)
      · exact Or.inr (Or.inr h2)

theorem insertProjModelPairsAux_entry {tKey : Key .anon} :
    ∀ {i : Nat} {acc acc' : AddrModelTrie} {ps : List DigestWords},
      insertProjModelPairsAux acc tKey i ps = some acc' →
      ∀ a e, addrModelLookup acc' a = some e →
        addrModelLookup acc a = some e ∨ e.key.isModelSuffix = false
  | _, _, _, [], h, _, _, he => by cases h; exact Or.inl he
  | _, _, _, [_], h, _, _, _ => nomatch h
  | i, acc, _, pAddr :: ioAddr :: _, h, a, e, he => by
    unfold insertProjModelPairsAux at h
    split at h
    · exact nomatch h
    dsimp only at h
    split at h
    · exact nomatch h
    rcases insertProjModelPairsAux_entry h a e he with h1 | h1
    · rcases VerifySemantics.addrModelLookup_insert_mem _ a ioAddr _ h1 with ⟨-, rfl⟩ | h2
      · exact Or.inr rfl
      · rcases VerifySemantics.addrModelLookup_insert_mem acc a pAddr _ h2 with ⟨-, rfl⟩ | h3
        · exact Or.inr rfl
        · exact Or.inl h3
    · exact Or.inr h1

theorem insertProjModelsLoop_entry {c : WConstant} :
    ∀ {acc acc' : AddrModelTrie} {typeKeys : List (Key .anon)} {ms : List WMutConst}
      {tail : ByteList},
      insertProjModelsLoop c acc typeKeys ms tail = some acc' →
      ∀ a e, addrModelLookup acc' a = some e →
        addrModelLookup acc a = some e ∨ e.key.isModelSuffix = false
  | _, _, _, _, .nil, h, _, _, he => by
    unfold insertProjModelsLoop at h; cases h; exact Or.inl he
  | _, _, _, [], .cons _ _, h, _, _, he => by
    unfold insertProjModelsLoop at h; cases h; exact Or.inl he
  | _, _, typeKeys, m :: _, .cons _ _, h, a, e, he => by
    unfold insertProjModelsLoop at h
    cases m with
    | defn _ => exact insertProjModelsLoop_entry h a e he
    | recr _ => exact insertProjModelsLoop_entry h a e he
    | indc _ =>
      cases typeKeys with
      | nil => cases h; exact Or.inl he
      | cons tKey _ =>
        dsimp only at h
        split at h
        · exact insertProjModelsLoop_entry h a e he
        · split at h
          · cases h; exact Or.inl he
          · cases hp : insertProjModelPairsAux _ tKey 0 _ with
            | none => rw [hp] at h; exact nomatch h
            | some acc1 =>
              rw [hp] at h
              dsimp only at h
              rcases insertProjModelsLoop_entry h a e he with h1 | h1
              · exact insertProjModelPairsAux_entry hp a e h1
              · exact Or.inr h1

theorem recordLoadedConst_modelKeys' (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).modelKeys = st.modelKeys := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> rfl

/-- **The loader's model names.** After one `loadModelAdviceStore` step for `blockAddr`, every
`modelKeys` entry keyed `auxKey X .model` was already present, or was inserted while consuming
the channel-7 payload of the `.muts` block at `blockAddr`, which the step records in
`modelRecBlocks`; then `X` is one of that block's type or constructor keys, or one of the keys
of the recursor block the payload names. -/
theorem loadModelAdviceStore_modelEntry {s : Store} {rt : WRoleTable} {blockAddr : DigestWords}
    {st : LoadedEnv} {asmSet : AddrNatTrie} {a : DigestWords} {e : ModelKeyEntry} {X : Key .anon}
    (hlk : addrModelLookup (loadModelAdviceStore s rt blockAddr st asmSet).st.modelKeys a = some e)
    (hX : e.key = auxKey X .model) :
    addrModelLookup st.modelKeys a = some e ∨
    ∃ (lc : LoadedConst) (ms : List WMutConst) (recBlock : DigestWords) (recC : WConstant)
      (indLvls : Nat) (recMetas : List ModelRecMeta) (mrb : AddrDigestTrie),
      constTrieLookup st.consts blockAddr = some lc ∧ lc.c.info = .muts ms ∧
      (loadModelAdviceStore s rt blockAddr st asmSet).st.modelRecBlocks =
        addrDigestInsert mrb blockAddr recBlock ∧
      collectRecBlockMeta rt blake3PureWords recBlock indLvls recC = some recMetas ∧
      (X ∈ (collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms).1 ∨
       X ∈ (collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms).2 ∨
       ∃ m ∈ recMetas, X = m.key) := by
  have hms : e.key.isModelSuffix = true := by rw [hX]; rfl
  revert hlk
  generalize hres : loadModelAdviceStore s rt blockAddr st asmSet = res
  intro hlk
  unfold loadModelAdviceStore at hres
  dsimp only at hres
  cases hlkBlk : constTrieLookup st.consts blockAddr with
  | none => rw [hlkBlk] at hres; subst hres; exact Or.inl hlk
  | some lc =>
    rw [hlkBlk] at hres; dsimp only at hres
    cases hinfoBlk : lc.c.info with
    | muts ms =>
      rw [hinfoBlk] at hres; dsimp only at hres
      rcases hmod : blockIsModeled blake3PureWords st blockAddr lc.c ms with _ | (_ | _)
      · rw [hmod] at hres; subst hres; exact Or.inl hlk
      · rw [hmod] at hres; subst hres; exact Or.inl hlk
      · rw [hmod] at hres; dsimp only at hres
        cases hnd : (wMutConstsNoDefn ms && !mutsHasRecr ms) with
        | false => rw [hnd] at hres; subst hres; exact Or.inl hlk
        | true =>
        rw [hnd] at hres; dsimp only at hres
        cases hreadAdv : s.readAdvice blockAddr with
        | none => rw [hreadAdv] at hres; subst hres; exact Or.inl hlk
        | some payloadBytes =>
          rw [hreadAdv] at hres
          cases payloadBytes with
          | nil => subst hres; exact Or.inl hlk
          | cons b bs =>
            dsimp only at hres
            cases hHeadOk : (parseModelPayloadHead (.cons b bs)).ok with
            | false => rw [hHeadOk] at hres; subst hres; exact Or.inl hlk
            | true =>
              rw [hHeadOk] at hres; dsimp only at hres
              split at hres
              · subst hres; exact Or.inl hlk
              rename_i recC st1 recDeps hrecLoad
              have hmk1Eq : st1.modelKeys = st.modelKeys := by
                repeat' split at hrecLoad
                all_goals cases hrecLoad
                all_goals first
                  | rfl
                  | exact recordLoadedConst_modelKeys' _ _
              split at hres
              · subst hres; exact Or.inl hlk
              split at hres
              · subst hres; exact Or.inl hlk
              split at hres
              · subst hres; exact Or.inl hlk
              split at hres
              · subst hres; exact Or.inl hlk
              cases hFirst : findFirstIndc 0 ms with
              | none => rw [hFirst] at hres; subst hres; exact Or.inl hlk
              | some firstPair =>
                rw [hFirst] at hres; dsimp only at hres
                cases hMetas : collectRecBlockMeta rt blake3PureWords
                    (parseModelPayloadHead (.cons b bs)).recBlock firstPair.2.lvls recC with
                | none => rw [hMetas] at hres; subst hres; exact Or.inl hlk
                | some recMetas =>
                  rw [hMetas] at hres; dsimp only at hres
                  split at hres
                  · subst hres; exact Or.inl hlk
                  split at hres
                  · subst hres; exact Or.inl hlk
                  split at hres
                  · subst hres; exact Or.inl hlk
                  rename_i mk1 hmk1
                  split at hres
                  · subst hres; exact Or.inl hlk
                  rename_i mk2 hmk2
                  split at hres
                  · subst hres; exact Or.inl hlk
                  rename_i mk3 hmk3
                  split at hres
                  · subst hres; exact Or.inl hlk
                  rename_i mk4 hmk4
                  subst hres
                  have hkeyEq : ∀ {k : Key .anon}, e.key = auxKey k .model → X = k := by
                    intro k hk
                    have h0 := hX.symm.trans hk
                    unfold auxKey at h0
                    injection h0
                  cases hRS : noRoleBoundInModelKeys mk4 rt.bound with
                  | false =>
                    simp only [hRS] at hlk
                    rw [hmk1Eq] at hlk
                    exact Or.inl hlk
                  | true =>
                    simp only [hRS] at hlk
                    have hcases : addrModelLookup st.modelKeys a = some e ∨
                        (X ∈ (collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms).1 ∨
                         X ∈ (collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms).2 ∨
                         ∃ m ∈ recMetas, X = m.key) := by
                      rcases insertProjModelsLoop_entry hmk4 a e hlk with h3 | h3
                      · rcases insertRecAndIotaModels_entry hmk3 a e h3 with h2 | ⟨m, hm, hk⟩ | h2
                        · rcases insertSimpleModels_entry hmk2 a e h2 with h1 | ⟨k, hk, hkey⟩
                          · rcases insertSimpleModels_entry hmk1 a e h1 with h0 | ⟨k, hk, hkey⟩
                            · rw [hmk1Eq] at h0
                              exact Or.inl h0
                            · exact Or.inr (Or.inl (hkeyEq hkey ▸ hk))
                          · exact Or.inr (Or.inr (Or.inl (hkeyEq hkey ▸ hk)))
                        · exact Or.inr (Or.inr (Or.inr ⟨m, hm, hkeyEq hk⟩))
                        · rw [h2] at hms
                          exact nomatch hms
                      · rw [h3] at hms
                        exact nomatch hms
                    rcases hcases with h0 | hx
                    · exact Or.inl h0
                    · exact Or.inr ⟨lc, ms, _, recC, _, recMetas, _, rfl, hinfoBlk, rfl, hMetas, hx⟩
    | defn _ | axio _ | quot _ | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfoBlk] at hres; subst hres; exact Or.inl hlk

/-! ## Kernel side -/

/-- Syntactic fold invariants of `checkDeclsTrieFinalLoop`: the trie agrees with the
environment at the reached ceiling, lookups only grow, and every accepted `.defnDecl` is
installed under its name. -/
theorem checkDeclsTrieFinalLoop_defn_installed {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie → ctx.trie.WF → EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' → FinalCapsMatch ctx env → StoreInv env →
      RecCtorsResolved env → NatOpGuardInv env → PrimEnableValidND ctx.prim env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ EnvAgree ctx.trie limit' env' ∧
      (∀ k c, env.find? k = some c → env'.find? k = some c) ∧
      (∀ cv v h, Declaration.defnDecl cv v h ∈ ds → (env'.find? cv.name).isSome = true)
  | [], ctx, ctx', limit, limit', env, env', _, _, hag, _, _, _, _, _, _, h => by
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, hag, fun _ _ hf => hf, fun _ _ _ hm => nomatch hm⟩
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hwfT, hag, hnlaEnd, hcaps, hS, hrc,
      hnop, hprim, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hchk] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hchk] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      obtain ⟨_, hp1, _, hag1, hcaps1, hrc1, hpres1, hstep1⟩ :=
        checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
      have hS1 : StoreInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hS
        · exact declRunJ_preserves_storeInv_rulesJND hS hrun
      have hnop1 : NatOpGuardInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hnop
        · exact declRunJ_preserves_natOpGuardInv hnop hrun
      have hprim1 : PrimEnableValidND ctx1.prim env1 := by
        rw [hp1]
        rcases hstep1 with rfl | hrun
        · exact hprim
        · exact hprim.weaken_thmBlind (EnvExtThmBlind.of_envExt (declRunJ_envExt_routes hrun)) hpres1
      have hmono1 : ∀ k c, env.find? k = some c → env1.find? k = some c := by
        intro k c hf
        rcases hstep1 with rfl | hrun
        · exact hf
        · exact (declRunJ_envExt_routes hrun).find hf
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨ht2, hag2, hmono2, hdefs2⟩ :=
        checkDeclsTrieFinalLoop_defn_installed hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1
          hprim1 h
      refine ⟨ht2.trans ht1, ht1 ▸ hag2, fun k c hf => hmono2 k c (hmono1 k c hf), ?_⟩
      intro cv v hint hmem
      rcases List.mem_cons.mp hmem with he | hmem'
      · subst he
        obtain ⟨_, _, _, _, hf⟩ :=
          checkDeclTrieFinal_stores_defn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
        rw [hmono2 _ _ hf]
        rfl
      · exact hdefs2 cv v hint hmem'

/-- **Verifier-modeled implies kernel-modeled.** Let `buildDeclsFromLoaded` produce `ds`, and
let the certified kernel accept `ds`. For every inductive declaration of `ds` and every type
`T` of its block that the verifier collected as modeled (a type key of a block with a consumed
channel-7 payload), the kernel state `s` reached just before that declaration has
`auxKey T .model` installed. So the kernel's route test at that declaration
(`indexedFind? s.trie s.limit (auxKey T .model)`) selects `checkModeledFO` whenever `T` is the
block's head type. -/
theorem runCertifiedKernelTrie_modeled_of_consumed {rt : WRoleTable}
    {H : ByteList → DigestWords} {st : LoadedEnv} {ds : List (Declaration .anon)}
    {ev : Evidences .anon} {pre : Bool}
    (hBuild : buildDeclsFromLoaded rt H st = some (ds, ev, pre))
    {preK : Bool} {evK : Evidences .anon} {res : FinalEnv .anon × Env .anon}
    (hRun : runCertifiedKernelTrie preK evK ds = some res)
    {dsPre dsPost : List (Declaration .anon)} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hSplit : ds = dsPre ++ .indDecl block nP :: dsPost)
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} (hT : ConstantInfo.indInfo cvT caps ∈ block)
    (hMod : (collectModeledTypeKeysLoop rt H st KeyTrie.empty st.order).contains cvT.name = true) :
    ∃ (planned : List (ConstantInfo .anon)) (s fin : FinalEnv .anon × Nat × Env .anon),
      planDeclsFinalFrom preK KeyTrie.empty Env.empty ds = some planned ∧
      checkDeclsTrieFinalLoop claimKernelFuel preK evK
        (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
          (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length,
          (Env.empty : Env .anon).consts.length, Env.empty) dsPre = .ok s ∧
      checkDeclsTrieFinalLoop claimKernelFuel preK evK s (.indDecl block nP :: dsPost) = .ok fin ∧
      (indexedFind? s.1.trie s.2.1 (auxKey cvT.name .model)).isSome = true := by
  obtain ⟨cvD, v, hint, hmemD, hnD⟩ := buildDeclsFromLoaded_model_before hBuild hSplit hT hMod
  unfold runCertifiedKernelTrie at hRun
  cases hp : planDeclsFinalFrom preK KeyTrie.empty Env.empty ds with
  | none => rw [hp] at hRun; exact nomatch hRun
  | some planned =>
    rw [hp] at hRun
    dsimp only at hRun
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel preK evK planned ds with
    | error _ => rw [hc] at hRun; exact nomatch hRun
    | ok r =>
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hc
      dsimp only at hc
      by_cases hrcOk : addedRecCtorsOkIdx (mkFinalTrieFrom Env.empty planned)
          (Env.empty : Env .anon).consts.length (Env.empty : Env .anon).consts = true
      case neg => simp [hrcOk] at hc
      simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel preK evK
          (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
            (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length,
            (Env.empty : Env .anon).consts.length, Env.empty) ds with
      | error _ => rw [hl] at hc; exact nomatch hc
      | ok fin =>
        obtain ⟨ctx1, limit1, env1⟩ := fin
        rw [hl] at hc
        dsimp only at hc
        split at hc
        case isFalse => exact nomatch hc
        case isTrue hlim =>
        have hlimEq : limit1 = (Env.empty : Env .anon).consts.length + planned.length :=
          Nat.eq_of_beq_eq_true hlim
        rw [hSplit] at hl
        obtain ⟨s, hs, hrest⟩ := (checkDeclsTrieFinalLoop_append _ _ _ _ _ _ _).mp hl
        refine ⟨planned, s, (ctx1, limit1, env1), rfl, hs, hrest, ?_⟩
        obtain ⟨sctx, slim, senv⟩ := s
        have hinv := mkFinalTrieFrom_inv (Env.empty : Env .anon) planned
        have hwfT := mkFinalTrieFrom_wf (Env.empty : Env .anon) planned
        have hag0 := mkFinalTrieFrom_agree (Env.empty : Env .anon) planned
        have hcaps0 :=
          FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO (Env.empty : Env .anon).consts) hag0
        have hrc0 : RecCtorsResolved (Env.empty : Env .anon) :=
          RecCtorsResolved.of_added hag0 RecCtorsResolved.empty (List.append_nil _).symm
            (fun _ hk => nomatch hk) hrcOk
        have hnlaEnd : NoLateAux (mkFinalTrieFrom (Env.empty : Env .anon) planned) limit1 :=
          NoLateAux.of_bound (fun _ _ _ hf =>
            hlimEq ▸ mkFinalTrieFrom_bound (Env.empty : Env .anon) planned hf)
        have hinvS : FinalTrieInv (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
            (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length).trie := hinv
        obtain ⟨htS, _, hnlaS⟩ := checkDeclsTrieFinalLoop_noLateAux hinvS hs
        have hnlaSlim : NoLateAux (mkFinalTrieFrom (Env.empty : Env .anon) planned) slim := by
          have h1 := (checkDeclsTrieFinalLoop_noLateAux (htS ▸ hinvS) hrest).2.2
          rw [htS] at h1
          exact h1 hnlaEnd
        obtain ⟨htS', hagS, _, hdefsS⟩ :=
          checkDeclsTrieFinalLoop_defn_installed hinvS hwfT hag0 hnlaSlim hcaps0 StoreInv.empty hrc0
            NatOpGuardInv.empty (PrimEnableValidND.none _) hs
        dsimp only
        rw [htS', hagS, ← hnD]
        exact hdefsS cvD v hint hmemD

/-! ## Kernel side: model names are declared names -/

/-- Every name of shape `auxKey _ .model` present in `env'` is present in `env` or is one of
`ns`. -/
def ModelGrow (ns : List (Key .anon)) (env env' : Env .anon) : Prop :=
  ∀ k, k.isModelSuffix = true → (env'.find? k).isSome = true →
    (env.find? k).isSome = true ∨ k ∈ ns

theorem ModelGrow.refl (ns : List (Key .anon)) (env : Env .anon) : ModelGrow ns env env :=
  fun _ _ h => Or.inl h

theorem ModelGrow.mono {ns ns' : List (Key .anon)} {env env' : Env .anon}
    (hs : ∀ k ∈ ns, k ∈ ns') (h : ModelGrow ns env env') : ModelGrow ns' env env' := by
  intro k hk hf
  rcases h k hk hf with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (hs k h1)

theorem ModelGrow.trans {ns ns' : List (Key .anon)} {env₁ env₂ env₃ : Env .anon}
    (h₁ : ModelGrow ns env₁ env₂) (h₂ : ModelGrow ns' env₂ env₃) :
    ModelGrow (ns ++ ns') env₁ env₃ := by
  intro k hk hf
  rcases h₂ k hk hf with h | h
  · rcases h₁ k hk h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (List.mem_append_left _ h')
  · exact Or.inr (List.mem_append_right _ h)

theorem ModelGrow.trans' {ns : List (Key .anon)} {env₁ env₂ env₃ : Env .anon}
    (h₁ : ModelGrow ns env₁ env₂) (h₂ : ModelGrow ns env₂ env₃) : ModelGrow ns env₁ env₃ :=
  (h₁.trans h₂).mono fun _ hk => (List.mem_append.mp hk).elim id id

theorem ModelGrow.cons {ns : List (Key .anon)} {env : Env .anon} {c : ConstantInfo .anon}
    (hc : c.name.isModelSuffix = false ∨ c.name ∈ ns) : ModelGrow ns env ⟨c :: env.consts⟩ := by
  intro k hk hf
  rw [Env.find?_cons] at hf
  split at hf
  · rename_i he
    subst he
    rcases hc with hc | hc
    · rw [hc] at hk; exact nomatch hk
    · exact Or.inr hc
  · exact Or.inl hf

theorem checkStructProjTable_shape {T C : Key .anon} {lps : List LevelParam} {nP nF : Nat}
    {resSort : Level} {guards : List Level} {off : Nat} {cvCa : ConstantVal .anon}
    {env env₂ : Env .anon}
    (h : checkStructProjTable (m := CheckM .anon) T C lps nP nF resSort guards off cvCa env =
      .ok env₂) :
    ∃ tbl : ProjTable .anon, env₂ = ⟨.projInfo tbl :: env.consts⟩ := by
  unfold checkStructProjTable unwrapOr at h
  cases hb : structProjBodies T nP nF cvCa.type with
  | none => simp [hb] at h; exact nomatch h
  | some bodies =>
    simp [hb] at h
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
      · cases h
    · cases h

theorem checkNativeTable_modelGrow {ns : List (Key .anon)} {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)} {env env₂ : Env .anon}
    (h : checkNativeTable (m := CheckM .anon) p ctorsA sortss env = .ok env₂) :
    ModelGrow ns env env₂ := by
  unfold checkNativeTable at h
  split at h
  · split at h
    · obtain ⟨tbl, rfl⟩ := checkStructProjTable_shape h
      exact ModelGrow.cons (Or.inl rfl)
    · cases h; exact ModelGrow.refl ns env
  · cases h; exact ModelGrow.refl ns env

theorem ModelGrow.consSumCtors {ns : List (Key .anon)} (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (env : Env .anon),
      (∀ c ∈ cs, c.1.name ∈ ns) → ModelGrow ns env (consSumCtors nP cs env)
  | [], env, _ => ModelGrow.refl ns env
  | c :: cs, _, h =>
    (ModelGrow.cons (c := .ctorInfo c.1 nP c.2) (Or.inr (h c List.mem_cons_self))).trans'
      (ModelGrow.consSumCtors nP cs _ fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem declsA_noModel (k : BasisKind) :
    (k.declsA (md := .anon)).all (fun ci => !ci.name.isModelSuffix) = true := by
  cases k <;> rfl

theorem basisInstallRun_modelGrow {ns : List (Key .anon)} :
    ∀ (env : Env .anon) (l : List (ConstantInfo .anon)) (env₂ : Env .anon),
      (∀ ci ∈ l, ci.name.isModelSuffix = false) → BasisInstallRun env l env₂ →
      ModelGrow ns env env₂
  | _, [], env₂, _, h => by subst h; exact ModelGrow.refl ns env₂
  | _, ci :: rest, env₂, hl, h =>
    (ModelGrow.cons (Or.inl (hl ci List.mem_cons_self))).trans'
      (basisInstallRun_modelGrow _ rest env₂ (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h.2)

theorem declBasisRun_modelGrow {ns : List (Key .anon)} {env env₂ : Env .anon} {kind : BasisKind}
    (h : DeclBasisRun env kind env₂) : ModelGrow ns env env₂ :=
  basisInstallRun_modelGrow env _ env₂ (fun ci hci => by
    have h1 := List.all_eq_true.mp (declsA_noModel kind) ci hci
    simpa using h1) h.2

theorem memberValRunJ_noModel {J : Judgements .anon} {env' : Env .anon}
    {bn : List (Key .anon)} {cv cvA : ConstantVal .anon} (h : MemberValRunJ J env' bn cv cvA) :
    cvA.name.isModelSuffix = false := by
  obtain ⟨_, _, _, hms, _⟩ := h
  exact hms

theorem indMembersRunJ_modelGrow {J : Judgements .anon} {bn : List (Key .anon)}
    {caps : IndCaps .anon} {ns : List (Key .anon)} :
    ∀ (env' : Env .anon) (l : List (ConstantInfo .anon)) (env₂ : Env .anon),
      IndMembersRunJ J bn caps env' l env₂ → ModelGrow ns env' env₂
  | env', [], env₂, h => by
    have h' : env₂ = env' := h
    subst h'
    exact ModelGrow.refl ns _
  | env', ci :: rest, env₂, h => by
    obtain ⟨cvA, hm, hrest⟩ := h
    have hms := memberValRunJ_noModel hm
    cases ci with
    | indInfo cv caps' =>
      exact (ModelGrow.cons (c := .indInfo cvA caps) (Or.inl hms)).trans'
        (indMembersRunJ_modelGrow _ rest env₂ hrest)
    | ctorInfo cv nP nF =>
      exact (ModelGrow.cons (c := .ctorInfo cvA nP nF) (Or.inl hms)).trans'
        (indMembersRunJ_modelGrow _ rest env₂ hrest)
    | axiomInfo _ => exact hrest.elim
    | defnInfo _ _ _ => exact hrest.elim
    | thmInfo _ _ => exact hrest.elim
    | recInfo _ _ _ _ => exact hrest.elim
    | projInfo _ => exact hrest.elim

theorem provisionRecsRunJ_noModel {J : Judgements .anon} {bn : List (Key .anon)} :
    ∀ (envAcc : Env .anon) (l : List (ConstantInfo .anon)) (envSelf : Env .anon)
      (checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))),
      ProvisionRecsRunJ J bn envAcc l envSelf checked →
      ∀ c ∈ checked, c.1.name.isModelSuffix = false
  | _, [], _, _, h => by
    obtain ⟨-, rfl⟩ := h
    intro c hc
    exact nomatch hc
  | _, _ :: rest, envSelf, _, h => by
    obtain ⟨cvA, mI, rP, rules, rest', -, hm, hr, rfl⟩ := h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact memberValRunJ_noModel hm
    · exact provisionRecsRunJ_noModel _ rest envSelf rest' hr c hc

theorem indRecsFoldRunJ_modelGrow {J : Judgements .anon} {bn : List (Key .anon)}
    {envBase envSelf : Env .anon} {ns : List (Key .anon)} :
    ∀ (acc : Env .anon) (checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon)))
      (out : Env .anon),
      (∀ c ∈ checked, c.1.name.isModelSuffix = false) →
      IndRecsFoldRunJ J bn envBase envSelf acc checked out → ModelGrow ns acc out
  | acc, [], out, _, h => by
    have h' : out = acc := h
    subst h'
    exact ModelGrow.refl ns _
  | acc, c :: rest, out, hc, h => by
    obtain ⟨rules', -, hr⟩ := h
    exact (ModelGrow.cons (c := .recInfo c.1 c.2.1 c.2.2.1 rules')
        (Or.inl (hc c List.mem_cons_self))).trans'
      (indRecsFoldRunJ_modelGrow _ rest out (fun c' h' => hc c' (List.mem_cons_of_mem _ h')) hr)

/-- The modeled route installs no name of shape `auxKey _ .model`: its members and recursors
pass `MemberValRunJ`, which rejects that shape, and it installs no projection. -/
theorem declIndRunJ_modelGrow {J : Judgements .anon} {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {ns : List (Key .anon)}
    (h : DeclIndRunJ J env block env₂) : ModelGrow ns env env₂ := by
  obtain ⟨-, envM, hmem, hrecs⟩ := h
  have h1 := indMembersRunJ_modelGrow (ns := ns) _ _ _ hmem
  rcases hrecs with ⟨-, rfl⟩ | ⟨-, -, envSelf, checked, hprov, hfold⟩
  · exact h1
  · exact h1.trans' (indRecsFoldRunJ_modelGrow _ _ _
      (provisionRecsRunJ_noModel _ _ _ _ hprov) hfold)

/-- The native route installs the block's former, constructors and recursor under their
declared names, and possibly a projection table (`auxKey _ .projTable`). -/
theorem declNativeRunJ_modelGrow {J : Judgements .anon} {env env₂ : Env .anon}
    {p₀ : NativeParts .anon} {ns : List (Key .anon)}
    (hT : p₀.cvT.name ∈ ns) (hR : p₀.cvR.name ∈ ns) (hC : ∀ c ∈ p₀.ctors, c.1.name ∈ ns)
    (h : DeclNativeRunJ J env p₀ env₂) : ModelGrow ns env env₂ := by
  obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd, hp, hCtors, -, -, -, -, -, -, hRec, hTab, -⟩ := h
  obtain ⟨cvTa₀, s, bs, cvS, hcv0, hcvTa, -, hstored, hp', henv⟩ := hInd
  subst hp' hp henv
  have hnT : cvTa.name = p₀.cvT.name := by
    rcases hcvTa with rfl | ⟨ty, hty⟩
    · exact hcv0.name_eq
    · exact hty.name_eq
  have hnS : cvS.name = p₀.cvT.name := by
    rcases hstored with rfl | ⟨rfl, -, -⟩
    · exact hnT
    · exact hcv0.name_eq
  have g1 : ModelGrow ns env ⟨ConstantInfo.indInfo cvS
      (nativeCapsAt (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩ :=
    ModelGrow.cons (Or.inr (by show cvS.name ∈ ns; rw [hnS]; exact hT))
  obtain ⟨hlenA, -, hpos⟩ := hCtors
  have hCA : ∀ cA ∈ ctorsA, cA.1.name ∈ ns := by
    intro cA hcA
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hcA
    have hjlt : j < ctorsA.length := (List.getElem?_eq_some_iff.mp hj).1
    cases hc : (((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).ctors)[j]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      omega
    | some c =>
      obtain ⟨-, sorts, -, hrun⟩ := hpos j c cA hc hj
      rw [hrun.names.1]
      exact hC c (List.mem_of_getElem? hc)
  have g2 := ModelGrow.consSumCtors (ns := ns)
    ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nP ctorsA
    ⟨ConstantInfo.indInfo cvS (nativeCapsAt (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩
    hCA
  obtain ⟨cvRg, rhsG, hRun, hStored⟩ := hRec
  have hnRg : cvRg.name = p₀.cvR.name := by
    obtain ⟨-, -, cvRi, recTy, -, -, -, -, -, -, -, -, hcv⟩ := hRun
    rw [hcv]
    rfl
  have hnR : cvRa.name = p₀.cvR.name := by
    rcases hStored with ⟨rfl, -⟩ | ⟨cvRi, -, hcv, -⟩
    · exact hnRg
    · rw [hcv]; rfl
  have g3 := ModelGrow.cons (ns := ns)
    (env := consSumCtors ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nP ctorsA
      ⟨ConstantInfo.indInfo cvS (nativeCapsAt (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩)
    (c := .recInfo cvRa ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).majorIdx
      ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).rulePrefix
      (sumRules (consSumCtors ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nP
          ctorsA ⟨ConstantInfo.indInfo cvS
            (nativeCapsAt (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩).find?
        cvRa.name ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nP
        ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).majorIdx
        ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).rulePrefix cvRa.type
        ctorsA rhss))
    (Or.inr (by show cvRa.name ∈ ns; rw [hnR]; exact hR))
  have g4 := checkNativeTable_modelGrow (ns := ns) hTab
  exact g1.trans' (g2.trans' (g3.trans' g4))

theorem sumSplit_mem {md : Mode} :
    ∀ {l : List (ConstantInfo md)} {cs : List (ConstantVal md × Nat × Nat)} {cvR : ConstantVal md}
      {mI rP : Nat} {rules : List (RecRule md)}, sumSplit l = some (cs, cvR, mI, rP, rules) →
      ConstantInfo.recInfo cvR mI rP rules ∈ l ∧ ∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ l
  | [.recInfo _ _ _ _], _, _, _, _, _, h => by
    simp only [sumSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨List.mem_singleton_self _, fun _ h => nomatch h⟩
  | .ctorInfo cvC nP nF :: rest, cs, cvR, mI, rP, rules, h => by
    simp only [sumSplit, Option.map_eq_some_iff] at h
    obtain ⟨⟨cs', q⟩, hq, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hr, hc⟩ := sumSplit_mem hq
    refine ⟨List.mem_cons_of_mem _ hr, fun c hc' => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hc c hc')
  | [], _, _, _, _, _, h => nomatch h
  | .recInfo _ _ _ _ :: _ :: _, _, _, _, _, _, h => nomatch h
  | .axiomInfo _ :: _, _, _, _, _, _, h => nomatch h
  | .defnInfo _ _ _ :: _, _, _, _, _, _, h => nomatch h
  | .thmInfo _ _ :: _, _, _, _, _, _, h => nomatch h
  | .indInfo _ _ :: _, _, _, _, _, _, h => nomatch h
  | .projInfo _ :: _, _, _, _, _, _, h => nomatch h

/-- A block the native recogniser accepts starts with its former, and its recursor and
constructors are members of the block. -/
theorem nativeParts?_shape {md : Mode} {nP : Nat} {block : List (ConstantInfo md)}
    {p : NativeParts md} (h : nativeParts? nP block = some p) :
    (∃ caps rest, block = .indInfo p.cvT caps :: rest) ∧
    p.cvT.name ∈ block.map (·.name) ∧ p.cvR.name ∈ block.map (·.name) ∧
      ∀ c ∈ p.ctors, c.1.name ∈ block.map (·.name) := by
  simp only [nativeParts?, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  unfold nativeShape? at hs
  split at hs
  · rename_i cvT caps rest
    split at hs
    · rename_i cs cvR mI rP rules hsplit
      obtain ⟨hr, hc⟩ := sumSplit_mem hsplit
      have key : s.cvT = cvT ∧ s.cvR = cvR ∧ s.ctors = cs.map fun c => (c.1, c.2.2) := by
        repeat' split at hs
        all_goals first
          | (simp at hs; obtain ⟨-, rfl⟩ := hs; exact ⟨rfl, rfl, rfl⟩)
          | (simp at hs; obtain ⟨-, hs⟩ := hs
             split at hs <;> (obtain rfl := Option.some.inj hs; exact ⟨rfl, rfl, rfl⟩))
          | (simp at hs)
      obtain ⟨h1, h2, h3⟩ := key
      refine ⟨⟨caps, rest, ?_⟩, ?_, ?_, ?_⟩
      · show _ = ConstantInfo.indInfo s.cvT caps :: rest
        rw [h1]
      · show s.cvT.name ∈ _
        rw [h1]; exact List.mem_map_of_mem List.mem_cons_self
      · show s.cvR.name ∈ _
        rw [h2]
        exact List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ hr, rfl⟩
      · intro c hc'
        change c ∈ s.ctors at hc'
        rw [h3] at hc'
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
        exact List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (hc c₀ hc₀), rfl⟩
    · exact nomatch hs
  · exact nomatch hs

/-- The executed inductive arm of `checkDeclTrieFinal` takes the native or the modeled route, or
installs a pinned basis block, so it installs no name of shape `auxKey _ .model` other than the
block's own member names. -/
theorem checkDeclTrieFinal_indDecl_modelGrow {ctx ctx' : FinalEnv .anon} {fuel : Nat} {pre : Bool}
    {ev : Evidences .anon} {limit limit' : Nat} {env env' : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat} (hwf : EnvWF env)
    (hstep : env' = env ∨
      DeclRunJ Semantics.rulesJND (IndRoutesJ Semantics.rulesJND env) env (.indDecl block nP) env')
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.indDecl block nP) =
      .ok (ctx', limit', env')) :
    ModelGrow (block.map (·.name)) env env' := by
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  unfold checkDeclTrieFinal at h
  split at h
  · exact nomatch h
  dsimp only at h
  split at h
  · exact nomatch h
  split at h
  · rename_i kind hpin
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · rw [basisPinHitFO_eq] at hpin
      have hb : DeclBasisRun env kind env' := by
        unfold DeclRunJ at hrun
        dsimp only at hrun
        rw [hpin] at hrun
        exact hrun
      exact declBasisRun_modelGrow hb
  · split at h
    case isFalse => exact nomatch h
    split at h
    · cases h
    rename_i e2 hres
    have he : env' = e2 := by
      split at h
      · split at h
        · cases h
        · split at h
          · split at h
            · exact (congrArg (fun q => q.2.2) (SilentM.ok.inj h)).symm
            · cases h
          · cases h
      · cases h
    subst he
    split at hres
    · rename_i p hnat
      split at hres
      · rw [checkModeledFO_eq_nat] at hres
        exact declIndRunJ_modelGrow (checkModeledFast_rulesJ
          (fastOpsPackNat_rulesJND ctx.natOps fastCheckFuel false) hSC hres)
      · rw [checkNativeFast_eq_nat] at hres
        rw [nativeParts?FO_eq] at hnat
        obtain ⟨-, hT, hR, hC⟩ := nativeParts?_shape hnat
        exact declNativeRunJ_modelGrow hT hR hC (checkNative_fast_rulesJ
          (fastOpsPackNat_rulesJND ctx.natOps fastCheckFuel false) hSC hres)
    · rw [checkModeledFO_eq_nat] at hres
      exact declIndRunJ_modelGrow (checkModeledFast_rulesJ
        (fastOpsPackNat_rulesJND ctx.natOps fastCheckFuel false) hSC hres)

/-- An accepted kernel step installs no name of shape `auxKey _ .model` that its declaration
does not declare. -/
theorem checkDeclTrieFinal_modelGrow {ctx ctx' : FinalEnv .anon} (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF) {fuel : Nat} {pre : Bool} {ev : Evidences .anon} {limit limit' : Nat}
    {env env' : Env .anon} {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : NatOpGuardInv env) (hprim : PrimEnableValidND ctx.prim env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ModelGrow d.names env env' := by
  obtain ⟨-, -, -, -, -, -, -, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim h
  cases d with
  | indDecl block nP => exact checkDeclTrieFinal_indDecl_modelGrow hwf hstep h
  | defnDecl cv value hint =>
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · obtain ⟨type', value', -, -, rfl, -, -⟩ := hrun
      exact ModelGrow.cons (Or.inr (List.mem_singleton_self _))
  | thmDecl cv value =>
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · obtain ⟨type', value', -, -, -, rfl⟩ := hrun
      exact ModelGrow.cons (Or.inr (List.mem_singleton_self _))
  | opaqueDecl cv value =>
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · obtain ⟨type', value', -, -, rfl⟩ := hrun
      exact ModelGrow.cons (Or.inr (List.mem_singleton_self _))
  | axiomDecl cv =>
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · rcases hrun with ⟨-, rfl⟩ | ⟨type', -, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
      · exact ModelGrow.refl _ _
      · exact ModelGrow.cons (Or.inr (List.mem_singleton_self _))
      · exact ModelGrow.refl _ _
  | basisDecl kind =>
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · exact declBasisRun_modelGrow hrun
  | quotDecl k cv =>
    rcases hstep with rfl | hrun
    · exact ModelGrow.refl _ _
    · cases k with
      | type => exact declBasisRun_modelGrow hrun
      | ctor => have h' : env' = env := hrun; subst h'; exact ModelGrow.refl _ _
      | lift => have h' : env' = env := hrun; subst h'; exact ModelGrow.refl _ _
      | ind => have h' : env' = env := hrun; subst h'; exact ModelGrow.refl _ _
      | sound => have h' : env' = env := hrun; subst h'; exact ModelGrow.refl _ _

/-- An accepted kernel fold installs no name of shape `auxKey _ .model` that one of its
declarations does not declare. -/
theorem checkDeclsTrieFinalLoop_modelGrow {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie → ctx.trie.WF → EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' → FinalCapsMatch ctx env → StoreInv env →
      RecCtorsResolved env → NatOpGuardInv env → PrimEnableValidND ctx.prim env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ModelGrow (ds.flatMap Declaration.names) env env'
  | [], _, _, _, _, env, env', _, _, _, _, _, _, _, _, _, h => by
    have heEq : env = env' := congrArg (fun p => p.2.2) (SilentM.ok.inj h)
    subst heEq
    exact ModelGrow.refl _ _
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hwfT, hag, hnlaEnd, hcaps, hS, hrc,
      hnop, hprim, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hchk] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hchk] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      obtain ⟨_, hp1, _, hag1, hcaps1, hrc1, hpres1, hstep1⟩ :=
        checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
      have hS1 : StoreInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hS
        · exact declRunJ_preserves_storeInv_rulesJND hS hrun
      have hnop1 : NatOpGuardInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hnop
        · exact declRunJ_preserves_natOpGuardInv hnop hrun
      have hprim1 : PrimEnableValidND ctx1.prim env1 := by
        rw [hp1]
        rcases hstep1 with rfl | hrun
        · exact hprim
        · exact hprim.weaken_thmBlind (EnvExtThmBlind.of_envExt (declRunJ_envExt_routes hrun)) hpres1
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      have g1 :=
        checkDeclTrieFinal_modelGrow hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
      have g2 :=
        checkDeclsTrieFinalLoop_modelGrow hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 h
      rw [List.flatMap_cons]
      exact g1.trans g2

/-- **Kernel-modeled implies declared.** Let the certified kernel accept
`ds = dsPre ++ .indDecl block nP :: dsPost`, and let `s` be its state after `dsPre`. If the
kernel's route test at `block` finds `auxKey T .model` in `s`, some declaration of `dsPre`
declares that name: the kernel itself never installs a name of that shape (its modeled route
rejects member names of that shape, its native route installs the block's members and a
projection table, and the pinned basis blocks carry none). -/
theorem runCertifiedKernelTrie_modelRoute_declared {preK : Bool} {evK : Evidences .anon}
    {ds : List (Declaration .anon)} {res : FinalEnv .anon × Env .anon}
    (hRun : runCertifiedKernelTrie preK evK ds = some res)
    {dsPre dsPost : List (Declaration .anon)} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hSplit : ds = dsPre ++ .indDecl block nP :: dsPost)
    {planned : List (ConstantInfo .anon)}
    (hp : planDeclsFinalFrom preK KeyTrie.empty Env.empty ds = some planned)
    {s : FinalEnv .anon × Nat × Env .anon}
    (hs : checkDeclsTrieFinalLoop claimKernelFuel preK evK
      (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
        (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length,
        (Env.empty : Env .anon).consts.length, Env.empty) dsPre = .ok s)
    {T : Key .anon} (hT : (indexedFind? s.1.trie s.2.1 (auxKey T .model)).isSome = true) :
    ∃ d ∈ dsPre, auxKey T .model ∈ d.names := by
  unfold runCertifiedKernelTrie at hRun
  rw [hp] at hRun
  dsimp only at hRun
  cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel preK evK planned ds with
  | error _ => rw [hc] at hRun; exact nomatch hRun
  | ok r =>
    unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hc
    dsimp only at hc
    by_cases hrcOk : addedRecCtorsOkIdx (mkFinalTrieFrom Env.empty planned)
        (Env.empty : Env .anon).consts.length (Env.empty : Env .anon).consts = true
    case neg => simp [hrcOk] at hc
    simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases hl : checkDeclsTrieFinalLoop claimKernelFuel preK evK
        (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
          (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length,
          (Env.empty : Env .anon).consts.length, Env.empty) ds with
    | error _ => rw [hl] at hc; exact nomatch hc
    | ok fin =>
      obtain ⟨ctx1, limit1, env1⟩ := fin
      rw [hl] at hc
      dsimp only at hc
      split at hc
      case isFalse => exact nomatch hc
      case isTrue hlim =>
      have hlimEq : limit1 = (Env.empty : Env .anon).consts.length + planned.length :=
        Nat.eq_of_beq_eq_true hlim
      rw [hSplit] at hl
      obtain ⟨s', hs', hrest⟩ := (checkDeclsTrieFinalLoop_append _ _ _ _ _ _ _).mp hl
      rw [hs] at hs'
      obtain rfl := SilentM.ok.inj hs'
      obtain ⟨sctx, slim, senv⟩ := s
      have hinv := mkFinalTrieFrom_inv (Env.empty : Env .anon) planned
      have hwfT := mkFinalTrieFrom_wf (Env.empty : Env .anon) planned
      have hag0 := mkFinalTrieFrom_agree (Env.empty : Env .anon) planned
      have hcaps0 :=
        FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO (Env.empty : Env .anon).consts) hag0
      have hrc0 : RecCtorsResolved (Env.empty : Env .anon) :=
        RecCtorsResolved.of_added hag0 RecCtorsResolved.empty (List.append_nil _).symm
          (fun _ hk => nomatch hk) hrcOk
      have hnlaEnd : NoLateAux (mkFinalTrieFrom (Env.empty : Env .anon) planned) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound (Env.empty : Env .anon) planned hf)
      have hinvS : FinalTrieInv (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
          (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length).trie := hinv
      obtain ⟨htS, _, -⟩ := checkDeclsTrieFinalLoop_noLateAux hinvS hs
      have hnlaSlim : NoLateAux (mkFinalTrieFrom (Env.empty : Env .anon) planned) slim := by
        have h1 := (checkDeclsTrieFinalLoop_noLateAux (htS ▸ hinvS) hrest).2.2
        rw [htS] at h1
        exact h1 hnlaEnd
      obtain ⟨htS', hagS, _, _⟩ :=
        checkDeclsTrieFinalLoop_defn_installed hinvS hwfT hag0 hnlaSlim hcaps0 StoreInv.empty hrc0
          NatOpGuardInv.empty (PrimEnableValidND.none _) hs
      have g := checkDeclsTrieFinalLoop_modelGrow hinvS hwfT hag0 hnlaSlim hcaps0 StoreInv.empty
        hrc0 NatOpGuardInv.empty (PrimEnableValidND.none _) hs
      dsimp only at hT
      rw [htS', hagS] at hT
      rcases g _ rfl hT with h0 | hmem
      · have hnone : (Env.empty : Env .anon).find? (auxKey T .model) = none := rfl
        rw [hnone] at h0
        exact nomatch h0
      · obtain ⟨d, hd, hk⟩ := List.mem_flatMap.mp hmem
        exact ⟨d, hd, hk⟩

/-- **Route agreement on acceptance.** Let `buildDeclsFromLoaded` produce `ds`, let the
certified kernel accept `ds = dsPre ++ .indDecl block nP :: dsPost`, let `s` be the kernel
state after `dsPre`, and let the native recogniser accept `block` with head type `p.cvT`. Then
the kernel's route test at `block` equals the verifier's modeled classification of `p.cvT`,
provided the verifier's classification covers every type whose model name a declaration of
`dsPre` declares (`hDecl`). The direction from the verifier's classification to the kernel's
route needs no such premise (`runCertifiedKernelTrie_modeled_of_consumed`); the converse rests
on `runCertifiedKernelTrie_modelRoute_declared`, which reduces the kernel's route test to the
names `dsPre` declares. -/
theorem route_agrees_on_accept {rt : WRoleTable} {H : ByteList → DigestWords} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {pre : Bool}
    (hBuild : buildDeclsFromLoaded rt H st = some (ds, ev, pre))
    {preK : Bool} {evK : Evidences .anon} {res : FinalEnv .anon × Env .anon}
    (hRun : runCertifiedKernelTrie preK evK ds = some res)
    {dsPre dsPost : List (Declaration .anon)} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hSplit : ds = dsPre ++ .indDecl block nP :: dsPost)
    {planned : List (ConstantInfo .anon)}
    (hp : planDeclsFinalFrom preK KeyTrie.empty Env.empty ds = some planned)
    {s : FinalEnv .anon × Nat × Env .anon}
    (hs : checkDeclsTrieFinalLoop claimKernelFuel preK evK
      (mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty : Env .anon).consts)
        (mkFinalTrieFrom Env.empty planned) (Env.empty : Env .anon).consts.length,
        (Env.empty : Env .anon).consts.length, Env.empty) dsPre = .ok s)
    {p : NativeParts .anon} (hNat : nativeParts?FO nP block = some p)
    (hDecl : (∃ d ∈ dsPre, auxKey p.cvT.name .model ∈ d.names) →
      (collectModeledTypeKeysLoop rt H st KeyTrie.empty st.order).contains p.cvT.name = true) :
    (indexedFind? s.1.trie s.2.1 (auxKey p.cvT.name .model)).isSome =
      (collectModeledTypeKeysLoop rt H st KeyTrie.empty st.order).contains p.cvT.name := by
  cases hm : (collectModeledTypeKeysLoop rt H st KeyTrie.empty st.order).contains p.cvT.name with
  | true =>
    rw [nativeParts?FO_eq] at hNat
    obtain ⟨⟨caps, rest, hblk⟩, -⟩ := nativeParts?_shape hNat
    have hT : ConstantInfo.indInfo p.cvT caps ∈ block := by
      rw [hblk]; exact List.mem_cons_self
    obtain ⟨planned', s', fin, hp', hs', -, hfind⟩ :=
      runCertifiedKernelTrie_modeled_of_consumed hBuild hRun hSplit hT hm
    rw [hp] at hp'
    obtain rfl := Option.some.inj hp'
    rw [hs] at hs'
    obtain rfl := SilentM.ok.inj hs'
    exact hfind
  | false =>
    cases hf : (indexedFind? s.1.trie s.2.1 (auxKey p.cvT.name .model)).isSome with
    | false => rfl
    | true =>
      have h1 := hDecl (runCertifiedKernelTrie_modelRoute_declared hRun hSplit hp hs hf)
      rw [hm] at h1
      exact nomatch h1


end IxCCAiur.IxVM.RouteAgree
