import IxCCAiur.IxVM.PartitionGlue.Core
import IxCCAiur.IxVM.PureSoundness
import IxCK.Kernel.SetTheory.FiniteChain
import IxCK.Kernel.Model.Capstone

/-! # PartitionGlue Induction: `verify = 1` Unpacking, Schedule Chain, Induction, & `CompiledPartitionCoherence` Bridge
(`IxCCAiur.IxVM.PartitionGlue.Induction`)

Sections 2.3, 2.4, 3, 4, and 5 of `IxCCAiur.IxVM.PartitionGlue`:
- Owned singleton declaration emission and `IxCCAiur.IxVM.verify = 1` unpacking (`BindingLeafWitness`,
  `ShardPreparedAt`, `ShardExec`);
- `PartitionScheduleFrom`, `ShardGluesFrom`, `ShardExecChain`, `SeedSingletonByteTied`;
- Closed-ordered-partition induction (`VerifiedPartition`, `PartitionOrderedCoherent`,
  `gluePartition_actually_hashed_byte_tied`, `gluePartition_no_False_seed`);
- 2-shard non-vacuity witness, `RoleTableRefinesSpec`, `compiledPartitionCoherence_of_partitionGlue`,
  and compositional shard hardening (`stepAssumedAt` axioms-tree cross-check & `primValid` analysis). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u
open Internal

/-! ### 2.3 Owned Singleton Declaration Emission (`A3`) -/

/-- Exact header agreement between a singleton constant decoded by `wSingletonToDeclPre`
(`d0`) and the declaration `d` emitted into `ds` / `steps`:
- `.defnDecl cv val hint`: preserves `cv` (name, levelParams, and wire type) identically;
- `.thmDecl`, `.opaqueDecl`, `.axiomDecl`, etc.: exact declaration equality `d = d0`. -/
def SingletonDeclHeaderMatch (d0 d : Declaration .anon) : Prop :=
  match d0 with
  | .defnDecl cv _ hint => ∃ val', d = .defnDecl cv val' hint
  | _ => d = d0

private theorem listRevPrependDecl_mem (xs acc : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons x rest ih => simp only [listRevPrependDecl, ih, List.mem_cons]; tauto

private theorem listReverseDecl_mem (xs : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [listRevPrependDecl_mem]
  simp

private theorem listReverseInterleavedStepAux_mem (xs acc : List InterleavedStep) (s : InterleavedStep) :
    s ∈ listReverseInterleavedStepAux xs acc ↔ s ∈ xs ∨ s ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listReverseInterleavedStepAux]
  | cons x rest ih => simp only [listReverseInterleavedStepAux, ih, List.mem_cons]; tauto

private theorem listReverseInterleavedStep_mem (xs : List InterleavedStep) (s : InterleavedStep) :
    s ∈ listReverseInterleavedStep xs ↔ s ∈ xs := by
  unfold listReverseInterleavedStep
  rw [listReverseInterleavedStepAux_mem]
  simp

private theorem buildDeclsFromLoaded_buildList_mono (rt : WRoleTable)
    (hashWordsFn : ByteList → Addr64) (st : LoadedEnv) :
    ∀ (xs : List Addr64) (em : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk : Bool)
      {ds : List (Declaration .anon)} {pre' : Bool},
      buildDeclsFromLoaded.buildList rt hashWordsFn st em revDs preOk xs = some (ds, pre') →
      ∀ d ∈ revDs, d ∈ ds
  | [], _, revDs, _, _, _, h, d, hd => by
    unfold buildDeclsFromLoaded.buildList at h; cases h
    exact (listReverseDecl_mem revDs d).mpr hd
  | addr :: rest, em, revDs, preOk, _, _, h, d, hd => by
    unfold buildDeclsFromLoaded.buildList at h
    cases hasm : addrSetContains st.assumedSet addr with
    | true =>
      rw [hasm] at h; exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest em revDs preOk h d hd
    | false =>
      rw [hasm] at h; dsimp only at h
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at h; exact nomatch h
      | some lc =>
        rw [hlk] at h; dsimp only at h
        cases hinfo : lc.c.info with
        | defn _ | axio _ | quot _ =>
          rw [hinfo] at h; dsimp only at h
          cases hw : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at h; exact nomatch h
          | some _ =>
            rw [hw] at h
            exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d (List.mem_cons_of_mem _ hd)
        | recr r =>
          rw [hinfo] at h; dsimp only at h
          split at h
          · split at h
            · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d hd
            · exact nomatch h
          · exact nomatch h
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at h
          exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d hd
        | muts ms =>
          rw [hinfo] at h; dsimp only at h
          cases hem : addrSetContains em addr with
          | true =>
            rw [hem] at h
            exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d hd
          | false =>
            rw [hem] at h; dsimp only at h
            cases hi : mutsHasIndc ms with
            | true =>
              rw [hi] at h; dsimp only at h
              split at h; · exact nomatch h
              split at h
              · exact nomatch h
              · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d (List.mem_cons_of_mem _ hd)
            | false =>
              rw [hi] at h; dsimp only at h
              cases har : mutsAllRecr ms with
              | true =>
                rw [har] at h; dsimp only at h
                split at h
                · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d hd
                · exact nomatch h
              | false =>
                rw [har] at h; dsimp only at h
                cases hcm : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                | none => rw [hcm] at h; exact nomatch h
                | some res =>
                  rw [hcm] at h; dsimp only at h
                  exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d
                    ((listRevPrependDecl_mem _ revDs d).mpr (Or.inr hd))

private theorem buildDeclsFromLoaded_buildList_emits_singleton (rt : WRoleTable)
    (hashWordsFn : ByteList → Addr64) (st : LoadedEnv)
    {a : Addr64} {lc : LoadedConst}
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlkA : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∀ (xs : List Addr64) (em : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk : Bool)
      {ds : List (Declaration .anon)} {pre' : Bool},
      a ∈ xs →
      buildDeclsFromLoaded.buildList rt hashWordsFn st em revDs preOk xs = some (ds, pre') →
      ∃ d0 p1 d,
        wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
        SingletonDeclHeaderMatch d0 d ∧ d ∈ ds
  | [], _, _, _, _, _, hm, _ => nomatch hm
  | addr :: rest, em, revDs, preOk, _, _, hm, h => by
    rcases List.mem_cons.mp hm with rfl | hRest
    · unfold buildDeclsFromLoaded.buildList at h
      rw [hNotAsm, hlkA] at h; dsimp only at h
      rcases hSing with ⟨wd, hinfo⟩ | ⟨wa, hinfo⟩
      · rw [hinfo] at h; dsimp only at h
        cases hw : wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs with
        | none => rw [hw] at h; exact nomatch h
        | some res =>
          obtain ⟨d0, p1⟩ := res
          rw [hw] at h; dsimp only at h
          have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
            cases d0 <;> simp [SingletonDeclHeaderMatch]
          exact ⟨d0, p1, d0, rfl, hSelfMatch,
            buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d0 List.mem_cons_self⟩
      · rw [hinfo] at h; dsimp only at h
        cases hw : wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs with
        | none => rw [hw] at h; exact nomatch h
        | some res =>
          obtain ⟨d0, p1⟩ := res
          rw [hw] at h; dsimp only at h
          have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
            cases d0 <;> simp [SingletonDeclHeaderMatch]
          exact ⟨d0, p1, d0, rfl, hSelfMatch,
            buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ h d0 List.mem_cons_self⟩
    · unfold buildDeclsFromLoaded.buildList at h
      repeat (first
        | contradiction
        | exact buildDeclsFromLoaded_buildList_emits_singleton rt hashWordsFn st hNotAsm hlkA hSing
            rest _ _ _ hRest h
        | dsimp only at h
        | split at h)

/-- Any owned singleton seed (`a ∈ st.order`, `addrSetContains st.assumedSet a = false`,
`lc.c.info` is `.defn` or `.axio`) is emitted into `ds` by `buildDeclsFromLoaded` with its exact
`ConstantVal` header matching `wSingletonToDeclPre`! -/
theorem buildDeclsFromLoaded_emits_owned_singleton {rt : WRoleTable}
    {hashWordsFn : ByteList → Addr64} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    {a : Addr64} {lc : LoadedConst}
    (hbuild : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, preOk))
    (hOrd : a ∈ st.order)
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlk : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∃ d0 p1 d,
      wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
      SingletonDeclHeaderMatch d0 d ∧ d ∈ ds := by
  unfold buildDeclsFromLoaded at hbuild
  cases hbl : buildDeclsFromLoaded.buildList rt hashWordsFn st .empty [] true st.order with
  | none => rw [hbl] at hbuild; exact nomatch hbuild
  | some p =>
    obtain ⟨ds0, pre0⟩ := p
    rw [hbl] at hbuild; dsimp only at hbuild
    have hdsEq : ds = ds0 := by
      split at hbuild
      · cases hbuild; rfl
      · split at hbuild
        · exact nomatch hbuild
        · split at hbuild
          · cases hbuild; rfl
          · exact nomatch hbuild
    subst hdsEq
    exact buildDeclsFromLoaded_buildList_emits_singleton rt hashWordsFn st hNotAsm hlk hSing
      st.order .empty [] true hOrd hbl

private theorem planInterleavedLoop_mono (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (st : LoadedEnv) (evPreOk : Bool) :
    ∀ (xs : List Addr64) (em : AddrNatTrie) (acc : PlanAcc) (revSteps : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      planInterleavedLoop rt hashWordsFn st evPreOk em acc revSteps xs = some (planned, steps) →
      ∀ s ∈ revSteps, s ∈ steps
  | [], _, _, revSteps, _, _, h, s, hs => by
    unfold planInterleavedLoop at h; cases h
    exact (listReverseInterleavedStep_mem revSteps s).mpr hs
  | addr :: rest, em, acc, revSteps, _, _, h, s, hs => by
    unfold planInterleavedLoop at h
    cases his : isAssumedStepNode hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hst : stepAssumedAt rt hashWordsFn st em addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hst] at h; exact nomatch h
      | some p =>
        obtain ⟨em', cis⟩ := p
        rw [hst] at h; dsimp only at h
        cases cis with
        | nil => exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' _ revSteps h s hs
        | cons c cs => exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' _ _ h s (List.mem_cons_of_mem _ hs)
    | false =>
      rw [his] at h; dsimp only at h
      cases hbo : buildOwnedDeclsAt rt hashWordsFn st em addr acc.trie acc.natOps with
      | none => rw [hbo] at h; exact nomatch h
      | some p =>
        obtain ⟨em', ds, preOk⟩ := p
        rw [hbo] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; exact nomatch h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          split at h
          · exact nomatch h
          · cases ds with
            | nil => exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' acc' revSteps h s hs
            | cons d0 ds0 =>
              exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' acc' _ h s (List.mem_cons_of_mem _ hs)

private theorem planInterleavedLoop_emits_owned_singleton_aux (rt : WRoleTable)
    (hashWordsFn : ByteList → Addr64) (st : LoadedEnv) (evPreOk : Bool)
    {a : Addr64} {lc : LoadedConst}
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlkA : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∀ (xs : List Addr64) (em : AddrNatTrie) (acc : PlanAcc) (revSteps : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      a ∈ xs →
      planInterleavedLoop rt hashWordsFn st evPreOk em acc revSteps xs = some (planned, steps) →
      ∃ d0 p1 dsA effPre d,
        wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
        InterleavedStep.owned dsA effPre ∈ steps ∧
        SingletonDeclHeaderMatch d0 d ∧ d ∈ dsA
  | [], _, _, _, _, _, hm, _ => nomatch hm
  | addr :: rest, em, acc, revSteps, planned, steps, hm, h => by
    rcases List.mem_cons.mp hm with rfl | hRest
    · unfold planInterleavedLoop at h
      have hIsNotAsm : isAssumedStepNode hashWordsFn st a = false := by
        unfold isAssumedStepNode; rw [hNotAsm]
      rw [hIsNotAsm] at h; dsimp only at h
      cases hbo : buildOwnedDeclsAt rt hashWordsFn st em a acc.trie acc.natOps with
      | none => rw [hbo] at h; exact nomatch h
      | some p =>
        obtain ⟨em', dsA, preOk⟩ := p
        rw [hbo] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk dsA) acc dsA with
        | none => rw [hpl] at h; exact nomatch h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          have hEmit : ∃ d0 p1 d,
              wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
              dsA ≠ [] ∧ SingletonDeclHeaderMatch d0 d ∧ d ∈ dsA := by
            unfold buildOwnedDeclsAt at hbo
            rw [hlkA] at hbo; dsimp only at hbo
            rcases hSing with ⟨wd, hinfo⟩ | ⟨wa, hinfo⟩
            · rw [hinfo] at hbo; dsimp only at hbo
              cases hw : wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs with
              | none => rw [hw] at hbo; exact nomatch hbo
              | some res =>
                obtain ⟨d0, p1⟩ := res
                rw [hw] at hbo; dsimp only at hbo
                have hdsEq : dsA = [d0] :=
                  (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                rw [hdsEq]
                have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
                  cases d0 <;> simp [SingletonDeclHeaderMatch]
                exact ⟨d0, p1, d0, rfl, List.cons_ne_nil _ _, hSelfMatch, List.mem_cons_self⟩
            · rw [hinfo] at hbo; dsimp only at hbo
              cases hw : wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs with
              | none => rw [hw] at hbo; exact nomatch hbo
              | some res =>
                obtain ⟨d0, p1⟩ := res
                rw [hw] at hbo; dsimp only at hbo
                have hdsEq : dsA = [d0] :=
                  (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                rw [hdsEq]
                have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
                  cases d0 <;> simp [SingletonDeclHeaderMatch]
                exact ⟨d0, p1, d0, rfl, List.cons_ne_nil _ _, hSelfMatch, List.mem_cons_self⟩
          obtain ⟨d0, p1, d, hw, hNe, hMatch, hInDs⟩ := hEmit
          cases hds : dsA with
          | nil => exact absurd hds hNe
          | cons dH dT =>
            rw [hds] at h hInDs
            have hStepNext : planInterleavedLoop rt hashWordsFn st evPreOk em' acc'
                (.owned (dH :: dT) (effPreForDecls preOk evPreOk (dH :: dT)) :: revSteps) rest =
                some (planned, steps) := by
              split at h
              · exact nomatch h
              · exact h
            have hStepMem := planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' acc'
              (.owned (dH :: dT) (effPreForDecls preOk evPreOk (dH :: dT)) :: revSteps)
              hStepNext _ List.mem_cons_self
            exact ⟨d0, p1, dH :: dT, effPreForDecls preOk evPreOk (dH :: dT), d, hw, hStepMem, hMatch, hInDs⟩
    · unfold planInterleavedLoop at h
      cases his : isAssumedStepNode hashWordsFn st addr with
      | true =>
        rw [his] at h; dsimp only at h
        cases hst : stepAssumedAt rt hashWordsFn st em addr acc.trie acc.natOps acc.natAssumed with
        | none => rw [hst] at h; exact nomatch h
        | some p =>
          rw [hst] at h; dsimp only at h
          exact planInterleavedLoop_emits_owned_singleton_aux rt hashWordsFn st evPreOk
            hNotAsm hlkA hSing rest _ _ _ hRest h
      | false =>
        rw [his] at h; dsimp only at h
        cases hbo : buildOwnedDeclsAt rt hashWordsFn st em addr acc.trie acc.natOps with
        | none => rw [hbo] at h; exact nomatch h
        | some p =>
          rw [hbo] at h; dsimp only at h
          cases hpl : planDeclsFinalLoop _ acc _ with
          | none => rw [hpl] at h; exact nomatch h
          | some acc' =>
            rw [hpl] at h; dsimp only at h
            split at h
            · exact nomatch h
            · exact planInterleavedLoop_emits_owned_singleton_aux rt hashWordsFn st evPreOk
                hNotAsm hlkA hSing rest _ acc' _ hRest h

/-- Any owned singleton seed (`a ∈ st.order`, `addrSetContains st.assumedSet a = false`,
`lc.c.info` is `.defn` or `.axio`) is emitted into an `.owned dsA effPre ∈ steps` step by
`planInterleavedLoop` with its exact `ConstantVal` header matching `wSingletonToDeclPre`! -/
theorem planInterleavedLoop_emits_owned_singleton {rt : WRoleTable}
    {hashWordsFn : ByteList → Addr64} {st : LoadedEnv} {evPreOk natAssumed : Bool}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    {a : Addr64} {lc : LoadedConst}
    (hplan : planInterleavedLoop rt hashWordsFn st evPreOk .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := natAssumed } [] st.order =
      some (planned, steps))
    (hOrd : a ∈ st.order)
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlk : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∃ d0 p1 dsA effPre d,
      wSingletonToDeclPre rt a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
      InterleavedStep.owned dsA effPre ∈ steps ∧
      SingletonDeclHeaderMatch d0 d ∧ d ∈ dsA :=
  planInterleavedLoop_emits_owned_singleton_aux rt hashWordsFn st evPreOk hNotAsm hlk hSing
    st.order .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := natAssumed } [] hOrd hplan

/-! ### 2.4 Unpacking `IxCCAiur.IxVM.verify = 1` for `Binding`, `Check`, and `CheckEnv` -/

private theorem absurd_zero_eq_one {P : Prop} (h : (0 : Nat) = 1) : P := nomatch h

namespace Internal
theorem addedRecCtorsOkIdx_empty_false_pg (final : FinalTrie .anon) :
    (!addedRecCtorsOkIdx final (Env.empty (md := .anon)).consts.length
      (Env.empty (md := .anon)).consts) = false := rfl
end Internal

private theorem checkDeclsTrieFinalLoop_envModelTU_noProjFn {V : Type w} [SetTheory V]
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
      NoProjFnNames env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      PrimEnableValid ctx'.prim env' ∧
      EnvModelTU V .verified env' ∧
      NoProjFnNames env'
  | [], ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, hnpf, h => by
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprim, h0, hnpf⟩
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, hnpf, h => by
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
      obtain ⟨u0, _⟩ := h0.1
      obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
        checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnlaLim0 hcaps
          (EnvModelT.storeInv h0.toT).wf hrc u0.mp.toEnvFacts.nat_op_guard hprim hd
      have hnpf1 : NoProjFnNames env1 := by
        rcases hstep with rfl | hrun
        · exact hnpf
        · exact declRunJ_preserves_noProjFnNames_uniform hnpf hrun
      obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelTU hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2, hnpf2⟩ :=
        checkDeclsTrieFinalLoop_envModelTU_noProjFn hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 hnpf1 h
      exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2, hrc2,
        hfa2, hprim2, hm2, hnpf2⟩

/-- Unconditional uniform-route kernel soundness (`EnvModelTU` + `NoProjFnNames`) and exact
final-trie agreement for any accepted `ClaimVerify.runCertifiedKernelTrie` starting from `Env.empty`. -/
theorem runCertifiedKernelTrie_envModelTU_facts (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {res : FinalEnv .anon × Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    EnvModelTU V .verified res.2 ∧
    NoProjFnNames res.2 ∧
    FinalTrieInv res.1.trie ∧
    FinalEnvAgree res.2 res.1 ∧
    (∀ k, finalFind? res.1.trie k = res.2.find? k) := by
  unfold runCertifiedKernelTrie at h
  cases hplan : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; exact nomatch h
  | some planned =>
    rw [hplan] at h; dsimp only at h
    cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hchk] at h; exact nomatch h
    | ok res0 =>
      rw [hchk] at h
      obtain rfl := Option.some.inj h
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
      dsimp only at hchk
      rw [addedRecCtorsOkIdx_empty_false_pg] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) planned = mkFinalTrie planned := rfl
      have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hnat0 : (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts) = true := rfl
      have hctx0 : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
      rw [hmkEq, hlen0, Nat.zero_add, hnat0, hctx0] at hchk
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => simp only [hl] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx', limit', env'⟩ := st1
        simp only [hl] at hchk
        by_cases hlim : Nat.beq limit' planned.length = true
        · simp only [hlim, ↓reduceIte] at hchk
          obtain rfl := SilentM.ok.inj hchk
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          have hinv : FinalTrieInv (mkFinalEnv (mkFinalTrie planned) 0).trie :=
            mkFinalTrie_inv planned
          have hag0 : EnvAgree (mkFinalEnv (mkFinalTrie planned) 0).trie 0 Env.empty :=
            mkFinalTrie_agree planned
          have hcaps0 : FinalCapsMatch (mkFinalEnv (mkFinalTrie planned) 0) Env.empty :=
            FinalCapsMatch.mkFinalEnv hag0
          have hnlaEnd : NoLateAux (mkFinalEnv (mkFinalTrie planned) 0).trie limit' :=
            NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
          obtain ⟨ht', _, _, hag', hcaps', _, _, _, hM', hnpf'⟩ :=
            checkDeclsTrieFinalLoop_envModelTU_noProjFn (V := V) hinv hag0 hnlaEnd hcaps0
              RecCtorsResolved.empty (PrimEnableValid.empty PrimEnable.none)
              (EnvModelTU.empty (V := V)) NoProjFnNames.empty hl
          refine ⟨hM', hnpf', ht'.symm ▸ hinv,
            FinalEnvAgree.of_caps (ht'.symm ▸ hinv) (ht'.symm ▸ hag') (ht'.symm ▸ hnlaEnd) hcaps',
            fun k => ?_⟩
          rw [ht']
          exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        · simp only [hlim] at hchk
          exact nomatch hchk

/-- Unconditional kernel soundness and exact final-trie agreement for any accepted
`ClaimVerify.runCertifiedKernelTrie` starting from `Env.empty`. -/
theorem runCertifiedKernelTrie_envModelT_facts (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {res : FinalEnv .anon × Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    EnvModelT V .verified res.2 ∧
    FinalTrieInv res.1.trie ∧
    FinalEnvAgree res.2 res.1 ∧
    (∀ k, finalFind? res.1.trie k = res.2.find? k) := by
  obtain ⟨hM, _, hinv, hfa, hfind⟩ := runCertifiedKernelTrie_envModelTU_facts V h
  exact ⟨hM.toT, hinv, hfa, hfind⟩

/-- Extracted collector-pinned semantic witness of an accepted `Binding` leaf verification at
binding hash `b` (`N1` fix: includes the exact `collectStoreFuel` equation so `stB` and all
subsequent outputs are deterministically pinned to `(pB, b)`). -/
def BindingLeafWitness (pB : VerifyParams) (b : Address)
    (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon) : Prop :=
  loadRoleTableStore pB.index (addr64OfAddress b) = some rtB ∧
  allRolesBoundB rtB = true ∧
  collectStoreFuel pB.index rtB false false .empty .empty claimWalkFuel
      (listAppendWorkItem (mkWorkItems false (bindingAddrs rtB.bound))
        (mkWorkItems false (collectEvProofAddrs rtB.evidence)))
      .empty default = some stB ∧
  buildDeclsFromLoaded rtB b2m16PureAddr64 stB = some (dsB, evB, preB) ∧
  runCertifiedKernelTrie preB evB dsB = some resB ∧
  (checkRoleEquationsStrictFO resB.1 rtB evB = true ∧
   resB.1.hasStr = true ∧
   checkBindingRoleShapesFO resB.1 = true) ∧
  seedsStored rtB b2m16PureAddr64 stB resB.1.trie (nonInertBindingAddrs rtB.bound) = true

/-- **Determinism of `BindingLeafWitness` (`N1` closure):**
`(rtB, stB, dsB, evB, preB, resB)` are uniquely determined by `(pB, b)` — no synthetic or
arbitrary `stB` can satisfy `BindingLeafWitness`. -/
theorem bindingLeafWitness_unique {pB : VerifyParams} {b : Address}
    {rt1 rt2 : WRoleTable} {st1 st2 : LoadedEnv}
    {ds1 ds2 : List (Declaration .anon)} {ev1 ev2 : Evidences .anon}
    {pre1 pre2 : Bool} {res1 res2 : FinalEnv .anon × Env .anon}
    (h1 : BindingLeafWitness pB b rt1 st1 ds1 ev1 pre1 res1)
    (h2 : BindingLeafWitness pB b rt2 st2 ds2 ev2 pre2 res2) :
    rt1 = rt2 ∧ st1 = st2 ∧ ds1 = ds2 ∧ ev1 = ev2 ∧ pre1 = pre2 ∧ res1 = res2 := by
  obtain ⟨hrt1, _, hcol1, hbd1, hrun1, _, _⟩ := h1
  obtain ⟨hrt2, _, hcol2, hbd2, hrun2, _, _⟩ := h2
  have hrt : rt1 = rt2 := Option.some.inj (hrt1.symm.trans hrt2)
  subst hrt
  have hst : st1 = st2 := Option.some.inj (hcol1.symm.trans hcol2)
  subst hst
  have hbd : (ds1, ev1, pre1) = (ds2, ev2, pre2) := Option.some.inj (hbd1.symm.trans hbd2)
  obtain ⟨rfl, h23⟩ := Prod.mk.inj hbd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
  exact ⟨rfl, rfl, rfl, rfl, rfl, Option.some.inj (hrun1.symm.trans hrun2)⟩

/-- **Unconditional Binding-to-Glued Native-Primitive Validity (`B2`):**
any `BindingLeafWitness` delivers `Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals` and therefore
both `PrimEnableValidND p X` and `PrimEnableValid p X` for EVERY `p : PrimEnable` (including
`PrimEnable.all`) on EVERY environment `X` extending `resB.2`! -/
theorem bindingLeafWitness_primEqnEnv (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB) :
    Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals ∧
    (∀ X : Env .anon, EnvExt resB.2 X →
      ∀ p : PrimEnable, PrimEnableValidND p X ∧ PrimEnableValid p X) := by
  rcases resB with ⟨ctxB, envB⟩
  obtain ⟨_, hallB, _, _, hrun, ⟨hchkFO, hstr, hshFO⟩, _⟩ := hBindW
  obtain ⟨_, hfa, hfind, hwf, _, hrc, hnop, hm, hprim⟩ :=
    PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
  obtain ⟨hwfT, hprimNone⟩ :=
    PrimEqnsBridge.runCertifiedKernelTrie_trieWF_and_prim V hrun
  have hprimND : PrimEnableValidND ctxB.prim envB := by
    rw [hprimNone]; exact PrimEnableValidND.none envB
  have hall : PrimEqnsBridge.AllEqnsBound rtB :=
    PrimEqnsBridge.allEqnsBound_of_allRolesBoundB hallB
  have hstrict : PrimEqnsBridge.checkRoleEquationsStrict ctxB rtB evB = true :=
    PrimEqnsBridge.checkRoleEquationsStrict_of_FO hchkFO
  have hmin : PrimEqnsBridge.checkBindingRoleShapesMinFinal ctxB = true :=
    PrimEqnsBridge.checkBindingRoleShapesMinFinal_of_FO hshFO
  have hpeE : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals :=
    PrimEqnsBridge.primEqnEnv_eraseThmVals_of_checkRoleEquationsStrict_of_allEqnsBound
      hm hfa hwfT hfind hwf hrc hnop hprim hprimND hstr hall hmin hstrict
  refine ⟨hpeE, fun X hExt p => ?_⟩
  have hExtTB : EnvExtThmBlind envB X := EnvExtThmBlind.of_envExt hExt
  exact ⟨PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpeE hExtTB p,
    PrimEqnsBridge.primEnableValid_of_primEqnEnv_erase_weaken hpeE hExtTB p⟩

/-- Unpack an accepted `IxCCAiur.IxVM.verify pB dB = 1` on a `Binding` claim with strictly
verifier-hashed collision predicate (`CompiledLeaf.RunHashedCollision hashed refs`). -/
theorem verifyBinding_unpack_runHashed {hashed refs : List ByteArray} {pB : VerifyParams}
    {bindRef : ByteArray} {b : Address}
    (hok : ParamsByteListOk pB)
    (hpMem : byteArrayOfByteList pB.claim ∈ hashed)
    (hrMem : bindRef ∈ refs)
    (hDe : Ix.Claim.de bindRef = .ok (.binding (addressOfAddr64 specDigest64) b))
    (hVer :
      let d := addr64OfAddress (Address.blake3Pure bindRef)
      IxCCAiur.IxVM.verify pB d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
      ∃ rtB stB dsB evB preB resB, BindingLeafWitness pB b rtB stB dsB evB preB resB := by
  dsimp only at hVer
  generalize hdDef : addr64OfAddress (Address.blake3Pure bindRef) = d at hVer
  cases d with
  | mk dLo dHi =>
    rcases dLo with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
    rcases dHi with ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩
    dsimp only at hVer
    unfold IxCCAiur.IxVM.verify verifyClaimStore at hVer
    cases hrc : pB.index.readClaim (addr64OfWords16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) with
    | none => rw [hrc] at hVer; exact absurd_zero_eq_one hVer
    | some claimBytes =>
      rw [hrc] at hVer; dsimp only at hVer
      obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
      unfold addr64OfWords16 at hhash
      rw [← hdDef] at hhash
      have hclaimEq : pB.index.claim = pB.claim := rfl
      rw [hclaimEq] at hcb; subst hcb
      rcases claim_eq_or_runHashedCollision hok.1 hpMem hrMem hhash with hEq | hCol
      · right
        rw [hEq] at hVer
        obtain ⟨hhdrOk, hkind, hval, hpSpecOk, hpSpecEq, hpBindOk, hBindAddr, hBindRest⟩ :=
          claimDe_binding_refines_wire hDe
        have hhdrRestOk : ByteListOk (parseClaimHeader (byteListOfByteArray bindRef)).rest :=
          (parseClaimHeader_reads (byteListOk_ofByteArray bindRef) rfl hhdrOk
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hkind, hval⟩)))))).1
        have hpSpecRestOk : ByteListOk (parseAddr64 (parseClaimHeader (byteListOfByteArray bindRef)).rest).rest :=
          (parseAddr64_reads hhdrRestOk rfl hpSpecOk).2.1
        have hdBindOk : Addr64Ok
            (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray bindRef)).rest).rest).addr :=
          (parseAddr64_reads hpSpecRestOk rfl hpBindOk).1
        have hBindDig :
            (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray bindRef)).rest).rest).addr =
              addr64OfAddress b := by
          rw [← hBindAddr, addr64OfAddress_ofAddr64 hdBindOk]
        rw [hhdrOk, hkind] at hVer; dsimp only at hVer
        unfold verifyBindingStore at hVer
        rw [hval, show Nat.beq 3 3 = true from rfl] at hVer; dsimp only at hVer
        rw [hpSpecOk, hpSpecEq, show (true && true) = true from rfl] at hVer; dsimp only at hVer
        rw [hpBindOk, hBindRest, hBindDig] at hVer; dsimp only at hVer
        cases hrt : loadRoleTableStore pB.index (addr64OfAddress b) with
        | none => rw [hrt] at hVer; exact absurd_zero_eq_one hVer
        | some rtB =>
          rw [hrt] at hVer; dsimp only at hVer
          cases hall : allRolesBoundB rtB with
          | false => rw [hall] at hVer; exact absurd_zero_eq_one hVer
          | true =>
            rw [hall] at hVer; dsimp only at hVer
            cases hcol : collectStoreFuel pB.index rtB false false .empty .empty claimWalkFuel
                (listAppendWorkItem (mkWorkItems false (bindingAddrs rtB.bound))
                  (mkWorkItems false (collectEvProofAddrs rtB.evidence)))
                .empty default with
            | none => rw [hcol] at hVer; exact absurd_zero_eq_one hVer
            | some stB =>
              rw [hcol] at hVer; dsimp only at hVer
              cases hbd : buildDeclsFromLoaded rtB b2m16PureAddr64 stB with
              | none => rw [hbd] at hVer; exact absurd_zero_eq_one hVer
              | some bRes =>
                obtain ⟨dsB, evB, preB⟩ := bRes
                rw [hbd] at hVer; dsimp only at hVer
                cases hrk : runCertifiedKernelTrie preB evB dsB with
                | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
                | some resB =>
                  rw [hrk] at hVer; dsimp only at hVer
                  cases hre : checkRoleEquationsStrictFO resB.1 rtB evB with
                  | false => rw [hre] at hVer; exact absurd_zero_eq_one hVer
                  | true =>
                    rw [hre] at hVer; dsimp only at hVer
                    cases hstr : resB.1.hasStr with
                    | false => rw [hstr] at hVer; exact absurd_zero_eq_one hVer
                    | true =>
                      rw [hstr] at hVer; dsimp only at hVer
                      cases hsh : checkBindingRoleShapesFO resB.1 with
                      | false => rw [hsh] at hVer; exact absurd_zero_eq_one hVer
                      | true =>
                        rw [hsh] at hVer; dsimp only at hVer
                        cases hss : seedsStored rtB b2m16PureAddr64 stB resB.1.trie
                            (nonInertBindingAddrs rtB.bound) with
                        | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                        | true =>
                          rw [hss] at hVer; dsimp only at hVer
                          cases hrbk : checkRoleBindingKinds rtB b2m16PureAddr64 stB rtB.bound with
                          | false => rw [hrbk] at hVer; exact absurd_zero_eq_one hVer
                          | true =>
                            exact ⟨rtB, stB, dsB, evB, preB, resB, hrt, hall, hcol, hbd, hrk,
                              ⟨hre, hstr, hsh⟩, hss⟩
      · exact Or.inl hCol

/-- Legacy wrapper of `verifyBinding_unpack_runHashed` over `HashedCollision pool`. -/
theorem verifyBinding_unpack {pool : List ByteArray} {pB : VerifyParams}
    {bindRef : ByteArray} {b : Address}
    (hok : ParamsByteListOk pB)
    (hpMem : byteArrayOfByteList pB.claim ∈ pool)
    (hrMem : bindRef ∈ pool)
    (hDe : Ix.Claim.de bindRef = .ok (.binding (addressOfAddr64 specDigest64) b))
    (hVer :
      let d := addr64OfAddress (Address.blake3Pure bindRef)
      IxCCAiur.IxVM.verify pB d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    HashedCollision pool ∨
      ∃ rtB stB dsB evB preB resB, BindingLeafWitness pB b rtB stB dsB evB preB resB := by
  rcases verifyBinding_unpack_runHashed hok hpMem hrMem hDe hVer with ⟨x, hx, y, hy, hne, heq⟩ | hW
  · refine Or.inl ⟨x, hx, y, ?_, hne, heq⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hy1
    · exact hy2
  · exact Or.inr hW

/-- Execution witness of an accepted `Check` or `CheckEnv` shard leaf: either self-contained
(`runCertifiedKernelTrie`) or compositional (`runInterleavedWith`), together with `seedsStored = true`. -/
inductive ShardExec (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64)
    (res : FinalEnv .anon × Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (hbuild : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk))
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true) :
      ShardExec rt st seeds res
  | compositional (allowNativePrims : Bool)
      (hrun : runInterleavedWith allowNativePrims rt b2m16PureAddr64 st = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true) :
      ShardExec rt st seeds res

/-- In-scope `Check` or `CheckEnv` claim under binding `b`, pinned spec digest, and no literal class. -/
def ShardClaimInScope (b : Address) : Ix.Claim → Prop
  | .check ctx _ _ =>
      ctx.spec = addressOfAddr64 specDigest64 ∧ ctx.binding = b
  | .checkEnv ctx _ _ =>
      ctx.spec = addressOfAddr64 specDigest64 ∧
      ctx.literalClass = false ∧
      ctx.binding = b
  | _ => False

/-- Deterministic seed-digest extraction from `(p, c)`:
- `.check _ target _`: singleton `[addr64OfAddress target]`;
- `.checkEnv _ root _`: the non-empty Merkle leaf list authenticated by
  `loadAssumptionTreeStore p.index (addr64OfAddress root)`. -/
def shardSeedsOf (p : VerifyParams) : Ix.Claim → Option (List Addr64)
  | .check _ target _ => some [addr64OfAddress target]
  | .checkEnv _ root _ =>
      let rootRes := loadAssumptionTreeStore p.index (addr64OfAddress root)
      match rootRes.ok with
      | false => none
      | true =>
        match rootRes.leaves with
        | .nil => none
        | .cons h t => some (addr64ListToList (.cons h t))
  | _ => none

/-- One verified shard entry in a closed ordered partition. -/
structure ShardLeafInput where
  params : VerifyParams
  claimBytes : ByteArray
  claim : Ix.Claim

/-- Exact collector-to-executor binding for an accepted `Check` or `CheckEnv` shard (`A3d-1` fix):
pins `rt`, ALL 6 fields of `st : LoadedEnv` (`consts`, `blobs`, `recsByMajor`, `assumedSet`,
`order`, `orderSet`), `seeds`, the preparation mode (`selfContained` vs `compositional`), and the
exact native-prim flag `validatorAllowsNativePrims hdr.validator` deterministically to
`prepareCheckStore` / `prepareCheckEnvStore` on `(s.params.index, hdr.validator, hdr.rest)`. -/
def ShardCollectorExec (rt : WRoleTable) (s : ShardLeafInput)
    (st : LoadedEnv) (seeds : List Addr64) (res : FinalEnv .anon × Env .anon) : Prop :=
  let hdr := parseClaimHeader (byteListOfByteArray s.claimBytes)
  let prepOpt : Option PreparedKernelClaim :=
    match s.claim with
    | .check _ _ _ => prepareCheckStore s.params.index hdr.validator hdr.rest
    | .checkEnv _ _ _ => prepareCheckEnvStore s.params.index hdr.validator hdr.rest
    | _ => none
  (∃ ds ev preOk,
      prepOpt = some (.selfContained rt st seeds ds ev preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some res ∧
      seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true) ∨
  (prepOpt = some (.compositional rt st seeds) ∧
   runInterleavedWith (validatorAllowsNativePrims hdr.validator) rt b2m16PureAddr64 st = some res ∧
   seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)

/-- **Determinism of `ShardCollectorExec` (`A3d-1` closure):**
`(rt, st, seeds, res)` are uniquely determined by `s : ShardLeafInput`! -/
theorem shardCollectorExec_unique {rt1 rt2 : WRoleTable} {s : ShardLeafInput}
    {st1 st2 : LoadedEnv} {seeds1 seeds2 : List Addr64}
    {res1 res2 : FinalEnv .anon × Env .anon}
    (h1 : ShardCollectorExec rt1 s st1 seeds1 res1)
    (h2 : ShardCollectorExec rt2 s st2 seeds2 res2) :
    rt1 = rt2 ∧ st1 = st2 ∧ seeds1 = seeds2 ∧ res1 = res2 := by
  unfold ShardCollectorExec at h1 h2
  dsimp only at h1 h2
  rcases h1 with ⟨ds1, ev1, pre1, hp1, hr1, _⟩ | ⟨hp1, hr1, _⟩ <;>
  rcases h2 with ⟨ds2, ev2, pre2, hp2, hr2, _⟩ | ⟨hp2, hr2, _⟩
  · have hEq := Option.some.inj (hp1.symm.trans hp2)
    injection hEq with hrt hst hsd hds hev hpre
    subst hrt; subst hst; subst hsd; subst hds; subst hev; subst hpre
    exact ⟨rfl, rfl, rfl, Option.some.inj (hr1.symm.trans hr2)⟩
  · exact nomatch (Option.some.inj (hp1.symm.trans hp2))
  · exact nomatch (Option.some.inj (hp1.symm.trans hp2))
  · have hEq := Option.some.inj (hp1.symm.trans hp2)
    injection hEq with hrt hst hsd
    subst hrt; subst hst; subst hsd
    exact ⟨rfl, rfl, rfl, Option.some.inj (hr1.symm.trans hr2)⟩

/-- Full authenticated, collector-pinned shard witness unpacked from `IxCCAiur.IxVM.verify = 1`
under shared role table `rt` at binding `b`, carrying collector constant provenance
(`ConstTrieAuthBoth`), per-seed ownership/order/full-wire-parse provenance (`A3`), AND exact
collector determinism (`ShardCollectorExec`, closing `A3d-1`)! -/
def ShardPreparedAt (rt : WRoleTable) (b : Address) (s : ShardLeafInput)
    (st : LoadedEnv) (seeds : List Addr64) (res : FinalEnv .anon × Env .anon) : Prop :=
  loadRoleTableStore s.params.index (addr64OfAddress b) = some rt ∧
  ConstTrieAuthBoth s.params.index st.consts ∧
  (∀ a ∈ seeds,
    addrSetContains st.assumedSet a = false ∧
    (∀ lc, constTrieLookup st.consts a = some lc →
      ∃ raw pc, s.params.index.readConst a = some raw ∧ lc.c = pc.c ∧
        parseWConstantWithRefs raw = some pc) ∧
    (s.params.index.absent a = false → a ∈ st.order)) ∧
  shardSeedsOf s.params s.claim = some seeds ∧
  ShardExec rt st seeds res ∧
  ShardCollectorExec rt s st seeds res

/-- **Determinism of `ShardPreparedAt` (`A3d-1` closure):**
all 6 fields of `st`, `seeds`, and `res` are uniquely determined by `s : ShardLeafInput` — no
synthetic `LoadedEnv` or flipped `allowNativePrims`/execution mode can satisfy `ShardPreparedAt`. -/
theorem shardPreparedAt_unique {rt1 rt2 : WRoleTable} {b : Address} {s : ShardLeafInput}
    {st1 st2 : LoadedEnv} {seeds1 seeds2 : List Addr64}
    {res1 res2 : FinalEnv .anon × Env .anon}
    (h1 : ShardPreparedAt rt1 b s st1 seeds1 res1)
    (h2 : ShardPreparedAt rt2 b s st2 seeds2 res2) :
    rt1 = rt2 ∧ st1 = st2 ∧ seeds1 = seeds2 ∧ res1 = res2 :=
  shardCollectorExec_unique h1.2.2.2.2.2 h2.2.2.2.2.2

private theorem prepareCheckStore_extract {s : Store} {validator : Nat} {payload : ByteList}
    {p : PreparedKernelClaim}
    (hp : prepareCheckStore s validator payload = some p) :
    let pCtx := parseClaimContext payload
    let pTarget := parseAddr64 pCtx.rest
    pCtx.ok = true ∧ pTarget.ok = true ∧
      match p with
      | .selfContained rt st seeds ds ev preOk =>
          loadRoleTableStore s pCtx.bindingAddr = some rt ∧
          seeds = [pTarget.addr] ∧
          ConstTrieAuthBoth s st.consts ∧
          addrSetContains st.assumedSet pTarget.addr = false ∧
          (∀ lc, constTrieLookup st.consts pTarget.addr = some lc →
            ∃ raw pc, s.readConst pTarget.addr = some raw ∧ lc.c = pc.c ∧
              parseWConstantWithRefs raw = some pc) ∧
          (s.absent pTarget.addr = false → pTarget.addr ∈ st.order) ∧
          buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)
      | .compositional rt st seeds =>
          loadRoleTableStore s pCtx.bindingAddr = some rt ∧
          seeds = [pTarget.addr] ∧
          ConstTrieAuthBoth s st.consts ∧
          addrSetContains st.assumedSet pTarget.addr = false ∧
          (∀ lc, constTrieLookup st.consts pTarget.addr = some lc →
            ∃ raw pc, s.readConst pTarget.addr = some raw ∧ lc.c = pc.c ∧
              parseWConstantWithRefs raw = some pc) ∧
          (s.absent pTarget.addr = false → pTarget.addr ∈ st.order) := by
  unfold prepareCheckStore at hp
  dsimp only at hp ⊢
  cases hval : isCheckValidator validator with
  | false => rw [hval] at hp; exact nomatch hp
  | true =>
    rw [hval] at hp; dsimp only at hp
    cases hctx : (parseClaimContext payload).ok with
    | false => rw [hctx] at hp; exact nomatch hp
    | true =>
      rw [hctx] at hp; dsimp only at hp
      cases htgt : (parseAddr64 (parseClaimContext payload).rest).ok with
      | false => rw [htgt] at hp; exact nomatch hp
      | true =>
        rw [htgt] at hp; dsimp only at hp
        cases hasm : (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).ok with
        | false => rw [hasm] at hp; exact nomatch hp
        | true =>
          rw [hasm] at hp; dsimp only at hp
          cases htr : checkTrailingEvalRootStore s validator
              (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at hp; exact nomatch hp
          | true =>
            rw [htr] at hp; dsimp only at hp
            cases hax : axiomsTreeOkStore s (parseClaimContext payload).hasAxioms
                (parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at hp; exact nomatch hp
            | true =>
              rw [hax] at hp; dsimp only at hp
              cases hrt : loadRoleTableStore s (parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at hp; exact nomatch hp
              | some rt =>
                rw [hrt] at hp; dsimp only at hp
                cases hinert : addrIsInertRole rt (parseAddr64 (parseClaimContext payload).rest).addr with
                | true => rw [hinert] at hp; exact nomatch hp
                | false =>
                  rw [hinert] at hp; dsimp only at hp
                  let tgt := (parseAddr64 (parseClaimContext payload).rest).addr
                  cases hHas : (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).hasAddr with
                  | false =>
                    rw [hHas] at hp; dsimp only at hp
                    have hAsmEmpty : addrSetOfAddr64List .empty .nil = .empty := rfl
                    have hNotInEmpty : addrSetContains .empty tgt = false := rfl
                    have hstInitEq :
                        { (default : LoadedEnv) with
                          consts := (default : LoadedEnv).consts, blobs := (default : LoadedEnv).blobs,
                          recsByMajor := (default : LoadedEnv).recsByMajor } = (default : LoadedEnv) := rfl
                    rw [hAsmEmpty, hNotInEmpty, hstInitEq] at hp; dsimp only at hp
                    cases hcol : collectStoreFuel s rt false false .empty .empty claimWalkFuel
                        [.enter tgt false false] .empty default with
                    | none => rw [hcol] at hp; exact nomatch hp
                    | some st =>
                      rw [hcol] at hp; dsimp only at hp
                      cases hna : addrSetContains st.assumedSet tgt with
                      | true => rw [hna] at hp; exact nomatch hp
                      | false =>
                        rw [hna] at hp; dsimp only at hp
                        cases hbd : buildDeclsFromLoaded rt b2m16PureAddr64 st with
                        | none => rw [hbd] at hp; exact nomatch hp
                        | some bRes =>
                          obtain ⟨ds, ev, preOk⟩ := bRes
                          rw [hbd] at hp; cases hp
                          obtain ⟨hB, hRoots⟩ := collectStoreFuel_from_empty_selfContained
                            (roots := [tgt]) (List.cons_ne_nil _ _) hcol
                          obtain ⟨hFull, hOrd⟩ := hRoots tgt List.mem_cons_self
                          exact ⟨rfl, rfl, rfl, rfl, hB, hna, hFull hna, hOrd, hbd⟩
                  | true =>
                    rw [hHas] at hp; dsimp only at hp
                    let asmRes := loadAssumptionTreeStore s
                      (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).addr
                    cases haok : asmRes.ok with
                    | false => rw [haok] at hp; exact nomatch hp
                    | true =>
                      rw [haok] at hp; dsimp only at hp
                      let asmSet := addrSetOfAddr64List .empty asmRes.leaves
                      cases hinAsm : addrSetContains asmSet tgt with
                      | true => rw [hinAsm] at hp; exact nomatch hp
                      | false =>
                        rw [hinAsm] at hp; dsimp only at hp
                        cases hpo : collectOwnedSetEnvStoreFuel s rt false asmSet .empty claimWalkFuel
                            [.enter tgt false] .empty default with
                        | none => rw [hpo] at hp; exact nomatch hp
                        | some pOwned =>
                          obtain ⟨ownedSet, stPre⟩ := pOwned
                          rw [hpo] at hp; dsimp only at hp
                          have hPinPre : TargetPinnedFull s tgt stPre.consts ∧ ConstTrieDepthLe 6 stPre.consts :=
                            collectOwnedSetEnvStoreFuel_target claimWalkFuel [.enter tgt false] .empty default
                              (fun _ _ h => nomatch h) trivial trivial (Or.inl hinAsm)
                              (Or.inr ⟨hinAsm, ⟨false, List.mem_cons_self⟩, fun h => nomatch h⟩) hpo
                          cases hcol1 : collectStoreFuel s rt true false asmSet ownedSet claimWalkFuel
                              [.enter tgt false false] .empty
                              { (default : LoadedEnv) with
                                consts := stPre.consts, blobs := stPre.blobs,
                                recsByMajor := stPre.recsByMajor } with
                          | none => rw [hcol1] at hp; exact nomatch hp
                          | some st =>
                            rw [hcol1] at hp; dsimp only at hp
                            have hPinAll : ∀ t ∈ [tgt], TargetPinnedFull s t stPre.consts := fun t ht => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact hPinPre.1
                            obtain ⟨hB, hRoots⟩ := collectStoreFuel_from_pinned
                              (roots := [tgt]) (List.cons_ne_nil _ _) hPinAll hcol1
                            cases hna : addrSetContains st.assumedSet tgt with
                            | true => rw [hna] at hp; exact nomatch hp
                            | false =>
                              rw [hna] at hp; cases hp
                              obtain ⟨hFull, hOrd⟩ := hRoots tgt List.mem_cons_self
                              exact ⟨rfl, rfl, rfl, rfl, hB, hna, hFull hna, fun _ => hOrd⟩

private theorem prepareCheckEnvStore_extract {s : Store} {validator : Nat} {payload : ByteList}
    {p : PreparedKernelClaim}
    (hp : prepareCheckEnvStore s validator payload = some p) :
    let pCtx := parseClaimContext payload
    let pRoot := parseAddr64 pCtx.rest
    let rootRes := loadAssumptionTreeStore s pRoot.addr
    pCtx.ok = true ∧ pRoot.ok = true ∧ rootRes.ok = true ∧
      ∃ h t, rootRes.leaves = .cons h t ∧
        let seeds0 := addr64ListToList (.cons h t)
        match p with
        | .selfContained rt st seeds ds ev preOk =>
            loadRoleTableStore s pCtx.bindingAddr = some rt ∧
            seeds = seeds0 ∧
            ConstTrieAuthBoth s st.consts ∧
            (∀ a ∈ seeds0,
              addrSetContains st.assumedSet a = false ∧
              (∀ lc, constTrieLookup st.consts a = some lc →
                ∃ raw pc, s.readConst a = some raw ∧ lc.c = pc.c ∧
                  parseWConstantWithRefs raw = some pc) ∧
              (s.absent a = false → a ∈ st.order)) ∧
            buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)
        | .compositional rt st seeds =>
            loadRoleTableStore s pCtx.bindingAddr = some rt ∧
            seeds = seeds0 ∧
            ConstTrieAuthBoth s st.consts ∧
            (∀ a ∈ seeds0,
              addrSetContains st.assumedSet a = false ∧
              (∀ lc, constTrieLookup st.consts a = some lc →
                ∃ raw pc, s.readConst a = some raw ∧ lc.c = pc.c ∧
                  parseWConstantWithRefs raw = some pc) ∧
              (s.absent a = false → a ∈ st.order)) := by
  unfold prepareCheckEnvStore at hp
  dsimp only at hp ⊢
  cases hval : isCheckValidator validator with
  | false => rw [hval] at hp; exact nomatch hp
  | true =>
    rw [hval] at hp; dsimp only at hp
    cases hctx : (parseClaimContext payload).ok with
    | false => rw [hctx] at hp; exact nomatch hp
    | true =>
      rw [hctx] at hp; dsimp only at hp
      cases hroot : (parseAddr64 (parseClaimContext payload).rest).ok with
      | false => rw [hroot] at hp; exact nomatch hp
      | true =>
        rw [hroot] at hp; dsimp only at hp
        cases hasm : (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).ok with
        | false => rw [hasm] at hp; exact nomatch hp
        | true =>
          rw [hasm] at hp; dsimp only at hp
          cases htr : checkTrailingEvalRootStore s validator
              (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at hp; exact nomatch hp
          | true =>
            rw [htr] at hp; dsimp only at hp
            cases hax : axiomsTreeOkStore s (parseClaimContext payload).hasAxioms
                (parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at hp; exact nomatch hp
            | true =>
              rw [hax] at hp; dsimp only at hp
              cases hrt : loadRoleTableStore s (parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at hp; exact nomatch hp
              | some rt =>
                rw [hrt] at hp; dsimp only at hp
                cases hrok : (loadAssumptionTreeStore s
                    (parseAddr64 (parseClaimContext payload).rest).addr).ok with
                | false => rw [hrok] at hp; exact nomatch hp
                | true =>
                  rw [hrok] at hp; dsimp only at hp
                  cases hrl : (loadAssumptionTreeStore s
                      (parseAddr64 (parseClaimContext payload).rest).addr).leaves with
                  | nil => rw [hrl] at hp; exact nomatch hp
                  | cons hd tl =>
                    rw [hrl] at hp; dsimp only at hp
                    let ownedList := addr64ListToList (.cons hd tl)
                    have hNeOwned : ownedList ≠ [] := List.cons_ne_nil _ _
                    cases hinert : anyAddrIsInertRole rt ownedList with
                    | true => rw [hinert] at hp; exact nomatch hp
                    | false =>
                      rw [hinert] at hp; dsimp only at hp
                      cases hHas : (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).hasAddr with
                      | false =>
                        rw [hHas] at hp; dsimp only at hp
                        have hAsmEmpty : addrSetOfAddr64List .empty .nil = .empty := rfl
                        have hstInitEq :
                            { (default : LoadedEnv) with
                              consts := (default : LoadedEnv).consts, blobs := (default : LoadedEnv).blobs,
                              recsByMajor := (default : LoadedEnv).recsByMajor } = (default : LoadedEnv) := rfl
                        rw [hAsmEmpty, hstInitEq] at hp
                        cases hna0 : anyDigestInSet .empty ownedList with
                        | true => rw [hna0] at hp; exact nomatch hp
                        | false =>
                          rw [hna0] at hp; dsimp only at hp
                          let origOwnedSet := addrSetOfAddr64List .empty (.cons hd tl)
                          cases hcol : collectStoreFuel s rt false true .empty origOwnedSet claimWalkFuel
                              (mkWorkItems false ownedList) .empty default with
                          | none => rw [hcol] at hp; exact nomatch hp
                          | some st =>
                            rw [hcol] at hp; dsimp only at hp
                            cases hna : anyDigestInSet st.assumedSet ownedList with
                            | true => rw [hna] at hp; exact nomatch hp
                            | false =>
                              rw [hna] at hp; dsimp only at hp
                              cases hbd : buildDeclsFromLoaded rt b2m16PureAddr64 st with
                              | none => rw [hbd] at hp; exact nomatch hp
                              | some bRes =>
                                obtain ⟨ds, ev, preOk⟩ := bRes
                                rw [hbd] at hp; cases hp
                                obtain ⟨hB, hRoots⟩ := collectStoreFuel_from_empty_selfContained hNeOwned hcol
                                have hAllNA := (anyDigestInSet_false_iff st.assumedSet ownedList).mp hna
                                refine ⟨rfl, rfl, rfl, hd, tl, rfl, rfl, rfl, hB, fun a ha => ?_, hbd⟩
                                obtain ⟨hFull, hOrd⟩ := hRoots a ha
                                exact ⟨hAllNA a ha, hFull (hAllNA a ha), hOrd⟩
                      | true =>
                        rw [hHas] at hp; dsimp only at hp
                        let asmRes := loadAssumptionTreeStore s
                          (parseOptAddr64 (parseAddr64 (parseClaimContext payload).rest).rest).addr
                        cases haok : asmRes.ok with
                        | false => rw [haok] at hp; exact nomatch hp
                        | true =>
                          rw [haok] at hp; dsimp only at hp
                          let asmSet := addrSetOfAddr64List .empty asmRes.leaves
                          cases hinAsm : anyDigestInSet asmSet ownedList with
                          | true => rw [hinAsm] at hp; exact nomatch hp
                          | false =>
                            rw [hinAsm] at hp; dsimp only at hp
                            have hAllNotInAsm := (anyDigestInSet_false_iff asmSet ownedList).mp hinAsm
                            let origOwnedSet := addrSetOfAddr64List .empty (.cons hd tl)
                            cases hpo : collectOwnedSetEnvStoreFuel s rt true asmSet origOwnedSet claimWalkFuel
                                (mkOwnedSetItems true ownedList) .empty default with
                            | none => rw [hpo] at hp; exact nomatch hp
                            | some pOwned =>
                              obtain ⟨ownedSet, stPre⟩ := pOwned
                              rw [hpo] at hp; dsimp only at hp
                              have hPinAll : ∀ a ∈ ownedList, TargetPinnedFull s a stPre.consts := fun a ha =>
                                (collectOwnedSetEnvStoreFuel_target claimWalkFuel (mkOwnedSetItems true ownedList) .empty default
                                  (fun _ _ h => nomatch h) trivial trivial (Or.inl (hAllNotInAsm a ha))
                                  (Or.inr ⟨hAllNotInAsm a ha, ⟨true, mkOwnedSetItems_enter_mem true ha⟩, fun h => nomatch h⟩) hpo).1
                              cases hcol1 : collectStoreFuel s rt true true asmSet ownedSet claimWalkFuel
                                  (mkWorkItems true ownedList) .empty
                                  { (default : LoadedEnv) with
                                    consts := stPre.consts, blobs := stPre.blobs,
                                    recsByMajor := stPre.recsByMajor } with
                              | none => rw [hcol1] at hp; exact nomatch hp
                              | some st =>
                                rw [hcol1] at hp; dsimp only at hp
                                obtain ⟨hB, hRoots⟩ := collectStoreFuel_from_pinned hNeOwned hPinAll hcol1
                                cases hna : anyDigestInSet st.assumedSet ownedList with
                                | true => rw [hna] at hp; exact nomatch hp
                                | false =>
                                  rw [hna] at hp; cases hp
                                  have hAllNA := (anyDigestInSet_false_iff st.assumedSet ownedList).mp hna
                                  refine ⟨rfl, rfl, rfl, hd, tl, rfl, rfl, rfl, hB, fun a ha => ?_⟩
                                  obtain ⟨hFull, hOrd⟩ := hRoots a ha
                                  exact ⟨hAllNA a ha, hFull (hAllNA a ha), fun _ => hOrd⟩

/-- **Strictly verifier-hashed shard unpacker (`A3` + `A4`)**:
unpacks an accepted `IxCCAiur.IxVM.verify s.params d_s = 1` on any in-scope `Check` or `CheckEnv`
shard into EITHER `CompiledLeaf.RunHashedCollision hashed refs` OR a full `ShardPreparedAt rt b s st seeds res`
carrying authenticated `ConstTrieAuthBoth` + owned-seed full-wire-parse + order provenance! -/
theorem verifyShard_unpack_runHashed {hashed refs : List ByteArray} {b : Address} {s : ShardLeafInput}
    (hok : ParamsByteListOk s.params)
    (hpMem : byteArrayOfByteList s.params.claim ∈ hashed)
    (hrMem : s.claimBytes ∈ refs)
    (hDe : Ix.Claim.de s.claimBytes = .ok s.claim)
    (hScope : ShardClaimInScope b s.claim)
    (hVer :
      let d := addr64OfAddress (Address.blake3Pure s.claimBytes)
      IxCCAiur.IxVM.verify s.params d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
      ∃ rt st seeds res, ShardPreparedAt rt b s st seeds res := by
  dsimp only at hVer
  generalize hdDef : addr64OfAddress (Address.blake3Pure s.claimBytes) = d at hVer
  cases d with
  | mk dLo dHi =>
    rcases dLo with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
    rcases dHi with ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩
    dsimp only at hVer
    unfold IxCCAiur.IxVM.verify verifyClaimStore at hVer
    cases hrc : s.params.index.readClaim (addr64OfWords16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) with
    | none => rw [hrc] at hVer; exact absurd_zero_eq_one hVer
    | some claimBytes =>
      rw [hrc] at hVer; dsimp only at hVer
      obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
      unfold addr64OfWords16 at hhash
      rw [← hdDef] at hhash
      have hclaimEq : s.params.index.claim = s.params.claim := rfl
      rw [hclaimEq] at hcb; subst hcb
      rcases claim_eq_or_runHashedCollision hok.1 hpMem hrMem hhash with hEq | hCol
      · right
        rw [hEq] at hVer
        cases hcl : s.claim with
        | check ctx target _ =>
          rw [hcl] at hDe hScope
          obtain ⟨hspec, hbind⟩ := hScope
          obtain ⟨hhdrOk, hkind, hval, hpCtxOk, hBindAddr, _, hpTgtOk, hTgtAddr, _, _, _⟩ :=
            claimDe_check_refines_wire hspec hDe
          have hval34 : (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 3 ∨
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 4 := by
            rw [hval]; cases ctx.bindingAssumed <;> simp
          have hhdrRestOk : ByteListOk (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest :=
            (parseClaimHeader_reads (byteListOk_ofByteArray s.claimBytes) rfl hhdrOk
              (Or.inr (Or.inl ⟨hkind, hval34⟩))).1
          obtain ⟨hdBind, _, hpCtxRestOk, _⟩ := parseClaimContext_reads hhdrRestOk rfl hpCtxOk
          have hdTgt : Addr64Ok
              (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr :=
            (parseAddr64_reads hpCtxRestOk rfl hpTgtOk).1
          have hBindDig : (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).bindingAddr =
              addr64OfAddress b := by
            rw [← hbind, ← hBindAddr, addr64OfAddress_ofAddr64 hdBind]
          have hTgtDig : (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr =
              addr64OfAddress target := by
            rw [← hTgtAddr, addr64OfAddress_ofAddr64 hdTgt]
          rw [hhdrOk, hkind] at hVer; dsimp only at hVer
          unfold verifyCheckStore at hVer
          cases hp : prepareCheckStore s.params.index
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest with
          | none => rw [hp] at hVer; exact absurd_zero_eq_one hVer
          | some prep =>
            have hex := prepareCheckStore_extract hp
            rw [hp] at hVer; dsimp only at hex
            cases prep with
            | selfContained rt st seeds ds ev preOk =>
              dsimp only at hVer hex
              obtain ⟨_, _, hrt, rfl, hAuth, hNA, hFull, hOrd, hbd⟩ := hex
              rw [hBindDig] at hrt
              rw [hTgtDig] at hp hVer hNA hFull hOrd
              cases hrk : runCertifiedKernelTrie preOk ev ds with
              | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hrk] at hVer; dsimp only at hVer
                cases hss : seedsStored rt b2m16PureAddr64 st res.1.trie [addr64OfAddress target] with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  refine ⟨rt, st, [addr64OfAddress target], res, hrt, hAuth, ?_, by rw [hcl]; rfl,
                    .selfContained ds ev preOk hbd hrk hss,
                    Or.inl ⟨ds, ev, preOk, by rw [hcl]; exact hp, hrk, hss⟩⟩
                  intro a ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  subst ha; exact ⟨hNA, hFull, hOrd⟩
            | compositional rt st seeds =>
              dsimp only at hVer hex
              obtain ⟨_, _, hrt, rfl, hAuth, hNA, hFull, hOrd⟩ := hex
              rw [hBindDig] at hrt
              rw [hTgtDig] at hp hVer hNA hFull hOrd
              cases hri : runInterleavedWith
                  (validatorAllowsNativePrims (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator)
                  rt b2m16PureAddr64 st with
              | none => rw [hri] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hri] at hVer; dsimp only at hVer
                cases hss : seedsStored rt b2m16PureAddr64 st res.1.trie [addr64OfAddress target] with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  refine ⟨rt, st, [addr64OfAddress target], res, hrt, hAuth, ?_, by rw [hcl]; rfl,
                    .compositional _ hri hss,
                    Or.inr ⟨by rw [hcl]; exact hp, hri, hss⟩⟩
                  intro a ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  subst ha; exact ⟨hNA, hFull, hOrd⟩
        | checkEnv ctx root asm =>
          rw [hcl] at hDe hScope
          obtain ⟨hspec, hnoClass, hbind⟩ := hScope
          obtain ⟨hhdrOk, hkind, hval, hpCtxOk, hBindAddr, _, hpRootOk, hRootAddr, _, _, _⟩ :=
            claimDe_checkEnv_refines_wire hspec hnoClass hDe
          have hval34 : (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 3 ∨
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 4 := by
            rw [hval]; cases ctx.bindingAssumed <;> simp
          have hhdrRestOk : ByteListOk (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest :=
            (parseClaimHeader_reads (byteListOk_ofByteArray s.claimBytes) rfl hhdrOk
              (Or.inr (Or.inr (Or.inl ⟨hkind, hval34⟩)))).1
          obtain ⟨hdBind, _, hpCtxRestOk, _⟩ := parseClaimContext_reads hhdrRestOk rfl hpCtxOk
          have hdRoot : Addr64Ok
              (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr :=
            (parseAddr64_reads hpCtxRestOk rfl hpRootOk).1
          have hBindDig : (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).bindingAddr =
              addr64OfAddress b := by
            rw [← hbind, ← hBindAddr, addr64OfAddress_ofAddr64 hdBind]
          have hRootDig : (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr =
              addr64OfAddress root := by
            rw [← hRootAddr, addr64OfAddress_ofAddr64 hdRoot]
          rw [hhdrOk, hkind] at hVer; dsimp only at hVer
          unfold verifyCheckEnvStore at hVer
          cases hp : prepareCheckEnvStore s.params.index
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest with
          | none => rw [hp] at hVer; exact absurd_zero_eq_one hVer
          | some prep =>
            have hex := prepareCheckEnvStore_extract hp
            rw [hp] at hVer; dsimp only at hex
            obtain ⟨_, _, hrok, hd, tl, hrl, hbr⟩ := hex
            rw [hRootDig] at hrok hrl
            have hSeedsEq : shardSeedsOf s.params (.checkEnv ctx root asm) =
                some (addr64ListToList (.cons hd tl)) := by
              unfold shardSeedsOf; dsimp only; rw [hrok, hrl]
            cases prep with
            | selfContained rt st seeds ds ev preOk =>
              dsimp only at hVer hbr
              obtain ⟨hrt, rfl, hAuth, hSeedsProv, hbd⟩ := hbr
              rw [hBindDig] at hrt
              cases hrk : runCertifiedKernelTrie preOk ev ds with
              | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hrk] at hVer; dsimp only at hVer
                cases hss : seedsStored rt b2m16PureAddr64 st res.1.trie
                    (addr64ListToList (.cons hd tl)) with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  exact ⟨rt, st, addr64ListToList (.cons hd tl), res, hrt, hAuth, hSeedsProv,
                    by rw [hcl]; exact hSeedsEq, .selfContained ds ev preOk hbd hrk hss,
                    Or.inl ⟨ds, ev, preOk, by rw [hcl]; exact hp, hrk, hss⟩⟩
            | compositional rt st seeds =>
              dsimp only at hVer hbr
              obtain ⟨hrt, rfl, hAuth, hSeedsProv⟩ := hbr
              rw [hBindDig] at hrt
              cases hri : runInterleavedWith
                  (validatorAllowsNativePrims (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator)
                  rt b2m16PureAddr64 st with
              | none => rw [hri] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hri] at hVer; dsimp only at hVer
                cases hss : seedsStored rt b2m16PureAddr64 st res.1.trie
                    (addr64ListToList (.cons hd tl)) with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  exact ⟨rt, st, addr64ListToList (.cons hd tl), res, hrt, hAuth, hSeedsProv,
                    by rw [hcl]; exact hSeedsEq, .compositional _ hri hss,
                    Or.inr ⟨by rw [hcl]; exact hp, hri, hss⟩⟩
        | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
          rw [hcl] at hScope; exact False.elim hScope
      · exact Or.inl hCol

/-- Legacy wrapper of `verifyShard_unpack_runHashed` over `HashedCollision pool`. -/
theorem verifyShard_unpack {pool : List ByteArray} {b : Address} {s : ShardLeafInput}
    (hok : ParamsByteListOk s.params)
    (hpMem : byteArrayOfByteList s.params.claim ∈ pool)
    (hrMem : s.claimBytes ∈ pool)
    (hDe : Ix.Claim.de s.claimBytes = .ok s.claim)
    (hScope : ShardClaimInScope b s.claim)
    (hVer :
      let d := addr64OfAddress (Address.blake3Pure s.claimBytes)
      IxCCAiur.IxVM.verify s.params d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    HashedCollision pool ∨
      ∃ rt st seeds res,
        loadRoleTableStore s.params.index (addr64OfAddress b) = some rt ∧
        shardSeedsOf s.params s.claim = some seeds ∧
        ShardExec rt st seeds res := by
  rcases verifyShard_unpack_runHashed hok hpMem hrMem hDe hScope hVer with
    ⟨x, hx, y, hy, hne, heq⟩ | ⟨rt, st, seeds, res, hrt, _, _, hSm, hExec, _⟩
  · refine Or.inl ⟨x, hx, y, ?_, hne, heq⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hy1
    · exact hy2
  · exact Or.inr ⟨rt, st, seeds, res, hrt, hSm, hExec⟩


/-! ## Section 3: `PartitionScheduleFrom`, Execution-Coupled `ShardGluesFrom` & `ShardExecChain`, and `SeedSingletonByteTied` (`A1`, `A3`) -/

/-- A multi-leaf partition schedule over `Ix.Kernel.PartitionStep` starting from an arbitrary
certified base environment `X₀` (e.g. the `Binding` leaf's verified environment `envB`).
Completely independent of the set-theoretic universe `V`, so a single constructed schedule
delivers `Ix.Kernel.Model W X` for EVERY `Ix.Kernel.SetTheory W` across all universes! -/
inductive PartitionScheduleFrom (n : Nat) (X₀ : Env .anon) :
    (Fin n → Env .anon) → Env .anon → Prop where
  | empty : PartitionScheduleFrom n X₀ (fun _ => Env.empty) X₀
  | step {leafEnvs leafEnvs' : Fin n → Env .anon} {X X' : Env .anon} :
      PartitionScheduleFrom n X₀ leafEnvs X →
      PartitionStep n leafEnvs X leafEnvs' X' →
      PartitionScheduleFrom n X₀ leafEnvs' X'

/-- Lift any single-leaf schedule `LeafScheduleFrom (leafEnvs k) X envLeaf' X'` at slot `k`
directly onto an existing `PartitionScheduleFrom n X₀ leafEnvs X`. -/
theorem LeafScheduleFrom.liftToPartitionFrom {n : Nat} {X₀ : Env .anon} (k : Fin n)
    {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
    (hpart : PartitionScheduleFrom n X₀ leafEnvs X)
    (hleaf : LeafScheduleFrom (leafEnvs k) X envLeaf' X') :
    PartitionScheduleFrom n X₀ (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [hfun]
    exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStep ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionScheduleFrom.step ih (hstepAt.toPartitionStep k)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [hfun] at hnext
    exact hnext

/-- **Universe-polymorphic soundness of `PartitionScheduleFrom`**:
given `EnvModelT W .verified X₀` in ANY set theory `W : Type u`, a completed
`PartitionScheduleFrom n X₀ leafEnvs X` yields `EnvModelT W .verified X`,
`Nonempty (Ix.Kernel.Model W X)`, `Ix.Kernel.Consistent X` (no `False`), no `Empty`,
and `∀ j : Fin n, EnvExtThmBlind (leafEnvs j) X`. -/
theorem partitionScheduleFrom_envModelT (W : Type u) [SetTheory W] {n : Nat}
    {X₀ : Env .anon} {leafEnvs : Fin n → Env .anon} {X : Env .anon}
    (hM0 : EnvModelTU W .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hsched : PartitionScheduleFrom n X₀ leafEnvs X) :
    EnvModelT W .verified X ∧
    (∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelTU W .verified X ∧ NoProjFnNames X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, hnpf0, fun _ => EnvExtCoherent.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih => exact partition_step_envModelTU hstep ih.1 ih.2.1 ih.2.2
  obtain ⟨hM, _, hExt⟩ := hcore
  have hMT : EnvModelT W .verified X := hM.toT
  have hM' := hMT
  obtain ⟨⟨mp, _⟩, _⟩ := hM'
  refine ⟨hMT, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

/-- Every owned declaration emitted by an accepted shard execution on `(rt, st)` is kept in `X`
via `DeclKeptIn X d`. -/
inductive ShardDeclKeptIn (rt : WRoleTable) (st : LoadedEnv) (X : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (hbuild : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk))
      (hkept : ∀ d ∈ ds, DeclKeptIn X d) :
      ShardDeclKeptIn rt st X
  | compositional (natAssumed : Bool) (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt b2m16PureAddr64 st
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := natAssumed } [] st.order =
        some (planned, steps))
      (hkept : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
        ∀ d ∈ ds, DeclKeptIn X d) :
      ShardDeclKeptIn rt st X

theorem ShardDeclKeptIn.weaken {rt : WRoleTable} {st : LoadedEnv} {X X' : Env .anon}
    (hExt : EnvExt X X') (h : ShardDeclKeptIn rt st X) :
    ShardDeclKeptIn rt st X' := by
  cases h with
  | selfContained ds ev preOk hbuild hkept =>
    exact .selfContained ds ev preOk hbuild (fun d hd => (hkept d hd).weaken hExt)
  | compositional natAssumed planned steps hplan hkept =>
    exact .compositional natAssumed planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).weaken hExt)

/-- **Universe-free, execution-coupled single-shard gluing witness (`A1`)**:
couples a concrete accepted `ShardExec rt st seeds res` directly to an actual `DeclsGlueFrom`
or `InterleavedStepsGlue` derivation from the ACTUAL accumulated environment `X` to the ACTUAL
next environment `X'`. Zero universal `∀ X` quantification and zero `SetTheory` universe
dependency! -/
inductive ShardGluesFrom (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (planned : List (ConstantInfo .anon))
      (hbuild : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk))
      (hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)
      (hglue : DeclsGlueFrom claimKernelFuel preOk ev (mkFinalEnv (mkFinalTrie planned) 0)
        0 Env.empty X ds X') :
      ShardGluesFrom rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt b2m16PureAddr64 st
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
      (hrun : runInterleavedWith allowNativePrims rt b2m16PureAddr64 st = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)
      (hglue : InterleavedStepsGlue
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0)
        0 Env.empty X steps X') :
      ShardGluesFrom rt st seeds res X X'

/-- **Single-shard execution-coupled advance (`A1`)**:
advances `X` to the EXACT `X'` fixed by `ShardGluesFrom rt st seeds res X X'`, yielding
`EnvExt X X'`, `EnvModelT V .verified X'`, `EnvExtThmBlind res.2 X'`, every seed stored in `X'`,
`LeafScheduleFrom Env.empty X res.2 X'`, AND `ShardDeclKeptIn rt st X'`. -/
theorem shardGluesFrom_advance (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List Addr64}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelTU V .verified X)
    (hnpf : NoProjFnNames X)
    (hGlue : ShardGluesFrom rt st seeds res X X') :
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent res.2 X' ∧
    (∀ a ∈ seeds, SeedStoredInEnv rt b2m16PureAddr64 st X' a) ∧
    LeafScheduleFrom Env.empty X res.2 X' ∧
    ShardDeclKeptIn rt st X' := by
  cases hGlue with
  | selfContained ds ev preOk planned hbuild hplan hrun hseeds hglue =>
    unfold runCertifiedKernelTrie at hrun
    rw [hplan] at hrun; dsimp only at hrun
    cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel preOk ev planned ds with
    | error _ => rw [hchk] at hrun; exact nomatch hrun
    | ok res0 =>
      rw [hchk] at hrun
      obtain rfl := Option.some.inj hrun
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
      dsimp only at hchk
      rw [addedRecCtorsOkIdx_empty_false_pg] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) planned = mkFinalTrie planned := rfl
      have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hnat0 : (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts) = true := rfl
      have hctx0 : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
      rw [hmkEq, hlen0, Nat.zero_add, hnat0, hctx0] at hchk
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel preOk ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => simp only [hl] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx', limit', env'⟩ := st1
        simp only [hl] at hchk
        by_cases hlim : Nat.beq limit' planned.length = true
        · simp only [hlim, ↓reduceIte] at hchk
          obtain rfl := SilentM.ok.inj hchk
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          have hinv := mkFinalTrie_inv planned
          have hwfT := mkFinalTrie_wf planned
          have hag0 := mkFinalTrie_agree planned
          have hcaps0 := FinalCapsMatch.mkFinalEnv hag0
          have hnlaEnd : NoLateAux (mkFinalEnv (mkFinalTrie planned) 0).trie limit' :=
            NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
          obtain ⟨ht', _, _, hag', _, _, _, _, _, hXX', hM', hnpf', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_leafSchedule hglue hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
              (PrimEnableValidND.empty PrimEnable.none) hM hnpf (EnvExtCoherent.of_envExt (envExt_empty X)) hl
          have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
            rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
          exact ⟨hXX', hM', hnpf', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
            .selfContained ds ev preOk hbuild (fun d hd => (hkept d hd).2)⟩
        · simp only [hlim] at hchk; exact nomatch hchk
  | compositional allowNativePrims planned steps hplan hrun hseeds hglue =>
    unfold runInterleavedWith at hrun
    dsimp only at hrun
    rw [hplan] at hrun; dsimp only at hrun
    let p : PrimEnable := match allowNativePrims with
      | true => primEnableForPlan (mkFinalTrie planned) steps
      | false => PrimEnable.none
    have hglue' : InterleavedStepsGlue
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0)
        0 Env.empty X steps X' := by
      cases allowNativePrims <;> exact hglue
    have hrun' : (match execInterleavedFinalLoop (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => none
        | some (ctx', limit', env') =>
          match Nat.beq limit' planned.length with
          | true => some (ctx', env')
          | false => none) = some res := by
      cases allowNativePrims <;> exact hrun
    cases hexec : execInterleavedFinalLoop (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
    | none => rw [hexec] at hrun'; exact nomatch hrun'
    | some st1 =>
      obtain ⟨ctx', limit', env'⟩ := st1
      rw [hexec] at hrun'; dsimp only at hrun'
      cases hlim : Nat.beq limit' planned.length with
      | false => rw [hlim] at hrun'; exact nomatch hrun'
      | true =>
        rw [hlim] at hrun'
        obtain rfl := Option.some.inj hrun'
        have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
        have hinv : FinalTrieInv (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie :=
          mkFinalTrie_inv planned
        have hwfT : (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie.WF :=
          mkFinalTrie_wf planned
        have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
          mkFinalTrie_agree planned
        have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) Env.empty :=
          FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0
        have hnlaEnd : NoLateAux (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie limit' :=
          NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
        obtain ⟨ht', _, _, hag', _, _, _, hXX', hM', hnpf', hx', hsched, hkept⟩ :=
          execInterleavedFinalLoop_leafSchedule hglue' hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
            (PrimEnableValidND.empty p) hM hnpf (EnvExtCoherent.of_envExt (envExt_empty X)) hexec
        have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
          rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        exact ⟨hXX', hM', hnpf', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
          .compositional allowNativePrims planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).2)⟩

/-- **Universe-free, execution-coupled partition gluing chain (`ShardExecChain`, `A1`)**:
inductively threads concrete `ShardGluesFrom` derivations across the ACTUAL accumulated
environments `X₀ → X₁ → ... → X_fin` for an ordered list of unpacked shard executions.
Zero universal `∀ X` quantification and zero set-theoretic universe dependence! -/
inductive ShardExecChain (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : ShardExecChain rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List Addr64} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
      (hstep : ShardGluesFrom rtB st seeds res X X1)
      (hrest : ShardExecChain rtB X1 rest Xfin) :
      ShardExecChain rtB X ((st, seeds, res) :: rest) Xfin

private theorem shardExecChain_prefix_sound (V : Type w) [SetTheory V] {rtB : WRoleTable}
    {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelTU V .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hChain : ShardExecChain rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelTU V .verified Xfin ∧
    NoProjFnNames Xfin ∧
    PartitionScheduleFrom execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB b2m16PureAddr64 (execs[j.1]'j.2).1 Xfin a) ∧
    (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
  -- Prove by reverse-prefix (append-on-left via `PartitionScheduleFrom.step` induction on `hrest`)!
  let consEnv : ∀ {n : Nat}, Env .anon → (Fin n → Env .anon) → Fin (n + 1) → Env .anon :=
    fun e0 f j => match j with
      | ⟨0, _⟩ => e0
      | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  have hLiftHead : ∀ {n : Nat} {X₀' X₁' X₂' : Env .anon} {e0 : Env .anon}
      {tailEnvs : Fin n → Env .anon},
      PartitionScheduleFrom (n + 1) X₀' (consEnv e0 (fun _ => Env.empty)) X₁' →
      PartitionScheduleFrom n X₁' tailEnvs X₂' →
      PartitionScheduleFrom (n + 1) X₀' (consEnv e0 tailEnvs) X₂' := by
    intro n X₀' X₁' X₂' e0 tailEnvs hHead hTail
    have hFun : ∀ (l1 : Fin n → Env .anon) (k : Fin n) (e' : Env .anon),
        (fun j : Fin (n + 1) =>
          if j = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ then e' else consEnv e0 l1 j) =
        consEnv e0 (fun m => if m = k then e' else l1 m) := by
      intro l1 k e'
      funext j
      cases j with
      | mk v hv =>
        cases v with
        | zero =>
          dsimp only [consEnv]
          rw [ite_eq_right (fun heq => Nat.noConfusion (congrArg Fin.val heq))]
        | succ m =>
          dsimp only [consEnv]
          by_cases hmk : m = k.1
          · have h1 : (⟨m + 1, hv⟩ : Fin (n + 1)) = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :=
              Fin.ext (congrArg Nat.succ hmk)
            have h2 : (⟨m, Nat.lt_of_succ_lt_succ hv⟩ : Fin n) = k := Fin.ext hmk
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h1 : (⟨m + 1, hv⟩ : Fin (n + 1)) ≠ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :=
              fun heq => hmk (Nat.succ.inj (congrArg Fin.val heq))
            have h2 : (⟨m, Nat.lt_of_succ_lt_succ hv⟩ : Fin n) ≠ k :=
              fun heq => hmk (congrArg Fin.val heq)
            rw [ite_eq_right h1, ite_eq_right h2]
    induction hTail with
    | empty => exact hHead
    | @step l1 l2 Xa Xb _ hst ih =>
      cases hst with
      | @assumed k _ _ ctx ctx' limit limit' envLeaf' cis hinv hag hcaps hrc hadv hcoh =>
        have hst' := PartitionStep.assumed (md := .anon) (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) (X := Xa) hinv hag hcaps hrc hadv hcoh
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFrom.step ih hst'
      | @owned k _ _ _ fuel pre ev ctx ctx' limit limit' envLeaf' d
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
        have hst' := PartitionStep.owned (md := .anon) (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) (X := Xa) (X' := Xb)
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFrom.step ih hst'
      | @ownedIdemp k _ _ fuel pre ev ctx ctx' limit limit' envLeaf' d added
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
        have hst' := PartitionStep.ownedIdemp (md := .anon) (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) (X := Xa)
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFrom.step ih hst'
  induction hChain with
  | nil X =>
    have hFun : (fun j : Fin ([] : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))).length =>
        (([] : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)))[j.1]'j.2).2.2.2) =
        (fun _ => Env.empty) := by
      funext j; exact Fin.elim0 j
    rw [hFun]
    exact ⟨EnvExt.refl X, hM0, hnpf0, .empty, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | @cons X X1 Xfin st seeds res rest hstep hrest ih =>
    obtain ⟨hXX1, hM1, hnpf1, hx1, hSeeds1, hLeaf1, hKept1⟩ := shardGluesFrom_advance V hM0 hnpf0 hstep
    obtain ⟨hX1Fin, hMFin, hnpfFin, hTailSched, hTailExt, hTailSeeds, hTailKept⟩ := ih hM1 hnpf1
    have hHead0 : PartitionScheduleFrom (rest.length + 1) X
        (fun j : Fin (rest.length + 1) =>
          if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) X1 :=
      LeafScheduleFrom.liftToPartitionFrom ⟨0, Nat.zero_lt_succ _⟩ PartitionScheduleFrom.empty hLeaf1
    have hHeadEq : (fun j : Fin (rest.length + 1) =>
          if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) =
        consEnv res.2 (fun _ => Env.empty) := by
      funext j
      cases j with
      | mk v hv =>
        cases v with
        | zero =>
          dsimp only [consEnv]
          rw [ite_eq_left rfl]
        | succ _ =>
          dsimp only [consEnv]
          rw [ite_eq_right (fun heq => Nat.noConfusion (congrArg Fin.val heq))]
    rw [hHeadEq] at hHead0
    have hAllSched := hLiftHead hHead0 hTailSched
    have hFinalEq : consEnv res.2 (fun k : Fin rest.length => (rest[k.1]'k.2).2.2.2) =
        (fun j : Fin ((st, seeds, res) :: rest).length => (((st, seeds, res) :: rest)[j.1]'j.2).2.2.2) := by
      funext j; cases j with | mk v hv => cases v <;> rfl
    rw [hFinalEq] at hAllSched
    refine ⟨hXX1.trans hX1Fin, hMFin, hnpfFin, hAllSched, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | mk v hv =>
        cases v with
        | zero => exact hx1.trans (EnvExtCoherent.of_envExt hX1Fin)
        | succ k => exact hTailExt ⟨k, Nat.lt_of_succ_lt_succ hv⟩
    · intro j a ha
      cases j with
      | mk v hv =>
        cases v with
        | zero => exact (hSeeds1 a ha).weaken hX1Fin
        | succ k => exact hTailSeeds ⟨k, Nat.lt_of_succ_lt_succ hv⟩ a ha
    · intro j
      cases j with
      | mk v hv =>
        cases v with
        | zero => exact hKept1.weaken hX1Fin
        | succ k => exact hTailKept ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-- **Soundness of `ShardExecChain` (`A1`)**:
turns any universe-free `ShardExecChain rtB X₀ execs Xfin` plus `EnvModelTU V .verified X₀` and
`NoProjFnNames X₀` into `EnvExt X₀ Xfin`, `EnvModelT V .verified Xfin`, `PartitionScheduleFrom`,
per-shard `EnvExtCoherent`, per-shard `SeedStoredInEnv`, AND per-shard `ShardDeclKeptIn`! -/
theorem shardExecChain_sound (V : Type w) [SetTheory V] {rtB : WRoleTable}
    {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelTU V .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hChain : ShardExecChain rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFrom execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB b2m16PureAddr64 (execs[j.1]'j.2).1 Xfin a) ∧
    (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
  obtain ⟨hExt, hM, _, hSched, hCoh, hSeeds, hKept⟩ := shardExecChain_prefix_sound V hM0 hnpf0 hChain
  exact ⟨hExt, hM.toT, hSched, hCoh, hSeeds, hKept⟩

/-- **Authenticated Singleton Seed-to-Byte Tie (`A3`)**:
for any claimed seed `a` of an accepted shard `(rtB, st, p, X_final)`:
1. `st.consts` stores `lc` at `a`, authenticated directly by `p.index.readConst a = some raw`
   (`b2m16PureAddr64 raw = a`) and decoded in full by `parseWConstantWithRefs raw = some pc`
   with `lc.c = pc.c`;
2. Whenever `lc.c.info` is a singleton `.defn` or `.axio`, `wSingletonToDeclPre` decodes `lc.c`
   into `d0`, and a declaration `d` matching `d0`'s exact `ConstantVal` header
   (`SingletonDeclHeaderMatch d0 d`) is kept in `X_final` (`DeclKeptIn X_final d`), tying the
   constant stored in `X_final` directly back to the authenticated wire bytes `raw`! -/
def SeedSingletonByteTied (rtB : WRoleTable) (st : LoadedEnv) (p : VerifyParams)
    (X : Env .anon) (a : Addr64) : Prop :=
  ∃ lc raw pc,
    constTrieLookup st.consts a = some lc ∧
    p.index.readConst a = some raw ∧
    lc.c = pc.c ∧
    parseWConstantWithRefs raw = some pc ∧
    (((∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) →
      ∃ d0 p1 d,
        wSingletonToDeclPre rtB a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
        SingletonDeclHeaderMatch d0 d ∧
        DeclKeptIn X d)

theorem SeedSingletonByteTied.weaken {rtB : WRoleTable} {st : LoadedEnv} {p : VerifyParams}
    {X X' : Env .anon} {a : Addr64}
    (hExt : EnvExt X X') (h : SeedSingletonByteTied rtB st p X a) :
    SeedSingletonByteTied rtB st p X' a := by
  obtain ⟨lc, raw, pc, hlk, hrc, hc, hparse, hSing⟩ := h
  refine ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hs => ?_⟩
  obtain ⟨d0, p1, d, hw, hm, hdk⟩ := hSing hs
  exact ⟨d0, p1, d, hw, hm, hdk.weaken hExt⟩

theorem seedSingletonByteTied_of_prepared {rtB : WRoleTable} {b : Address} {s : ShardLeafInput}
    {st : LoadedEnv} {seeds : List Addr64} {res : FinalEnv .anon × Env .anon}
    {X : Env .anon} {a : Addr64}
    (hPrep : ShardPreparedAt rtB b s st seeds res)
    (hSeed : SeedStoredInEnv rtB b2m16PureAddr64 st X a)
    (hKept : ShardDeclKeptIn rtB st X)
    (ha : a ∈ seeds) :
    SeedSingletonByteTied rtB st s.params X a := by
  obtain ⟨lc, hlk, _⟩ := hSeed
  obtain ⟨hNotAsm, hFull, hOrd⟩ := hPrep.2.2.1 a ha
  obtain ⟨raw, pc, hrc, hc, hparse⟩ := hFull lc hlk
  have hNotAbs : s.params.index.absent a = false := by
    unfold Store.absent; rw [(readAuth_sound hrc).1]; rfl
  have hInOrd : a ∈ st.order := hOrd hNotAbs
  refine ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hSing => ?_⟩
  cases hKept with
  | selfContained ds ev preOk hbuild hkd =>
    obtain ⟨d0, p1, d, hw, hm, hdIn⟩ :=
      buildDeclsFromLoaded_emits_owned_singleton hbuild hInOrd hNotAsm hlk hSing
    exact ⟨d0, p1, d, hw, hm, hkd d hdIn⟩
  | compositional _ planned steps hplan hkd =>
    obtain ⟨d0, p1, dsA, effPre, d, hw, hStepIn, hm, hdIn⟩ :=
      planInterleavedLoop_emits_owned_singleton hplan hInOrd hNotAsm hlk hSing
    exact ⟨d0, p1, d, hw, hm, hkd dsA effPre hStepIn d hdIn⟩

/-- **Direct `A3` Non-Contradiction Consequence (`seedSingletonByteTied_no_False`)**:
if `X` is consistent (`Ix.Kernel.Consistent X`) and `SeedSingletonByteTied rtB st p X a` holds on
a singleton `.defn` or `.axio` seed `a`, then `wSingletonToDeclPre` CANNOT decode `a`'s
authenticated wire constant into a definition, theorem, non-compiler-trust opaque, or
non-compiler-trust/non-quotSound/non-sorryAx axiom whose wire type is `False` (`.const falseName []`)! -/
theorem seedSingletonByteTied_no_False {rtB : WRoleTable} {st : LoadedEnv} {p : VerifyParams}
    {X : Env .anon} {a : Addr64}
    (hCons : Ix.Kernel.Consistent X)
    (hTied : SeedSingletonByteTied rtB st p X a)
    {lc : LoadedConst} (hlk : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa))
    {d0 : Declaration .anon} {p1 : Bool}
    (hw : wSingletonToDeclPre rtB a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1)) :
    (∀ cv val hint, d0 = .defnDecl cv val hint → cv.type ≠ .const falseName []) ∧
    (∀ cv val, d0 = .thmDecl cv val → cv.type ≠ .const falseName []) ∧
    (∀ cv val, d0 = .opaqueDecl cv val → keyIsCompilerTrustOpaqueFO cv.name = false →
      cv.type ≠ .const falseName []) ∧
    (∀ cv, d0 = .axiomDecl cv →
      keyIsCompilerTrustAxiomFO cv.name = false →
      cv.name ≠ quotSoundName →
      cv.name ≠ sorryAxName →
      cv.type ≠ .const falseName []) := by
  obtain ⟨lc0, _, _, hlk0, _, _, _, hFn⟩ := hTied
  have hlcEq : lc0 = lc := Option.some.inj (hlk0.symm.trans hlk)
  subst hlcEq
  obtain ⟨d0', p1', d, hw', hm, hdk⟩ := hFn hSing
  have hPair : (d0', p1') = (d0, p1) := Option.some.inj (hw'.symm.trans hw)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cv _ _ hd0 hty
    subst hd0
    obtain ⟨_, rfl⟩ := hm
    obtain ⟨type', _, _, hAnn, hFind⟩ := hdk
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl
  · intro cv _ hd0 hty
    subst hd0
    dsimp only [SingletonDeclHeaderMatch] at hm
    subst hm
    obtain ⟨type', _, hAnn, hFind⟩ := hdk
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl
  · intro cv _ hd0 hNotCT hty
    subst hd0
    dsimp only [SingletonDeclHeaderMatch] at hm
    subst hm
    obtain ⟨type', hAnn, hFind⟩ := hdk hNotCT
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl
  · intro cv hd0 hNotCT hNeQ hNeS hty
    subst hd0
    dsimp only [SingletonDeclHeaderMatch] at hm
    subst hm
    obtain ⟨type', hAnn, hFind⟩ := hdk hNotCT hNeQ hNeS
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl

/-! ## Section 4: Closed-Ordered-Partition Induction (`A1`, `A3`, `A4`, Backwards-Compatible!) -/

/-- A verified closed-ordered partition:
1. An accepted `Binding` leaf `(pBind, bindRef, b)` with `ParamsByteListOk pBind`;
2. An ordered list `shards` of accepted in-scope `Check` / `CheckEnv` leaves under `b`
   with `ParamsByteListOk`. -/
structure VerifiedPartition (pBind : VerifyParams) (bindRef : ByteArray) (b : Address)
    (shards : List ShardLeafInput) : Prop where
  bindOk : ParamsByteListOk pBind
  bindDe : Ix.Claim.de bindRef = .ok (.binding (addressOfAddr64 specDigest64) b)
  bindVer :
    let d := addr64OfAddress (Address.blake3Pure bindRef)
    IxCCAiur.IxVM.verify pBind d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1
  shardsValid : ∀ s ∈ shards,
    ParamsByteListOk s.params ∧
    Ix.Claim.de s.claimBytes = .ok s.claim ∧
    ShardClaimInScope b s.claim ∧
    let d := addr64OfAddress (Address.blake3Pure s.claimBytes)
    IxCCAiur.IxVM.verify s.params d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1

/-- **Non-vacuous, execution-coupled ordered partition coherence (`A1`)**:
replaces the vacuous universal `∀ X : Env .anon` body with the universe-free execution-coupled
chain `∃ X_fin, ShardExecChain rtB resB.2 execs X_fin` starting at the ACTUAL binding environment
`resB.2` and threading the ACTUAL unpacked `ShardPreparedAt rtB b` shard runs — while keeping the
exact signature `(V : Type w) [SetTheory V] (pBind : VerifyParams) (b : Address)
(shards : List ShardLeafInput) : Prop` 100% backwards-compatible with `IxVMCertChain.lean`! -/
def PartitionOrderedCoherent (_V : Type w) [_inst : SetTheory _V]
    (pBind : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∃ X_fin, ShardExecChain rtB resB.2 execs X_fin

namespace Internal
theorem unpackAllShards_runHashed {pBind : VerifyParams} {bindRef : ByteArray}
    {b : Address} {rtB : WRoleTable} {shards : List ShardLeafInput}
    (hBindOk : ParamsByteListOk pBind)
    (hBindRt : loadRoleTableStore pBind.index (addr64OfAddress b) = some rtB)
    (hShards : ∀ s ∈ shards,
      ParamsByteListOk s.params ∧
      Ix.Claim.de s.claimBytes = .ok s.claim ∧
      ShardClaimInScope b s.claim ∧
      let d := addr64OfAddress (Address.blake3Pure s.claimBytes)
      IxCCAiur.IxVM.verify s.params d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    let hashed := partitionRunHashedBytes pBind b (shards.map (·.params))
    let refs := bindRef :: shards.map (·.claimBytes)
    ∀ (sub : List ShardLeafInput),
      (∀ s ∈ sub, s ∈ shards) →
      Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
        ∃ (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
          List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) sub execs := by
  intro hashed refs sub
  induction sub with
  | nil => intro _; exact Or.inr ⟨[], List.Forall₂.nil⟩
  | cons s rest ih =>
    intro hsub
    have hsMem : s ∈ shards := hsub s List.mem_cons_self
    obtain ⟨hokS, hDeS, hScopeS, hVerS⟩ := hShards s hsMem
    have hpSMem : s.params ∈ shards.map (·.params) := List.mem_map.mpr ⟨s, hsMem, rfl⟩
    have hcSMem : s.claimBytes ∈ refs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hsMem, rfl⟩)
    have hSubS : ∀ ba ∈ leafClaimRoleHashedBytes s.params b, ba ∈ hashed :=
      fun ba hba => mem_partitionRunHashedBytes_shard hpSMem hba
    have hSubB : ∀ ba ∈ leafClaimRoleHashedBytes pBind b, ba ∈ hashed :=
      fun ba hba => mem_partitionRunHashedBytes_bind hba
    rcases verifyShard_unpack_runHashed hokS (hSubS _ (mem_leafClaimRoleHashedBytes_claim s.params b))
        hcSMem hDeS hScopeS hVerS with hCol | ⟨rtS, stS, seedsS, resS, hPrepS⟩
    · exact Or.inl hCol
    · rcases roleTable_eq_or_runHashedCollision hokS hBindOk hSubS hSubB hPrepS.1 hBindRt with
        hrteq | hCol
      · subst hrteq
        rcases ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) with hCol | ⟨exRest, hF2⟩
        · exact Or.inl hCol
        · exact Or.inr ⟨(stS, seedsS, resS) :: exRest, List.Forall₂.cons hPrepS hF2⟩
      · exact Or.inl hCol
end Internal

namespace Internal
theorem forall₂_getElem {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys →
      xs.length = ys.length ∧ ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), P (xs[i]'hx) (ys[i]'hy)
  | [], [], List.Forall₂.nil => ⟨rfl, fun _ hx => nomatch hx⟩
  | _ :: _, _ :: _, List.Forall₂.cons h rest => by
    obtain ⟨hlen, hget⟩ := forall₂_getElem rest
    refine ⟨congrArg Nat.succ hlen, fun i hx hy => ?_⟩
    cases i with
    | zero => exact h
    | succ k => exact hget k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
end Internal

/-- **Constant-Origin Provenance along `PartitionScheduleFrom` (`B1d-2`):**
`PartitionStep.assumed` and `PartitionStep.ownedIdemp` never modify the glued environment `X`,
so every constant `c ∈ X_final.consts` originates EITHER in the base environment `X₀.consts` OR
in the freshly checked `added` slice of an owned declaration accepted by `checkDeclTrieFinal` —
never injected solely by an assumed step. -/
theorem partitionScheduleFrom_const_origin {n : Nat} {X₀ X_final : Env .anon}
    {leafEnvs : Fin n → Env .anon}
    (hSched : PartitionScheduleFrom n X₀ leafEnvs X_final) :
    ∀ c ∈ X_final.consts,
      c ∈ X₀.consts ∨
      ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
        (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
        (envLeaf envLeaf' : Env .anon) (d : Declaration .anon)
        (added : List (ConstantInfo .anon)),
        checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf') ∧
        envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧
        c ∈ added := by
  induction hSched with
  | empty =>
    intro c hc
    exact Or.inl hc
  | @step _ _ _ _ _ hst ih =>
    intro c hc
    cases hst with
    | @assumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ih c hc
    | @ownedIdemp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ih c hc
    | @owned _ _ _ _ fuel pre ev ctx ctx' limit limit' envLeaf' d
        _ _ _ _ _ _ _ _ _ hcheck _ _ _ _ hXeq =>
      rcases hXeq with ⟨_, rfl⟩ | ⟨added, hEnvEq, hX'Eq⟩
      · exact ih c hc
      · rw [hX'Eq] at hc
        rcases List.mem_append.mp hc with hInAdd | hInPrev
        · exact Or.inr ⟨fuel, pre, ev, ctx, ctx', limit, limit', _, envLeaf', d, added,
            hcheck, hEnvEq, hInAdd⟩
        · exact ih c hInPrev

/-- **Headline Strictly-Hashed, Byte-Tied, Collector-Pinned, Execution-Coupled Partition Gluing Theorem (`A1`+`A3`+`A4`+`N1`+`A3d-1`+`N4`+`B2`)**:
From a `VerifiedPartition` and execution-coupled `PartitionOrderedCoherent V`, discharges EITHER
a strictly verifier-hashed `ActuallyHashedCollision` (ZERO witness padding in `advice`, `trees`,
`hints`, `consts`, `blobs`, or unread `roles`) OR a single unified glued environment `X_final`
with:
- Collector-pinned `BindingLeafWitness pBind b rtB stB dsB evB preB resB` (`N1`, unique by
  `bindingLeafWitness_unique`),
- Content-tied bound role-table bytes (`pBind.index.readRole (addr64OfAddress b) = some bsB`,
  `b2m16PureAddr64 bsB = addr64OfAddress b`, `parseWRoleTableExact bsB = some rtB`,
  `checkWRoleTable rtB = true`),
- Unconditional native-primitive validity (`Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals` and
  `∀ p : PrimEnable, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final`, `B2`),
- `EnvExt resB.2 X_final` and `EnvModelT V .verified X_final`,
- **Universal models across EVERY `SetTheory W` in ANY universe `u`**:
  `∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)`,
- `Ix.Kernel.Consistent X_final` (no `False`) and no `Empty`,
- `PartitionScheduleFrom shards.length resB.2 (fun j => (leafRess j).2) X_final` with
  `EnvExtThmBlind (leafRess j).2 X_final`,
- Collector-pinned `ShardPreparedAt rtB b (shards[j]) (leafSts j) (leafSeeds j) (leafRess j)`
  per shard (`A3d-1`, unique by `shardPreparedAt_unique`, pinning `blobs`/`order`/mode/prims),
- Concrete `SeedStoredInEnv` AND authenticated byte-to-`ConstantInfo` tie `SeedSingletonByteTied`
  for every seed of every shard! -/
theorem gluePartition_actually_hashed_byte_tied (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List Addr64)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (addr64OfAddress b) = some bsB ∧
        b2m16PureAddr64 bsB = addr64OfAddress b ∧
        parseWRoleTableExact bsB = some rtB ∧
        checkWRoleTable rtB = true) ∧
      Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals ∧
      (∀ p : PrimEnable, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final) ∧
      EnvExt resB.2 X_final ∧
      EnvModelT V .verified X_final ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      PartitionScheduleFrom shards.length resB.2 (fun j => (leafRess j).2) X_final ∧
      (∀ j : Fin shards.length, EnvExtCoherent (leafRess j).2 X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB b2m16PureAddr64 stB X_final s) ∧
      (∀ j : Fin shards.length,
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          SeedStoredInEnv rtB b2m16PureAddr64 (leafSts j) X_final a ∧
          SeedSingletonByteTied rtB (leafSts j) (shards[j.1]'j.2).params X_final a) := by
  have hMapFst : (shards.map fun s => (s.params, s.claimBytes)).map Prod.fst = shards.map (·.params) := by
    rw [List.map_map]; rfl
  have hMapSnd : (shards.map fun s => (s.params, s.claimBytes)).map Prod.snd = shards.map (·.claimBytes) := by
    rw [List.map_map]; rfl
  have hColCast : Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision
      (partitionRunHashedBytes pBind b (shards.map (·.params)))
      (bindRef :: shards.map (·.claimBytes)) →
      ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) := by
    intro hc; unfold ActuallyHashedCollision; rw [hMapFst, hMapSnd]; exact hc
  rcases verifyBinding_unpack_runHashed hPart.bindOk
      (mem_partitionRunHashedBytes_bind (mem_leafClaimRoleHashedBytes_claim pBind b))
      List.mem_cons_self hPart.bindDe hPart.bindVer with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, hBindW⟩
  · exact Or.inl (hColCast hCol)
  · rcases unpackAllShards_runHashed (bindRef := bindRef) hPart.bindOk hBindW.1 hPart.shardsValid
        shards (fun _ h => h) with hCol | ⟨execs, hF2⟩
    · exact Or.inl (hColCast hCol)
    · obtain ⟨X_final, hChain⟩ := hCoh rtB stB dsB evB preB resB execs hBindW hF2
      obtain ⟨hLen, hGet⟩ := forall₂_getElem hF2
      obtain ⟨hMBV, hnpfB, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelTU_facts V hBindW.2.2.2.2.1
      obtain ⟨hExtB, hMFin, hSchedEx, hExtEx, hSeedsEx, hKeptEx⟩ :=
        shardExecChain_sound V hMBV hnpfB hChain
      obtain ⟨bsB, hrBsB, _, hhBsB, hpBsB, hcBsB⟩ := loadRoleTableStore_bytes hPart.bindOk hBindW.1
      obtain ⟨hPeB, hPrimX⟩ := bindingLeafWitness_primEqnEnv V hBindW
      have hBindSeeds0 : ∀ s ∈ nonInertBindingAddrs rtB.bound,
          SeedStoredInEnv rtB b2m16PureAddr64 stB resB.2 s :=
        seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hBindW.2.2.2.2.2.2
      have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW := runCertifiedKernelTrie_envModelTU_facts W hBindW.2.2.2.2.1
        exact (partitionScheduleFrom_envModelT W hMBW.1 hMBW.2.1 hSchedEx).2.2.1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFrom_envModelT V hMBV hnpfB hSchedEx
      -- Reindex `execs.length` to `shards.length` via `hLen : shards.length = execs.length`
      have hReidx : ∀ {n m : Nat} (h : n = m) {f : Fin m → Env .anon},
          PartitionScheduleFrom m resB.2 f X_final →
          PartitionScheduleFrom n resB.2 (fun j : Fin n => f ⟨j.1, h ▸ j.2⟩) X_final := by
        intro n m h f hs; cases h; exact hs
      have hSchedSh : PartitionScheduleFrom shards.length resB.2
          (fun j : Fin shards.length => (execs[j.1]'(hLen ▸ j.2)).2.2.2) X_final :=
        hReidx hLen hSchedEx
      refine Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final,
        fun j => (execs[j.1]'(hLen ▸ j.2)).1,
        fun j => (execs[j.1]'(hLen ▸ j.2)).2.1,
        fun j => (execs[j.1]'(hLen ▸ j.2)).2.2,
        hBindW, ⟨bsB, hrBsB, hhBsB, hpBsB, hcBsB⟩, hPeB, hPrimX X_final hExtB,
        hExtB, hMFin, hUniv, hCons, hNoEmpty, hSchedSh,
        fun j => hExtEx ⟨j.1, hLen ▸ j.2⟩,
        fun s hs => (hBindSeeds0 s hs).weaken hExtB,
        fun j => ?_⟩
      have hPrepJ := hGet j.1 j.2 (hLen ▸ j.2)
      refine ⟨hPrepJ, fun a ha => ?_⟩
      have hSeedA := hSeedsEx ⟨j.1, hLen ▸ j.2⟩ a ha
      exact ⟨hSeedA, seedSingletonByteTied_of_prepared hPrepJ hSeedA (hKeptEx ⟨j.1, hLen ▸ j.2⟩) ha⟩

/-- **Headline Collector-Pinned `A3` Non-Contradiction Corollary (`gluePartition_no_False_seed`, closing `N5`)**:
in any verified closed-ordered partition satisfying `PartitionOrderedCoherent`, either a strictly
verifier-hashed `ActuallyHashedCollision` occurred OR — for the uniquely determined, content-tied
bound role table `rtB` (`BindingLeafWitness`) and collector-pinned shard states `leafSts j`
(`ShardPreparedAt`, fixing `blobs`) — NO shard can claim an authenticated singleton
seed (`a ∈ leafSeeds j`) whose `wSingletonToDeclPre`-decoded declaration is a definition,
theorem, non-compiler-trust opaque, or non-compiler-trust/non-quotSound/non-sorryAx axiom of type
`False`! -/
theorem gluePartition_no_False_seed (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List Addr64)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (addr64OfAddress b) = some bsB ∧
        b2m16PureAddr64 bsB = addr64OfAddress b ∧
        parseWRoleTableExact bsB = some rtB ∧
        checkWRoleTable rtB = true) ∧
      ∀ (j : Fin shards.length),
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          ∃ lc raw pc,
            constTrieLookup (leafSts j).consts a = some lc ∧
            (shards[j.1]'j.2).params.index.readConst a = some raw ∧
            lc.c = pc.c ∧
            parseWConstantWithRefs raw = some pc ∧
            (((∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) →
              ∀ d0 p1,
                wSingletonToDeclPre rtB a lc.c
                  (hintOfTag lc.hintTag) (leafSts j).blobs = some (d0, p1) →
                (∀ cv val hint, d0 = .defnDecl cv val hint → cv.type ≠ .const falseName []) ∧
                (∀ cv val, d0 = .thmDecl cv val → cv.type ≠ .const falseName []) ∧
                (∀ cv val, d0 = .opaqueDecl cv val → keyIsCompilerTrustOpaqueFO cv.name = false →
                  cv.type ≠ .const falseName []) ∧
                (∀ cv, d0 = .axiomDecl cv →
                  keyIsCompilerTrustAxiomFO cv.name = false →
                  cv.name ≠ quotSoundName →
                  cv.name ≠ sorryAxName →
                  cv.type ≠ .const falseName [])) := by
  rcases gluePartition_actually_hashed_byte_tied.{w, w} V hPart hCoh with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, leafSts, leafSeeds, leafRess,
      hBindW, hRoleBytes, _, _, _, _, _, hCons, _, _, _, _, hJ⟩
  · exact Or.inl hCol
  · refine Or.inr ⟨rtB, stB, dsB, evB, preB, resB, leafSts, leafSeeds, leafRess,
      hBindW, hRoleBytes, fun j => ?_⟩
    obtain ⟨hPrepJ, hCov⟩ := hJ j
    refine ⟨hPrepJ, fun a ha => ?_⟩
    have hTied := (hCov a ha).2
    obtain ⟨lc, raw, pc, hlk, hrc, hc, hparse, _⟩ := (hCov a ha).2
    exact ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hSing d0 p1 hw =>
      seedSingletonByteTied_no_False hCons hTied hlk hSing hw⟩

/-- **Sharded Assumed-`.axio` Non-Smuggling Theorem (`gluePartition_no_assumed_only_const_in_glued`, `B1d-2`):**
in any verified closed-ordered partition satisfying `PartitionOrderedCoherent`, either a strictly
verifier-hashed `ActuallyHashedCollision` occurred OR every constant `c ∈ X_final.consts` in the
glued environment originates EITHER in the verified binding environment `resB.2.consts` OR in an
owned declaration accepted by `checkDeclTrieFinal` (never inserted solely by `PartitionStep.assumed`).

**Honest scope note (`B1d-2`):** `ClaimVerify.stepAssumedAt` itself does not cross-check assumed
`.axio` records against the shard's axioms tree; this theorem establishes that in any closed
glued partition (`PartitionOrderedCoherent`), no unchecked assumed `.axio` can enter `X_final`. -/
theorem gluePartition_no_assumed_only_const_in_glued (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      Ix.Kernel.Consistent X_final ∧
      ∀ c ∈ X_final.consts,
        c ∈ resB.2.consts ∨
        ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
          (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
          (envLeaf envLeaf' : Env .anon) (d : Declaration .anon)
          (added : List (ConstantInfo .anon)),
          checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf') ∧
          envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧
          c ∈ added := by
  rcases gluePartition_actually_hashed_byte_tied.{w, w} V hPart hCoh with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, _, _, _,
      hBindW, _, _, _, _, _, _, hCons, _, hSched, _, _, _⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final, hBindW, hCons,
      partitionScheduleFrom_const_origin hSched⟩

/-- **Backwards-compatible Headline Real Partition Gluing Theorem (`S2`, `A3-F3`)**:
derived directly from `gluePartition_actually_hashed_byte_tied` + `actuallyHashedCollision_imp_hashedCollision`. -/
theorem gluePartition_schedule_and_model (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    HashedCollision (partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (envB X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List Addr64)
      (leafEnvs : Fin shards.length → Env .anon),
      allRolesBoundB rtB = true ∧
      EnvExt envB X_final ∧
      EnvModelT V .verified X_final ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      PartitionScheduleFrom shards.length envB leafEnvs X_final ∧
      (∀ j : Fin shards.length, EnvExtCoherent (leafEnvs j) X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB b2m16PureAddr64 stB X_final s) ∧
      (∀ j : Fin shards.length,
        shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some (leafSeeds j) ∧
        ∀ a ∈ leafSeeds j, SeedStoredInEnv rtB b2m16PureAddr64 (leafSts j) X_final a) := by
  rcases gluePartition_actually_hashed_byte_tied.{w, u} V hPart hCoh with
    hCol | ⟨rtB, stB, _, _, _, resB, X_final, leafSts, leafSeeds, leafRess,
      hBindW, _, _, _, hExtB, hMFin, hUniv, hCons, hNoEmpty, hSched, hLeafExt, hBindSeeds, hShards⟩
  · exact Or.inl (actuallyHashedCollision_imp_hashedCollision hCol)
  · exact Or.inr ⟨rtB, stB, resB.2, X_final, leafSts, leafSeeds, fun j => (leafRess j).2,
      hBindW.2.1, hExtB, hMFin, hUniv, hCons, hNoEmpty, hSched, hLeafExt, hBindSeeds,
      fun j => ⟨(hShards j).1.2.2.2.1, fun a ha => ((hShards j).2 a ha).1⟩⟩

/-- Concrete, non-vacuous seed coverage predicate over the glued partition's authenticated
role table `rtB` and shard `LoadedEnv`s. -/
def PartitionSeedCovered (rtB : WRoleTable) (sts : List LoadedEnv)
    (env : Env .anon) (a : Address) : Prop :=
  ∃ st ∈ sts, SeedStoredInEnv rtB b2m16PureAddr64 st env (addr64OfAddress a)

/-- `PartitionSeedCovered` is strictly false on `Env.empty` (ruling out `A3-F2` vacuity). -/
theorem partitionSeedCovered_not_empty (rtB : WRoleTable) (sts : List LoadedEnv) (a : Address) :
    ¬ PartitionSeedCovered rtB sts Env.empty a := by
  rintro ⟨st, _, hs⟩
  exact SeedStoredInEnv.not_empty rtB b2m16PureAddr64 st (addr64OfAddress a) hs

/-- **Backwards-compatible Direct Non-Vacuous Coherence Discharger (`A3-F3`)**
(preserves exact signature consumed by `IxVMCertChain.ixvmC_partition_glued_of_runOk`). -/
theorem gluePartition_discharges_coherence (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    HashedCollision (partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))) ∨
    ∃ (rtB : WRoleTable) (sts : List LoadedEnv) (X_final : Env .anon),
      allRolesBoundB rtB = true ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      (shards ≠ [] → X_final.consts ≠ []) ∧
      (∀ (j : Fin shards.length) (seeds : List Addr64),
        shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
        ∀ a : Address, addr64OfAddress a ∈ seeds →
          PartitionSeedCovered rtB sts X_final a) := by
  rcases gluePartition_schedule_and_model.{w, u} V hPart hCoh with
    hCol | ⟨rtB, _, _, X_final, leafSts, leafSeeds, _, hAllRoles, _, _, hUniv, hCons, hNoEmpty,
      _, _, _, hSeeds⟩
  · exact Or.inl hCol
  · let sts : List LoadedEnv := (List.finRange shards.length).map leafSts
    refine Or.inr ⟨rtB, sts, X_final, hAllRoles, hUniv, hCons, hNoEmpty, ?_, ?_⟩
    · intro hne hempty
      have hpos : 0 < shards.length := by
        cases shards with
        | nil => exact absurd rfl hne
        | cons _ _ => exact Nat.zero_lt_succ _
      let j0 : Fin shards.length := ⟨0, hpos⟩
      obtain ⟨hSm0, hCov0⟩ := hSeeds j0
      have hNonEmptySeeds : leafSeeds j0 ≠ [] := by
        dsimp only [j0] at hSm0
        cases hcl : (shards[0]'hpos).claim with
        | check _ _ _ =>
          rw [hcl] at hSm0; unfold shardSeedsOf at hSm0
          rw [← Option.some.inj hSm0]; exact List.cons_ne_nil _ _
        | checkEnv _ root _ =>
          rw [hcl] at hSm0; unfold shardSeedsOf at hSm0; dsimp only at hSm0
          cases hok : (loadAssumptionTreeStore (shards[0]'hpos).params.index (addr64OfAddress root)).ok with
          | false => rw [hok] at hSm0; exact nomatch hSm0
          | true =>
            rw [hok] at hSm0; dsimp only at hSm0
            cases hlv : (loadAssumptionTreeStore (shards[0]'hpos).params.index (addr64OfAddress root)).leaves with
            | nil => rw [hlv] at hSm0; exact nomatch hSm0
            | cons _ _ =>
              rw [hlv] at hSm0; dsimp only at hSm0
              rw [← Option.some.inj hSm0]; exact List.cons_ne_nil _ _
        | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
          rw [hcl] at hSm0; exact nomatch hSm0
      cases hls : leafSeeds j0 with
      | nil => exact hNonEmptySeeds hls
      | cons a0 _ =>
        have hst0 := hCov0 a0 (by rw [hls]; exact List.mem_cons_self)
        have hXempty : X_final = Env.empty := by
          cases X_final with
          | mk cs => simp only at hempty; subst hempty; rfl
        rw [hXempty] at hst0
        exact SeedStoredInEnv.not_empty rtB b2m16PureAddr64 (leafSts j0) a0 hst0
    · intro j seeds hSm a ha
      obtain ⟨hSmJ, hCovJ⟩ := hSeeds j
      have hEq : seeds = leafSeeds j := Option.some.inj (hSm.symm.trans hSmJ)
      subst hEq
      exact ⟨leafSts j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hCovJ _ ha⟩

/-! ## Section 5: 2-Shard Non-Vacuity Witness (`A1`) & `CompiledLeaf.CompiledPartitionCoherence` Bridge (`A5`) -/

/-- **Synthetic 2-Shard Compositional Positive Control (`partitionGluesChain_inhabited_two_shard`, `A1`, `N8`):**
constructs an explicit 2-shard `ShardExecChain` on two synthetic `LoadedEnv` shards under
`default` role table and `PrimEnable.none` (positive control against vacuity of `ShardExecChain`,
NOT a full `VerifiedPartition` / native-prim shard):
- Shard 1 (`witnessStDefn`): owns `d₁ : Type 0 := Prop`, checked from `Env.empty` into `X₁ = ⟨[witnessCi1]⟩`;
- Shard 2 (`witnessStAssumedAndOwned`): assumes `d₁` and owns `d₄ : Type 0 := d₁`, glued onto `X₁`
  into `X₂ = ⟨[witnessCi4, witnessCi1]⟩`;
and runs `shardExecChain_sound` end-to-end into `EnvModelT W .verified X₂`, `PartitionScheduleFrom`,
`SeedStoredInEnv`, and `ShardDeclKeptIn` in EVERY set theory `W`. -/
theorem partitionGluesChain_inhabited_two_shard (W : Type u) [SetTheory W] :
    ∃ (res1 res2 : FinalEnv .anon × Env .anon),
      ShardExecChain default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  obtain ⟨hCoh1, _, _⟩ := interleavedLeafCoherent_inhabited_defn
  obtain ⟨hCoh2, _, _⟩ := interleavedLeafCoherent_inhabited_assumed_and_owned
  let ctx0_1 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0_1 1, ⟨[witnessCi1]⟩)
  let ctx0_2 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let ctx1_2 := refreshFinalEnvCaps ctx0_2 1
  let res2 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx1_2 2, ⟨[witnessCi4, witnessCi1]⟩)
  have hchk1 : checkDeclTrieFinal claimKernelFuel true [] (ctx0_1, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps ctx0_1 1, 1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx0_1, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps ctx0_1 1, 1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hrun1 : runInterleavedWith false default b2m16PureAddr64 witnessStDefn = some res1 := by
    have hev : resolveEvEntries default b2m16PureAddr64 witnessStDefn
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessDefn]; dsimp only [execInterleavedFinalLoop]
    rw [hloop1]; rfl
  have hadv1 : advanceAssumedListFinal (ctx0_2, 0, Env.empty) [witnessCi1] =
      some (ctx1_2, 1, ⟨[witnessCi1]⟩) := rfl
  have hchk4 : checkDeclTrieFinal claimKernelFuel true [] (ctx1_2, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (refreshFinalEnvCaps ctx1_2 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness4 fk
  have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1_2, 1, ⟨[witnessCi1]⟩) [witnessDecl4] =
      .ok (refreshFinalEnvCaps ctx1_2 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk4]
  have hrun2 : runInterleavedWith false default b2m16PureAddr64 witnessStAssumedAndOwned = some res2 := by
    have hev : resolveEvEntries default b2m16PureAddr64 witnessStAssumedAndOwned
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessAssumedAndOwned]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hadv1]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hloop4]; rfl
  have hseeds1 : seedsStored default b2m16PureAddr64 witnessStDefn res1.1.trie [witnessAddr1] = true := rfl
  have hseeds2 : seedsStored default b2m16PureAddr64 witnessStAssumedAndOwned res2.1.trie [witnessAddr4] = true := rfl
  obtain ⟨X1, hGlue1⟩ := hCoh1 [witnessCi1] [.owned [witnessDecl1] true] plan_witnessDefn
  have hX1Eq : X1 = ⟨[witnessCi1]⟩ := by
    cases hGlue1 with
    | owned _ hds1 hnil1 =>
      cases hnil1
      cases hds1 with
      | @consFresh _ _ _ _ _ env1 _ _ _ _ _ hchk1' _ _ _ _ hstep1 hnil2 =>
        cases hnil2
        have hEq1 := SilentM.ok.inj (hchk1'.symm.trans hchk1)
        have hEnv1 : env1 = ⟨[witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq1
        rcases hstep1 with ⟨hno, _⟩ | ⟨added, hA1, hX1⟩
        · rw [hEnv1] at hno; exact nomatch hno
        · rw [hEnv1] at hA1
          have hAdd : added = [witnessCi1] := by
            have hc := congrArg Env.consts hA1
            simpa only [Env.empty, List.append_nil] using hc.symm
          subst hAdd
          simpa only [Env.empty, List.append_nil] using hX1
      | @consIdemp _ _ _ _ _ env1 _ _ _ _ added hchk1' hpre1 hcoh1 _ =>
        have hEq1 := SilentM.ok.inj (hchk1'.symm.trans hchk1)
        have hEnv1 : env1 = ⟨[witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq1
        have hAdd : added = [witnessCi1] := by
          have hc := congrArg Env.consts (hEnv1.symm.trans hpre1)
          simpa only [Env.empty, List.append_nil] using hc.symm
        have hIn := hcoh1.coherent witnessCi1 (by rw [hAdd]; exact List.mem_cons_self)
        obtain ⟨_, hf, _⟩ := hIn
        exact nomatch hf
  subst hX1Eq
  obtain ⟨X2, hGlue2⟩ := hCoh2 [witnessCi1, witnessCi4] [.assumed [witnessCi1], .owned [witnessDecl4] true]
    plan_witnessAssumedAndOwned
  have hX2Eq : X2 = ⟨[witnessCi4, witnessCi1]⟩ := by
    cases hGlue2 with
    | @assumed _ ctxA _ limA _ envA _ _ _ _ hadv' _ hrest2 =>
      have hEqA := Option.some.inj (hadv'.symm.trans hadv1)
      have hCtxA : ctxA = ctx1_2 := congrArg Prod.fst hEqA
      have hLimA : limA = 1 := congrArg (fun p => p.2.1) hEqA
      have hEnvA : envA = ⟨[witnessCi1]⟩ := congrArg (fun p => p.2.2) hEqA
      subst hCtxA; subst hLimA; subst hEnvA
      cases hrest2 with
      | owned _ hds4 hnil4 =>
        cases hnil4
        cases hds4 with
        | @consFresh _ _ _ _ _ env4 _ _ _ _ _ hchk4' _ _ _ _ hstep4 hnil5 =>
          cases hnil5
          have hEq4 := SilentM.ok.inj (hchk4'.symm.trans hchk4)
          have hEnv4 : env4 = ⟨[witnessCi4, witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq4
          rcases hstep4 with ⟨hno, _⟩ | ⟨added, hA4, hX2⟩
          · rw [hEnv4] at hno; exact nomatch hno
          · rw [hEnv4] at hA4
            have hAdd : added = [witnessCi4] := by
              have hc : added ++ [witnessCi1] = [witnessCi4, witnessCi1] := (congrArg Env.consts hA4).symm
              cases added with
              | nil => exact nomatch hc
              | cons a rest =>
                simp only [List.cons_append, List.cons.injEq] at hc
                obtain ⟨rfl, hrest⟩ := hc
                have hl := congrArg List.length hrest
                simp only [List.length_append] at hl
                have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hnil; rfl
            subst hAdd; exact hX2
        | @consIdemp _ _ _ _ _ env4 _ _ _ _ added hchk4' hpre4 hcoh4 _ =>
          have hEq4 := SilentM.ok.inj (hchk4'.symm.trans hchk4)
          have hEnv4 : env4 = ⟨[witnessCi4, witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq4
          have hAdd : added = [witnessCi4] := by
            have hc : added ++ [witnessCi1] = [witnessCi4, witnessCi1] := (congrArg Env.consts (hEnv4.symm.trans hpre4)).symm
            cases added with
            | nil => exact nomatch hc
            | cons a rest =>
              simp only [List.cons_append, List.cons.injEq] at hc
              obtain ⟨rfl, hrest⟩ := hc
              have hl := congrArg List.length hrest
              simp only [List.length_append] at hl
              have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hnil; rfl
          have hIn := hcoh4.coherent witnessCi4 (by rw [hAdd]; exact List.mem_cons_self)
          obtain ⟨_, hf, _⟩ := hIn
          have hNone : (⟨[witnessCi1]⟩ : Env .anon).find? witnessCi4.name = none := by decide
          rw [hNone] at hf; exact nomatch hf
  subst hX2Eq
  have hStep1 : ShardGluesFrom default witnessStDefn [witnessAddr1] res1 Env.empty ⟨[witnessCi1]⟩ :=
    .compositional false [witnessCi1] [.owned [witnessDecl1] true] plan_witnessDefn hrun1 hseeds1 hGlue1
  have hStep2 : ShardGluesFrom default witnessStAssumedAndOwned [witnessAddr4] res2
      ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    .compositional false [witnessCi1, witnessCi4] [.assumed [witnessCi1], .owned [witnessDecl4] true]
      plan_witnessAssumedAndOwned hrun2 hseeds2 hGlue2
  have hChain : ShardExecChain default Env.empty
      [(witnessStDefn, [witnessAddr1], res1),
       (witnessStAssumedAndOwned, [witnessAddr4], res2)]
      ⟨[witnessCi4, witnessCi1]⟩ :=
    .cons hStep1 (.cons hStep2 (.nil _))
  obtain ⟨_, hMW, hSchedW, _, hSeedsW, _⟩ :=
    shardExecChain_sound W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hChain
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hSchedW
  exact ⟨res1, res2, hChain, hMW, hConsW,
    hSeedsW ⟨0, Nat.zero_lt_succ 1⟩ witnessAddr1 List.mem_cons_self,
    hSeedsW ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ witnessAddr4 List.mem_cons_self⟩

/-! ### 5.1 Role-Table Refinement & Constructive Bridge to `CompiledLeaf.CompiledPartitionCoherence` (`A5`) -/

/-- **Role-table & projection-address refinement contract (`A5`)**:
witnesses that the role-table bytes `tblBytes` parsed by `loadRoleTableStore` into `rtB`
refine an admitted, fully-bound `Ix.Kernel.RoleTable` `t` whose key mapping `IxVM.Consistency.keyOf t`
matches `keyOfAddr rtB` on all 32-byte addresses and whose `.muts` member/constructor projection
addresses match `mutMemberProjAddr` / `mutCtorProjAddr`. -/
structure RoleTableRefinesSpec (tblBytes : ByteArray) (rtB : WRoleTable)
    (t : Ix.Kernel.RoleTable) : Prop where
  ofBytes : Ix.Kernel.RoleTable.ofBytes tblBytes = some t
  checked : t.check = .ok ()
  allBound : IxVM.Consistency.AllBound t
  keyEq : ∀ a : Address, a.hash.size = 64 →
    keyOfAddr rtB (addr64OfAddress a) = IxVM.Consistency.keyOf t a
  memberAddrEq : ∀ (s : Address) (i : Nat) (m : Ixon.MutConst), s.hash.size = 64 →
    keyOfAddr rtB (mutMemberProjAddr b2m16PureAddr64 (addr64OfAddress s) i (ofIxonMutConst m)) =
      IxVM.Consistency.keyOf t (IxVM.Consistency.memberAddr s i m)
  ctorAddrEq : ∀ (s : Address) (i j : Nat), s.hash.size = 64 →
    keyOfAddr rtB (mutCtorProjAddr b2m16PureAddr64 (addr64OfAddress s) i j) =
      IxVM.Consistency.keyOf t (IxVM.Consistency.ctorAddr s i j)

private theorem seedMutsKeysStored_getElem {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {env : Env .anon} {blk : Addr64} :
    ∀ (base : Nat) (ms : List WMutConst),
      SeedMutsKeysStored rt hashWordsFn env blk base ms →
      ∀ (k : Nat) (m : WMutConst), ms[k]? = some m →
        (env.find? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blk (base + k) m))).isSome = true ∧
        (∀ ind, m = .indc ind → SeedCtorKeysStored rt hashWordsFn env blk (base + k) ind.ctors)
  | _, [], _, _, _, hm => nomatch hm
  | base, m0 :: rest, ⟨hMem0, hCtor0, hRest⟩, 0, m, hm => by
    obtain rfl := Option.some.inj hm
    rw [Nat.add_zero]
    refine ⟨hMem0, fun ind hind => ?_⟩
    subst hind; exact hCtor0
  | base, _ :: rest, ⟨_, _, hRest⟩, k + 1, m, hm => by
    have hEq : base + (k + 1) = Nat.succ base + k := by omega
    rw [hEq]
    exact seedMutsKeysStored_getElem (Nat.succ base) rest hRest k m hm

private theorem isSome_to_exists {α : Type} {o : Option α} (h : o.isSome = true) :
    ∃ a, o = some a := by
  cases o with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl⟩

/-- **Bridge from `SeedStoredInEnv` to `CompiledLeaf.SeedStoredAt` (`A5`)**:
using `WireLift.parseWConstantWithRefs_refines_deConstantExact_byteList` + `RoleTableRefinesSpec`,
lifts concrete `SeedStoredInEnv` coverage in `PartitionGlue` directly into
`Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt`! -/
theorem seedStoredAt_of_seedStoredInEnv
    {tblBytes : ByteArray} {rtB : WRoleTable} {t : Ix.Kernel.RoleTable}
    {p : VerifyParams} {st : LoadedEnv} {blobs : List ByteArray}
    {env : Env .anon} {s : Address}
    (hsSize : s.hash.size = 64)
    (hSpec : RoleTableRefinesSpec tblBytes rtB t)
    (hok : ParamsByteListOk p)
    (hAuth : ConstTrieAuthBoth p.index st.consts)
    (hBlob : ∀ raw, p.index.readConst (addr64OfAddress s) = some raw →
      byteArrayOfByteList raw ∈ blobs)
    (hCidx : ∀ (raw : ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      p.index.readConst (addr64OfAddress s) = some raw →
      Ixon.deConstantExact (byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hSeed : SeedStoredInEnv rtB b2m16PureAddr64 st env (addr64OfAddress s)) :
    Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt t blobs env s := by
  obtain ⟨lc, hlk, hBody⟩ := hSeed
  cases hinfo : lc.c.info with
  | muts msW =>
    rw [hinfo] at hBody
    obtain ⟨hmsNe, hMuts⟩ := hBody
    obtain ⟨raw, pc, hrc, hcEq, hParseOr⟩ := hAuth (addr64OfAddress s) lc hlk
    have hPcInfo : pc.c.info = .muts msW := hcEq ▸ hinfo
    have hParse : parseWConstantWithRefs raw = some pc := by
      rcases hParseOr with h1 | ⟨_, h2⟩
      · exact h1
      · exact parseWConstantAssumedWithRefs_of_muts h2 hPcInfo
    obtain ⟨hTrieMem, hHashRaw⟩ := readAuth_sound hrc
    have hOkRaw : ByteListOk raw := hok.2.1 _ (index_consts_mem hTrieMem)
    have hAddrEq : Address.blake3Pure (byteArrayOfByteList raw) = s :=
      addressBlake3_eq_of_b2m16PureAddr64_eq hsSize hHashRaw
    obtain ⟨c, hDeC, hOfC⟩ := parseWConstantWithRefs_refines_deConstantExact_byteList hOkRaw hParse
    have hOfInfo : ofIxonConstInfo c.info = .muts msW := by
      have : (ofIxonConstant c).info = pc.c.info := congrArg WConstant.info hOfC
      exact this.trans hPcInfo
    cases hcInfo : c.info with
    | muts ms =>
      rw [hcInfo] at hOfInfo
      unfold ofIxonConstInfo at hOfInfo
      have hMsEq : ms.toList.map ofIxonMutConst = msW := WConstInfo.muts.inj hOfInfo
      have hPos : 0 < ms.size := by
        cases hsz : ms.size with
        | zero =>
          have hNil : ms.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [Array.length_toList] using hsz)
          rw [hNil] at hMsEq; exact absurd hMsEq.symm hmsNe
        | succ _ => exact Nat.zero_lt_succ _
      refine Or.inr ⟨byteArrayOfByteList raw, c, ms, hBlob raw hrc, hAddrEq, hDeC, hcInfo, hPos,
        fun i m hm => ?_⟩
      have hListGet : ms.toList[i]? = some m := by
        rw [Array.getElem?_toList]; exact hm
      have hMapGet : msW[i]? = some (ofIxonMutConst m) := by
        rw [← hMsEq, List.getElem?_map, hListGet]; rfl
      obtain ⟨hMemStored, hCtorStored⟩ :=
        seedMutsKeysStored_getElem 0 msW hMuts i (ofIxonMutConst m) hMapGet
      rw [Nat.zero_add] at hMemStored hCtorStored
      rw [hSpec.memberAddrEq s i m hsSize] at hMemStored
      refine ⟨isSome_to_exists hMemStored, fun ind hind j hj => ?_⟩
      have hIndStored := hCtorStored (ofIxonInd ind) (by rw [hind]; rfl)
      obtain ⟨ct, hctMem, hctIdx⟩ := hCidx raw c ms hrc hDeC hcInfo i ind (by rw [← hind]; exact hm) j hj
      have hWctMem : ofIxonCtor ct ∈ (ofIxonInd ind).ctors :=
        List.mem_map.mpr ⟨ct, hctMem, rfl⟩
      have hKeyC := hIndStored (ofIxonCtor ct) hWctMem
      have hCidxEq : (ofIxonCtor ct).cidx = j := hctIdx
      rw [hCidxEq, hSpec.ctorAddrEq s i j hsSize] at hKeyC
      exact isSome_to_exists hKeyC
    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ =>
      rw [hcInfo] at hOfInfo; exact nomatch hOfInfo
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at hBody
    rw [hSpec.keyEq s hsSize] at hBody
    exact Or.inl (isSome_to_exists hBody)

namespace Internal
theorem verify_congr_claim {p₁ p₂ : VerifyParams} {a₁ a₂ : Address}
    (hp : p₁ = p₂) (ha : a₁ = a₂)
    (h : let d := addr64OfAddress a₁
      IxCCAiur.IxVM.verify p₁ d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    let d := addr64OfAddress a₂
    IxCCAiur.IxVM.verify p₂ d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  subst hp; subst ha; exact h
end Internal

/-- **Pure `VerifyParams`-Backed Leaf Verdict Interface (`LeafVerdictToVerifyParams`, `A5`)**:
connects any compiled-leaf `Verdict claimDigest claimBytes c blobs` (such as
`IxVMCertChain.IxVMLeafVerdict`) to an accepted `IxCCAiur.IxVM.verify p d0..d15 = 1` run whose
`blobs` record every byte array actually authenticated (`p.claim`, `readRole`, and `readConst`),
and whose binding/check/checkEnv claims are pinned to `specDigest64`. -/
def LeafVerdictToVerifyParams
    (Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop) (b : Address) : Prop :=
  ∀ (claimDigest : Address) (claimBytes : ByteArray) (c : Ix.Claim) (blobs : List ByteArray),
    claimDigest = Address.blake3Pure claimBytes →
    Verdict claimDigest claimBytes c blobs →
    ∃ p : VerifyParams,
      ParamsByteListOk p ∧
      (let d := addr64OfAddress claimDigest
       IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) ∧
      byteArrayOfByteList p.claim ∈ blobs ∧
      (∀ bs, p.index.readRole (addr64OfAddress b) = some bs →
        byteArrayOfByteList bs ∈ blobs) ∧
      (∀ a raw, p.index.readConst a = some raw →
        byteArrayOfByteList raw ∈ blobs) ∧
      (∀ bindingSpec, c = .binding bindingSpec b →
        bindingSpec = addressOfAddr64 specDigest64) ∧
      (∀ ctx tgt asm, c = .check ctx tgt asm →
        ctx.spec = addressOfAddr64 specDigest64) ∧
      (∀ ctx root asm, c = .checkEnv ctx root asm →
        ctx.spec = addressOfAddr64 specDigest64 ∧ ctx.literalClass = false)

/-- **Constructive Bridge from `PartitionGlue` to `CompiledLeaf.CompiledPartitionCoherence` (`A5`, closing `N3`)**:
builds `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries`
DIRECTLY (without `ofStepGlue`'s false universal quantification over arbitrary `env_k`) from:
- `LeafVerdictToVerifyParams Verdict b`,
- `RoleTableRefinesSpec` on accepted binding role tables,
- per-shard seed alignment (between `e.seeds` and `shardSeedsOf`),
- constructor-index well-formedness scoped strictly to verified shard `VerifyParams`
  (`ParamsByteListOk p` ∧ `IxCCAiur.IxVM.verify p ... = 1`), and
- execution-coupled `PartitionOrderedCoherent V0 pB b shards` on the ACTUAL unpacked
  `VerifiedPartition pB bindingBytes b shards` matching `entries` (threading the actual
  `resB.2 → ... → X_final` chain, with collector-pinned `BindingLeafWitness` & `ShardPreparedAt`)! -/
theorem compiledPartitionCoherence_of_partitionGlue (V0 : Type w) [SetTheory V0]
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    (hbSize : b.hash.size = 64)
    (hToParams : LeafVerdictToVerifyParams Verdict b)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      Address.blake3Pure tblBytes = b →
      parseWRoleTableExact (byteListOfByteArray tblBytes) = some rtB →
      checkWRoleTable rtB = true →
      allRolesBoundB rtB = true →
      ∃ t, RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (seeds : List Addr64),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds →
      shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 64 ∧ addr64OfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (s : Address) (raw : ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := addr64OfAddress (Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) →
      p.index.readConst (addr64OfAddress s) = some raw →
      Ixon.deConstantExact (byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hCoh : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      PartitionOrderedCoherent V0 pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries := by
  refine ⟨fun bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hEntries _ => ?_⟩
  let hashed := bindBlobs ++ entryBlobs.flatten
  let refs := bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries
  obtain ⟨pB, hokB, hVerB, hClaimInB, hRoleInB, _, hSpecEq, _, _⟩ :=
    hToParams (Address.blake3Pure bindingBytes) bindingBytes (.binding bindingSpec b) bindBlobs rfl hBindV
  have hSpecB := hSpecEq bindingSpec rfl
  subst hSpecB
  rcases verifyBinding_unpack_runHashed (hashed := hashed) (refs := refs)
      hokB (List.mem_append_left _ hClaimInB) List.mem_cons_self hBindDe hVerB with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, hBindW⟩
  · exact Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed hCol)
  · obtain ⟨bsB, hrBsB, hokBsB, hHashBsB, hParseBsB, hChkBsB⟩ :=
      loadRoleTableStore_bytes hokB hBindW.1
    let tblBytes := byteArrayOfByteList bsB
    have hTblHash : Address.blake3Pure tblBytes = b :=
      addressBlake3_eq_of_b2m16PureAddr64_eq hbSize hHashBsB
    have hParseTbl : parseWRoleTableExact (byteListOfByteArray tblBytes) = some rtB := by
      rw [byteListOfByteArray_ofByteList hokBsB]; exact hParseBsB
    obtain ⟨t, hSpec⟩ := hRoleSpecBind tblBytes rtB hTblHash hParseTbl hChkBsB hBindW.2.1
    have hExtract :
        ∀ {subE : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
          {subB : List (List ByteArray)},
          List.Forall₂
            (fun e blobs =>
              Ix.Claim.de e.claimBytes = .ok e.claim ∧
              Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
              (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
              Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds ∧
              Ix.Cert.Aggr.ShardClaimAssumptions e.claim V e.asms ∧
              Verdict e.claimDigest e.claimBytes e.claim blobs)
            subE subB →
          (∀ e ∈ subE, e ∈ entries) →
          (∀ bs ∈ subB, ∀ x ∈ bs, x ∈ hashed) →
          Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
            ∃ (shards : List ShardLeafInput)
              (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
              shards.map (fun s => (s.claimBytes, s.claim)) =
                subE.map (fun e => (e.claimBytes, e.claim)) ∧
              (∀ s ∈ shards,
                ParamsByteListOk s.params ∧
                Ix.Claim.de s.claimBytes = .ok s.claim ∧
                ShardClaimInScope b s.claim ∧
                let d := addr64OfAddress (Address.blake3Pure s.claimBytes)
                IxCCAiur.IxVM.verify s.params d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) ∧
              List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs ∧
              List.Forall₂ (fun _ s =>
                ∀ a raw, s.params.index.readConst a = some raw → byteArrayOfByteList raw ∈ hashed)
                subE shards ∧
              List.Forall₂ (fun e ex =>
                ∀ s ∈ e.seeds, s.hash.size = 64 ∧ addr64OfAddress s ∈ ex.2.1)
                subE execs := by
      intro subE subB hF
      induction hF with
      | nil =>
        intro _ _
        exact Or.inr ⟨[], [], rfl, (fun _ hm => nomatch hm),
          List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil⟩
      | @cons e blobs es bss hHead _ ih =>
        intro hSubE hSubB
        obtain ⟨hDeK, hInScK, ⟨ctxK, hCtxK, hBindK⟩, hSeedsK, _, hVerdictK⟩ := hHead
        have hBlobsSub : ∀ x ∈ blobs, x ∈ hashed := hSubB blobs List.mem_cons_self
        have hEMem : e ∈ entries := hSubE e List.mem_cons_self
        have hRefKMem : e.claimBytes ∈ refs :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, hEMem, rfl⟩)
        obtain ⟨pK, hokK, hVerK, hClaimInK, hRoleInK, hConstInK, _, hChkSpec, hChkEnvSpec⟩ :=
          hToParams (Address.blake3Pure e.claimBytes) e.claimBytes e.claim blobs rfl hVerdictK
        have hScopeK : ShardClaimInScope b e.claim := by
          cases hcl : e.claim with
          | check ctx tgt asm =>
            rw [hcl] at hCtxK
            simp only [Ix.Claim.context?, Option.some.injEq] at hCtxK
            subst hCtxK
            exact ⟨hChkSpec ctx tgt asm hcl, hBindK⟩
          | checkEnv ctx root asm =>
            rw [hcl] at hCtxK
            simp only [Ix.Claim.context?, Option.some.injEq] at hCtxK
            subst hCtxK
            obtain ⟨hs, hlc⟩ := hChkEnvSpec ctx root asm hcl
            exact ⟨hs, hlc, hBindK⟩
          | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
            rw [hcl] at hInScK
            exact False.elim hInScK
        let sLeafK : ShardLeafInput := ⟨pK, e.claimBytes, e.claim⟩
        have hVerLeaf := verify_congr_claim (p₁ := pK) (p₂ := sLeafK.params)
          (a₁ := Address.blake3Pure e.claimBytes) (a₂ := Address.blake3Pure sLeafK.claimBytes)
          rfl rfl hVerK
        rcases verifyShard_unpack_runHashed (hashed := hashed) (refs := refs) (s := sLeafK)
            hokK (hBlobsSub _ hClaimInK) hRefKMem hDeK hScopeK hVerLeaf with
          hCol | ⟨rtK, stK, seedsK, resK, hPrepK⟩
        · exact Or.inl hCol
        · obtain ⟨bsK, hrBsK, hokBsK, hHashBsK, hParseBsK, _⟩ :=
            loadRoleTableStore_bytes hokK hPrepK.1
          have hAddrK : Address.blake3Pure (byteArrayOfByteList bsK) = b :=
            addressBlake3_eq_of_b2m16PureAddr64_eq hbSize hHashBsK
          by_cases hEqTbl : byteArrayOfByteList bsK = tblBytes
          · have hbsEq : bsK = bsB := by
              rw [← byteListOfByteArray_ofByteList hokBsK, hEqTbl,
                byteListOfByteArray_ofByteList hokBsB]
            have hrtEq : rtK = rtB := by
              rw [hbsEq] at hParseBsK
              exact Option.some.inj (hParseBsK.symm.trans hParseBsB)
            subst hrtEq
            rcases ih (fun x hx => hSubE x (List.mem_cons_of_mem _ hx))
                (fun bs hbs => hSubB bs (List.mem_cons_of_mem _ hbs)) with
              hCol | ⟨shRest, exRest, hMapR, hValR, hPrepR, hConstR, hSeedsR⟩
            · exact Or.inl hCol
            · refine Or.inr ⟨sLeafK :: shRest, (stK, seedsK, resK) :: exRest, ?_, ?_,
                .cons hPrepK hPrepR,
                .cons (fun a raw hrc => hBlobsSub _ (hConstInK a raw hrc)) hConstR,
                .cons (hSeedsAlign e pK seedsK hEMem hSeedsK hPrepK.2.2.2.1) hSeedsR⟩
              · rw [List.map_cons, List.map_cons, hMapR]
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hmem
                · exact ⟨hokK, hDeK, hScopeK, hVerLeaf⟩
                · exact hValR s hmem
          · exact Or.inl
              ⟨byteArrayOfByteList bsK, hBlobsSub _ (hRoleInK bsK hrBsK),
               tblBytes, List.mem_append_left refs (List.mem_append_left _ (hRoleInB bsB hrBsB)),
               hEqTbl, by rw [hAddrK, hTblHash]⟩
    rcases hExtract hEntries (fun _ h => h)
        (fun bs hbs x hx => List.mem_append_right bindBlobs (List.mem_flatten.mpr ⟨bs, hbs, hx⟩)) with
      hCol | ⟨shards, execs, hMapEq, hShardsValid, hF2Prep, hF2Const, hF2Seeds⟩
    · exact Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed hCol)
    · have hVP : VerifiedPartition pB bindingBytes b shards :=
        ⟨hokB, hBindDe, hVerB, hShardsValid⟩
      obtain ⟨X_final, hChain⟩ :=
        hCoh pB bindingBytes shards hMapEq hVP rtB stB dsB evB preB resB execs hBindW hF2Prep
      obtain ⟨hMBV0, hnpfB0, _, _, _⟩ :=
        runCertifiedKernelTrie_envModelTU_facts V0 hBindW.2.2.2.2.1
      obtain ⟨_, _, hSchedEx, _, hSeedsEx, _⟩ := shardExecChain_sound V0 hMBV0 hnpfB0 hChain
      obtain ⟨_, hGetPrep⟩ := forall₂_getElem hF2Prep
      obtain ⟨hLenEC, hGetConst⟩ := forall₂_getElem hF2Const
      obtain ⟨hLenES, hGetSeeds⟩ := forall₂_getElem hF2Seeds
      refine Or.inr ⟨tblBytes, t, X_final,
        List.mem_append_left _ (hRoleInB bsB hrBsB), hTblHash,
        hSpec.ofBytes, hSpec.checked, hSpec.allBound, ?_, ?_⟩
      · intro s hs
        dsimp only [Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds] at hs
        obtain ⟨e, he, hse⟩ := List.mem_flatMap.mp hs
        obtain ⟨k, hkE, rfl⟩ := List.mem_iff_getElem.mp he
        have hkSh : k < shards.length := hLenEC ▸ hkE
        have hkEx : k < execs.length := hLenES ▸ hkE
        have hPrepK := hGetPrep k hkSh hkEx
        have hConstK := hGetConst k hkE hkSh
        have hAlignK := hGetSeeds k hkE hkEx s hse
        obtain ⟨hokK, _, _, hVerK⟩ := hShardsValid (shards[k]'hkSh) (List.getElem_mem hkSh)
        have hClaimBytesEq : (shards[k]'hkSh).claimBytes = (entries[k]'hkE).claimBytes := by
          have hGetMap := congrArg (fun l => l[k]?) hMapEq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hkSh,
            List.getElem?_eq_getElem hkE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hGetMap
          exact hGetMap.1
        rw [hClaimBytesEq] at hVerK
        exact seedStoredAt_of_seedStoredInEnv hAlignK.1 hSpec hokK hPrepK.2.1
          (fun raw hrc => hConstK (addr64OfAddress s) raw hrc)
          (fun raw c ms hrc hde hc =>
            hCidx (entries[k]'hkE) (shards[k]'hkSh).params s raw c ms
              (List.getElem_mem hkE) hokK hVerK hrc hde hc)
          (hSeedsEx ⟨k, hkEx⟩ (addr64OfAddress s) hAlignK.2)
      · intro W _
        have hMBW := runCertifiedKernelTrie_envModelTU_facts W hBindW.2.2.2.2.1
        exact (partitionScheduleFrom_envModelT W hMBW.1 hMBW.2.1 hSchedEx).2.2.1

/-! ### 5.2 Compositional Shard Hardening: `stepAssumedAt` Axioms-Tree Cross-Check & `primValid` Discharge (`P1-8`) -/

/-- Exact case analysis of `ClaimVerify.stepAssumedAt` on an assumed `.axio` constant:
either `isQuotSoundKey selfKey = true` (emitting standard `BasisKind.quotK.declsA`), or `selfKey`
is already present in `trie` (emitting `[]`), or `stepAssumedAt` emits the singleton
`[.axiomInfo ⟨selfKey, levelParamsRange a.lvls, tyA⟩]`. -/
theorem stepAssumedAt_axio_cases {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : Addr64}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    {lc : LoadedConst} {a : WAxiom}
    (hlk : constTrieLookup st.consts addr = some lc)
    (hinfo : lc.c.info = .axio a)
    (hstep : stepAssumedAt rt hashWordsFn st emitted addr trie natOps = some (emitted', cis)) :
    emitted' = emitted ∧
    addrIsInertRole rt addr = false ∧
    wConstIsUnsafe lc.c = false ∧
    anyCiNeverInstalled cis = false ∧
    let selfKey := keyOfAddr rt addr
    (isQuotSoundKey selfKey = true ∧ cis = BasisKind.quotK.declsA) ∨
    (isQuotSoundKey selfKey = false ∧ (indexedFind? trie 0 selfKey).isSome = true ∧ cis = []) ∨
    (isQuotSoundKey selfKey = false ∧ indexedFind? trie 0 selfKey = none ∧
      ∃ tyA, cis = [.axiomInfo ⟨selfKey, levelParamsRange a.lvls, tyA⟩]) := by
  unfold stepAssumedAt at hstep
  rw [hlk] at hstep; dsimp only at hstep
  cases hbad : addrIsInertRole rt addr || wConstIsUnsafe lc.c with
  | true => rw [hbad] at hstep; exact nomatch hstep
  | false =>
    rw [hbad] at hstep; dsimp only at hstep
    have hInert : addrIsInertRole rt addr = false := by
      cases h1 : addrIsInertRole rt addr with
      | false => rfl
      | true => rw [h1] at hbad; exact nomatch hbad
    have hUnsafe : wConstIsUnsafe lc.c = false := by
      cases h2 : wConstIsUnsafe lc.c with
      | false => rfl
      | true => rw [hInert, h2] at hbad; exact nomatch hbad
    rw [hinfo] at hstep; dsimp only at hstep
    unfold buildAssumedSingletonCis at hstep
    dsimp only at hstep
    rw [hinfo] at hstep; dsimp only at hstep
    cases hqs : isQuotSoundKey (keyOfAddr rt addr) with
    | true =>
      rw [hqs] at hstep; dsimp only at hstep
      cases hpin : (verifyAssumedQuotSoundPin rt addr lc.c a && optIsEqAFO (indexedFind? trie 0 eqName)) with
      | false => rw [hpin] at hstep; exact nomatch hstep
      | true =>
      rw [hpin] at hstep; dsimp only at hstep
      cases hni : anyCiNeverInstalled BasisKind.quotK.declsA with
      | true => rw [hni] at hstep; exact nomatch hstep
      | false =>
        rw [hni] at hstep
        have hEq := Option.some.inj hstep
        have hEm : emitted' = emitted := (congrArg Prod.fst hEq).symm
        have hCis : cis = BasisKind.quotK.declsA := (congrArg Prod.snd hEq).symm
        subst hEm; subst hCis
        exact ⟨rfl, hInert, hUnsafe, hni, Or.inl ⟨hqs, rfl⟩⟩
    | false =>
      rw [hqs] at hstep; dsimp only at hstep
      cases hres : keyListContainsFO reservedBasisNames (keyOfAddr rt addr) with
      | true => rw [hres] at hstep; exact nomatch hstep
      | false =>
        rw [hres] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep
        cases hf : indexedFind? trie 0 (keyOfAddr rt addr) with
        | some ci =>
          rw [hf] at hstep; dsimp only at hstep
          cases hni : anyCiNeverInstalled [] with
          | true => rw [hni] at hstep; exact nomatch hstep
          | false =>
            rw [hni] at hstep
            have hEq := Option.some.inj hstep
            have hEm : emitted' = emitted := (congrArg Prod.fst hEq).symm
            have hCis : cis = [] := (congrArg Prod.snd hEq).symm
            subst hEm; subst hCis
            exact ⟨rfl, hInert, hUnsafe, hni, Or.inr (Or.inl ⟨hqs, by rw [hf]; rfl, rfl⟩)⟩
        | none =>
          rw [hf] at hstep; dsimp only at hstep
          cases hfin : finalizeAssumedExpr trie _ natOps with
          | none => rw [hfin] at hstep; exact nomatch hstep
          | some tyA =>
            rw [hfin] at hstep; dsimp only at hstep
            cases hni : anyCiNeverInstalled [.axiomInfo ⟨keyOfAddr rt addr, levelParamsRange a.lvls, tyA⟩] with
            | true => rw [hni] at hstep; exact nomatch hstep
            | false =>
              rw [hni] at hstep
              have hEq := Option.some.inj hstep
              have hEm : emitted' = emitted := (congrArg Prod.fst hEq).symm
              have hCis : cis = [.axiomInfo ⟨keyOfAddr rt addr, levelParamsRange a.lvls, tyA⟩] :=
                (congrArg Prod.snd hEq).symm
              subst hEm; subst hCis
              exact ⟨rfl, hInert, hUnsafe, hni, Or.inr (Or.inr ⟨hqs, hf, tyA, rfl⟩)⟩

/-- Decidable single-shard authorization check for an assumed `.axio` address `addr`:
permits ONLY `Quot.sound`, `propext`, `Classical.choice`, compiler-trust axioms, or an address
explicitly present in the shard's Merkle-authenticated axioms tree set `axSet`. -/
def assumedAxioAllowedB (rt : WRoleTable) (axSet : AddrNatTrie)
    (addr : Addr64) : Bool :=
  let selfKey := keyOfAddr rt addr
  isQuotSoundKey selfKey ||
  keyEqFO selfKey propextName ||
  keyEqFO selfKey choiceName ||
  keyIsCompilerTrustAxiomFO selfKey ||
  addrSetContains axSet addr

/-- Axioms-tree-checked wrapper around `ClaimVerify.stepAssumedAt`: for every assumed `.axio`
node, enforces `assumedAxioAllowedB rt axSet addr = true` before delegating to
`stepAssumedAt`. -/
def stepAssumedAtWithAxiomsCheck (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (st : LoadedEnv) (axSet : AddrNatTrie) (emitted : AddrNatTrie) (addr : Addr64)
    (trie : FinalTrie .anon) : Option (AddrNatTrie × List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .axio _ =>
      match assumedAxioAllowedB rt axSet addr with
      | false => none
      | true => stepAssumedAt rt hashWordsFn st emitted addr trie
    | _ => stepAssumedAt rt hashWordsFn st emitted addr trie

private theorem addrSetOfDigestWordsList_mem_aux :
    ∀ (t : AddrNatTrie) (ds : Addr64List) {a : Addr64},
      addrSetContains (addrSetOfAddr64List t ds) a = true →
      a ∈ addr64ListToList ds ∨ addrSetContains t a = true
  | _, .nil, _, h => Or.inr h
  | t, .cons d rest, a, h => by
    unfold addrSetOfAddr64List at h
    rcases addrSetOfDigestWordsList_mem_aux (addrSetInsert t d) rest h with hRest | hIns
    · exact Or.inl (List.mem_cons_of_mem _ hRest)
    · rcases addrSetContains_insert_mem hIns with rfl | hOld
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hOld

private theorem addrSetContains_ofDigestWordsList_mem {ds : Addr64List} {a : Addr64}
    (h : addrSetContains (addrSetOfAddr64List .empty ds) a = true) :
    a ∈ addr64ListToList ds := by
  rcases addrSetOfDigestWordsList_mem_aux .empty ds h with hMem | hEmpty
  · exact hMem
  · exact nomatch hEmpty

/-- Single-shard axioms-tree leaf list extracted from a shard's claim context (`[]` when
`pCtx.hasAxioms = false`). -/
def shardAxiomsTreeLeaves (s : ShardLeafInput) : List Addr64 :=
  let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
  match pCtx.hasAxioms with
  | false => []
  | true => addr64ListToList (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).leaves

/-- Single-shard axioms-tree address trie built from a shard's authenticated axioms tree. -/
def shardAxiomsTreeSet (s : ShardLeafInput) : AddrNatTrie :=
  let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
  match pCtx.hasAxioms with
  | false => .empty
  | true => addrSetOfAddr64List .empty (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).leaves

/-- **Single-shard assumed-`.axio` axioms-tree cross-check predicate (`P1-8`)**:
every assumed `.axio` node in `st.order` has a key that is either `Quot.sound`, `propext`,
`Classical.choice`, a compiler-trust axiom, OR an address explicitly authenticated in the shard's
Merkle axioms tree (`pCtx.hasAxioms = true ∧ addr ∈ shardAxiomsTreeLeaves s`). -/
def ShardAssumedAxioCrossChecked (s : ShardLeafInput) (rt : WRoleTable) (st : LoadedEnv) : Prop :=
  let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
  ∀ addr ∈ st.order,
    isAssumedStepNode b2m16PureAddr64 st addr = true →
    ∀ lc a, constTrieLookup st.consts addr = some lc →
    lc.c.info = .axio a →
    let selfKey := keyOfAddr rt addr
    isQuotSoundKey selfKey = true ∨
    selfKey = propextName ∨
    selfKey = choiceName ∨
    keyIsCompilerTrustAxiomFO selfKey = true ∨
    (pCtx.hasAxioms = true ∧ addr ∈ shardAxiomsTreeLeaves s)

/-- Decidable single-shard cross-checker for `ShardAssumedAxioCrossChecked`. -/
def checkShardAssumedAxioCrossCheck (s : ShardLeafInput) (rt : WRoleTable) (st : LoadedEnv) : Bool :=
  let axSet := shardAxiomsTreeSet s
  st.order.all fun addr =>
    if isAssumedStepNode b2m16PureAddr64 st addr then
      match constTrieLookup st.consts addr with
      | some lc =>
        match lc.c.info with
        | .axio _ => assumedAxioAllowedB rt axSet addr
        | _ => true
      | none => true
    else true

/-- **Soundness of `checkShardAssumedAxioCrossCheck` (`P1-8`)**:
whenever the decidable checker returns `true`, `ShardAssumedAxioCrossChecked s rt st` holds. -/
theorem checkShardAssumedAxioCrossCheck_sound {s : ShardLeafInput} {rt : WRoleTable}
    {st : LoadedEnv} (h : checkShardAssumedAxioCrossCheck s rt st = true) :
    ShardAssumedAxioCrossChecked s rt st := by
  unfold checkShardAssumedAxioCrossCheck at h
  rw [List.all_eq_true] at h
  intro addr hOrd hAsm lc a hlk hinfo
  have hAt := h addr hOrd
  simp only [hAsm, ↓reduceIte, hlk, hinfo] at hAt
  unfold assumedAxioAllowedB at hAt
  simp only [Bool.or_eq_true, keyEqFO_eq, beq_iff_eq] at hAt
  rcases hAt with (((hqs | hpe) | hcc) | hct) | hax
  · exact Or.inl hqs
  · exact Or.inr (Or.inl hpe)
  · exact Or.inr (Or.inr (Or.inl hcc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hct)))
  · right; right; right; right
    unfold shardAxiomsTreeSet at hax
    unfold shardAxiomsTreeLeaves
    dsimp only at hax ⊢
    cases hh : (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).hasAxioms with
    | false => rw [hh] at hax; exact nomatch hax
    | true =>
      rw [hh] at hax
      exact ⟨rfl, addrSetContains_ofDigestWordsList_mem hax⟩

/-- **Single-shard `stepAssumedAt` Axioms-Tree Membership Cross-Check Theorem (`P1-8`)**:
for any single shard satisfying `ShardAssumedAxioCrossChecked s rt st` (e.g. via
`checkShardAssumedAxioCrossCheck_sound`) and `axiomsTreeOkStore` on its claim context:
1. `stepAssumedAtWithAxiomsCheck` agrees identically with `stepAssumedAt` on every assumed `.axio`
   node `addr ∈ st.order`;
2. Every newly emitted `.axiomInfo cv ∈ cis` from an assumed `.axio` step at `addr ∈ st.order` is
   EITHER a standard/compiler-trust axiom (`Quot.sound` / `propext` / `Classical.choice` /
   `keyIsCompilerTrustAxiomFO`) OR explicitly authenticated in the shard's Merkle axioms tree
   (`pCtx.hasAxioms = true ∧ (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).ok = true ∧
    addr ∈ shardAxiomsTreeLeaves s`);
3. When `pCtx.hasAxioms = false`, NO unverified user `.axio` can EVER be emitted by `stepAssumedAt`. -/
theorem stepAssumedAt_axio_crossCheck_sound {s : ShardLeafInput} {rt : WRoleTable}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : Addr64}
    {trie : FinalTrie .anon} {cis : List (ConstantInfo .anon)}
    {lc : LoadedConst} {a : WAxiom}
    (hCross : ShardAssumedAxioCrossChecked s rt st)
    (hAxOk : let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
      axiomsTreeOkStore s.params.index pCtx.hasAxioms pCtx.axiomsAddr = true)
    (hOrd : addr ∈ st.order)
    (hAsm : isAssumedStepNode b2m16PureAddr64 st addr = true)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hinfo : lc.c.info = .axio a)
    (hstep : stepAssumedAt rt b2m16PureAddr64 st emitted addr trie = some (emitted', cis)) :
    let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
    ∀ (cv : Ix.Kernel.ConstantVal .anon), Ix.Kernel.ConstantInfo.axiomInfo cv ∈ cis →
      Ix.Kernel.ConstantInfo.axiomInfo cv ∈ BasisKind.quotK.declsA ∨
      cv.name = propextName ∨
      cv.name = choiceName ∨
      keyIsCompilerTrustAxiomFO cv.name = true ∨
      (pCtx.hasAxioms = true ∧
        (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).ok = true ∧
        addr ∈ shardAxiomsTreeLeaves s) := by
  intro pCtx cv hMem
  obtain ⟨_, _, _, _, hCases⟩ := stepAssumedAt_axio_cases hlk hinfo hstep
  have hAuth := hCross addr hOrd hAsm lc a hlk hinfo
  rcases hCases with ⟨_, hQuot⟩ | ⟨_, _, hNil⟩ | ⟨hqsFalse, _, tyA, hSing⟩
  · rw [hQuot] at hMem
    exact Or.inl hMem
  · rw [hNil] at hMem; exact nomatch hMem
  · rw [hSing] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    cases hMem
    rcases hAuth with hqs | hpe | hcc | hct | ⟨hHas, hInLeaves⟩
    · rw [hqsFalse] at hqs; exact nomatch hqs
    · exact Or.inr (Or.inl hpe)
    · exact Or.inr (Or.inr (Or.inl hcc))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hct)))
    · right; right; right; right
      unfold axiomsTreeOkStore at hAxOk
      dsimp only at hAxOk
      rw [hHas] at hAxOk
      exact ⟨hHas, hAxOk, hInLeaves⟩

/-- **Coherent-Partition `stepAssumedAt` `.axio` Origin Theorem (`P1-8`):**
Even without an extra single-shard axioms-tree cross-check, in any glued environment `X` built by
`PartitionScheduleFrom n resB.2 leafEnvs X` with `EnvModelT V .verified X`, whenever
`stepAssumedAt` emits `.axiomInfo cv ∈ cis` on an assumed `.axio` node and `CoherentAssumed envLeaf X cis`
holds (as enforced at every `.assumed` step of `InterleavedStepsGlue` inside `PartitionOrderedCoherent`):
1. `X.find? cv.name = some (.axiomInfo cv)` verbatim (never fabricated solely inside the assuming shard);
2. `ConstantInfo.axiomInfo cv` originates EITHER in `resB.2.consts` (the verified binding leaf) OR
   in an owned declaration accepted by `checkDeclTrieFinal` in an earlier shard;
3. `cv.type ≠ .const falseName [] ∧ cv.type ≠ .const emptyName []`. -/
theorem stepAssumedAt_axio_coherent_in_glued (V : Type w) [SetTheory V]
    {n : Nat} {resBEnv X envLeaf : Env .anon} {leafEnvs : Fin n → Env .anon}
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : Addr64}
    {trie : FinalTrie .anon} {cis : List (ConstantInfo .anon)}
    {lc : LoadedConst} {a : WAxiom}
    (hM : EnvModelT V .verified X)
    (hSched : PartitionScheduleFrom n resBEnv leafEnvs X)
    (hCoh : CoherentAssumed envLeaf X cis)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hinfo : lc.c.info = .axio a)
    (hstep : stepAssumedAt rt hashWordsFn st emitted addr trie = some (emitted', cis)) :
    ∀ (cv : Ix.Kernel.ConstantVal .anon), Ix.Kernel.ConstantInfo.axiomInfo cv ∈ cis →
      (Ix.Kernel.ConstantInfo.axiomInfo cv ∈ BasisKind.quotK.declsA ∨
        cv.name = keyOfAddr rt addr) ∧
      X.find? cv.name = some (.axiomInfo cv) ∧
      (Ix.Kernel.ConstantInfo.axiomInfo cv ∈ resBEnv.consts ∨
        ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
          (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
          (eL eL' : Env .anon) (d : Declaration .anon) (added : List (Ix.Kernel.ConstantInfo .anon)),
          checkDeclTrieFinal fuel pre ev (ctx, limit, eL) d = .ok (ctx', limit', eL') ∧
          eL' = ⟨added ++ eL.consts⟩ ∧
          Ix.Kernel.ConstantInfo.axiomInfo cv ∈ added) ∧
      cv.type ≠ .const falseName [] ∧
      cv.type ≠ .const emptyName [] := by
  intro cv hMem
  obtain ⟨_, _, _, _, hCases⟩ := stepAssumedAt_axio_cases hlk hinfo hstep
  have hKind : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ BasisKind.quotK.declsA ∨
      cv.name = keyOfAddr rt addr := by
    rcases hCases with ⟨_, hQuot⟩ | ⟨_, _, hNil⟩ | ⟨_, _, _, hSing⟩
    · rw [hQuot] at hMem; exact Or.inl hMem
    · rw [hNil] at hMem; exact nomatch hMem
    · rw [hSing] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      cases hMem; exact Or.inr rfl
  obtain ⟨cX, hFindX, hConstCoh⟩ := hCoh.coherent (.axiomInfo cv) hMem
  have hcXEq : cX = .axiomInfo cv := by
    unfold ConstCoherent at hConstCoh
    cases cX with
    | axiomInfo cvX =>
      simp only [Ix.Kernel.ConstantInfo.canonCoherent] at hConstCoh
      exact hConstCoh.symm
    | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [Ix.Kernel.ConstantInfo.canonCoherent] at hConstCoh
      exact nomatch hConstCoh
  subst hcXEq
  have hInX : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ X.consts := List.mem_of_find?_eq_some hFindX
  have hOrig := partitionScheduleFrom_const_origin hSched (.axiomInfo cv) hInX
  obtain ⟨⟨mp, _⟩, _⟩ := hM
  have hNoFalse : cv.type ≠ .const falseName [] :=
    fun hty => no_constant_of_False mp (.axiomInfo cv) hInX hty
  have hNoEmpty : cv.type ≠ .const emptyName [] :=
    fun hty => no_constant_of_Empty mp (.axiomInfo cv) hInX hty
  exact ⟨hKind, hFindX, hOrig, hNoFalse, hNoEmpty⟩

/-! #### `AssumedBatchCoherent.primValid` Discharge & Weakening Analysis (`P1-8`)

In `IxCK/Kernel/Verify/CoreFastThmBlind.lean`, `checkDeclTrieFinal_step_rulesJND` takes
`hprim : PrimEnableValidND ctx.prim envLeaf`, which requires `Rules.Red envLeaf.eraseThmVals`
for any enabled primitive operation (`intPrimOpNames`, `bitVecPrimOpNames`, `strPrimOpNames`)
present in `envLeaf` itself. Without modifying `IxCK/`, `AssumedBatchCoherent.primValid` CANNOT
be deleted for a partial shard that assumes a native primitive operation (e.g. `Int.pow`) with
`ctx.prim.int = true` while omitting its `envB` reduction dependencies.

However, we discharge `AssumedBatchCoherent.primValid` **unconditionally** without touching `IxCK/`
in ALL of the following cases:
1. `prim = PrimEnable.none` (validators `3`/`10`);
2. **Every non-prim assumed batch on ANY partial shard** (`assumedBatchCoherent_of_glued_nonPrim`):
   whenever `cis` introduces no newly-present enabled prim-op key, `PrimEnableValidND.weaken_thmBlind`
   preserves `PrimEnableValidND prim envLeaf` unconditionally with ZERO `envB` requirement;
3. **Per-family binding-backed discharge (`assumedBatchCoherent_of_glued_binding_per_family`)**:
   using `bindingLeafWitness_primEqnEnv`, each enabled family (`int`, `bitVec`, `str`) is
   discharged independently either because `cis` adds no key of that family OR because
   `installIdempSpec envLeaf cis` extends `resB.2` theorem-blindly. -/

namespace Internal
theorem installIdempSpec_find_mono :
    ∀ (env : Env .anon) (cis : List (Ix.Kernel.ConstantInfo .anon))
      {k : Key .anon} {c : Ix.Kernel.ConstantInfo .anon},
      env.find? k = some c → (installIdempSpec env cis).find? k = some c
  | _, [], _, _, h => h
  | env, ci :: rest, k, c, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_mono env rest h
    | none =>
      apply installIdempSpec_find_mono ⟨ci :: env.consts⟩ rest
      unfold Env.find? at h ⊢
      simp only [List.find?_cons]
      by_cases heq : ci.name = k
      · subst heq
        unfold Env.find? at hf
        rw [hf] at h
        exact nomatch h
      · rw [beq_false_of_ne heq]
        exact h
end Internal

namespace Internal
theorem installIdempSpec_find_eq_of_not_added :
    ∀ (env : Env .anon) (cis : List (Ix.Kernel.ConstantInfo .anon)) (k : Key .anon),
      (∀ c ∈ cis, c.name = k → (env.find? k).isSome = true) →
      (installIdempSpec env cis).find? k = env.find? k
  | env, [], _, _ => rfl
  | env, ci :: rest, k, hNoAdd => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ =>
      exact installIdempSpec_find_eq_of_not_added env rest k
        (fun c hc hck => hNoAdd c (List.mem_cons_of_mem _ hc) hck)
    | none =>
      have hne : ci.name ≠ k := by
        intro heq
        have his := hNoAdd ci List.mem_cons_self heq
        rw [heq] at hf
        rw [hf] at his
        exact nomatch his
      have hFind1 : (⟨ci :: env.consts⟩ : Env .anon).find? k = env.find? k := by
        unfold Env.find?
        simp only [List.find?_cons, beq_false_of_ne hne]
      have hRec := installIdempSpec_find_eq_of_not_added ⟨ci :: env.consts⟩ rest k
        (fun c hc hck => by
          rw [hFind1]
          exact hNoAdd c (List.mem_cons_of_mem _ hc) hck)
      rw [hRec, hFind1]
end Internal

private theorem envExt_installIdempSpec_of_noBack (env : Env .anon)
    (cis : List (Ix.Kernel.ConstantInfo .anon))
    (hNoBack : ∀ ci ∈ cis, ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
      ci.name ≠ projTableName T) :
    EnvExt env (installIdempSpec env cis) where
  find := fun h => installIdempSpec_find_mono env cis h
  tables := fun hT =>
    installIdempSpec_find_eq_of_not_added env cis _
      (fun c hc hck => absurd hck (hNoBack c hc _ _ _ hT))

/-- Predicate asserting that an assumed batch `cis` installs no newly-present constant from any
primitive family enabled in `prim`. -/
def PrimOpsDisjointFromBatch (prim : PrimEnable) (envLeaf : Env .anon)
    (cis : List (ConstantInfo .anon)) : Prop :=
  (prim.int = true → ∀ c ∈ cis, c.name ∈ intPrimOpNames → (envLeaf.find? c.name).isSome = true) ∧
  (prim.bitVec = true → ∀ c ∈ cis, c.name ∈ bitVecPrimOpNames → (envLeaf.find? c.name).isSome = true) ∧
  (prim.str = true → ∀ c ∈ cis, c.name ∈ strPrimOpNames → (envLeaf.find? c.name).isSome = true)

/-- **Unconditional Non-Prim Assumed-Batch Discharge (`P1-8`):**
for ANY `prim : PrimEnable` (including `PrimEnable.all` / validators `4`/`11`) and ANY partial
shard `envLeaf` (with ZERO `envB` inclusion requirement!), every assumed batch `cis` satisfying
`AssumedBatchCoherentGlued envLeaf X cis` and `PrimOpsDisjointFromBatch prim envLeaf cis`
automatically discharges `AssumedBatchCoherent.primValid` via `PrimEnableValidND.weaken_thmBlind`! -/
theorem assumedBatchCoherent_of_glued_nonPrim {envLeaf X : Env .anon} {prim : PrimEnable}
    {cis : List (ConstantInfo .anon)}
    (hGlued : AssumedBatchCoherentGlued envLeaf X cis)
    (hDisj : PrimOpsDisjointFromBatch prim envLeaf cis) :
    AssumedBatchCoherent envLeaf X prim cis where
  coh := hGlued.coh
  resolves := hGlued.resolves
  projHeads := hGlued.projHeads
  natOps := hGlued.natOps
  primValid := fun hPrim =>
    PrimEnableValidND.weaken_thmBlind
      (EnvExtThmBlind.of_envExt (envExt_installIdempSpec_of_noBack envLeaf cis hGlued.coh.noBackTable))
      ⟨fun hi k hk =>
          installIdempSpec_find_eq_of_not_added envLeaf cis k
            (fun c hc hck => hDisj.1 hi c hc (hck ▸ hk) |> fun h => hck ▸ h),
       fun hb k hk =>
          installIdempSpec_find_eq_of_not_added envLeaf cis k
            (fun c hc hck => hDisj.2.1 hb c hc (hck ▸ hk) |> fun h => hck ▸ h),
       fun hs k hk =>
          installIdempSpec_find_eq_of_not_added envLeaf cis k
            (fun c hc hck => hDisj.2.2 hs c hc (hck ▸ hk) |> fun h => hck ▸ h)⟩
      hPrim

/-- **Binding-Backed Per-Family `AssumedBatchCoherent.primValid` Discharge (`P1-8`):**
directly connects `BindingLeafWitness` (via `bindingLeafWitness_primEqnEnv`) to
`AssumedBatchCoherent envLeaf X prim cis`: for EACH enabled primitive family (`int`, `bitVec`,
`str`) independently, `primValid` is discharged whenever EITHER `cis` introduces no newly-present
op of that family OR `installIdempSpec envLeaf cis` extends `resB.2` theorem-blindly.
Subsumes `AssumedBatchCoherent.of_glued_none`, `AssumedBatchCoherent.of_glued_binding`, and
`assumedBatchCoherent_of_glued_nonPrim`. -/
theorem assumedBatchCoherent_of_glued_binding_per_family (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    {envLeaf X : Env .anon} {prim : PrimEnable} {cis : List (ConstantInfo .anon)}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB)
    (hGlued : AssumedBatchCoherentGlued envLeaf X cis)
    (hInt : prim.int = true →
      (∀ c ∈ cis, c.name ∈ intPrimOpNames → (envLeaf.find? c.name).isSome = true) ∨
      EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis))
    (hBv : prim.bitVec = true →
      (∀ c ∈ cis, c.name ∈ bitVecPrimOpNames → (envLeaf.find? c.name).isSome = true) ∨
      EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis))
    (hStr : prim.str = true →
      (∀ c ∈ cis, c.name ∈ strPrimOpNames → (envLeaf.find? c.name).isSome = true) ∨
      EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis)) :
    AssumedBatchCoherent envLeaf X prim cis where
  coh := hGlued.coh
  resolves := hGlued.resolves
  projHeads := hGlued.projHeads
  natOps := hGlued.natOps
  primValid := fun hPrim => by
    have hpe : Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals :=
      (bindingLeafWitness_primEqnEnv V hBindW).1
    have hExtLeaf : EnvExt envLeaf.eraseThmVals (installIdempSpec envLeaf cis).eraseThmVals :=
      (EnvExtThmBlind.of_envExt (envExt_installIdempSpec_of_noBack envLeaf cis hGlued.coh.noBackTable)).toEnvExt_eraseThmVals
    refine ⟨?_, ?_, ?_⟩
    · intro hi
      rcases hInt hi with hNoInt | hExtB
      · exact (hPrim.1 hi).weaken hExtLeaf (fun k hk => by
          rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals,
            installIdempSpec_find_eq_of_not_added envLeaf cis k
              (fun c hc hck => by have := hNoInt c hc (hck ▸ hk); rwa [hck] at this)])
      · exact (PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim).1 hi
    · intro hb
      rcases hBv hb with hNoBv | hExtB
      · exact (hPrim.2.1 hb).weaken hExtLeaf (fun k hk => by
          rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals,
            installIdempSpec_find_eq_of_not_added envLeaf cis k
              (fun c hc hck => by have := hNoBv c hc (hck ▸ hk); rwa [hck] at this)])
      · exact (PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim).2.1 hb
    · intro hs
      rcases hStr hs with hNoStr | hExtB
      · exact (hPrim.2.2 hs).weaken hExtLeaf (fun k hk => by
          rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals,
            installIdempSpec_find_eq_of_not_added envLeaf cis k
              (fun c hc hck => by have := hNoStr c hc (hck ▸ hk); rwa [hck] at this)])
      · exact (PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim).2.2 hs


end IxCCAiur.IxVM.PartitionGlue
