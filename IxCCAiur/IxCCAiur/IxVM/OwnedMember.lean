import IxCCAiur.IxVM.OwnerChecked
import IxCCAiur.IxVM.PartitionGlue
import IxCCAiur.IxVM.MutualMemberSemantics
import IxCK.Kernel.Audit.Axioms

/-! # Owned declarations for mutual definition blocks

The owner block emits all
its physical definition slots. Each builder records a block only at
its own address, so the first occurrence in the order is sufficient.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire IxonWire ClaimVerify VerifySemantics MutualMemberSemantics
open private IxCCAiur.IxVM.MutualMemberSemantics.convertMutsDefnBlock_typed
  from IxCCAiur.IxVM.MutualMemberSemantics
open private IxCCAiur.IxVM.PartitionGlue.buildDeclsFromLoaded_buildList_mono
  IxCCAiur.IxVM.PartitionGlue.planInterleavedLoop_mono
  IxCCAiur.IxVM.PartitionGlue.listRevPrependDeclNone_mem_acc
  from IxCCAiur.IxVM.PartitionGlue

variable {rt : WRoleTable} {st : LoadedEnv} {owner : DigestWords} {lc : LoadedConst}
    {ms : List WMutConst} {i : Nat} {wd : WDef}

private theorem hasDefn (slot : ms[i]? = some (.defn wd)) :
    wMutConstsNoDefn ms = false ∧ mutsAllRecr ms = false := by
  suffices wMutConstsNoDefn ms = false ∧ mutsAllRecrAux ms = false ∧ mutsAllRecr ms = false from
    ⟨this.1, this.2.2⟩
  have mem := List.mem_of_getElem? slot
  clear slot
  induction ms with
  | nil => cases mem
  | cons m ms ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨rfl, rfl, rfl⟩
    obtain ⟨a, b, _⟩ := ih tail
    cases m <;> simp [wMutConstsNoDefn, mutsAllRecr, mutsAllRecrAux, a, b]

private theorem convertLength (ctx : RootConvCtx) (rt : WRoleTable) (st : LoadedEnv)
    (owner : DigestWords) {off idx ds pre}
    (read : convertMutsDefnBlock.go rt blake3PureWords st owner ctx idx off ms = some (ds, pre)) :
    ds.length = ms.length := by
  induction ms generalizing off idx ds pre with
  | nil =>
    unfold convertMutsDefnBlock.go at read
    cases read
    rfl
  | cons m rest ih =>
    cases m with
    | indc | recr => unfold convertMutsDefnBlock.go at read; cases read
    | defn d =>
      unfold convertMutsDefnBlock.go at read
      dsimp only at read
      split at read
      · cases read
      split at read
      · cases read
      rename_i ds' pre' tail
      cases read
      exact congrArg Nat.succ (ih tail)

private theorem convertsMember {ds pre}
    (converted : convertMutsDefnBlock rt blake3PureWords st owner lc.c ms = some (ds, pre))
    (slot : ms[i]? = some (.defn wd)) :
    ∃ d, MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧ d ∈ ds := by
  have len : ds.length = ms.length := convertLength
    (mutsDefnRootCtx rt st.blobs owner lc.c ms) rt st owner (idx := 0) (off := 0) converted
  have lt : i < ds.length := len.symm ▸ (List.getElem?_eq_some_iff.mp slot).1
  have get := List.getElem?_eq_getElem lt
  obtain ⟨_, _, rfl, hit, typed⟩ :=
    IxCCAiur.IxVM.MutualMemberSemantics.convertMutsDefnBlock_typed converted i _ get
  cases WMutConst.defn.inj (Option.some.inj (hit.symm.trans slot))
  exact ⟨_, by simpa only [Nat.zero_add] using typed, List.mem_of_getElem? get⟩

private theorem prependMember {d : Declaration .anon} {ds : List (Declaration .anon)}
    (mem : d ∈ ds) (acc : List DeclRec) : (d, none) ∈ listRevPrependDeclNone ds acc := by
  induction ds generalizing acc with
  | nil => cases mem
  | cons x xs ih =>
    rw [listRevPrependDeclNone]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact IxCCAiur.IxVM.PartitionGlue.listRevPrependDeclNone_mem_acc List.mem_cons_self
    exact ih tail _

private theorem pairMember {d : Declaration .anon} {ds : List (Declaration .anon)}
    (mem : d ∈ ds) : (d, none) ∈ declsWithNoRecs ds := by
  induction ds with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih tail)

private theorem insertOther {em : AddrNatTrie} {a : DigestWords}
    (fresh : addrSetContains em owner = false) (other : owner ≠ a) :
    addrSetContains (addrSetInsert em a) owner = false := by
  cases hit : addrSetContains (addrSetInsert em a) owner with
  | false => rfl
  | true =>
    rcases addrSetContains_insert_mem _ _ _ hit with eq | old
    · exact (other eq).elim
    rw [fresh] at old
    cases old

private theorem buildOwnedOther {em em' : AddrNatTrie} {a : DigestWords} {trie natOps ds pre}
    (fresh : addrSetContains em owner = false) (other : owner ≠ a)
    (h : buildOwnedDeclsAt rt blake3PureWords st em a trie natOps = some (em', ds, pre)) :
    addrSetContains em' owner = false := by
  unfold buildOwnedDeclsAt at h
  repeat first
    | contradiction
    | (cases h; first | exact fresh | exact insertOther fresh other)
    | dsimp only at h
    | split at h

private theorem assumedOther {em em' : AddrNatTrie} {a : DigestWords} {trie natOps natAsm cis}
    (fresh : addrSetContains em owner = false) (other : owner ≠ a)
    (h : stepAssumedAt rt blake3PureWords st em a trie natOps natAsm = some (em', cis)) :
    addrSetContains em' owner = false := by
  unfold stepAssumedAt at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i p resolved
  split at h
  · cases h
  cases h
  repeat first
    | contradiction
    | (cases resolved; first | exact fresh | exact insertOther fresh other)
    | dsimp only at resolved
    | split at resolved

private theorem buildEmits
    (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd)) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (acc : List DeclRec)
      (pre autoPU : Bool) {ds : List DeclRec} {pre' : Bool},
      addrSetContains em owner = false → owner ∈ xs →
      buildDeclsFromLoaded.buildList rt blake3PureWords st em acc pre autoPU xs = some (ds, pre') →
      ∃ d, MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
        (d, none) ∈ ds
  | [], _, _, _, _, _, _, _, mem, _ => nomatch mem
  | a :: rest, em, acc, pre, autoPU, _, _, fresh, mem, build => by
    by_cases other : owner = a
    · subst a
      unfold buildDeclsFromLoaded.buildList at build
      rw [owned, loaded] at build
      dsimp only at build
      rw [info, fresh] at build
      dsimp only at build
      obtain ⟨noDef, allRec⟩ := hasDefn slot
      cases isInd : mutsHasIndc ms with
      | true =>
        rw [isInd, noDef] at build
        cases build
      | false =>
        rw [isInd, allRec] at build
        dsimp only at build
        cases conv : convertMutsDefnBlock rt blake3PureWords st owner lc.c ms with
        | none => rw [conv] at build; cases build
        | some pair =>
          obtain ⟨decls, pre₁⟩ := pair
          rw [conv] at build
          dsimp only at build
          obtain ⟨d, typed, present⟩ := convertsMember conv slot
          exact ⟨d, typed, IxCCAiur.IxVM.PartitionGlue.buildDeclsFromLoaded_buildList_mono
            rt blake3PureWords st rest _ _ _ _ build _ (prependMember present _)⟩
    · have tail := (List.mem_cons.mp mem).resolve_left other
      have fresh' := insertOther fresh other
      unfold buildDeclsFromLoaded.buildList at build
      repeat first
        | contradiction
        | exact buildEmits owned loaded info slot rest _ _ _ _ fresh tail build
        | exact buildEmits owned loaded info slot rest _ _ _ _ fresh' tail build
        | dsimp only at build
        | split at build

theorem buildDeclsFromLoaded_emits_owned_mutual {ds : List DeclRec} {ev pre}
    (build : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, pre))
    (ordered : owner ∈ st.order) (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd)) :
    ∃ d, MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
      (d, none) ∈ ds := by
  unfold buildDeclsFromLoaded at build
  cases h : buildDeclsFromLoaded.buildList rt blake3PureWords st .empty [] true false st.order with
  | none => rw [h] at build; cases build
  | some p =>
    obtain ⟨ds₀, pre₀⟩ := p
    rw [h] at build
    dsimp only at build
    have same : ds = ds₀ := by
      split at build
      · cases build; rfl
      split at build
      · cases build
      split at build
      · cases build; rfl
      cases build
    subst ds
    exact buildEmits owned loaded info slot st.order .empty [] true false rfl ordered h

private theorem ownedMember {em em' : AddrNatTrie} {trie natOps ds pre}
    (fresh : addrSetContains em owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd))
    (h : buildOwnedDeclsAt rt blake3PureWords st em owner trie natOps = some (em', ds, pre)) :
    ∃ d, MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
      (d, none) ∈ ds := by
  unfold buildOwnedDeclsAt at h
  rw [loaded] at h
  dsimp only at h
  rw [info, fresh] at h
  dsimp only at h
  obtain ⟨noDef, allRec⟩ := hasDefn slot
  cases isInd : mutsHasIndc ms with
  | true =>
    rw [isInd, noDef] at h
    cases unsafeFlag : wConstIsUnsafe lc.c <;> rw [unsafeFlag] at h <;> cases h
  | false =>
    rw [isInd, allRec] at h
    dsimp only at h
    cases conv : convertMutsDefnBlock rt blake3PureWords st owner lc.c ms with
    | none => rw [conv] at h; cases h
    | some pair =>
      obtain ⟨decls, pre₁⟩ := pair
      rw [conv] at h
      cases h
      obtain ⟨d, typed, present⟩ := convertsMember conv slot
      exact ⟨d, typed, pairMember present⟩

private theorem planEmits (evPre : Bool)
    (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd)) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (acc : PlanAcc) (rev : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      addrSetContains em owner = false → owner ∈ xs →
      planInterleavedLoop rt blake3PureWords st evPre em acc rev xs = some (planned, steps) →
      ∃ ds pre d, InterleavedStep.owned ds pre ∈ steps ∧
        MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
        (d, none) ∈ ds
  | [], _, _, _, _, _, _, mem, _ => nomatch mem
  | addr :: rest, em, acc, rev, _, _, fresh, mem, plan => by
    unfold planInterleavedLoop at plan
    cases assumed : isAssumedStepNode blake3PureWords st addr with
    | true =>
      have other : owner ≠ addr := by
        rintro rfl
        exact Bool.false_ne_true (owned.symm.trans assumed)
      have tail := (List.mem_cons.mp mem).resolve_left other
      rw [assumed] at plan
      dsimp only at plan
      cases step : stepAssumedAt rt blake3PureWords st em addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [step] at plan; cases plan
      | some p =>
        obtain ⟨em', cis⟩ := p
        rw [step] at plan
        dsimp only at plan
        exact planEmits evPre owned loaded info slot rest em' _ _
          (assumedOther fresh other step) tail plan
    | false =>
      rw [assumed] at plan
      dsimp only at plan
      cases step : buildOwnedDeclsAt rt blake3PureWords st em addr acc.trie acc.natOps with
      | none => rw [step] at plan; cases plan
      | some p =>
        obtain ⟨em', ds, pre⟩ := p
        rw [step] at plan
        dsimp only at plan
        cases pl : planDeclsFinalLoop (effPreForDecls pre evPre ds) acc ds with
        | none => rw [pl] at plan; cases plan
        | some acc' =>
          rw [pl] at plan
          dsimp only at plan
          split at plan
          · cases plan
          by_cases other : owner = addr
          · subst addr
            obtain ⟨d, typed, inside⟩ := ownedMember fresh loaded info slot step
            cases ds with
            | nil => cases inside
            | cons hd tl =>
              have placed := IxCCAiur.IxVM.PartitionGlue.planInterleavedLoop_mono
                rt blake3PureWords st evPre rest em' acc'
                (.owned (hd :: tl) (effPreForDecls pre evPre (hd :: tl)) :: rev)
                plan _ List.mem_cons_self
              exact ⟨_, _, d, placed, typed, inside⟩
          have tail := (List.mem_cons.mp mem).resolve_left other
          exact planEmits evPre owned loaded info slot rest em' acc' _
            (buildOwnedOther fresh other step) tail plan

theorem planInterleavedLoop_emits_owned_mutual {evPreOk natAssumed : Bool}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    (plan : planInterleavedLoop rt blake3PureWords st evPreOk .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := natAssumed } [] st.order = some (planned, steps))
    (ordered : owner ∈ st.order) (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd)) :
    ∃ ds pre d, InterleavedStep.owned ds pre ∈ steps ∧
      MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
      (d, none) ∈ ds :=
  planEmits evPreOk owned loaded info slot st.order .empty _ [] rfl ordered plan

theorem ownerChecked_mutual {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
    (run : PartitionGlue.ShardExec rt st seeds res)
    (ordered : owner ∈ st.order) (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd)) :
    ∃ d, MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
      OwnerChecked rt st res d := by
  apply ownerChecked_of_emission run
  · exact fun _ _ _ build => buildDeclsFromLoaded_emits_owned_mutual build ordered owned loaded info slot
  · exact fun _ _ _ plan => planInterleavedLoop_emits_owned_mutual plan ordered owned loaded info slot

theorem ownerKept_mutual {X : Env .anon}
    (retained : PartitionGlue.ShardDeclKeptIn rt st X)
    (ordered : owner ∈ st.order) (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd)) :
    ∃ d, MutsDefnMemberDecl rt owner (mutsDefnRootCtx rt st.blobs owner lc.c ms) i wd d ∧
      ConditionalSound.DeclKeptIn X d := by
  cases retained with
  | selfContained ds ev pre build keep =>
    obtain ⟨d, typed, inside⟩ :=
      buildDeclsFromLoaded_emits_owned_mutual build ordered owned loaded info slot
    exact ⟨d, typed, keep (d, none) inside⟩
  | compositional allow planned steps plan keep =>
    obtain ⟨ds, pre, d, batch, typed, inside⟩ :=
      planInterleavedLoop_emits_owned_mutual plan ordered owned loaded info slot
    exact ⟨d, typed, keep ds pre batch (d, none) inside⟩

/-- The raw theorem in the owner's kernel call and the declaration
    retained by the common environment come from identical physical slots. -/
theorem ownerCheckedKept_theorem {X : Env .anon} {seeds : List DigestWords}
    {res : FinalEnv .anon × Env .anon}
    (run : PartitionGlue.ShardExec rt st seeds res)
    (retained : PartitionGlue.ShardDeclKeptIn rt st X)
    (ordered : owner ∈ st.order) (owned : addrSetContains st.assumedSet owner = false)
    (loaded : constTrieLookup st.consts owner = some lc)
    (info : lc.c.info = .muts ms) (slot : ms[i]? = some (.defn wd))
    (kind : wd.kind = .thm) :
    let k := keyOfAddr rt (blake3PureWords (serWProjConstant 7 i none owner))
    let ctx := mutsDefnRootCtx rt st.blobs owner lc.c ms
    ∃ ty proof,
      (convertRootSlotCtx ctx (2*i) wd.typ).toExpr? = some ty ∧
      (convertRootSlotCtx ctx (2*i+1) wd.value).toExpr? = some proof ∧
      OwnerChecked rt st res (.thmDecl ⟨k, levelParamsRange wd.lvls, ty⟩ proof) ∧
      ConditionalSound.DeclKeptIn X (.thmDecl ⟨k, levelParamsRange wd.lvls, ty⟩ proof) := by
  obtain ⟨d, ⟨⟨name, ls, ty⟩, val, kn, lp, tySlot, valSlot, tag⟩, called⟩ :=
    ownerChecked_mutual run ordered owned loaded info slot
  obtain ⟨d', ⟨⟨name', ls', ty'⟩, val', kn', lp', tySlot', valSlot', tag'⟩, kept⟩ :=
    ownerKept_mutual retained ordered owned loaded info slot
  rcases tag with ⟨bad, _⟩ | ⟨_, rfl⟩ | ⟨bad, _⟩
  · cases kind.symm.trans bad
  · rcases tag' with ⟨bad, _⟩ | ⟨_, rfl⟩ | ⟨bad, _⟩
    · cases kind.symm.trans bad
    · dsimp only at kn lp kn' lp' tySlot tySlot'
      have tyEq := Option.some.inj (tySlot.symm.trans tySlot')
      have valueEq := Option.some.inj (valSlot.symm.trans valSlot')
      rw [kn, lp] at called
      rw [kn', lp', ← tyEq, ← valueEq] at kept
      exact ⟨ty, val, tySlot, valSlot, called, kept⟩
    · cases kind.symm.trans bad
  · cases kind.symm.trans bad

#guard_kernel_axioms ownerChecked_mutual [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ownerKept_mutual [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ownerCheckedKept_theorem [propext, Classical.choice, Quot.sound]

end IxCCAiur.IxVM.ShardCoherence
