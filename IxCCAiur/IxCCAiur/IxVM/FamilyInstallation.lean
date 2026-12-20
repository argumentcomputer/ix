import IxCCAiur.IxVM.MutualMemberSemantics
import IxCK.Kernel.Verify.Cached.ConstructorFidelity
import IxCK.Kernel.Verify.Cached.StoredRecErasure
import IxCK.Kernel.Verify.Rules.AnnotOf
import IxCK.Kernel.Model.Inductives.BlockRouteStoreInv
import IxCK.Kernel.Audit.Axioms

/-! # Installation of family declarations in the compiled kernel

The former can be checked twice if the initial annotation does not
expose the telescope. Constructors use the declared type directly.
The recursor installer checks every rule against its corresponding
generated major before rebuilding the firing data.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace IxCCAiur.IxVM.FamilyInstallation

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.SetModel
open Wire IxonWire ClaimVerify Soundness VerifySemantics MutualMemberSemantics

abbrev Info := Ix.Kernel.ConstantInfo .anon
abbrev Header := Ix.Kernel.ConstantVal .anon
abbrev Term := Ix.Kernel.Expr .anon
abbrev StoreEnv := Ix.Kernel.Env .anon
abbrev Rule := Ix.Kernel.RecRule .anon

def Rechecked (raw installed : Term) : Prop :=
  ∃ (ops : CheckerOps .anon (CheckM .anon)) (env : StoreEnv), ∃ (n : Nat) (first : Term), ∃ bs s,
    OpsJudged ops Model.rulesJ ∧ AnnotOf raw first ∧
    (∀ binders u, first.stripPis n ≠ some (binders, .sort u)) ∧
    whnfTelescope ops env 0 n first = .ok (bs, s) ∧
    AnnotOf (closeTelescope bs 0 (.sort s)) installed

def RulesStored (raw installed : List Rule) : Prop :=
  installed.length = raw.length ∧
  ∀ (i : Nat) (r : Rule), raw[i]? = some r →
    ∃ r' : Rule, installed[i]? = some r' ∧ r'.ctor = r.ctor ∧ r'.nfields = r.nfields ∧ AnnotOf r.rhs r'.rhs

def From (raw installed : Info) : Prop :=
  installed.name = raw.name ∧ installed.toConstantVal.levelParams = raw.toConstantVal.levelParams ∧
  match raw, installed with
  | .indInfo cv _, .indInfo cv' _ =>
    AnnotOf cv.type cv'.type ∨ Rechecked cv.type cv'.type
  | .ctorInfo cv np nf, .ctorInfo cv' np' nf' =>
    np' = np ∧ nf' = nf ∧ AnnotOf cv.type cv'.type
  | .recInfo cv major n rs, .recInfo cv' major' n' rs' =>
    major' = major ∧ n' = n ∧ AnnotOf cv.type cv'.type ∧ RulesStored rs rs'
  | _, _ => False

variable {ops : CheckerOps .anon (CheckM .anon)} {env env' : StoreEnv}
    {block : List Info} {nP : Nat} {p : BlockParts .anon}

private theorem annotate {raw checked : Header}
    (judge : OpsJudged ops Model.rulesJ) (h : checkConstantVal ops env raw = .ok checked) :
    checked.name = raw.name ∧ checked.levelParams = raw.levelParams ∧
    AnnotOf raw.type checked.type := by
  obtain ⟨_, _, _, _, hb, hf, _, _, _, ha, _, _, _, _, rfl⟩ := checkConstantVal_invAt h
  have ann : Rules.Annot 0 raw.type _ := judge.annot _ _ _ _ ha
  exact ⟨rfl, rfl, ann.annotOf hb (fvarsBelow_zero_of_hasFvar_false hf)⟩

private theorem tele {ms : MemberShape .anon} {checked : Header} {s : Level}
    (judge : OpsJudged ops Model.rulesJ)
    (run : checkBlockTele ops env nP ms = .ok (checked, s)) :
    checked.name = ms.cvT.name ∧ checked.levelParams = ms.cvT.levelParams ∧
    (AnnotOf ms.cvT.type checked.type ∨ Rechecked ms.cvT.type checked.type) := by
  unfold checkBlockTele at run
  obtain ⟨first, hfirst, run⟩ := exceptBind_ok run
  obtain ⟨⟨cv, u⟩, h, run⟩ := exceptBind_ok run
  obtain ⟨⟨_, _⟩, _, run⟩ := exceptBind_ok run
  dsimp only at run
  split at run
  case isFalse => cases run
  cases run
  obtain ⟨name, levels, ann⟩ := annotate judge hfirst
  unfold checkSumTele at h
  split at h
  · cases h
    exact ⟨name, levels, .inl ann⟩
  · rename_i hidden
    obtain ⟨⟨bs, s⟩, reduced, h⟩ := exceptBind_ok h
    obtain ⟨_, again, h⟩ := exceptBind_ok h
    cases h
    obtain ⟨name', levels', ann'⟩ := annotate judge again
    exact ⟨name', levels', .inr ⟨ops, env, _, first.type, bs, s, judge, ann, hidden, reduced, ann'⟩⟩

private theorem former {isRec cvTas p₁ cv caps}
    (judge : OpsJudged ops Model.rulesJ) (parts : blockParts? nP block = some p)
    (run : checkBlockInds ops env p isRec = .ok (env', cvTas, p₁))
    (mem : cv ∈ cvTas) :
    ∃ raw ∈ block, From raw (.indInfo cv caps) := by
  obtain ⟨ms, tail, head, s, cvs, eq, formers, _, _, first, rest, _⟩ := checkBlockInds_shapeAt run
  have source : ∃ ms ∈ p.members, ∃ s, checkBlockTele ops env p.nP ms = .ok (cv, s) := by
    rw [formers] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨ms, eq ▸ List.mem_cons_self, s, first⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp later
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨len, each⟩ := checkBlockTeles_invAt rest
    have lt' : j < tail.length := len ▸ lt
    obtain ⟨q, atQ, checked⟩ := each j _ (List.getElem?_eq_getElem lt')
    rw [List.getElem?_eq_getElem lt, Option.some.injEq] at atQ
    subst q
    exact ⟨_, eq ▸ List.mem_cons_of_mem _ (List.getElem_mem lt'), _, checked⟩
  obtain ⟨m, hm, _, ht⟩ := source
  obtain ⟨_, member⟩ := blockParts?_member_mem parts m hm
  obtain ⟨name, levels, ty⟩ := tele judge ht
  exact ⟨_, member, name, levels, ty⟩

private theorem ctor {q : BlockShape .anon} {vals css sss cs x}
    (judge : OpsJudged ops Model.rulesJ) (parts : blockParts? nP block = some p)
    (run : checkBlockCtors ops env env q (p.members.zip vals) = .ok (css, sss))
    (row : cs ∈ css) (item : x ∈ cs) :
    ∃ raw ∈ block, From raw (.ctorInfo x.1 nP x.2) := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem row
  obtain ⟨n, _, all⟩ := checkBlockCtors_invAt run
  have enough : i < (p.members.zip vals).length := n ▸ lt
  obtain ⟨_, _, pos, _, group⟩ := all i _ (List.getElem?_eq_getElem enough)
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at pos
  subst pos
  obtain ⟨j, lt', rfl⟩ := List.getElem_of_mem item
  obtain ⟨nc, _, each⟩ := checkDeclCtors_invAt group
  have enough' : j < ((p.members.zip vals)[i]).1.ctors.length := nc ▸ lt'
  obtain ⟨fields, _, _, checked⟩ := each j _ _ (List.getElem?_eq_getElem enough')
    (List.getElem?_eq_getElem lt')
  have member := Cached.blockParts_ctor_member parts
    (List.of_mem_zip (List.getElem_mem enough)).1 (List.getElem_mem enough')
  obtain ⟨name, levels, ty⟩ := annotate judge (Model.front_checkDeclCtor_core checked).1
  exact ⟨_, member, name, levels, rfl, fields, ty⟩

private abbrev Major := Header × TargetMajor .anon × List Term
private abbrev RawRec := Header × Nat × Nat × List Rule

private theorem recSlot {find : Key .anon → Option Info} {res : Term → Bool}
    {q : BlockShape .anon} {xs : List Major} {offset : Nat} {ci : Info}
    (mem : ci ∈ (consBlockRecsT find res q offset xs env).consts) :
    ci ∈ env.consts ∨ ∃ (j : Nat) (x : Major), xs[j]? = some x ∧
      ci = .recInfo x.1 (q.majorIdxAt (offset+j)) (q.rulePrefixAt (offset+j))
        (tgtStoredRules find res x.1 (q.majorIdxAt (offset+j)) (q.rulePrefixAt (offset+j)) x.2.1 x.2.2) := by
  induction xs generalizing env offset with
  | nil => exact .inl mem
  | cons x xs ih =>
    obtain ⟨cv, M, rhss⟩ := x
    rw [consBlockRecsT] at mem
    rcases ih mem with prev | ⟨j, x, slot, present⟩
    · rcases List.mem_cons.mp prev with rfl | old
      · exact .inr ⟨0, _, rfl, rfl⟩
      exact .inl old
    · refine .inr ⟨j + 1, x, slot, ?_⟩
      rw [show offset + (j + 1) = offset + 1 + j by omega]
      exact present

private theorem recFrom {q : BlockShape .anon} {find : Key .anon → Option Info}
    {rd : ClassRead .anon} {gs xs : List Major} {ci : Info}
    (parts : blockParts? nP block = some p) (count : q.recs = p.recs)
    (run : checkStoredRecs (m := CheckM .anon) find q rd block gs = .ok xs)
    (mem : ci ∈ (consBlockRecsT find (·.constsResolve env) q 0 xs env).consts) :
    ci ∈ env.consts ∨ ∃ raw ∈ block, From raw ci := by
  rcases recSlot mem with old | ⟨j, x, pos, rfl⟩
  · exact .inl old
  right
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rs, _, split, _, _, _, _, _, _, recs⟩ :=
    blockShape?_inv (blockParts?_inv parts)
  obtain ⟨_, _, _, split', length, built, each⟩ := checkStoredRecs_fidelity run
  cases Option.some.inj (split'.symm.trans split)
  have lt : j < rs.length := by rw [length, ← built]; exact (List.getElem?_eq_some_iff.mp pos).1
  have slot := List.getElem?_eq_getElem lt
  obtain ⟨_, _, _, pos', matched⟩ := each j _ slot
  cases Option.some.inj (pos'.symm.trans pos)
  have raw := (blockSplit_mem split).2.2 _ (List.mem_of_getElem? slot)
  simp only [Nat.zero_add]
  refine ⟨_, raw, matched.name, matched.levels, ?_, ?_, matched.type, matched.ruleCount _, ?_⟩
  · simp only [BlockShape.majorIdxAt, count, recs, List.getD_eq_getElem?_getD, List.getElem?_map,
      slot, Option.map_some, Option.getD_some]
  · simp only [BlockShape.rulePrefixAt, count, recs, List.getD_eq_getElem?_getD, List.getElem?_map,
      slot, Option.map_some, Option.getD_some]
  · intro k r atK
    obtain ⟨_, _, _, _, key, fields, ann, rule⟩ :=
      matched.ruleAt (·.constsResolve env) (k := k) (r := r) atK
    exact ⟨_, rule, key.symm, fields.symm, ann⟩

theorem installed {ci : Info}
    (parts : blockParts? nP block = some p)
    (run : DeclBlockRunJ Model.rulesJ env block p env')
    (mem : ci ∈ env'.consts) (named : ci.name.isAux = false) :
    ci ∈ env.consts ∨ ∃ raw ∈ block, From raw ci := by
  obtain ⟨_, _, ops, judge, isRec, env₁, cvTas, p₁, q, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, eq, hCtors, _, _, _, _, _,
    _, _, hSt, _, hTbl, _⟩ := run
  obtain ⟨_, _, _, _, _, _, _, shape, first, _⟩ := checkBlockInds_shapeAt hInd
  have members : q.members = p.members := by rw [eq, shape]; rfl
  have counts : q.recs = p.recs := by rw [eq, shape]; rfl
  have params : q.nP = nP := by
    rw [eq, shape]
    exact (blockShape?_inv (blockParts?_inv parts)).1
  obtain ⟨_, rfl, tables⟩ := checkBlockTables_added hTbl
  rcases List.mem_append.mp mem with table | plain
  · obtain ⟨_, _, _, key⟩ := tables _ table
    rw [key] at named
    cases named
  rcases recFrom parts counts hSt plain with beforeRecs | recursor
  · obtain ⟨added, cons, atCtor⟩ := consBlockCtors_added q.nP ctorsAs
    rw [cons] at beforeRecs
    rcases List.mem_append.mp beforeRecs with c | beforeCtors
    · obtain ⟨_, row, _, item, rfl⟩ := atCtor _ c
      rw [params]
      rw [members] at hCtors
      exact .inr (ctor judge parts hCtors row item)
    · obtain ⟨_, consI, atInd, _⟩ := consBlockInds_added_mem p₁ isRec cvTas 0
      rw [first, consI] at beforeCtors
      rcases List.mem_append.mp beforeCtors with formerMem | old
      · obtain ⟨_, hit, _, rfl⟩ := atInd _ formerMem
        exact .inr (former judge parts hInd hit)
      exact .inl old
  exact .inr recursor


def IsFamily : Info → Prop
  | .indInfo .. | .ctorInfo .. | .recInfo .. => True
  | _ => False

def Source (d : Declaration .anon) (ci : Info) : Prop :=
  ∃ block nP, d = .indDecl block nP ∧ ∃ raw ∈ block, From raw ci

open private IxCCAiur.IxVM.VerifySemantics.declRunJ_keptIn
  IxCCAiur.IxVM.VerifySemantics.basisInstallRun_mem from IxCCAiur.IxVM.VerifySemantics

private theorem installStep {ci : Info} {d : Declaration .anon}
    (run : DeclRunJ Model.rulesJ (BlockRouteJ Model.rulesJ env) env d env')
    (family : IsFamily ci) (ordinary : reservedBasisNames.contains ci.name = false)
    (named : ci.name.isAux = false) (mem : ci ∈ env'.consts) :
    ci ∈ env.consts ∨ Source d ci := by
  rcases IxCCAiur.IxVM.VerifySemantics.declRunJ_keptIn run ci mem with before | added
  · exact .inl before
  cases d with
  | defnDecl | thmDecl => obtain ⟨_, _, rfl, _⟩ := added; cases family
  | opaqueDecl | axiomDecl => obtain ⟨_, rfl, _⟩ := added; cases family
  | basisDecl | quotDecl =>
    exact (Bool.false_ne_true (ordinary.symm.trans (pinnedBasis_reserved ⟨_, added⟩))).elim
  | indDecl block nP =>
    dsimp only [DeclRunJ] at run
    cases pin : basisPinHit block with
    | some kind =>
      rw [pin] at run
      rcases IxCCAiur.IxVM.VerifySemantics.basisInstallRun_mem run.2 ci mem with old | basis
      · exact .inl old
      exact (Bool.false_ne_true (ordinary.symm.trans (pinnedBasis_reserved ⟨kind, basis⟩))).elim
    | none =>
      rw [pin] at run
      obtain ⟨_, parts, pass⟩ := run
      exact (installed parts pass mem named).imp_right fun src => ⟨block, nP, rfl, src⟩

universe w

private theorem loop {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon × Option (BlockRecords .anon))} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelUT V .verified env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ∀ ci ∈ env'.consts, IsFamily ci → reservedBasisNames.contains ci.name = false →
        ci.name.isAux = false → ci ∈ env.consts ∨ ∃ d ∈ ds, Source d.1 ci
  | [], _, _, _, _, env, env', _, _, _, _, _, _, _, h, _, hci, _, _, _ => by
    have heEq : env = env' := congrArg (fun p => p.2.2) (SilentM.ok.inj h)
    subst heEq
    exact Or.inl hci
  | (d, recs?) :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, h,
      ci, hci, family, ordinary, named => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d recs? with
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
      have ⟨⟨mp, _⟩, _⟩ := h0
      obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
        checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnlaLim0 hcaps mp.base2.wf hrc
          mp.toEnvFacts.nat_op_guard hprim hd
      obtain ⟨_, _, _, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelT hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      rcases loop hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 h ci hci family ordinary named with
        hIn1 | ⟨d', hd', hSt'⟩
      · rcases hstep with rfl | hrun
        · exact Or.inl hIn1
        · rcases installStep hrun family ordinary named hIn1 with hIn0 | hSt
          · exact Or.inl hIn0
          · exact Or.inr ⟨(d, recs?), List.mem_cons_self, hSt⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem (d, recs?) hd', hSt'⟩

private theorem fromFinal (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env₀ env : Env .anon} {plannedNew : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon × Option (BlockRecords .anon))} {ctx : FinalEnv .anon}
    (hrc0 : RecCtorsResolved env₀)
    (h0 : EnvModelUT V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx, env)) :
    ∀ ci ∈ env.consts, IsFamily ci → reservedBasisNames.contains ci.name = false →
      ci.name.isAux = false → ci ∈ env₀.consts ∨ ∃ d ∈ ds, Source d.1 ci := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk :
      addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts)
        (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
        env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    split at h
    · rename_i hlim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO env₀.consts) hag0
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      exact loop (V := V) hinv hag0 hnlaEnd hcaps0
        hrc0 (PrimEnableValid.none env₀) h0 hl
    · exact nomatch h

/-- Every non-auxiliary family outside the pinned basis comes from an
    actual inductive declaration submitted to the certified kernel. -/
theorem ofRun (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon × Option (BlockRecords .anon))}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    ∀ ci ∈ env.consts, IsFamily ci → reservedBasisNames.contains ci.name = false →
      ci.name.isAux = false → ∃ d ∈ ds, Source d.1 ci := by
  unfold runCertifiedKernelTrie at h
  cases hp : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hp] at h; exact nomatch h
  | some planned =>
    rw [hp] at h; dsimp only at h
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hc] at h; exact nomatch h
    | ok _ =>
      rw [hc] at h; cases h
      intro ci hci family ordinary named
      rcases fromFinal V RecCtorsResolved.empty EnvModelUT.empty hc ci hci family ordinary named with
        hEmpty | hFound
      · exact nomatch hEmpty
      · exact hFound

/-! ### Builder Backward Provenance (`buildDeclsFromLoaded_decl_source`) -/

#guard_kernel_axioms ofRun [propext, Classical.choice, Quot.sound]

end IxCCAiur.IxVM.FamilyInstallation
