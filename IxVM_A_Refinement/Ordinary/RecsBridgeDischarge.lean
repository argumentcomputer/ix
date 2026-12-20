import IxVM_A_Refinement.Ordinary.BridgeRecs
import IxVM_A_Refinement.Ordinary.OrdinaryBlockStep
import IxVM_A_Refinement.Core.Open
import IxVM_A_Refinement.Decl.DeclInvM

/-! # Discharging recursor, stored-recursor, rule-firing, projection-table, and block-structure hypotheses

Discharges hypotheses of `BridgeRecs.checkBlockRec_of_scopedRecSlots`,
`BridgeRecs.checkStoredRecs_of_scopedRecSlots`, `BridgeRecs.tgtStoredRules_fire_ne_inert_of_scopedMajor`,
`BridgeRecs.checkBlockTables_of_scopedProj`, `OrdinaryBlockParts.blockParts_of_ordinary`, and
`OrdinaryBlockStep.declBlockRunJ_of_stages` / `uniformInv_of_stages` from:
- `Declared.ReadsBlock`, `DeclaredElimination`, and `RecordPins` (`recordPins = .ok`),
- `ScopedRecSlotFacts`, `ScopedHeaderFacts`, `ScopedMajorFacts`, `ScopedCanonicalRulesFacts`,
  and `ScopedProjectionFieldCheck`,
- pure kernel theorems on `leanRecEq`, `auxMajorRead`, `checkStoredLets`, `classesNfs`,
  `classesCtors`, `classFormerTy`, `ClassGen.prefixBinders`, `classRecTysOk`, `classRecsRulesOk`,
  `basisPinHit`, `NonAuxKey`, and `Nodup`.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  kexprEnum kexprListEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.Inductives.Gate
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 120000

/-! ## Section 1: `NonAuxKey`, `basisPinHit = none`, `recordPins` extraction, and `Nodup` -/

/-- Every key produced by `Core.keyOf` is a non-auxiliary key (`.role _` or `.id _`). -/
theorem nonAuxKey_keyOf (t : RoleTable) (a : _root_.Address) :
    Decl.NonAuxKey (Core.keyOf t a) := by
  unfold Core.keyOf Decl.NonAuxKey
  cases t.bound.find? (·.2 == a) with
  | none => intro k d h; cases h
  | some p => intro k d h; cases h

private theorem declaredMembers_keys {t : RoleTable} {env : Ixon.Env} {owner : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} :
    ∀ {i : Nat} {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))}
      {data : List Member},
      Declared.DeclaredMembers t env owner c ms i inds rows data →
      (∀ m ∈ data, ∃ a, m.key = Core.keyOf t a ∧ ∀ ct ∈ m.ctors, ∃ ac, ct.key = Core.keyOf t ac)
  | _, _, _, _, .nil => fun _ hm => nomatch hm
  | _, _, _, _, .cons _ _ tail => by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · refine ⟨_, rfl, fun ct hct => ?_⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hct
      exact ⟨_, rfl⟩
    · exact declaredMembers_keys tail m hmem

private theorem atSlots_keys {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {b : ByteAddr} {c : Ixon.Constant} {rs : Array Ixon.MutConst} {params : List LevelParam}
    {entries : List SV} {last : Heap F} {es : List Eliminator}
    (honly : ∀ m ∈ rs.toList, ∃ r, m = .recr r)
    (hslots : Declared.AtSlots (Declared.RecInput calls t env b c rs params entries last) rs.toList es) :
    ∀ e ∈ es, ∃ a, e.key = Core.keyOf t a := by
  have hlen : es.length = rs.toList.length := by
    have h1 := congrArg List.length hslots.1
    rw [List.length_map] at h1
    have hrecLen : ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
        (recordRows xs).length = xs.length := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hxs
        obtain ⟨r, rfl⟩ := hxs x List.mem_cons_self
        exact congrArg Nat.succ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
    exact h1.trans (hrecLen rs.toList honly)
  intro e he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hlt : j < rs.toList.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  obtain ⟨r, hr⟩ := honly rs.toList[j] (List.getElem_mem hlt)
  have hatJ : rs.toList[j]? = some (.recr r) := by
    rw [List.getElem?_eq_getElem hlt, hr]
  obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hatJ
  have heq : e = e' := Option.some.inj (hj.symm.trans he')
  subst heq
  exact ⟨_, hrecIn.1⟩

/-- Unconditionally from `Declared.ReadsBlock`: every constant in `Declared.block data es`
has a non-auxiliary key (`Decl.NonAuxKey`). -/
theorem nonAuxKey_of_readsBlock {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t env a b ptr data es) :
    ∀ ci ∈ Declared.block data es, Decl.NonAuxKey ci.name := by
  obtain ⟨_, _, _, _, _, rs, _, _, _, _, _, _, _, _, _, _, _, _, honly, _, _, _, _, _, _, hdecl,
    hslots, _⟩ := hread
  have hmemK := declaredMembers_keys hdecl
  have hrecK := atSlots_keys honly hslots
  intro ci hci
  unfold Declared.block at hci
  simp only [List.mem_append, List.mem_map] at hci
  rcases hci with (⟨m, hm, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨e, he, rfl⟩
  · obtain ⟨addr, haddr, _⟩ := hmemK m hm
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, Member.cv, haddr] using nonAuxKey_keyOf t addr
  · unfold Declared.ctors at hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    obtain ⟨m, hm, hfm⟩ := List.mem_flatMap.mp hf
    obtain ⟨_, _, hct⟩ := hmemK m hm
    obtain ⟨addr, haddr⟩ := hct f hfm
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, FieldRow.split, FieldRow.cv, haddr] using
      nonAuxKey_keyOf t addr
  · obtain ⟨addr, haddr⟩ := hrecK e he
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, Eliminator.split, haddr] using
      nonAuxKey_keyOf t addr

private def isRecInfo : ConstantInfo .anon → Bool
  | .recInfo .. => true
  | _ => false

private theorem isRecInfo_canon :
    ∀ ci : ConstantInfo .anon, isRecInfo (ConstantInfo.canon ci) = isRecInfo ci
  | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .ctorInfo _ _ _
  | .recInfo _ _ _ _ | .projInfo _ => rfl

private theorem canonEqList_recCount {xs ys : List (ConstantInfo .anon)}
    (h : canonEqList xs ys = true) :
    (xs.filter isRecInfo).length = (ys.filter isRecInfo).length := by
  unfold canonEqList at h
  have heq : xs.map ConstantInfo.canon = ys.map ConstantInfo.canon := of_decide_eq_true h
  have hlen : ∀ l : List (ConstantInfo .anon),
      ((l.map ConstantInfo.canon).filter isRecInfo).length = (l.filter isRecInfo).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.filter_cons, isRecInfo_canon]
      split <;> simp [ih]
  rw [← hlen xs, ← hlen ys, heq]

private theorem declaredBlock_recCount (data : List Member) (es : List Eliminator) :
    ((Declared.block data es).filter isRecInfo).length = es.length := by
  unfold Declared.block
  rw [List.filter_append, List.filter_append]
  have h1 : ((data.map fun m => ConstantInfo.indInfo m.cv {}).filter isRecInfo) = [] := by
    induction data with
    | nil => rfl
    | cons _ _ ih => simp [isRecInfo, ih]
  have h2 : (((Declared.ctors data).map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2).filter
      isRecInfo) = [] := by
    induction Declared.ctors data with
    | nil => rfl
    | cons _ _ ih => simp [isRecInfo, ih]
  have h3 : ((es.map fun r => ConstantInfo.recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2).filter
      isRecInfo).length = es.length := by
    induction es with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.filter_cons, isRecInfo, ↓reduceIte, List.length_cons, ih]
  rw [h1, h2, List.nil_append, List.nil_append, h3]

/-- Any declared block with more than one recursor (`1 < es.length`) cannot match any pinned
basis block (`basisPinHit = none`), because every pinned basis block has exactly one recursor. -/
theorem basisPinHit_of_many_recs {data : List Member} {es : List Eliminator}
    (hmany : 1 < es.length) :
    basisPinHit (Declared.block data es) = none := by
  unfold basisPinHit
  cases hf : ([BasisKind.eqK, .natK, .punitK, .emptyK, .falseK].find? fun k =>
      k.decls.map (·.name) == (Declared.block data es).map (·.name)) with
  | none => rfl
  | some k =>
    simp only [Option.filter_some]
    have hmem : k ∈ ([BasisKind.eqK, .natK, .punitK, .emptyK, .falseK] : List BasisKind) :=
      List.mem_of_find?_eq_some hf
    have hfalse : canonEqList (Declared.block data es) k.decls = false := by
      cases hce : canonEqList (Declared.block data es) k.decls with
      | false => rfl
      | true =>
        exfalso
        have hcnt := canonEqList_recCount hce
        rw [declaredBlock_recCount] at hcnt
        have hk1 : (k.decls.filter isRecInfo).length = 1 := by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [BasisKind.decls, eqBasis, eqRaw, eqReflRaw, eqRecRaw,
              List.filter_cons, List.filter_nil, isRecInfo, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [BasisKind.decls, natBasis, natRaw, natZeroRaw, natSuccRaw, natRecRaw,
              List.filter_cons, List.filter_nil, isRecInfo, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [BasisKind.decls, punitBasis, punitRaw, punitUnitRaw, punitRecRaw,
              List.filter_cons, List.filter_nil, isRecInfo, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [BasisKind.decls, emptyBasis, emptyRaw, emptyRecRaw,
              List.filter_cons, List.filter_nil, isRecInfo, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [BasisKind.decls, falseBasis, falseRaw, falseRecRaw,
              List.filter_cons, List.filter_nil, isRecInfo, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
          cases hmem
        omega
    simp [hfalse]

/-- Unconditionally from `Declared.ReadsBlock`: `basisPinHit (Declared.block data es) = none`. -/
theorem basisPinHit_of_readsBlock {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t env a b ptr data es) :
    basisPinHit (Declared.block data es) = none := by
  obtain ⟨_, _, _, _, _, rs, _, _, _, _, _, _, _, _, _, _, _, hmany, honly, _, _, _, _, _, _, _,
    hslots, _⟩ := hread
  have hlen : es.length = rs.size := by
    have h1 := congrArg List.length hslots.1
    rw [List.length_map] at h1
    have hrecLen : ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
        (recordRows xs).length = xs.length := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hxs
        obtain ⟨r, rfl⟩ := hxs x List.mem_cons_self
        exact congrArg Nat.succ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
    have h2 := hrecLen rs.toList honly
    rw [Array.length_toList] at h2
    exact h1.trans h2
  exact basisPinHit_of_many_recs (hlen.symm ▸ hmany)

/-- Unconditionally from `DeclaredElimination`: `basisPinHit (Declared.block data es) = none`. -/
theorem basisPinHit_of_declaredElim {data : List Member} {es : List Eliminator}
    (helim : DeclaredElimination data es) :
    basisPinHit (Declared.block data es) = none := by
  obtain ⟨_, _, _, _, hmany, _⟩ := helim
  exact basisPinHit_of_many_recs hmany

/-! ### `recordPins` field extraction -/

private theorem verdict_andThen_ok {v₁ v₂ : Verdict} (h : v₁.andThen v₂ = .ok) :
    v₁ = .ok ∧ v₂ = .ok := by
  cases v₁ <;> simp [Verdict.andThen] at h ⊢
  exact h

private theorem indPins_ok_fields {f : BlockFacts} :
    ∀ {rs : List IndRecord} {is : List Nat},
      indPins f rs is = .ok →
      rs.length = is.length ∧
      ∀ r ∈ rs, r.isUnsafe = false ∧ r.lvls = f.nLvls ∧ r.params = f.nP
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | r :: rs, i :: is, h => by
    unfold indPins at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨hlen, hrest⟩ := indPins_ok_fields h
    refine ⟨congrArg Nat.succ hlen, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · rename_i hu hl hp _
      simp only [Bool.not_eq_true] at hu
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl hp
      exact ⟨hu, hl, hp⟩
    · exact hrest x hmem
  | [], _ :: _, h | _ :: _, [], h => by unfold indPins at h; cases h

private theorem ctorPins_ok_fields {f : BlockFacts} :
    ∀ {j : Nat} {cs : List (CtorRecord .anon)},
      ctorPins f j cs = .ok →
      ∀ (k : Nat) (c : CtorRecord .anon), cs[k]? = some c →
        c.isUnsafe = false ∧ c.lvls = f.nLvls ∧ c.cidx = j + k ∧ c.params = f.nP
  | _, [], _, _, _, hk => by simp at hk
  | j, c :: cs, h, k, x, hk => by
    unfold ctorPins at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst x
      rename_i hu hl hci hp _
      simp only [Bool.not_eq_true] at hu
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl hci hp
      exact ⟨hu, hl, by omega, hp⟩
    | succ k =>
      have ih := ctorPins_ok_fields h k x (by simpa using hk)
      exact ⟨ih.1, ih.2.1, by omega, ih.2.2.2⟩

private theorem ctorsPins_ok_fields {f : BlockFacts} :
    ∀ {css : List (List (CtorRecord .anon))},
      ctorsPins f css = .ok →
      ∀ cs ∈ css, ∀ (k : Nat) (c : CtorRecord .anon), cs[k]? = some c →
        c.isUnsafe = false ∧ c.lvls = f.nLvls ∧ c.cidx = k ∧ c.params = f.nP
  | [], _, _, h => nomatch h
  | cs :: css, h, xs, hxs => by
    unfold ctorsPins at h
    obtain ⟨h1, h2⟩ := verdict_andThen_ok h
    rcases List.mem_cons.mp hxs with rfl | hmem
    · intro k c hk
      have := ctorPins_ok_fields h1 k c hk
      simpa using this
    · exact ctorsPins_ok_fields h2 xs hmem

/-- Unconditionally from `Declared.ReadsBlock`: every member has the first member's level and
parameter count, and every constructor at position `k` of a member has `cidx = k`, `params = first.params`,
and `lvls = first.lvls`. Discharges `hmlvl` and `hclvl` of `OrdinaryBlockParts.blockParts_of_ordinary`. -/
theorem readsBlock_member_ctor_fields {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t env a b ptr data es) :
    ∃ (first : Ixon.Inductive),
      (∀ m0, data[0]? = some m0 → m0.raw.lvls = first.lvls.toNat ∧ m0.raw.params = first.params.toNat) ∧
      (∀ m ∈ data, m.raw.lvls = first.lvls.toNat ∧ m.raw.params = first.params.toNat) ∧
      (∀ m ∈ data, ∀ (k : Nat) (c : FieldRow), m.ctors[k]? = some c →
        c.raw.cidx = k ∧ c.raw.params = first.params.toNat ∧ c.raw.lvls = first.lvls.toNat) := by
  obtain ⟨source, members, first, inds, c, rs, delta, flat, entries, last, rows,
    _, _, hfirst, horder, _, _, _, _, _, _, _, _, _, _, hdecl, _, _, _, hexact, hpins⟩ := hread
  unfold recordPins at hpins
  split at hpins
  · cases hpins
  obtain ⟨hindP, hrest⟩ := verdict_andThen_ok hpins
  obtain ⟨hctorP, _⟩ := verdict_andThen_ok hrest
  have hindF := (indPins_ok_fields hindP).2
  have hctorF := ctorsPins_ok_fields hctorP
  have hfLvls : (wireFacts first inds (classShapesAt rs.toList) delta).nLvls = first.lvls.toNat := rfl
  have hfParams : (wireFacts first inds (classShapesAt rs.toList) delta).nP = first.params.toNat := rfl
  refine ⟨first, ?_, ?_, ?_⟩
  · intro m0 hm0
    have hmem : m0.raw ∈ (Declared.records data es).inds := by
      unfold Declared.records
      exact List.mem_map_of_mem (List.mem_of_getElem? hm0)
    have h := hindF m0.raw hmem
    rw [hfLvls, hfParams] at h
    exact ⟨h.2.1, h.2.2⟩
  · intro m hm
    have hmem : m.raw ∈ (Declared.records data es).inds := by
      unfold Declared.records
      exact List.mem_map_of_mem hm
    have h := hindF m.raw hmem
    rw [hfLvls, hfParams] at h
    exact ⟨h.2.1, h.2.2⟩
  · intro m hm k ct hct
    have hrowMem : m.ctors.map FieldRow.raw ∈ (Declared.records data es).ctors := by
      unfold Declared.records
      exact List.mem_map_of_mem hm
    have hget : (m.ctors.map FieldRow.raw)[k]? = some ct.raw := by
      rw [List.getElem?_map, hct]; rfl
    have h := hctorF _ hrowMem k ct.raw hget
    rw [hfLvls, hfParams] at h
    exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩

/-! ### `Nodup` for `memberNames`, `allCtors`, and `recs` from `ReadsBlock` -/

private theorem toNat_toUInt64_lt {n : Nat} (hn : n < UInt64.size) : n.toUInt64.toNat = n := by
  change (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

private theorem declaredMembers_length {t : RoleTable} {env : Ixon.Env} {owner : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} :
    ∀ {i : Nat} {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))}
      {data : List Member},
      Declared.DeclaredMembers t env owner c ms i inds rows data →
      data.length = inds.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ _ tail => congrArg Nat.succ (declaredMembers_length tail)

/-- From `Declared.ReadsBlock`, `t.wf = true`, and projection-record presence in `env`,
the member names, all constructor names, and recursor names are each `Nodup`. -/
theorem nodup_of_readsBlock {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t env a b ptr data es)
    (htwf : t.wf = true)
    (hmemLt : data.length < UInt64.size)
    (hctorLt : ∀ m ∈ data, m.ctors.length < UInt64.size)
    (hrecLt : es.length < UInt64.size)
    (hprojInd : ∀ (j : Nat) (m : Member), data[j]? = some m →
      ∃ ind, recordOf env (memberAddr (ixAddr a) j (.indc ind)) =
        some (memberProjection (ixAddr a) j (.indc ind)))
    (hprojCtor : ∀ (j : Nat) (m : Member) (k : Nat) (ct : FieldRow),
      data[j]? = some m → m.ctors[k]? = some ct →
      recordOf env (ctorAddr (ixAddr a) j k) =
        some (constructorProjection (ixAddr a) j k))
    (hprojRec : ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
      ∃ r, recordOf env (memberAddr (ixAddr b) j (.recr r)) =
        some (memberProjection (ixAddr b) j (.recr r))) :
    (data.map Member.key).Nodup ∧
    ((Declared.ctors data).map (·.1.name)).Nodup ∧
    (es.map Eliminator.key).Nodup := by
  have hmc := readsBlock_member_ctor_fields hread
  obtain ⟨first, _, _, hctorIdx⟩ := hmc
  obtain ⟨source, members, first', inds, c, rs, delta, flat, entries, last, rows,
    _, _, _, _, _, _, _, honly, _, _, _, _, _, _, hdecl, hslots, _⟩ := hread
  have hdataLen : data.length = inds.length := declaredMembers_length hdecl
  -- 1. Member names Nodup
  have hmemNd : (data.map Member.key).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    have hiInd : inds[i]? = some (inds[i]'(hdataLen ▸ hi)) := List.getElem?_eq_getElem (hdataLen ▸ hi)
    have hjInd : inds[j]? = some (inds[j]'(hdataLen ▸ hj)) := List.getElem?_eq_getElem (hdataLen ▸ hj)
    obtain ⟨tyi, xsi, hmi, _, _⟩ := hdecl.atMember hiInd
    obtain ⟨tyj, xsj, hmj, _, _⟩ := hdecl.atMember hjInd
    have hdi : data[i] = Declared.fromRecord t (ixAddr a) i (inds[i]'(hdataLen ▸ hi)) tyi xsi := by
      have h := List.getElem?_eq_getElem hi
      rw [hmi, Nat.zero_add] at h
      exact (Option.some.inj h).symm
    have hdj : data[j] = Declared.fromRecord t (ixAddr a) j (inds[j]'(hdataLen ▸ hj)) tyj xsj := by
      have h := List.getElem?_eq_getElem hj
      rw [hmj, Nat.zero_add] at h
      exact (Option.some.inj h).symm
    rw [hdi, hdj] at heq
    simp only [Declared.fromRecord] at heq
    have haddr : memberAddr (ixAddr a) i (.indc (inds[i]'(hdataLen ▸ hi))) =
        memberAddr (ixAddr a) j (.indc (inds[j]'(hdataLen ▸ hj))) :=
      Core.keyOf_inj htwf heq
    obtain ⟨ind1, hp1⟩ := hprojInd i data[i] (List.getElem?_eq_getElem hi)
    obtain ⟨ind2, hp2⟩ := hprojInd j data[j] (List.getElem?_eq_getElem hj)
    have hma1 : memberAddr (ixAddr a) i (.indc (inds[i]'(hdataLen ▸ hi))) =
        memberAddr (ixAddr a) i (.indc ind1) := rfl
    have hma2 : memberAddr (ixAddr a) j (.indc (inds[j]'(hdataLen ▸ hj))) =
        memberAddr (ixAddr a) j (.indc ind2) := rfl
    rw [hma1, hma2] at haddr
    rw [haddr] at hp1
    have hrecEq := Option.some.inj (hp1.symm.trans hp2)
    have hinfoEq := congrArg Ixon.Constant.info hrecEq
    simp only [memberProjection, Ixon.ConstantInfo.iPrj.injEq,
      Ixon.InductiveProj.mk.injEq] at hinfoEq
    have hu := congrArg UInt64.toNat hinfoEq.1
    rw [toNat_toUInt64_lt (by omega), toNat_toUInt64_lt (by omega)] at hu
    exact hu
  -- 2. All constructors Nodup
  have hctorNd : ((Declared.ctors data).map (·.1.name)).Nodup := by
    have hmap : ((Declared.ctors data).map (·.1.name)) =
        (data.flatMap Member.ctors).map FieldRow.key := by
      simp [Declared.ctors, FieldRow.split, FieldRow.cv, List.map_map, Function.comp_def]
    rw [hmap]
    -- Represent via `(j, k)` pairs for each `(data[j], data[j].ctors[k])`
    have hkeys : ∀ (j : Nat) (hj : j < data.length) (k : Nat) (hk : k < data[j].ctors.length),
        data[j].ctors[k].key = Core.keyOf t (ctorAddr (ixAddr a) j k) := by
      intro j hj k hk
      have hjInd : inds[j]? = some (inds[j]'(hdataLen ▸ hj)) := List.getElem?_eq_getElem (hdataLen ▸ hj)
      obtain ⟨tyj, xsj, hmj, _, _⟩ := hdecl.atMember hjInd
      have hdj : data[j] = Declared.fromRecord t (ixAddr a) j (inds[j]'(hdataLen ▸ hj)) tyj xsj := by
        have h := List.getElem?_eq_getElem hj
        rw [hmj, Nat.zero_add] at h
        exact (Option.some.inj h).symm
      have hcidx : data[j].ctors[k].raw.cidx = k :=
        (hctorIdx data[j] (List.getElem_mem hj) k data[j].ctors[k] (List.getElem?_eq_getElem hk)).1
      have hmemC : data[j].ctors[k] ∈ (Declared.fromRecord t (ixAddr a) j (inds[j]'(hdataLen ▸ hj)) tyj xsj).ctors :=
        hdj ▸ List.getElem_mem hk
      simp only [Declared.fromRecord, Declared.fieldRows, List.mem_map] at hmemC
      obtain ⟨x, _, hx⟩ := hmemC
      have hrawEq : x = data[j].ctors[k].raw := congrArg FieldRow.raw hx
      have hkeyEq : data[j].ctors[k].key = Core.keyOf t (ctorAddr (ixAddr a) j x.cidx) :=
        (congrArg FieldRow.key hx).symm
      rw [hkeyEq, hrawEq, hcidx]
    -- Show `((data.flatMap Member.ctors).map FieldRow.key).Nodup` directly by induction on `off`
    have hinj : ∀ j₁ k₁ j₂ k₂,
        (hj₁ : j₁ < data.length) → (hk₁ : k₁ < data[j₁].ctors.length) →
        (hj₂ : j₂ < data.length) → (hk₂ : k₂ < data[j₂].ctors.length) →
        Core.keyOf t (ctorAddr (ixAddr a) j₁ k₁) =
          Core.keyOf t (ctorAddr (ixAddr a) j₂ k₂) →
        j₁ = j₂ ∧ k₁ = k₂ := by
      intro j₁ k₁ j₂ k₂ hj₁ hk₁ hj₂ hk₂ hkeq
      have haddr := Core.keyOf_inj htwf hkeq
      have hp1 := hprojCtor j₁ data[j₁] k₁ data[j₁].ctors[k₁]
        (List.getElem?_eq_getElem hj₁) (List.getElem?_eq_getElem hk₁)
      have hp2 := hprojCtor j₂ data[j₂] k₂ data[j₂].ctors[k₂]
        (List.getElem?_eq_getElem hj₂) (List.getElem?_eq_getElem hk₂)
      rw [haddr] at hp1
      have hrecEq := Option.some.inj (hp1.symm.trans hp2)
      have hinfoEq := congrArg Ixon.Constant.info hrecEq
      simp only [constructorProjection, Ixon.ConstantInfo.cPrj.injEq,
        Ixon.ConstructorProj.mk.injEq] at hinfoEq
      have hu1 := congrArg UInt64.toNat hinfoEq.1
      have hu2 := congrArg UInt64.toNat hinfoEq.2.1
      have hlt1 := hctorLt data[j₁] (List.getElem_mem hj₁)
      have hlt2 := hctorLt data[j₂] (List.getElem_mem hj₂)
      rw [toNat_toUInt64_lt (by omega), toNat_toUInt64_lt (by omega)] at hu1
      rw [toNat_toUInt64_lt (by omega), toNat_toUInt64_lt (by omega)] at hu2
      exact ⟨hu1, hu2⟩
    have hgo : ∀ (off : Nat) (xs : List Member),
        (∀ (r : Nat) (hr : r < xs.length),
          ∃ hr' : off + r < data.length,
            xs[r] = data[off + r]'hr') →
        ((xs.flatMap Member.ctors).map FieldRow.key).Nodup ∧
        ∀ key ∈ (xs.flatMap Member.ctors).map FieldRow.key,
          ∃ (j : Nat) (hj : j < data.length) (k : Nat) (hk : k < data[j].ctors.length),
            off ≤ j ∧ key = Core.keyOf t (ctorAddr (ixAddr a) j k) := by
      intro off xs
      induction xs generalizing off with
      | nil =>
        intro _
        exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      | cons x rest ih =>
        intro hxs
        obtain ⟨h0Lt, h0Eq⟩ := hxs 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0Eq h0Lt
        have hheadMem : ∀ key ∈ x.ctors.map FieldRow.key,
            ∃ (k : Nat) (hk : k < data[off].ctors.length),
              key = Core.keyOf t (ctorAddr (ixAddr a) off k) := by
          intro key hkey
          obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hkey
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
          have hkLt : k < x.ctors.length := (List.getElem?_eq_some_iff.mp hk).1
          have hkLt' : k < data[off].ctors.length := h0Eq ▸ hkLt
          have hctEq : ct = data[off].ctors[k]'hkLt' := by
            have h1 := Option.some.inj ((List.getElem?_eq_getElem hkLt).symm.trans hk)
            rw [← h1]
            cases h0Eq
            rfl
          rw [hctEq]
          exact ⟨k, hkLt', hkeys off h0Lt k hkLt'⟩
        have hheadNd : (x.ctors.map FieldRow.key).Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
          apply Fin.ext
          simp only [List.length_map] at hk₁ hk₂
          simp only [List.getElem_map] at heq
          have hk₁' : k₁ < data[off].ctors.length := h0Eq ▸ hk₁
          have hk₂' : k₂ < data[off].ctors.length := h0Eq ▸ hk₂
          have heq1 : x.ctors[k₁].key = Core.keyOf t (ctorAddr (ixAddr a) off k₁) := by
            cases h0Eq; exact hkeys off h0Lt k₁ hk₁'
          have heq2 : x.ctors[k₂].key = Core.keyOf t (ctorAddr (ixAddr a) off k₂) := by
            cases h0Eq; exact hkeys off h0Lt k₂ hk₂'
          rw [heq1, heq2] at heq
          exact (hinj off k₁ off k₂ h0Lt hk₁' h0Lt hk₂' heq).2
        obtain ⟨htailNd, htailMem⟩ := ih (off + 1) (fun r hr => by
          obtain ⟨hr', hEq⟩ := hxs (r + 1) (by simp; omega)
          have hidx : off + (r + 1) = off + 1 + r := by omega
          exact ⟨hidx ▸ hr', by simpa [hidx] using hEq⟩)
        rw [List.flatMap_cons, List.map_append]
        refine ⟨List.nodup_append.mpr ⟨hheadNd, htailNd, ?_⟩, ?_⟩
        · intro key₁ h₁ key₂ h₂ heq
          subst heq
          obtain ⟨k₁, hk₁, hkey₁⟩ := hheadMem key₁ h₁
          obtain ⟨j₂, hj₂, k₂, hk₂, hge, hkey₂⟩ := htailMem key₁ h₂
          have heqJ := (hinj off k₁ j₂ k₂ h0Lt hk₁ hj₂ hk₂ (hkey₁.symm.trans hkey₂)).1
          omega
        · intro key hkey
          rcases List.mem_append.mp hkey with h₁ | h₂
          · obtain ⟨k, hk, hEq⟩ := hheadMem key h₁
            exact ⟨off, h0Lt, k, hk, Nat.le_refl _, hEq⟩
          · obtain ⟨j, hj, k, hk, hge, hEq⟩ := htailMem key h₂
            exact ⟨j, hj, k, hk, by omega, hEq⟩
    exact (hgo 0 data (fun r hr => ⟨by simpa using hr, by simp⟩)).1
  -- 3. Recursor names Nodup
  have hrecNd : (es.map Eliminator.key).Nodup := by
    have hlenEs : es.length = rs.toList.length := by
      have h1 := congrArg List.length hslots.1
      rw [List.length_map] at h1
      have hrecLen : ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
          (recordRows xs).length = xs.length := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hxs
          obtain ⟨r, rfl⟩ := hxs x List.mem_cons_self
          exact congrArg Nat.succ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
      exact h1.trans (hrecLen rs.toList honly)
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    obtain ⟨ri, hri⟩ := honly rs.toList[i] (List.getElem_mem (hlenEs ▸ hi))
    obtain ⟨rj, hrj⟩ := honly rs.toList[j] (List.getElem_mem (hlenEs ▸ hj))
    have hati : rs.toList[i]? = some (.recr ri) := by
      rw [List.getElem?_eq_getElem (hlenEs ▸ hi), hri]
    have hatj : rs.toList[j]? = some (.recr rj) := by
      rw [List.getElem?_eq_getElem (hlenEs ▸ hj), hrj]
    obtain ⟨ei, hei, hreci⟩ := hslots.2 i ri hati
    obtain ⟨ej, hej, hrecj⟩ := hslots.2 j rj hatj
    have hdi : es[i] = ei := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hei)
    have hdj : es[j] = ej := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hej)
    rw [hdi, hdj, hreci.1, hrecj.1] at heq
    have haddr := Core.keyOf_inj htwf heq
    obtain ⟨r1, hp1⟩ := hprojRec i es[i] (List.getElem?_eq_getElem hi)
    obtain ⟨r2, hp2⟩ := hprojRec j es[j] (List.getElem?_eq_getElem hj)
    have hma1 : memberAddr (ixAddr b) i (.recr ri) =
        memberAddr (ixAddr b) i (.recr r1) := rfl
    have hma2 : memberAddr (ixAddr b) j (.recr rj) =
        memberAddr (ixAddr b) j (.recr r2) := rfl
    rw [hma1, hma2] at haddr
    rw [haddr] at hp1
    have hrecEq := Option.some.inj (hp1.symm.trans hp2)
    have hinfoEq := congrArg Ixon.Constant.info hrecEq
    simp only [memberProjection, Ixon.ConstantInfo.rPrj.injEq,
      Ixon.RecursorProj.mk.injEq] at hinfoEq
    have hu := congrArg UInt64.toNat hinfoEq.1
    rw [toNat_toUInt64_lt (by omega), toNat_toUInt64_lt (by omega)] at hu
    exact hu
  exact ⟨hmemNd, hctorNd, hrecNd⟩

/-- Lifting `Nodup` of `data.map Member.key` and `(Declared.ctors data).map (·.1.name)` directly
to `OrdinaryBlockStep.declBlockRunJ_of_stages`'s `hctorsNd` and `hmemsNd`. -/
theorem blockParts_nodup_of_members {p₀ : BlockParts .anon} {data : List Member}
    (hmembers : p₀.members = data.map Member.shape)
    (hmemNd : (data.map Member.key).Nodup)
    (hctorNd : ((Declared.ctors data).map (·.1.name)).Nodup) :
    (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup := by
  constructor
  · change (((p₀.members.flatMap (·.ctors)).map (·.1.name))).Nodup
    rw [hmembers, allCtors_names_of_members_shape]
    exact hctorNd
  · change (p₀.members.map (·.cvT.name)).Nodup
    rw [hmembers]
    simpa [List.map_map, Function.comp_def, Member.shape, Member.cv] using hmemNd

/-! ## Section 2: Discharging `hnfs`, `hctors`, `hminors`, `hformers`, `hpre`, `hrecTys`, `hrules` -/

/-- `targetParamsDefEq` over `oracleOps T` always terminates with `.ok b` whenever any
syntactically unequal pair `(a', b')` of bounded parameter expressions is inferable. -/
theorem targetParamsDefEq_oracle_exists {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {d : Nat} {absM : Expr .anon → Expr .anon} {pfvs : List (Expr .anon)} :
    ∀ {as bs : List (Expr .anon)},
      (∀ (j : Nat) (a b : Expr .anon), as[j]? = some a → bs[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ pfvs.length → b.fvarB ≤ pfvs.length →
        let a' := absM (targetCanonParams pfvs a)
        let b' := absM (targetCanonParams pfvs b)
        a' ≠ b' → (∃ ta, rulesJ.infer env d a' ta) ∧ (∃ tb, rulesJ.infer env d b' tb)) →
      ∃ b : Bool, targetParamsDefEq (oracleOps T) env d absM pfvs as bs = .ok b
  | [], [], _ => ⟨true, rfl⟩
  | [], _ :: _, _ => ⟨false, rfl⟩
  | _ :: _, [], _ => ⟨false, rfl⟩
  | a :: as, b :: bs, hall => by
    unfold targetParamsDefEq
    by_cases hbd : (a.bvarB == 0 && b.bvarB == 0 && a.fvarB ≤ pfvs.length && b.fvarB ≤ pfvs.length) = true
    · simp only [hbd, ↓reduceIte]
      have htail := targetParamsDefEq_oracle_exists hT (as := as) (bs := bs) (fun j a' b' ha hb =>
        hall (j + 1) a' b' (by simpa using ha) (by simpa using hb))
      obtain ⟨bt, hbt⟩ := htail
      by_cases hsyn : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = true
      · exact ⟨bt, by simp [hsyn, hbt]⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbd
        have hne : absM (targetCanonParams pfvs a) ≠ absM (targetCanonParams pfvs b) := by
          intro heq; simp [heq] at hsyn
        obtain ⟨hinfA, hinfB⟩ := hall 0 a b rfl rfl hbd.1.1.1 hbd.1.1.2 hbd.1.2 hbd.2 hne
        obtain ⟨ta, hta, _⟩ := oracleOps_infer_ok hT hinfA
        obtain ⟨tb, htb, _⟩ := oracleOps_infer_ok hT hinfB
        simp only [hsyn, Bool.false_eq_true, ↓reduceIte, hta, htb, bind, Except.bind]
        by_cases hdeq : rulesJ.defeq env d (absM (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b))
        · have hdeq' := oracleOps_isDefEq_true (T := T) hdeq
          exact ⟨bt, by simp [hdeq', hbt]⟩
        · have hdeq' : (oracleOps T).isDefEq env d
              (absM (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b)) = .ok false := by
            simp [oracleOps, hdeq]
          exact ⟨false, by simp [hdeq', pure, Except.pure]⟩
    · exact ⟨false, by simp [hbd, pure, Except.pure]⟩

/-- `targetClassMatch` over `oracleOps T` always succeeds with `.ok b` whenever any
syntactically unequal parameter pair at equivalent levels is inferable. -/
theorem targetClassMatch_oracle_exists {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {pfvs : List (Expr .anon)} {us lvls : List Level} {ds eds : List (Expr .anon)}
    (hds : Level.isEquivList us lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), ds[j]? = some a → eds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ pfvs.length → b.fvarB ≤ pfvs.length →
        let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length)
        let a' := absM (targetCanonParams pfvs a)
        let b' := absM (targetCanonParams pfvs b)
        a' ≠ b' →
          (∃ ta, rulesJ.infer env (pfvs.length + formerTys.length) a' ta) ∧
          (∃ tb, rulesJ.infer env (pfvs.length + formerTys.length) b' tb)) :
    ∃ b : Bool, targetClassMatch (oracleOps T) env p formerTys pfvs us ds lvls eds = .ok b := by
  unfold targetClassMatch
  by_cases hlv : (Level.isEquivList us lvls == some true) = true
  · simp only [hlv, ↓reduceIte]
    exact targetParamsDefEq_oracle_exists hT (hds (beq_iff_eq.mp hlv))
  · exact ⟨false, by simp [hlv, pure, Except.pure]⟩

/-- `targetMajorNfs` over `oracleOps T` succeeds whenever every table entry for a constructor
of the class has decidable `targetClassMatch`. -/
theorem targetMajorNfs_oracle_exists {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {pfvs : List (Expr .anon)} {us : List Level} {ds : List (Expr .anon)}
    {ctors : List (ConstantVal .anon × Nat)} :
    ∀ {tbl : List (NestCtorNf .anon)},
      (∀ e ∈ tbl, ctors.any (·.1.name == e.ctor) = true →
        Level.isEquivList us e.lvls = some true →
        ∀ (j : Nat) (a b : Expr .anon), ds[j]? = some a → e.ds[j]? = some b →
          a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ pfvs.length → b.fvarB ≤ pfvs.length →
          let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length)
          let a' := absM (targetCanonParams pfvs a)
          let b' := absM (targetCanonParams pfvs b)
          a' ≠ b' →
            (∃ ta, rulesJ.infer env (pfvs.length + formerTys.length) a' ta) ∧
            (∃ tb, rulesJ.infer env (pfvs.length + formerTys.length) b' tb)) →
      ∃ es, targetMajorNfs (oracleOps T) env p formerTys pfvs us ds ctors tbl = .ok es
  | [], _ => ⟨[], rfl⟩
  | e :: rest, hall => by
    obtain ⟨es, hes⟩ := targetMajorNfs_oracle_exists hT (tbl := rest)
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    unfold targetMajorNfs
    simp only [hes, bind, Except.bind]
    by_cases hct : ctors.any (·.1.name == e.ctor) = true
    · simp only [hct, ↓reduceIte]
      obtain ⟨b, hb⟩ := targetClassMatch_oracle_exists hT (hall e List.mem_cons_self hct)
      cases b
      · exact ⟨es, by simp [hb, pure, Except.pure]⟩
      · exact ⟨e :: es, by simp [hb, pure, Except.pure]⟩
    · exact ⟨es, by simp [hct, pure, Except.pure]⟩

/-- Discharges `hnfs` of `BridgeRecs.checkBlockRec_of_scopedRecSlots`: `classesNfs` over
`oracleOps T` succeeds whenever every class's matching table entries have inferable unequal
parameter terms. -/
theorem classesNfs_oracle_exists {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {tbl : List (NestCtorNf .anon)} :
    ∀ {Ms : List (TargetMajor .anon)},
      (∀ M ∈ Ms, ∀ e ∈ tbl, M.ctors.any (·.1.name == e.ctor) = true →
        Level.isEquivList M.lvls e.lvls = some true →
        ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
          a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
          let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length)
          let a' := absM (targetCanonParams M.pfvs a)
          let b' := absM (targetCanonParams M.pfvs b)
          a' ≠ b' →
            (∃ ta, rulesJ.infer env (M.pfvs.length + formerTys.length) a' ta) ∧
            (∃ tb, rulesJ.infer env (M.pfvs.length + formerTys.length) b' tb)) →
      ∃ Ms', classesNfs (oracleOps T) env p formerTys tbl Ms = .ok Ms' ∧
        Ms'.length = Ms.length ∧
        ∀ (j : Nat) (M M' : TargetMajor .anon), Ms[j]? = some M → Ms'[j]? = some M' →
          ∃ es, M' = { M with nfs := es }
  | [], _ => ⟨[], rfl, rfl, fun _ _ _ h => by simp at h⟩
  | M :: Ms, hall => by
    obtain ⟨es, hes⟩ := targetMajorNfs_oracle_exists hT (hall M List.mem_cons_self)
    obtain ⟨Ms', hMs', hlen, hAt⟩ := classesNfs_oracle_exists hT (Ms := Ms)
      (fun X hX => hall X (List.mem_cons_of_mem _ hX))
    refine ⟨{ M with nfs := es } :: Ms', ?_, by simp [hlen], ?_⟩
    · unfold classesNfs
      simp only [hes, hMs', bind, Except.bind, pure, Except.pure]
    · intro j X X' hX hX'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hX hX'
        subst X; subst X'
        exact ⟨es, rfl⟩
      | succ j => exact hAt j X X' (by simpa using hX) (by simpa using hX')

/-- Unconditional length preservation of `classCtorsOf`. -/
theorem classCtorsOf_length {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {rd : ClassRead .anon}
    {Ms : List (TargetMajor .anon)} {c : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {xs : List (ClassCtor .anon)},
      classCtorsOf ops env p formerTys rd Ms c cs = .ok xs →
      xs.length = cs.length
  | [], xs, h => by
    unfold classCtorsOf at h
    cases h
    rfl
  | cA :: rest, xs, h => by
    unfold classCtorsOf at h
    cases h1 : classCtorOf ops env p formerTys rd Ms c cA with
    | error e => rw [h1] at h; cases h
    | ok x =>
      rw [h1] at h
      cases h2 : classCtorsOf ops env p formerTys rd Ms c rest with
      | error e => rw [h2] at h; cases h
      | ok ys =>
        rw [h2] at h
        cases h
        exact congrArg Nat.succ (classCtorsOf_length h2)

/-- Unconditional constructor-count preservation of `classesCtors`. -/
theorem classesCtors_lengths {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {rd : ClassRead .anon}
    {Ms : List (TargetMajor .anon)} :
    ∀ {c : Nat} {Ms' : List (TargetMajor .anon)} {ctors : List (List (ClassCtor .anon))},
      classesCtors ops env p formerTys rd Ms c Ms' = .ok ctors →
      ctors.map List.length = Ms'.map (·.ctors.length)
  | _, [], ctors, h => by
    unfold classesCtors at h
    cases h
    rfl
  | c, M :: rest, ctors, h => by
    unfold classesCtors at h
    cases h1 : classCtorsOf ops env p formerTys rd Ms c M.ctors with
    | error e => rw [h1] at h; cases h
    | ok xs =>
      rw [h1] at h
      cases h2 : classesCtors ops env p formerTys rd Ms (c + 1) rest with
      | error e => rw [h2] at h; cases h
      | ok xss =>
        rw [h2] at h
        cases h
        simp only [List.map_cons, classCtorsOf_length h1, classesCtors_lengths h2]

/-- Discharges `hminors` of `BridgeRecs.checkBlockRec_of_scopedRecSlots` from `classesCtors`
and agreement between minor-slot count and total class constructor count. -/
theorem hminors_of_classesCtors {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {rd : ClassRead .anon}
    {Ms' : List (TargetMajor .anon)} {ctors : List (List (ClassCtor .anon))}
    (hctors : classesCtors ops env p formerTys rd Ms' 0 Ms' = .ok ctors)
    (hslots : (rd.slots.filter ClassSlot.isMinor).length = (Ms'.map (·.ctors.length)).sum) :
    (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum := by
  rw [classesCtors_lengths hctors]
  exact hslots

/-- Pointwise success criterion for `classFieldsOf`. -/
theorem classFieldsOf_ok {p : BlockShape .anon} {ctor : Key .anon} {ihs : List (Nat × Nat)} :
    ∀ (i : Nat) (fvs : List (Expr .anon)) (ks : List ClassField),
      fvs.length = ks.length →
      (∀ (j : Nat) (f : Expr .anon) (k : ClassField),
        fvs[j]? = some f → ks[j]? = some k →
        let w := f.fvarTypeD
        (w.nestOcc p.memberNames 0 0 = false ∧ ihs.filter (·.1 == i + j) = [] ∧ k = .ordinary) ∨
        (∃ t, w.nestOcc p.memberNames 0 0 = true ∧ ihs.filter (·.1 == i + j) = [(i + j, t)] ∧
          k = .recursive t w.piBinders.1.length)) →
      classFieldsOf (m := CheckM .anon) p ctor ihs i fvs = .ok ks
  | _, [], [], _, _ => rfl
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | i, f :: fs, k :: ks, hlen, hall => by
    have h0 := hall 0 f k rfl rfl
    have htail := classFieldsOf_ok (ctor := ctor) (i + 1) fs ks (by simpa using hlen)
      (fun j f' k' hf hk => by
        have := hall (j + 1) f' k' (by simpa using hf) (by simpa using hk)
        rwa [show i + (j + 1) = (i + 1) + j by omega] at this)
    unfold classFieldsOf
    rcases h0 with ⟨hocc, hfilt, rfl⟩ | ⟨t, hocc, hfilt, rfl⟩
    · simp only [Nat.add_zero] at hfilt
      simp only [hocc, hfilt, htail, bind, Except.bind, pure, Except.pure]
    · simp only [Nat.add_zero] at hfilt
      simp only [hocc, hfilt, htail, bind, Except.bind, pure, Except.pure]

/-- Pointwise success criterion for `classNodesAgree`. -/
theorem classNodesAgree_oracle_ok {T : OracleTables} {env : Env .anon} {p : BlockShape .anon}
    {formerTys : List (Expr .anon)} {Mc : TargetMajor .anon}
    {tele : List (Expr .anon × BinderMeta)} {leaf : Expr .anon}
    {fvs : List (Expr .anon)} {i : Nat} {ctor : Key .anon} :
    ∀ {E : List (NestCtorNf .anon)},
      (∀ e ∈ E, ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
        targetK53 (oracleOps T) env p formerTys Mc tele leaf f = .ok true) →
      classNodesAgree (oracleOps T) env p formerTys Mc tele leaf fvs i ctor E = .ok ()
  | [], _ => rfl
  | e :: es, hall => by
    obtain ⟨f, hf, hk53⟩ := hall e List.mem_cons_self
    have htail := classNodesAgree_oracle_ok (ctor := ctor) (E := es) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    unfold classNodesAgree
    simp only [hf, hk53, bind, Except.bind, ↓reduceIte, htail]

/-- Pointwise success criterion for `classFieldsAgree`. -/
theorem classFieldsAgree_oracle_ok {T : OracleTables} {env : Env .anon} {p : BlockShape .anon}
    {formerTys : List (Expr .anon)} {Ms : List (TargetMajor .anon)}
    {fvs : List (Expr .anon)} {ctor : Key .anon} {E : List (NestCtorNf .anon)} :
    ∀ (i : Nat) (ks : List ClassField),
      (∀ (j : Nat) (t tele : Nat), ks[j]? = some (.recursive t tele) →
        ∃ teleB leaf,
          (fvs.getD (i + j) default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
          classLeafAt (Ms.getD t default) leaf = true ∧
          ∀ e ∈ E, ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i + j]? = some f ∧
            targetK53 (oracleOps T) env p formerTys (Ms.getD t default) teleB leaf f = .ok true) →
      classFieldsAgree (oracleOps T) env p formerTys Ms fvs ctor E i ks = .ok ()
  | _, [], _ => rfl
  | i, .ordinary :: ks, hall =>
    classFieldsAgree_oracle_ok (ctor := ctor) (i + 1) ks fun j t tele hj => by
      have := hall (j + 1) t tele (by simpa using hj)
      rwa [show i + (j + 1) = (i + 1) + j by omega] at this
  | i, .recursive t tele :: ks, hall => by
    obtain ⟨teleB, leaf, hstrip, hleaf, hnodes⟩ := hall 0 t tele rfl
    simp only [Nat.add_zero] at hstrip hnodes
    have hagree := classNodesAgree_oracle_ok (ctor := ctor) hnodes
    have htail := classFieldsAgree_oracle_ok (ctor := ctor) (i + 1) ks fun j t' tele' hj => by
      have := hall (j + 1) t' tele' (by simpa using hj)
      rwa [show i + (j + 1) = (i + 1) + j by omega] at this
    unfold classFieldsAgree
    simp only [hstrip, unwrapOr, hleaf, ↓reduceIte, hagree, bind, Except.bind, pure, Except.pure, htail]

/-- Discharges `hformers` of `BridgeRecs.checkBlockRec_of_scopedRecSlots`: `Ms'.mapM classFormerTy`
succeeds whenever every outside class's inductive is present in `env`. -/
theorem classFormerTys_ok {env : Env .anon} {cvTas : List (ConstantVal .anon)} :
    ∀ {Ms' : List (TargetMajor .anon)} {formerTysC : List (Expr .anon)},
      Ms'.length = formerTysC.length →
      (∀ (j : Nat) (M : TargetMajor .anon) (ty : Expr .anon),
        Ms'[j]? = some M → formerTysC[j]? = some ty →
        match M.member with
        | some t => ty = (cvTas.getD t default).type
        | none => ∃ cv caps, env.find? M.ind = some (.indInfo cv caps) ∧
            ty = cv.type.instantiateLevelParams cv.levelParams M.lvls) →
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env) cvTas) = .ok formerTysC
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | M :: Ms', ty :: tys, hlen, hall => by
    have h0 := classFormerTy_ok (env := env) (cvTas := cvTas) (hall 0 M ty rfl rfl)
    have htail := classFormerTys_ok (env := env) (cvTas := cvTas) (by simpa using hlen)
      (fun j M' ty' hM hty => hall (j + 1) M' ty' (by simpa using hM) (by simpa using hty))
    simp only [List.mapM_cons, h0, htail, bind, Except.bind, pure, Except.pure]

/-- Discharges `hpre` of `BridgeRecs.checkBlockRec_of_scopedRecSlots`: `ClassGen.prefixBinders`
succeeds whenever each motive slot has `motiveTy` and each minor slot has its constructor and `minorTy`. -/
theorem prefixBinders_ok {g : ClassGen .anon} {slotBs : List (Expr .anon × BinderMeta)}
    (hlen : g.slots.length = slotBs.length)
    (hslots : ∀ (s : Nat) (b : Expr .anon × BinderMeta),
      s < g.slots.length → slotBs[s]? = some b →
      match g.slots.getD s default with
      | .motive _ =>
        let c := ((List.range s).filter fun s' => !ClassSlot.isMinor (g.slots.getD s' default)).length
        ∃ mty, g.motiveTy c (g.nP + s) = some mty ∧ b = (mty, g.bm)
      | .minor c C _ =>
        ∃ x mty, (g.ctors.getD c []).find? (·.cv.name == C) = some x ∧
          g.minorTy c x (g.nP + s) = some mty ∧ b = (mty, g.bm)) :
    g.prefixBinders = some (g.params.map g.binder ++ slotBs) := by
  have hmapM : ∀ (f : Nat → Option (Expr .anon × BinderMeta))
      (xs : List Nat) (ys : List (Expr .anon × BinderMeta)),
      xs.length = ys.length →
      (∀ (j s : Nat) (b : Expr .anon × BinderMeta),
        xs[j]? = some s → ys[j]? = some b → f s = some b) →
      xs.mapM f = some ys := by
    intro f xs
    induction xs with
    | nil =>
      intro ys hlen _
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons s rest ih =>
      intro ys hlen h
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        rw [List.mapM_cons, h 0 s b rfl rfl,
          ih bs (by simpa using hlen) (fun j s' b' hs hb =>
            h (j + 1) s' b' (by simpa using hs) (by simpa using hb))]
        rfl
  have hbind : ∀ (o : Option (List (Expr .anon × BinderMeta))),
      o = some slotBs →
      (do let xs ← o; pure (g.params.map g.binder ++ xs)) = some (g.params.map g.binder ++ slotBs) := by
    intro o ho; rw [ho]; rfl
  unfold ClassGen.prefixBinders
  refine hbind _ (hmapM _ (List.range g.slots.length) slotBs (by simpa using hlen) fun j s b hs hb => ?_)
  have hjLt : j < g.slots.length := by
    have := (List.getElem?_eq_some_iff.mp hs).1
    simpa using this
  rw [List.getElem?_range hjLt, Option.some.injEq] at hs
  subst s
  have h0 := hslots j b hjLt hb
  have hbind1 : ∀ (o : Option (Expr .anon)) (mty : Expr .anon),
      o = some mty → (do let v ← o; pure (v, g.bm)) = some (mty, g.bm) := by
    intro o mty ho; rw [ho]; rfl
  have hbind2 : ∀ {α : Type} (o : Option α) (f : α → Option (Expr .anon)) (x : α) (mty : Expr .anon),
      o = some x → f x = some mty →
      (do let a ← o; let v ← f a; pure (v, g.bm)) = some (mty, g.bm) := by
    intro α o f x mty ho hf; rw [ho]; exact hbind1 (f x) mty hf
  cases hslot : g.slots.getD j default with
  | motive _ =>
    rw [hslot] at h0
    obtain ⟨mty, hmty, rfl⟩ := h0
    apply hbind1 _ mty
    rw [← hmty]
    congr 1
    apply congrArg List.length
    apply List.filter_congr
    intro s' _
    cases g.slots.getD s' default <;> rfl
  | minor c C _ =>
    rw [hslot] at h0
    obtain ⟨x, mty, hfind, hmty, rfl⟩ := h0
    exact hbind2 _ _ x mty hfind hmty

private theorem lp_nodup_of_nodup :
    ∀ {l : List LevelParam}, l.Nodup → LevelParam.nodup l = true
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp [LevelParam.nodup, hx, lp_nodup_of_nodup hxs]

private theorem levelParam_nodup_of_range (nl : Nat) :
    LevelParam.nodup (List.range nl) = true :=
  lp_nodup_of_nodup List.nodup_range

private theorem levelParam_nodup_of_perm {l : List LevelParam} {nl : Nat}
    (h : l.Perm (List.range nl)) : LevelParam.nodup l = true := by
  have hnd : l.Nodup := h.nodup_iff.mpr List.nodup_range
  clear h nl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp [LevelParam.nodup, hx, ih hxs]

/-- Discharges `hrecTys` of `BridgeRecs.checkBlockRec_of_scopedRecSlots` directly from
`ScopedRecSlotFacts` when each generated recursor type `classGenRecTy g c` agrees with
the stream's annotated recursor type `tyA` (no duplicate `infer`/`sort`/`allLevelParamsDefined`
hypotheses needed). -/
theorem classRecTysOk_of_scopedRecSlots {T : OracleTables} (hT : OracleSound T)
    {c : ScopedCtx} {calls : List (Call F)}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {g : ClassGen .anon} {k : Nat}
    {rcs : List (RecShape .anon)} {tyAs : List (Expr .anon)} {recCls : List Nat}
    (hlen1 : rcs.length = tyAs.length)
    (hlen2 : rcs.length = recCls.length)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hslots : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon) (cls : Nat),
      rcs[j]? = some rcS → tyAs[j]? = some tyA → recCls[j]? = some cls →
      rcS.tgt = (g.cls.getD cls default).member.getD k ∧
      rcS.rP = g.nP + g.slots.length ∧
      rcS.mI = rcS.rP + (g.cls.getD cls default).nIdx ∧
      classGenRecTy g cls = some tyA ∧
      ∃ (a : ByteAddr) (nl : Nat),
        nl < 4294967296 ∧
        rcS.cvR.levelParams.Perm (List.range nl) ∧
        c.env.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        tyA.looseBVarsBounded 0 = true ∧
        tyA.hasFvar = false ∧
        tyA.constsResolve c.env = true ∧
        (∀ s, rulesJ.infer c.env 0 tyA s → ∃ u, rulesJ.sort c.env 0 s u) ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
            j a hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (nl : F) ∧
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) :
    classRecTysOk (oracleOps T) (mkFEnv c.env) g k rcs
      ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }) recCls =
      .ok ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }) := by
  refine classRecTysOk_oracle_ok hT (by simp [hlen1]) hlen2 hlen1 fun j rcS cvRi cls gty hrcS hcvRi hcls hgty => ?_
  have hcvRiEq : cvRi = { rcS.cvR with type := gty } := by
    have hjLt1 : j < rcs.length := (List.getElem?_eq_some_iff.mp hrcS).1
    have hjLt2 : j < tyAs.length := (List.getElem?_eq_some_iff.mp hgty).1
    have hrcAt : rcs[j] = rcS := Option.some.inj ((List.getElem?_eq_getElem hjLt1).symm.trans hrcS)
    have htyAt : tyAs[j] = gty := Option.some.inj ((List.getElem?_eq_getElem hjLt2).symm.trans hgty)
    have h1 : ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })[j]? =
        some { rcS.cvR with type := gty } := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp [hrcAt, htyAt]
    exact Option.some.inj (hcvRi.symm.trans h1)
  subst hcvRiEq
  obtain ⟨htgt, hrP, hmI, hgenTy, a, nl, hnl, hperm, hfresh, hres, hnproj, hlb, hnfv, hresA,
    hsortAll, hslot, hslotRep⟩ := hslots j rcS gty cls hrcS hgty hcls
  obtain ⟨ptr, x, h, m₁, m₂, _, _, _, _, _, _, ci, nl', ty, ni, nmin, rules, owner,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    csCi, hExt₀, _, _, evCi, hld, hci, hhdr, _⟩ := hslot
  obtain ⟨rfl, Γ, hrep⟩ := hslotRep ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi
    hExt₀ evCi hld hci hhdr
  have hrcM₁ : Core.RCRep c.t c.lim m₁ rc := hrc.mono (hExt₀.trans evCi.heap_extends)
  have htyShape : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (nl : F) ∧ ty'' = ty := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Value.construct.inj (hci.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  obtain ⟨hdefA, stype, _, hinf, _⟩ :=
    scopedHeader_sort_rulesJ_perm hnl hperm hnfv hstore hthm har hrcM₁ hef hlf hgood hhdr htyShape hrep
  have hlpsNd : LevelParam.nodup rcS.cvR.levelParams = true := levelParam_nodup_of_perm hperm
  exact ⟨htgt, hrP, hmI, hgenTy, hfresh, hres, hnproj, hlpsNd, hlb, hnfv, hdefA, hresA,
    ⟨stype, hinf⟩, hsortAll, Ix.Kernel.Rules.DefEq.refl⟩

/-! ## Section 3: Pure kernel discharges for `leanRecEq`, `auxMajorRead` invariance, and `checkStoredLets` -/

private theorem binderMeta_with_pw_eq (m m' : BinderMeta) :
    { m' with pw := m.pw } = m := by
  cases m; cases m'
  congr 1
  exact Subsingleton.elim _ _

private theorem leanLevel_self {lps : List LevelParam} {u : Level}
    (hu : u.allParamsDefined lps = true) :
    leanLevel lps u u = .ok u := by
  unfold leanLevel
  rw [Level.isEquiv_of_beq (beq_self_eq_true u)]
  simp [hu]

private theorem leanLevels_self {lps : List LevelParam} :
    ∀ {us : List Level}, us.all (Level.allParamsDefined lps) = true →
      leanLevels lps us us = .ok us
  | [], _ => rfl
  | u :: us, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold leanLevels
    rw [leanLevel_self h.1, leanLevels_self h.2]
    rfl

/-- `leanPlain` succeeds and returns `g` verbatim whenever `g` is let-free, fvar-free,
level-well-scoped, and agrees with `d` up to `resetMeta`. -/
theorem leanPlain_of_resetMeta_eq {lps : List LevelParam} :
    ∀ {g d : Expr .anon},
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      g.resetMeta = d.resetMeta →
      leanPlain lps g d = .ok g
  | .bvar i, d, _, _, _, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlain]
  | .fvar _ _, _, _, hfv, _, _ => by simp [Expr.hasFvar] at hfv
  | .sort u, d, _, _, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlain, leanLevel_self hlps, Except.map]
  | .const n us, d, _, _, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨rfl, rfl⟩ := hrm
    simp [leanPlain, leanLevels_self hlps, Except.map]
  | .app f a, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨hf, ha⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlain
    rw [leanPlain_of_resetMeta_eq hlf.1 hfv.1 hlps.1 hf,
        leanPlain_of_resetMeta_eq hlf.2 hfv.2 hlps.2 ha]
    rfl
  | .lam t b m, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlain
    rw [leanPlain_of_resetMeta_eq hlf.1 hfv.1 hlps.1.1 ht,
        leanPlain_of_resetMeta_eq hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | .forallE t b m, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlain
    rw [leanPlain_of_resetMeta_eq hlf.1 hfv.1 hlps.1.1 ht,
        leanPlain_of_resetMeta_eq hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | .letE _ _ _ _, _, hlf, _, _, _ => by simp [letFree] at hlf
  | .lit l, d, _, _, _, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlain]
  | .proj s i e, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨rfl, rfl, he⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined] at hlf hfv hlps
    unfold leanPlain
    rw [leanPlain_of_resetMeta_eq hlf hfv hlps he]
    simp [Except.map]

/-- `leanPlainZ` succeeds and returns `g` verbatim for any `z : Bool` when `g.resetMeta = d.resetMeta`. -/
theorem leanPlainZ_of_resetMeta_eq {lps : List LevelParam} (z : Bool) :
    ∀ {g d : Expr .anon},
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      g.resetMeta = d.resetMeta →
      leanPlainZ lps z g d = .ok g
  | .bvar i, d, _, _, _, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlainZ]
  | .fvar _ _, _, _, hfv, _, _ => by simp [Expr.hasFvar] at hfv
  | .sort u, d, _, _, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlainZ, leanLevel_self hlps, Except.map]
  | .const n us, d, _, _, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨rfl, rfl⟩ := hrm
    simp [leanPlainZ, leanLevels_self hlps, Except.map]
  | .app f a, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨hf, ha⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_of_resetMeta_eq z hlf.1 hfv.1 hlps.1 hf,
        leanPlainZ_of_resetMeta_eq z hlf.2 hfv.2 hlps.2 ha]
    rfl
  | .lam t b m, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_of_resetMeta_eq z hlf.1 hfv.1 hlps.1.1 ht,
        leanPlainZ_of_resetMeta_eq z hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | .forallE t b m, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_of_resetMeta_eq z hlf.1 hfv.1 hlps.1.1 ht,
        leanPlainZ_of_resetMeta_eq z hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | .letE _ _ _ _, _, hlf, _, _, _ => by simp [letFree] at hlf
  | .lit l, d, _, _, _, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlainZ]
  | .proj s i e, d, hlf, hfv, hlps, hrm => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨rfl, rfl, he⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_of_resetMeta_eq z hlf hfv hlps he]
    simp [Except.map]

/-- `leanPlainZ` with `z = true` succeeds and returns `g` verbatim when `g.resetMeta = (zetaLets d).resetMeta`. -/
theorem leanPlainZ_true_of_zeta_resetMeta_eq {lps : List LevelParam} :
    ∀ {d g : Expr .anon},
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      g.resetMeta = (zetaLets d).resetMeta →
      leanPlainZ lps true g d = .ok g
  | .letE _ _ _ _, g, hlf, hfv, hlps, hrm => by
    unfold leanPlainZ
    simp only [↓reduceIte]
    exact leanPlain_of_resetMeta_eq hlf hfv hlps hrm
  | .bvar i, g, _, _, _, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlainZ]
  | .fvar _ _, g, _, hfv, _, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    simp [Expr.hasFvar] at hfv
  | .sort u, g, _, _, hlps, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlainZ, leanLevel_self hlps, Except.map]
  | .const n us, g, _, _, hlps, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    obtain ⟨rfl, rfl⟩ := hrm
    simp [leanPlainZ, leanLevels_self hlps, Except.map]
  | .app f' a', g, hlf, hfv, hlps, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    obtain ⟨hf, ha⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_true_of_zeta_resetMeta_eq hlf.1 hfv.1 hlps.1 hf,
        leanPlainZ_true_of_zeta_resetMeta_eq hlf.2 hfv.2 hlps.2 ha]
    rfl
  | .lam t' b' m', g, hlf, hfv, hlps, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_true_of_zeta_resetMeta_eq hlf.1 hfv.1 hlps.1.1 ht,
        leanPlainZ_true_of_zeta_resetMeta_eq hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | .forallE t' b' m', g, hlf, hfv, hlps, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_true_of_zeta_resetMeta_eq hlf.1 hfv.1 hlps.1.1 ht,
        leanPlainZ_true_of_zeta_resetMeta_eq hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | .lit l, g, _, _, _, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    subst hrm
    simp [leanPlainZ]
  | .proj s i e', g, hlf, hfv, hlps, hrm => by
    cases g <;> simp [zetaLets, Expr.resetMeta] at hrm
    obtain ⟨rfl, rfl, he⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined] at hlf hfv hlps
    unfold leanPlainZ
    rw [leanPlainZ_true_of_zeta_resetMeta_eq hlf hfv hlps he]
    simp [Except.map]

/-- In `.anon` mode, `leanDom` returns `.ok (g, 0)` whenever `leanPlainZ lps z g d = .ok g`. -/
theorem leanDom_of_leanPlainZ {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {z : Bool} {g d : Expr .anon}
    (h : leanPlainZ lps z g d = .ok g) :
    leanDom find? lps z g d = .ok (g, 0) := by
  unfold leanDom sourceConsumption leanDomAddr
  simp [h]

private theorem exprSize_pos : ∀ (e : Expr .anon), 0 < exprSize e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp [exprSize]
  | .fvar _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => by
    simp [exprSize]

/-- Structural binder-count predicate ensuring `leanBinders`/`leanAt`/`leanSpine` does not run out
of binders or applications when walking a term `g`. -/
def HasLeanAt : LeanPos → Expr .anon → Prop
  | .lean, _ => True
  | .plain, _ => True
  | .motive, t => 1 ≤ leadingPis t
  | .minor n, t => n ≤ leadingPis t
  | .ih, _ => True

def HasLeanSpine : Nat → Expr .anon → Prop
  | 0, _ => True
  | n + 1, .app f _ => HasLeanSpine n f
  | _ + 1, _ => False

def HasLeanBinders : List LeanPos → LeanEnd → Expr .anon → Prop
  | [], .plain, _ => True
  | [], .spine n, g => HasLeanSpine n g
  | p :: ps, e, .forallE t b _ => HasLeanAt p t ∧ HasLeanBinders ps e b
  | p :: ps, e, .lam t b _ => HasLeanAt p t ∧ HasLeanBinders ps e b
  | _ :: _, _, _ => False

private theorem hasLeanBinders_append_pis :
    ∀ (ps₁ ps₂ : List LeanPos) (e : Expr .anon),
      (∀ p ∈ ps₁, p = .lean ∨ p = .plain ∨ p = .ih) →
      (∀ p ∈ ps₂, p = .lean ∨ p = .plain ∨ p = .ih) →
      ps₁.length + ps₂.length ≤ leadingPis e →
      HasLeanBinders (ps₁ ++ ps₂) .plain e
  | [], [], _, _, _, _ => trivial
  | [], p :: ps₂, .forallE t b _, _, hp₂, h => by
    have hp : HasLeanAt p t := by
      rcases hp₂ p List.mem_cons_self with rfl | rfl | rfl <;> trivial
    exact ⟨hp, hasLeanBinders_append_pis [] ps₂ b (fun _ hx => nomatch hx)
      (fun q hq => hp₂ q (List.mem_cons_of_mem _ hq)) (by simp [leadingPis] at h ⊢; omega)⟩
  | p :: ps₁, ps₂, .forallE t b _, hp₁, hp₂, h => by
    have hp : HasLeanAt p t := by
      rcases hp₁ p List.mem_cons_self with rfl | rfl | rfl <;> trivial
    exact ⟨hp, hasLeanBinders_append_pis ps₁ ps₂ b
      (fun q hq => hp₁ q (List.mem_cons_of_mem _ hq)) hp₂ (by simp [leadingPis] at h ⊢; omega)⟩
  | [], _ :: _, .bvar _, _, _, h | [], _ :: _, .fvar _ _, _, _, h | [], _ :: _, .sort _, _, _, h
  | [], _ :: _, .const _ _, _, _, h | [], _ :: _, .app _ _, _, _, h | [], _ :: _, .lam _ _ _, _, _, h
  | [], _ :: _, .letE _ _ _ _, _, _, h | [], _ :: _, .lit _, _, _, h | [], _ :: _, .proj _ _ _, _, _, h
  | _ :: _, _, .bvar _, _, _, h | _ :: _, _, .fvar _ _, _, _, h | _ :: _, _, .sort _, _, _, h
  | _ :: _, _, .const _ _, _, _, h | _ :: _, _, .app _ _, _, _, h | _ :: _, _, .lam _ _ _, _, _, h
  | _ :: _, _, .letE _ _ _ _, _, _, h | _ :: _, _, .lit _, _, _, h | _ :: _, _, .proj _ _ _, _, _, h => by
    simp [leadingPis] at h

private theorem hasLeanBinders_replicate_lams :
    ∀ (n : Nat) (e : Expr .anon), n ≤ leadingLams e →
      HasLeanBinders (List.replicate n .lean) .plain e
  | 0, _, _ => trivial
  | n + 1, .lam _ b _, h =>
    ⟨trivial, hasLeanBinders_replicate_lams n b (by simp [leadingLams] at h; omega)⟩
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .forallE _ _ _, h | _ + 1, .letE _ _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => by simp [leadingLams] at h

private theorem hasLeanBinders_motivePos (t : Expr .anon) (h : 1 ≤ leadingPis t) :
    HasLeanBinders (motivePos t) .plain t := by
  unfold motivePos
  exact hasLeanBinders_append_pis _ _ t
    (fun p hp => Or.inl (List.eq_of_mem_replicate hp))
    (fun p hp => Or.inr (Or.inl (List.mem_singleton.mp hp)))
    (by simp; omega)

private theorem hasLeanBinders_minorPos (n : Nat) (t : Expr .anon) (h : n ≤ leadingPis t) :
    HasLeanBinders (minorPos n t) .plain t := by
  unfold minorPos
  exact hasLeanBinders_append_pis _ _ t
    (fun p hp => Or.inl (List.eq_of_mem_replicate hp))
    (fun p hp => Or.inr (Or.inr (List.eq_of_mem_replicate hp)))
    (by simp; omega)

private theorem hasLeanBinders_ihPos (t : Expr .anon) :
    HasLeanBinders (ihPos t) .plain t := by
  unfold ihPos
  simpa using hasLeanBinders_append_pis (List.replicate (leadingPis t) .lean) [] t
    (fun p hp => Or.inl (List.eq_of_mem_replicate hp))
    (fun _ hp => nomatch hp)
    (by simp)

/-- Exact zero-depth list produced by `leanBinders`/`leanAt`/`leanSpine` when every consumption
position matches at depth `0`. -/
def zeroDepthsAtFuel : Nat → LeanPos → Expr .anon → List Nat
  | 0, _, _ => []
  | _ + 1, .lean, _ => [0]
  | _ + 1, .plain, _ => []
  | fuel + 1, .motive, t => (zeroDepthsBindersFuel fuel (motivePos t) .plain t).flatten
  | fuel + 1, .minor n, t => (zeroDepthsBindersFuel fuel (minorPos n t) .plain t).flatten
  | fuel + 1, .ih, t => (zeroDepthsBindersFuel fuel (ihPos t) .plain t).flatten
where
  zeroDepthsBindersFuel : Nat → List LeanPos → LeanEnd → Expr .anon → List (List Nat)
    | 0, _, _, _ => []
    | _ + 1, [], .plain, _ => []
    | fuel + 1, [], .spine n, g => zeroDepthsSpineFuel fuel n g
    | fuel + 1, p :: ps, e, .forallE t b _ =>
      zeroDepthsAtFuel fuel p t :: zeroDepthsBindersFuel fuel ps e b
    | fuel + 1, p :: ps, e, .lam t b _ =>
      zeroDepthsAtFuel fuel p t :: zeroDepthsBindersFuel fuel ps e b
    | _ + 1, _ :: _, _, _ => []
  zeroDepthsSpineFuel : Nat → Nat → Expr .anon → List (List Nat)
    | 0, _, _ => []
    | _ + 1, 0, _ => []
    | fuel + 1, n + 1, .app f a =>
      zeroDepthsSpineFuel fuel n f ++
        [(zeroDepthsBindersFuel fuel (List.replicate (leadingLams a) .lean) .plain a).flatten]
    | _ + 1, _ + 1, _ => []

mutual

/-- `leanBinders` succeeds with `.ok (g, cs)` (where `cs` is exact zero depths) whenever
`g` is let-free, fvar-free, level-well-scoped, has `HasLeanBinders ps e g`, sufficient fuel
`2 * exprSize g + 2 ≤ fuel`, and `g.resetMeta = d.resetMeta`. -/
theorem leanBinders_of_resetMeta_eq {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel : Nat) (ps : List LeanPos) (e : LeanEnd) (g d : Expr .anon),
      2 * exprSize g + 2 ≤ fuel →
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      g.resetMeta = d.resetMeta →
      HasLeanBinders ps e g →
      leanBinders find? lps z fuel ps e g d =
        .ok (g, zeroDepthsAtFuel.zeroDepthsBindersFuel fuel ps e g)
  | 0, _, _, g, _, hfuel, _, _, _, _, _ => by
    have := exprSize_pos g; omega
  | fuel + 1, [], .plain, g, d, _, hlf, hfv, hlps, hrm, _ => by
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [leanPlainZ_of_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, [], .spine n, g, d, hfuel, hlf, hfv, hlps, hrm, hsp => by
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    exact leanSpine_of_resetMeta_eq z fuel n g d (by omega) hlf hfv hlps hrm hsp
  | fuel + 1, p :: ps, e, .forallE t b m, d, hfuel, hlf, hfv, hlps, hrm, hhb => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    obtain ⟨hat, hrest⟩ := hhb
    have hst : 2 * exprSize t + 3 ≤ fuel := by
      simp only [exprSize] at hfuel
      have := exprSize_pos b
      omega
    have hsb : 2 * exprSize b + 2 ≤ fuel := by
      simp only [exprSize] at hfuel
      have := exprSize_pos t
      omega
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [leanAt_of_resetMeta_eq z fuel p t _ hst hlf.1 hfv.1 hlps.1.1 ht hat,
        leanBinders_of_resetMeta_eq z fuel ps e b _ hsb hlf.2 hfv.2 hlps.1.2 hb hrest]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | fuel + 1, p :: ps, e, .lam t b m, d, hfuel, hlf, hfv, hlps, hrm, hhb => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨ht, hb⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    obtain ⟨hat, hrest⟩ := hhb
    have hst : 2 * exprSize t + 3 ≤ fuel := by
      simp only [exprSize] at hfuel
      have := exprSize_pos b
      omega
    have hsb : 2 * exprSize b + 2 ≤ fuel := by
      simp only [exprSize] at hfuel
      have := exprSize_pos t
      omega
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [leanAt_of_resetMeta_eq z fuel p t _ hst hlf.1 hfv.1 hlps.1.1 ht hat,
        leanBinders_of_resetMeta_eq z fuel ps e b _ hsb hlf.2 hfv.2 hlps.1.2 hb hrest]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | _ + 1, _ :: _, _, .bvar _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .fvar _ _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .sort _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .const _ _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .app _ _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .letE _ _ _ _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .lit _, _, _, _, _, _, _, hhb
  | _ + 1, _ :: _, _, .proj _ _ _, _, _, _, _, _, _, hhb => nomatch hhb

theorem leanAt_of_resetMeta_eq {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel : Nat) (p : LeanPos) (t t' : Expr .anon),
      2 * exprSize t + 3 ≤ fuel →
      letFree t = true →
      t.hasFvar = false →
      t.allLevelParamsDefined lps = true →
      t.resetMeta = t'.resetMeta →
      HasLeanAt p t →
      leanAt find? lps z fuel p t t' = .ok (t, zeroDepthsAtFuel fuel p t)
  | 0, _, t, _, hfuel, _, _, _, _, _ => by
    have := exprSize_pos t; omega
  | fuel + 1, .lean, t, t', _, hlf, hfv, hlps, hrm, _ => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanDom_of_leanPlainZ (leanPlainZ_of_resetMeta_eq z hlf hfv hlps hrm)]
    rfl
  | fuel + 1, .plain, t, t', _, hlf, hfv, hlps, hrm, _ => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanPlainZ_of_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, .motive, t, t', hfuel, hlf, hfv, hlps, hrm, hat => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanBinders_of_resetMeta_eq z fuel (motivePos t) .plain t t' (by omega) hlf hfv hlps hrm
      (hasLeanBinders_motivePos t hat)]
    rfl
  | fuel + 1, .minor n, t, t', hfuel, hlf, hfv, hlps, hrm, hat => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanBinders_of_resetMeta_eq z fuel (minorPos n t) .plain t t' (by omega) hlf hfv hlps hrm
      (hasLeanBinders_minorPos n t hat)]
    rfl
  | fuel + 1, .ih, t, t', hfuel, hlf, hfv, hlps, hrm, _ => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanBinders_of_resetMeta_eq z fuel (ihPos t) .plain t t' (by omega) hlf hfv hlps hrm
      (hasLeanBinders_ihPos t)]
    rfl

theorem leanSpine_of_resetMeta_eq {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel n : Nat) (g d : Expr .anon),
      2 * exprSize g + 1 ≤ fuel →
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      g.resetMeta = d.resetMeta →
      HasLeanSpine n g →
      leanSpine find? lps z fuel n g d = .ok (g, zeroDepthsAtFuel.zeroDepthsSpineFuel fuel n g)
  | 0, _, g, _, hfuel, _, _, _, _, _ => by
    have := exprSize_pos g; omega
  | fuel + 1, 0, g, d, _, hlf, hfv, hlps, hrm, _ => by
    unfold leanSpine zeroDepthsAtFuel.zeroDepthsSpineFuel
    rw [leanPlainZ_of_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, n + 1, .app f a, d, hfuel, hlf, hfv, hlps, hrm, hsp => by
    cases d <;> simp [Expr.resetMeta] at hrm
    obtain ⟨hf, ha⟩ := hrm
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    have hsf : 2 * exprSize f + 1 ≤ fuel := by
      simp only [exprSize] at hfuel
      have := exprSize_pos a
      omega
    have hsa : 2 * exprSize a + 2 ≤ fuel := by
      simp only [exprSize] at hfuel
      have := exprSize_pos f
      omega
    unfold leanSpine zeroDepthsAtFuel.zeroDepthsSpineFuel
    rw [leanSpine_of_resetMeta_eq z fuel n f _ hsf hlf.1 hfv.1 hlps.1 hf hsp,
        leanBinders_of_resetMeta_eq z fuel (List.replicate (leadingLams a) .lean) .plain a _ hsa
          hlf.2 hfv.2 hlps.2 ha (hasLeanBinders_replicate_lams _ a (Nat.le_refl _))]
    rfl
  | _ + 1, _ + 1, .bvar _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .fvar _ _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .sort _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .const _ _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .lam _ _ _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .forallE _ _ _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .letE _ _ _ _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .lit _, _, _, _, _, _, _, hsp
  | _ + 1, _ + 1, .proj _ _ _, _, _, _, _, _, _, hsp => nomatch hsp

end

/-- Full `leanRecEq` discharge: when the stored recursor type `dTy` and rules `dRhss` agree up to
`resetMeta` with the generated `gTy` and `gRhss`, and the shape/depths match, `leanRecEq`
succeeds and returns `.ok (gTy, gRhss)` verbatim! -/
theorem leanRecEq_of_resetMeta_eq {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {sh : LeanRecShape} {gTy dTy : Expr .anon}
    {gRhss dRhss : List (Expr .anon)}
    (hlen1 : sh.rules.length = gRhss.length)
    (hlen2 : sh.rules.length = dRhss.length)
    (hty_lf : letFree gTy = true)
    (hty_fv : gTy.hasFvar = false)
    (hty_lps : gTy.allLevelParamsDefined lps = true)
    (hty_rm : gTy.resetMeta = dTy.resetMeta)
    (hty_hb : HasLeanBinders (sh.typePos gTy) .plain gTy)
    (hrules : ∀ (k : Nat) (r : Nat × Nat) (g d : Expr .anon),
      sh.rules[k]? = some r → gRhss[k]? = some g → dRhss[k]? = some d →
      ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
        letFree g = true ∧
        g.hasFvar = false ∧
        g.allLevelParamsDefined lps = true ∧
        g.resetMeta = d.resetMeta ∧
        HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g ∧
        let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gTy) (sh.typePos gTy) .plain gTy
        let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g
        let rP := sh.nP + sh.slots.length
        cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    leanRecEq find? lps sh gTy gRhss dTy dRhss = .ok (gTy, gRhss) := by
  have hty := leanBinders_of_resetMeta_eq (find? := find?) (lps := lps) sh.lets
    (leanFuel gTy) (sh.typePos gTy) .plain gTy dTy (Nat.le_refl _) hty_lf hty_fv hty_lps hty_rm hty_hb
  set ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gTy) (sh.typePos gTy) .plain gTy
  have hgo : ∀ (rs : List (Nat × Nat)) (gs ds : List (Expr .anon)),
      rs.length = gs.length → rs.length = ds.length →
      (∀ (k : Nat) (r : Nat × Nat) (g d : Expr .anon),
        rs[k]? = some r → gs[k]? = some g → ds[k]? = some d →
        ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
          letFree g = true ∧
          g.hasFvar = false ∧
          g.allLevelParamsDefined lps = true ∧
          g.resetMeta = d.resetMeta ∧
          HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g ∧
          let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g)
            (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g
          let rP := sh.nP + sh.slots.length
          cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) →
      leanRules find? lps sh ct rs gs ds = .ok gs := by
    intro rs
    induction rs with
    | nil =>
      intro gs ds h1 h2 _
      cases gs <;> cases ds <;> simp at h1 h2 ⊢
      rfl
    | cons r rest ih =>
      intro gs ds h1 h2 hall
      cases gs with
      | nil => simp at h1
      | cons g gs =>
        cases ds with
        | nil => simp at h2
        | cons d ds =>
          obtain ⟨nIh, hsl, hlf, hfv, hlps, hrm, hhb, htake, hdrop⟩ := hall 0 r g d rfl rfl rfl
          have hr1 : leanRule find? lps sh ct r g d = .ok g := by
            rcases r with ⟨s, nF⟩
            unfold leanRule
            dsimp only
            rw [hsl]
            dsimp only
            have hgb := leanBinders_of_resetMeta_eq (find? := find?) (lps := lps) sh.lets
              (leanFuel g) (sh.prefixPos ++ List.replicate nF .lean) (.spine nIh) g d
              (Nat.le_refl _) hlf hfv hlps hrm hhb
            rw [hgb]
            simp [htake, hdrop]
          have htail := ih gs ds (by simpa using h1) (by simpa using h2)
            (fun k r' g' d' hr hg hd =>
              hall (k + 1) r' g' d' (by simpa using hr) (by simpa using hg) (by simpa using hd))
          unfold leanRules
          rw [hr1, htail]
          rfl
  unfold leanRecEq
  rw [hty]
  dsimp only
  rw [hgo sh.rules gRhss dRhss hlen1 hlen2 hrules]
  rfl

/-- Applies `zetaLets` when `z = true`, and is the identity when `z = false`. -/
def zetaIf (z : Bool) (e : Expr .anon) : Expr .anon :=
  if z then zetaLets e else e

theorem leanPlainZ_of_zetaIf_resetMeta_eq {lps : List LevelParam} (z : Bool)
    {g d : Expr .anon}
    (hlf : letFree g = true) (hfv : g.hasFvar = false)
    (hlps : g.allLevelParamsDefined lps = true)
    (hrm : g.resetMeta = (zetaIf z d).resetMeta) :
    leanPlainZ lps z g d = .ok g := by
  cases z with
  | false => exact leanPlainZ_of_resetMeta_eq false hlf hfv hlps hrm
  | true => exact leanPlainZ_true_of_zeta_resetMeta_eq hlf hfv hlps hrm

/-- Fuel-indexed binder/spine structural match between a generated term `g` and a stored term `d`
under `zetaIf z`: at binder/spine positions visited by `leanBinders`/`leanAt`/`leanSpine`, both
terms share the same outer binder/application shape, while at leaf positions (`lean`/`plain`/
`spine 0`) they agree up to `resetMeta` after `zetaIf z` (allowing `letE` binders inside domains
and bodies whenever `z = true`). -/
def ZetaAtFuel (z : Bool) : Nat → LeanPos → Expr .anon → Expr .anon → Prop
  | 0, _, _, _ => False
  | _ + 1, .lean, t, t' => t.resetMeta = (zetaIf z t').resetMeta
  | _ + 1, .plain, t, t' => t.resetMeta = (zetaIf z t').resetMeta
  | fuel + 1, .motive, t, t' => ZetaBindersFuel z fuel (motivePos t) .plain t t'
  | fuel + 1, .minor n, t, t' => ZetaBindersFuel z fuel (minorPos n t) .plain t t'
  | fuel + 1, .ih, t, t' => ZetaBindersFuel z fuel (ihPos t) .plain t t'
where
  ZetaBindersFuel (z : Bool) : Nat → List LeanPos → LeanEnd → Expr .anon → Expr .anon → Prop
    | 0, _, _, _, _ => False
    | _ + 1, [], .plain, g, d => g.resetMeta = (zetaIf z d).resetMeta
    | fuel + 1, [], .spine n, g, d => ZetaSpineFuel z fuel n g d
    | fuel + 1, p :: ps, e, .forallE t b _, .forallE t' b' _ =>
        ZetaAtFuel z fuel p t t' ∧ ZetaBindersFuel z fuel ps e b b'
    | fuel + 1, p :: ps, e, .lam t b _, .lam t' b' _ =>
        ZetaAtFuel z fuel p t t' ∧ ZetaBindersFuel z fuel ps e b b'
    | _ + 1, _ :: _, _, _, _ => False
  ZetaSpineFuel (z : Bool) : Nat → Nat → Expr .anon → Expr .anon → Prop
    | 0, _, _, _ => False
    | _ + 1, 0, g, d => g.resetMeta = (zetaIf z d).resetMeta
    | fuel + 1, n + 1, .app f a, .app f' a' =>
        ZetaSpineFuel z fuel n f f' ∧
        ZetaBindersFuel z fuel (List.replicate (leadingLams a) .lean) .plain a a'
    | _ + 1, _ + 1, _, _ => False

mutual

theorem leanBinders_of_zetaBindersFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel : Nat) (ps : List LeanPos) (e : LeanEnd) (g d : Expr .anon),
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      ZetaAtFuel.ZetaBindersFuel z fuel ps e g d →
      leanBinders find? lps z fuel ps e g d =
        .ok (g, zeroDepthsAtFuel.zeroDepthsBindersFuel fuel ps e g)
  | 0, _, _, _, _, _, _, _, h => False.elim h
  | _ + 1, [], .plain, g, d, hlf, hfv, hlps, hrm => by
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, [], .spine n, g, d, hlf, hfv, hlps, hsp => by
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    exact leanSpine_of_zetaSpineFuel z fuel n g d hlf hfv hlps hsp
  | fuel + 1, p :: ps, e, .forallE t b m, .forallE t' b' m', hlf, hfv, hlps, ⟨ht, hb⟩ => by
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [leanAt_of_zetaAtFuel z fuel p t t' hlf.1 hfv.1 hlps.1.1 ht,
        leanBinders_of_zetaBindersFuel z fuel ps e b b' hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | fuel + 1, p :: ps, e, .lam t b m, .lam t' b' m', hlf, hfv, hlps, ⟨ht, hb⟩ => by
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanBinders zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [leanAt_of_zetaAtFuel z fuel p t t' hlf.1 hfv.1 hlps.1.1 ht,
        leanBinders_of_zetaBindersFuel z fuel ps e b b' hlf.2 hfv.2 hlps.1.2 hb]
    simp [leanBoth, Except.map, binderMeta_with_pw_eq]
  | _ + 1, _ :: _, _, .forallE _ _ _, .bvar _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .fvar _ _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .sort _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .const _ _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .app _ _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .lam _ _ _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .letE _ _ _ _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .lit _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .proj _ _ _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .bvar _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .fvar _ _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .sort _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .const _ _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .app _ _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .forallE _ _ _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .letE _ _ _ _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .lit _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .proj _ _ _, _, _, _, h
  | _ + 1, _ :: _, _, .bvar _, _, _, _, _, h
  | _ + 1, _ :: _, _, .fvar _ _, _, _, _, _, h
  | _ + 1, _ :: _, _, .sort _, _, _, _, _, h
  | _ + 1, _ :: _, _, .const _ _, _, _, _, _, h
  | _ + 1, _ :: _, _, .app _ _, _, _, _, _, h
  | _ + 1, _ :: _, _, .letE _ _ _ _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lit _, _, _, _, _, h
  | _ + 1, _ :: _, _, .proj _ _ _, _, _, _, _, h => False.elim h

theorem leanAt_of_zetaAtFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel : Nat) (p : LeanPos) (t t' : Expr .anon),
      letFree t = true →
      t.hasFvar = false →
      t.allLevelParamsDefined lps = true →
      ZetaAtFuel z fuel p t t' →
      leanAt find? lps z fuel p t t' = .ok (t, zeroDepthsAtFuel fuel p t)
  | 0, _, _, _, _, _, _, h => False.elim h
  | _ + 1, .lean, t, t', hlf, hfv, hlps, hrm => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanDom_of_leanPlainZ (leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm)]
    rfl
  | _ + 1, .plain, t, t', hlf, hfv, hlps, hrm => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, .motive, t, t', hlf, hfv, hlps, hm => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanBinders_of_zetaBindersFuel z fuel (motivePos t) .plain t t' hlf hfv hlps hm]
    rfl
  | fuel + 1, .minor n, t, t', hlf, hfv, hlps, hm => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanBinders_of_zetaBindersFuel z fuel (minorPos n t) .plain t t' hlf hfv hlps hm]
    rfl
  | fuel + 1, .ih, t, t', hlf, hfv, hlps, hm => by
    unfold leanAt zeroDepthsAtFuel
    rw [leanBinders_of_zetaBindersFuel z fuel (ihPos t) .plain t t' hlf hfv hlps hm]
    rfl

theorem leanSpine_of_zetaSpineFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel n : Nat) (g d : Expr .anon),
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      ZetaAtFuel.ZetaSpineFuel z fuel n g d →
      leanSpine find? lps z fuel n g d = .ok (g, zeroDepthsAtFuel.zeroDepthsSpineFuel fuel n g)
  | 0, _, _, _, _, _, _, h => False.elim h
  | _ + 1, 0, g, d, hlf, hfv, hlps, hrm => by
    unfold leanSpine zeroDepthsAtFuel.zeroDepthsSpineFuel
    rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, n + 1, .app f a, .app f' a', hlf, hfv, hlps, ⟨hf, ha⟩ => by
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanSpine zeroDepthsAtFuel.zeroDepthsSpineFuel
    rw [leanSpine_of_zetaSpineFuel z fuel n f f' hlf.1 hfv.1 hlps.1 hf,
        leanBinders_of_zetaBindersFuel z fuel (List.replicate (leadingLams a) .lean) .plain a a'
          hlf.2 hfv.2 hlps.2 ha]
    rfl
  | _ + 1, _ + 1, .app _ _, .bvar _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .fvar _ _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .sort _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .const _ _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .lam _ _ _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .forallE _ _ _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .letE _ _ _ _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .lit _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .proj _ _ _, _, _, _, h
  | _ + 1, _ + 1, .bvar _, _, _, _, _, h
  | _ + 1, _ + 1, .fvar _ _, _, _, _, _, h
  | _ + 1, _ + 1, .sort _, _, _, _, _, h
  | _ + 1, _ + 1, .const _ _, _, _, _, _, h
  | _ + 1, _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, _ + 1, .forallE _ _ _, _, _, _, _, h
  | _ + 1, _ + 1, .letE _ _ _ _, _, _, _, _, h
  | _ + 1, _ + 1, .lit _, _, _, _, _, h
  | _ + 1, _ + 1, .proj _ _ _, _, _, _, _, h => False.elim h

end

/-- Full `leanRecEq` discharge supporting both `sh.lets = false` and `sh.lets = true` (ζ-erasing
stored `letE` binders at leaf positions via `ZetaAtFuel.ZetaBindersFuel`). -/
theorem leanRecEq_of_zetaBindersFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {sh : LeanRecShape} {gTy dTy : Expr .anon}
    {gRhss dRhss : List (Expr .anon)}
    (hlen1 : sh.rules.length = gRhss.length)
    (hlen2 : sh.rules.length = dRhss.length)
    (hty_lf : letFree gTy = true)
    (hty_fv : gTy.hasFvar = false)
    (hty_lps : gTy.allLevelParamsDefined lps = true)
    (hty_zm : ZetaAtFuel.ZetaBindersFuel sh.lets (leanFuel gTy) (sh.typePos gTy) .plain gTy dTy)
    (hrules : ∀ (k : Nat) (r : Nat × Nat) (g d : Expr .anon),
      sh.rules[k]? = some r → gRhss[k]? = some g → dRhss[k]? = some d →
      ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
        letFree g = true ∧
        g.hasFvar = false ∧
        g.allLevelParamsDefined lps = true ∧
        ZetaAtFuel.ZetaBindersFuel sh.lets (leanFuel g)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g d ∧
        let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gTy) (sh.typePos gTy) .plain gTy
        let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g
        let rP := sh.nP + sh.slots.length
        cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    leanRecEq find? lps sh gTy gRhss dTy dRhss = .ok (gTy, gRhss) := by
  have hty := leanBinders_of_zetaBindersFuel (find? := find?) (lps := lps) sh.lets
    (leanFuel gTy) (sh.typePos gTy) .plain gTy dTy hty_lf hty_fv hty_lps hty_zm
  set ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gTy) (sh.typePos gTy) .plain gTy
  have hgo : ∀ (rs : List (Nat × Nat)) (gs ds : List (Expr .anon)),
      rs.length = gs.length → rs.length = ds.length →
      (∀ (k : Nat) (r : Nat × Nat) (g d : Expr .anon),
        rs[k]? = some r → gs[k]? = some g → ds[k]? = some d →
        ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
          letFree g = true ∧
          g.hasFvar = false ∧
          g.allLevelParamsDefined lps = true ∧
          ZetaAtFuel.ZetaBindersFuel sh.lets (leanFuel g)
            (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g d ∧
          let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g)
            (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g
          let rP := sh.nP + sh.slots.length
          cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) →
      leanRules find? lps sh ct rs gs ds = .ok gs := by
    intro rs
    induction rs with
    | nil =>
      intro gs ds h1 h2 _
      cases gs <;> cases ds <;> simp at h1 h2 ⊢
      rfl
    | cons r rest ih =>
      intro gs ds h1 h2 hall
      cases gs with
      | nil => simp at h1
      | cons g gs =>
        cases ds with
        | nil => simp at h2
        | cons d ds =>
          obtain ⟨nIh, hsl, hlf, hfv, hlps, hzm, htake, hdrop⟩ := hall 0 r g d rfl rfl rfl
          have hr1 : leanRule find? lps sh ct r g d = .ok g := by
            rcases r with ⟨s, nF⟩
            unfold leanRule
            dsimp only
            rw [hsl]
            dsimp only
            have hgb := leanBinders_of_zetaBindersFuel (find? := find?) (lps := lps) sh.lets
              (leanFuel g) (sh.prefixPos ++ List.replicate nF .lean) (.spine nIh) g d
              hlf hfv hlps hzm
            rw [hgb]
            simp [htake, hdrop]
          have htail := ih gs ds (by simpa using h1) (by simpa using h2)
            (fun k r' g' d' hr hg hd =>
              hall (k + 1) r' g' d' (by simpa using hr) (by simpa using hg) (by simpa using hd))
          unfold leanRules
          rw [hr1, htail]
          rfl
  unfold leanRecEq
  rw [hty]
  dsimp only
  rw [hgo sh.rules gRhss dRhss hlen1 hlen2 hrules]
  rfl

/-! ### `auxMajorRead` invariance -/

/-- When `leanRecEq` returns `(gTy, gRhss)` (as in `leanRecEq_of_resetMeta_eq`), `auxMajorRead`
invariance is literally reflexive (`rfl`). -/
theorem auxMajorRead_of_eq {p : BlockShape .anon} {i nPc : Nat} {lps : List LevelParam}
    {ty₁ ty₂ : Expr .anon} (h : ty₁ = ty₂) :
    auxMajorRead p i nPc lps ty₁ = auxMajorRead p i nPc lps ty₂ :=
  congrArg (auxMajorRead p i nPc lps) h

/-! ### `checkStoredLets` discharge -/

/-- `storedLetDom` is unconditionally `true` whenever both declared and stored domains are let-free. -/
theorem storedLetDom_of_letFree {find? : Key .anon → Option (ConstantInfo .anon)}
    {amount c : Nat} {D d : Expr .anon}
    (hD : gateHasLet D = false) (hd : gateHasLet d = false) :
    storedLetDom find? amount c D d = true := by
  simp [storedLetDom, hD, hd]

/-- Clean decomposition of `checkStoredLets find? p rd ctors ty rhss = true` into
prefix-domain checks and per-rule checks. -/
theorem checkStoredLets_of_domains {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {ctors : List (ConstantVal .anon × Nat)} {ty : Expr .anon} {rhss : List (Expr .anon)}
    (hty : ∃ ds rest,
      teleDoms (p.nP + rd.slots.length) ty = some (ds, rest) ∧
      storedLetPrefix find? p rd ds = true ∧
      gateHasLet rest = false)
    (hrules : ∀ (j : Nat) (c : ConstantVal .anon × Nat) (rhs : Expr .anon),
      ctors[j]? = some c → rhss[j]? = some rhs →
      ∃ ds body Ds,
        teleDoms (p.nP + rd.slots.length + c.2) rhs = some (ds, body) ∧
        declaredFields p c.1.name = some Ds ∧
        Ds.length = c.2 ∧
        storedLetPrefix find? p rd (ds.take (p.nP + rd.slots.length)) = true ∧
        (∀ f < c.2, storedLetDom find? rd.slots.length f (Ds.getD f (.sort .zero))
          (ds.getD (p.nP + rd.slots.length + f) (.sort .zero)) = true) ∧
        gateHasLet body = false) :
    checkStoredLets find? p rd ctors ty rhss = true := by
  obtain ⟨ds, rest, htele, hpre, hrest⟩ := hty
  unfold checkStoredLets
  simp only [htele, hpre, hrest, Bool.not_false, Bool.and_self, Bool.true_and]
  have hzipAll : ∀ {α β : Type} (f : α × β → Bool) (xs : List α) (ys : List β),
      (∀ (j : Nat) (x : α) (y : β), xs[j]? = some x → ys[j]? = some y → f (x, y) = true) →
      (xs.zip ys).all f = true := by
    intro α β f xs
    induction xs with
    | nil => intro ys _; rfl
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons y ys =>
        rw [List.zip_cons_cons, List.all_cons, h 0 x y rfl rfl, Bool.true_and]
        exact ih ys (fun j x' y' hx hy => h (j + 1) x' y' (by simpa using hx) (by simpa using hy))
  refine hzipAll _ ctors rhss fun j c rhs hc hr => ?_
  obtain ⟨dsR, bodyR, Ds, hteleR, hdeclR, hlenR, hpreR, hdomsR, hbodyR⟩ := hrules j c rhs hc hr
  simp only [hteleR, hdeclR, hlenR, beq_self_eq_true, hpreR, hbodyR, Bool.not_false,
    Bool.true_and, Bool.and_true]
  rw [List.all_eq_true]
  intro f hf
  exact hdomsR f (List.mem_range.mp hf)

/-- Discharges `BridgeRecs.checkStoredRecs_of_scopedRecSlots` when `blockHasLet p = false`
and each stored recursor matches the generated one up to `resetMeta`, using `leanRecEq_of_resetMeta_eq`
and `auxMajorRead_of_eq` (with `out' = out`). -/
theorem checkStoredRecs_of_scopedRecSlots_letFree {c : ScopedCtx}
    {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptrBlk : SV}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {data : List Member} {es : List Eliminator}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hread : Declared.ReadsBlock calls t envIx a b ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hnoLet : blockHasLet p = false)
    (h1 : es.length = out.length)
    (hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → g.2.1.member.isSome = true →
      ∀ ct ∈ g.2.1.ctors, ∀ TKey cv caps, c.env.find? TKey = some (.indInfo cv caps) → caps.ruleK = false)
    (hslots : ∀ (j : Nat) (e : Eliminator)
      (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g →
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.2.length ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
      ∃ sh,
        storedRecShape p rd j g.2.1 = some sh ∧
        sh.rules.length = g.2.2.length ∧
        letFree g.1.type = true ∧
        g.1.type.hasFvar = false ∧
        g.1.type.allLevelParamsDefined g.1.levelParams = true ∧
        g.1.type.resetMeta = e.type.resetMeta ∧
        HasLeanBinders (sh.typePos g.1.type) .plain g.1.type ∧
        ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
          sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
          ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
            letFree gr = true ∧
            gr.hasFvar = false ∧
            gr.allLevelParamsDefined g.1.levelParams = true ∧
            gr.resetMeta = dr.resetMeta ∧
            HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
            let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
              (sh.typePos g.1.type) .plain g.1.type
            let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
              (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
            let rP := sh.nP + sh.slots.length
            cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    checkStoredRecs (m := CheckM .anon) c.env.find? p rd (Declared.block data es) out = .ok out := by
  refine checkStoredRecs_of_scopedRecSlots hread helim h1 rfl hnoK ?_
  intro j e g g' he hg hg'
  have hgg' : g' = g := Option.some.inj (hg'.symm.trans hg)
  rw [hgg']
  obtain ⟨hname, hlps, hlenG, hlenC, hzip, sh, hsh, hshLen, hlf, hfv, htyLps, htyRm, htyHb, hrules⟩ :=
    hslots j e g he hg
  refine ⟨hname, hlps, hlenG, hlenC, hzip, sh, g.1.type, g.2.2, ?_, hsh, ?_, fun _ => rfl, ?_⟩
  · cases g; rfl
  · exact leanRecEq_of_resetMeta_eq (sh := { sh with lets := blockHasLet p })
      hshLen (by simp [hshLen, hlenG]) hlf hfv htyLps htyRm htyHb hrules
  · intro hlet; rw [hnoLet] at hlet; cases hlet

/-! ## Section 4: `tgtStoredRules_fire_ne_inert_of_scopedMajor` discharges from `ReadsBlock` & `RecordPins` -/

/-- From `Declared.ReadsBlock` and `RecordPins`, discharges `rulePrefixAt` and `majorIdxAt`
arithmetic identities (`rP = np + nmot + nmin`, `mI = rP + ni`) for every recursor slot `j`
when `p.recs` carries the `Eliminator.split` records. -/
theorem recIndices_of_readsBlock {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    {p : BlockShape .anon}
    (hread : Declared.ReadsBlock calls t env a b ptr data es)
    (hrecs : ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
      ∃ rcS, p.recs[j]? = some rcS ∧
        rcS.rP = e.raw.params + e.raw.motives + e.raw.minors ∧
        rcS.mI = rcS.rP + e.raw.indices) :
    ∃ (first : Ixon.Inductive) (nClasses nMinors : Nat),
      nClasses = es.length ∧
      ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
        p.rulePrefixAt j = first.params.toNat + nClasses + nMinors ∧
        p.majorIdxAt j = first.params.toNat + nClasses + nMinors + e.raw.indices := by
  obtain ⟨_, _, first, _, _, rs, _, _, _, _, _, _, _, _, _, _, _, _, honly, _, _, _, _,
    hpins, _, _, hslots, _⟩ := hread
  have hlenEs : es.length = rs.size := by
    have h1 := congrArg List.length hslots.1
    rw [List.length_map] at h1
    have hrecLen : ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
        (recordRows xs).length = xs.length := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hxs
        obtain ⟨r, rfl⟩ := hxs x List.mem_cons_self
        exact congrArg Nat.succ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
    have h2 := hrecLen rs.toList honly
    rw [Array.length_toList] at h2
    exact h1.trans h2
  refine ⟨first, rs.size, (rs.toList.map ruleCount).sum, hlenEs.symm, ?_⟩
  intro j e he
  obtain ⟨rcS, hrcS, hrP, hmI⟩ := hrecs j e he
  have hjLt : j < rs.size := by
    have := (List.getElem?_eq_some_iff.mp he).1
    omega
  obtain ⟨r, hr⟩ := honly rs.toList[j] (List.getElem_mem (by simpa using hjLt))
  have hatJ : rs.toList[j]? = some (.recr r) := by
    rw [List.getElem?_eq_getElem (by simpa using hjLt), hr]
  obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hatJ
  have heq : e = e' := Option.some.inj (he.symm.trans he')
  subst heq
  have hpin := hpins.1 j r (by rwa [← Array.getElem?_toList])
  have hraw : e.raw = Ix.Kernel.Reader.recRecordOf r := hrecIn.2.1
  have hrP_val : e.raw.params = first.params.toNat ∧ e.raw.motives = rs.size ∧
      e.raw.minors = (rs.toList.map ruleCount).sum := by
    rw [hraw]
    exact ⟨hpin.2.2.2.1, hpin.2.2.1, hpin.2.2.2.2.2.1⟩
  have hgetD : p.recs.getD j default = rcS := by
    simp [List.getD, hrcS]
  unfold BlockShape.rulePrefixAt BlockShape.majorIdxAt
  rw [hgetD, hmI, hrP, hrP_val.1, hrP_val.2.1, hrP_val.2.2]
  exact ⟨rfl, rfl⟩

/-! ## Section 5: `checkBlockTables_of_scopedProj` discharges (`NonAuxKey` preservation, `Nodup`, `Resolved`) -/

/-- `consBlockCtors` preserves `NonAuxKey` on all environment constants whenever every constructor
in `ctorsAs` has a non-auxiliary name. -/
theorem env_nonAux_consBlockCtors {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {env : Env .anon},
      (∀ ci ∈ env.consts, Decl.NonAuxKey ci.name) →
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, Decl.NonAuxKey c.1.name) →
      ∀ ci ∈ (consBlockCtors nP ctorsAs env).consts, Decl.NonAuxKey ci.name
  | [], env, henv, _ => henv
  | cs :: css, env, henv, hcs => by
    have hinner : ∀ (xs : List (ConstantVal .anon × Nat)) (e : Env .anon),
        (∀ ci ∈ e.consts, Decl.NonAuxKey ci.name) →
        (∀ c ∈ xs, Decl.NonAuxKey c.1.name) →
        ∀ ci ∈ (consSumCtors nP xs e).consts, Decl.NonAuxKey ci.name := by
      intro xs
      induction xs with
      | nil => intro e he _; exact he
      | cons c rest ih =>
        intro e he hxs
        unfold consSumCtors
        exact ih ⟨.ctorInfo c.1 nP c.2 :: e.consts⟩
          (fun ci hci => by
            rcases List.mem_cons.mp hci with rfl | hmem
            · exact hxs c List.mem_cons_self
            · exact he ci hmem)
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    unfold consBlockCtors
    exact env_nonAux_consBlockCtors
      (hinner cs env henv (hcs cs List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

/-- `consBlockRecsT` preserves `NonAuxKey` on all environment constants whenever every recursor
in `out` has a non-auxiliary name. -/
theorem env_nonAux_consBlockRecsT {find? : Key .anon → Option (ConstantInfo .anon)}
    {resolves : Expr .anon → Bool} {p : BlockShape .anon} :
    ∀ {i : Nat} {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
      {env : Env .anon},
      (∀ ci ∈ env.consts, Decl.NonAuxKey ci.name) →
      (∀ entry ∈ out, Decl.NonAuxKey entry.1.name) →
      ∀ ci ∈ (consBlockRecsT find? resolves p i out env).consts, Decl.NonAuxKey ci.name
  | _, [], env, henv, _ => henv
  | i, (cv, M, rhss) :: rest, env, henv, hout => by
    unfold consBlockRecsT
    refine env_nonAux_consBlockRecsT (fun ci hci => ?_)
      (fun x hx => hout x (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.mp hci with rfl | hmem
    · exact hout (cv, M, rhss) List.mem_cons_self
    · exact henv ci hmem

/-- `Core.keyOf c.t (ixAddr a) ≠ Core.unresolvedKey` holds unconditionally (discharging
`hres` of `BridgeRecs.checkBlockTables_of_scopedProj`). -/
theorem keyOf_ne_unresolvedKey (t : RoleTable) (a : ByteAddr) :
    Core.keyOf t (ixAddr a) ≠ Core.unresolvedKey :=
  (inferInstance : Core.Resolved (Core.keyOf t (ixAddr a))).1

/-- `Decl.AuxRootSynced env` + member freshness + non-auxiliary block additions guarantee that
every derived key `.aux T d` (in particular `projFnName T j` and `projTableName T`) is fresh in
`env_recs`. -/
theorem auxKey_fresh_of_auxRootSynced {env : Env .anon}
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hsync : Decl.AuxRootSynced env)
    (hnonAuxInd : ∀ cv ∈ cvTas, Decl.NonAuxKey cv.name)
    (hnonAuxCtor : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, Decl.NonAuxKey x.1.name)
    (hnonAuxRec : ∀ o ∈ out, Decl.NonAuxKey o.1.name)
    {T : Key .anon} (hTnonAux : Decl.NonAuxKey T) (hTfresh : env.find? T = none)
    (d : Derived) :
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    let env_ctors := consBlockCtors p₁.nP ctorsAs env₁
    let env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p₁ 0 out env_ctors
    env_recs.find? (auxKey T d) = none := by
  intro env₁ env_ctors env_recs
  have hbase : Decl.isBaseKey T = true := by
    cases T with
    | id _ => rfl
    | role _ => rfl
    | aux b s => exact absurd rfl (hTnonAux b s)
  have hfresh0 : env.find? (auxKey T d) = none := hsync.fresh_auxKey hbase hTfresh d
  have hne : ∀ k, Decl.NonAuxKey k → k ≠ auxKey T d := fun k hk h => hk T d h
  have hnotIn : ∀ (added : List (ConstantInfo .anon)) (e : Env .anon),
      (∀ ci ∈ added, Decl.NonAuxKey ci.name) → e.find? (auxKey T d) = none →
      (⟨added ++ e.consts⟩ : Env .anon).find? (auxKey T d) = none := by
    intro added e hna hf
    unfold Env.find? at hf ⊢
    rw [List.find?_append]
    have h1 : added.find? (·.name == auxKey T d) = none := by
      rw [List.find?_eq_none]
      intro ci hci
      simp only [beq_iff_eq]
      exact hne ci.name (hna ci hci)
    rw [h1]; exact hf
  have hfresh1 : env₁.find? (auxKey T d) = none := by
    have hadd : ∀ (l : List (ConstantVal .anon)) (b : Nat) (e : Env .anon),
        (∀ cv ∈ l, Decl.NonAuxKey cv.name) → e.find? (auxKey T d) = none →
        (consBlockInds p₁ isRec l b e).find? (auxKey T d) = none := by
      intro l
      induction l with
      | nil => intro _ _ _ hf; exact hf
      | cons cv rest ih =>
        intro b e hna hf
        apply ih (b + 1) _ (fun x hx => hna x (List.mem_cons_of_mem _ hx))
        exact hnotIn [_] e (fun ci hci => by
          simp only [List.mem_singleton] at hci; subst hci; exact hna cv List.mem_cons_self) hf
    exact hadd cvTas 0 env hnonAuxInd hfresh0
  have hfresh2 : env_ctors.find? (auxKey T d) = none := by
    have hsum : ∀ (cs : List (ConstantVal .anon × Nat)) (e : Env .anon),
        (∀ x ∈ cs, Decl.NonAuxKey x.1.name) → e.find? (auxKey T d) = none →
        (consSumCtors p₁.nP cs e).find? (auxKey T d) = none := by
      intro cs
      induction cs with
      | nil => intro _ _ hf; exact hf
      | cons x rest ih =>
        intro e hna hf
        apply ih _ (fun y hy => hna y (List.mem_cons_of_mem _ hy))
        exact hnotIn [_] e (fun ci hci => by
          simp only [List.mem_singleton] at hci; subst hci; exact hna x List.mem_cons_self) hf
    have hblk : ∀ (css : List (List (ConstantVal .anon × Nat))) (e : Env .anon),
        (∀ cs ∈ css, ∀ x ∈ cs, Decl.NonAuxKey x.1.name) → e.find? (auxKey T d) = none →
        (consBlockCtors p₁.nP css e).find? (auxKey T d) = none := by
      intro css
      induction css with
      | nil => intro _ _ hf; exact hf
      | cons cs rest ih =>
        intro e hna hf
        exact ih _ (fun c hc => hna c (List.mem_cons_of_mem _ hc))
          (hsum cs e (hna cs List.mem_cons_self) hf)
    exact hblk ctorsAs env₁ hnonAuxCtor hfresh1
  have hrecs : ∀ (xs : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (b : Nat) (e : Env .anon),
      (∀ o ∈ xs, Decl.NonAuxKey o.1.name) → e.find? (auxKey T d) = none →
      (consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p₁ b xs e).find? (auxKey T d) = none := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hf; exact hf
    | cons o rest ih =>
      intro b e hna hf
      apply ih (b + 1) _ (fun y hy => hna y (List.mem_cons_of_mem _ hy))
      exact hnotIn [_] e (fun ci hci => by
        simp only [List.mem_singleton] at hci; subst hci; exact hna o List.mem_cons_self) hf
  exact hrecs out 0 env_ctors hnonAuxRec hfresh2

/-- Discharges `BridgeRecs.checkBlockTables_of_scopedProj`'s `hnd`, `hfreshAux`, and
`c.κ (ixAddr a) ≠ Core.unresolvedKey` when `c.κ = Core.keyOf c.t` and `entries` is aligned with
`Declared.ReadsBlock`. -/
theorem checkBlockTables_of_scopedProj_discharged {c : ScopedCtx} {calls : List (Call F)}
    {p : BlockShape .anon} {data : List Member}
    {entries : List (MemberShape .anon × List (ConstantVal .anon × Nat) ×
      List (List Level) × Level)}
    (hκ : c.κ = Core.keyOf c.t)
    (hmemEq : entries.map (·.1.cvT.name) = data.map Member.key)
    (hmemNd : (data.map Member.key).Nodup)
    (hfreshAux : ∀ m ∈ data,
      (∀ j, c.env.find? (projFnName m.key j) = none) ∧
      c.env.find? (projTableName m.key) = none)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hstruct : ∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat)
      (sorts : List Level) (s : Level),
      (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
      (∃ nl, Declared.Returns (p.nP + cA.2) cA.1.type ms.cvT.name nl) ∧
      cA.1.type.hasFvar = false ∧
      cA.1.type.allLevelParamsDefined p.lps = true ∧
      cA.1.type.constsResolve c.env = true ∧
      cA.1.type.looseBVarsBounded 0 = true ∧
      (c.env.find? ms.cvT.name).isSome = true ∧
      (∀ j < cA.2,
        ∃ (Γ : Nat → KExpr) (d : Nat) (rc block idx addr after ctx : SV)
          (h h' : Heap F) (T : KExpr) (a : ByteAddr),
          0 < d ∧
          j < 18446744069414584321 ∧
          Core.RCRep c.t c.lim h rc ∧
          Core.TypesRep c.κ Γ h d ctx ∧
          Core.GhostScoped Γ d ∧
          Core.Tm c.κ d Γ h 0 T after ∧
          AddressRef h a addr ∧
          Core.ProjPermitted c.κ (ixAddr a) ∧
          ScopedProjectionFieldCheck calls rc block idx addr after ctx j h h')) :
    (∃ env₂, checkBlockTables (m := CheckM .anon) p entries c.env = .ok env₂) ∧
    (∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat)
      (sorts : List Level) (s : Level),
      (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
      ∀ j < cA.2,
        ∃ (d : Nat) (Γ : Nat → KExpr) (a : ByteAddr) (T FT stype : KExpr) (u : KLevel),
          Core.Specs.Infer.fieldTypeAt (c.κ (ixAddr a)) (.fvar (d - 1) (Γ (d - 1))) j 0 T = some FT ∧
          rulesJ.infer c.env d FT stype ∧
          rulesJ.sort c.env d stype u) := by
  have hfreshEntries : ∀ e ∈ entries,
      (∀ j, c.env.find? (projFnName e.1.cvT.name j) = none) ∧
      c.env.find? (projTableName e.1.cvT.name) = none := by
    intro e he
    have hmem : e.1.cvT.name ∈ data.map Member.key := by
      rw [← hmemEq]; exact List.mem_map_of_mem he
    obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmem
    rw [← hmEq]
    exact hfreshAux m hm
  refine checkBlockTables_of_scopedProj (hmemEq ▸ hmemNd) hfreshEntries hef hlf hgood ?_
  intro ms cA sorts s hmem hz
  obtain ⟨hret, hnfv, hlps, hres, hlb, hfind, hfields⟩ := hstruct ms cA sorts s hmem hz
  refine ⟨hret, hnfv, hlps, hres, hlb, hfind, fun j hj => ?_⟩
  obtain ⟨Γ, d, rc, block, idx, addr, after, ctx, h, h', T, a,
    hd, hjLt, hrc, hty, hsc, hT, ha, hperm, hproj⟩ := hfields j hj
  exact ⟨Γ, d, rc, block, idx, addr, after, ctx, h, h', T, a,
    hd, hjLt, hrc, hty, hsc, hT, ha, hκ ▸ keyOf_ne_unresolvedKey c.t a, hperm, hproj⟩

#guard_kernel_axioms IxVM_A.Ordinary.nonAuxKey_keyOf [propext]
#guard_kernel_axioms IxVM_A.Ordinary.nonAuxKey_of_readsBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisPinHit_of_many_recs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisPinHit_of_readsBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisPinHit_of_declaredElim [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.readsBlock_member_ctor_fields [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nodup_of_readsBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockParts_nodup_of_members [propext]
#guard_kernel_axioms IxVM_A.Ordinary.targetParamsDefEq_oracle_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetClassMatch_oracle_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetMajorNfs_oracle_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classesNfs_oracle_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classCtorsOf_length [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classesCtors_lengths [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hminors_of_classesCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classFieldsOf_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classNodesAgree_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classFieldsAgree_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classFormerTys_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.prefixBinders_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecTysOk_of_scopedRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanPlain_of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanPlainZ_of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanPlainZ_true_of_zeta_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanDom_of_leanPlainZ [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanBinders_of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanAt_of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanSpine_of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanRecEq_of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxMajorRead_of_eq [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedLetDom_of_letFree [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredLets_of_domains [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecs_of_scopedRecSlots_letFree [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recIndices_of_readsBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.env_nonAux_consBlockCtors [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.env_nonAux_consBlockRecsT [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.keyOf_ne_unresolvedKey [propext]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockTables_of_scopedProj_discharged [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
