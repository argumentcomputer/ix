module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the uniform installer: the recogniser (`BlockRenParts`)

The block recogniser `blockParts?` (`IxCK/Kernel/Inductives/BlockParts.lean`)
at a renamed block of good constants: it recognises the renamed shape
(`blockParts?_map`), a good one (`blockParts?_good`), whose names are the
block's (`blockParts?_names`). The recursor pins `targetRecPins`
(`IxCK/Kernel/Inductives/RecCheck.lean`) answer alike at the renamed shape
and block (`targetRecPins_sim`), and the elimination verdicts of
`IxCK/Kernel/Inductives/BlockRec.lean` read no key.

The recogniser's body is restated through named pieces (`blockShapeBody`,
`blockShapeGuard`, `blockSortOf`, `blockLargeOf`, `blockCtorsOf`,
`blockMembersOf`, `blockRecsOf`), definitionally (`blockShape?_eq`), so each
piece commutes with the renaming on its own.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}

namespace RenParts

/-! ## The splitter -/

/-- Rename a constructor entry of the splitter. -/
def ctorEntryMap (f : md.Id → md'.Id) (c : ConstantVal md × Nat × Nat) :
    ConstantVal md' × Nat × Nat :=
  (c.1.mapKeys f, c.2)

/-- Rename a recursor entry of the splitter. -/
def recEntryMap (f : md.Id → md'.Id) (r : ConstantVal md × Nat × Nat × List (RecRule md)) :
    ConstantVal md' × Nat × Nat × List (RecRule md') :=
  (r.1.mapKeys f, r.2.1, r.2.2.1, r.2.2.2.map (RecRule.mapKeys f))

@[simp] theorem ctorEntryMap_fst (c : ConstantVal md × Nat × Nat) :
    (ctorEntryMap f c).1 = c.1.mapKeys f := rfl
@[simp] theorem ctorEntryMap_snd (c : ConstantVal md × Nat × Nat) :
    (ctorEntryMap f c).2 = c.2 := rfl
@[simp] theorem recEntryMap_fst (r : ConstantVal md × Nat × Nat × List (RecRule md)) :
    (recEntryMap f r).1 = r.1.mapKeys f := rfl
@[simp] theorem recEntryMap_snd_fst (r : ConstantVal md × Nat × Nat × List (RecRule md)) :
    (recEntryMap f r).2.1 = r.2.1 := rfl
@[simp] theorem recEntryMap_snd_snd_fst (r : ConstantVal md × Nat × Nat × List (RecRule md)) :
    (recEntryMap f r).2.2.1 = r.2.2.1 := rfl
@[simp] theorem recEntryMap_snd_snd_snd (r : ConstantVal md × Nat × Nat × List (RecRule md)) :
    (recEntryMap f r).2.2.2 = r.2.2.2.map (RecRule.mapKeys f) := rfl

/-- Rename the splitter's output. -/
def splitMap (f : md.Id → md'.Id)
    (t : List (ConstantVal md) × List (ConstantVal md × Nat × Nat) ×
      List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    List (ConstantVal md') × List (ConstantVal md' × Nat × Nat) ×
      List (ConstantVal md' × Nat × Nat × List (RecRule md')) :=
  (t.1.map (ConstantVal.mapKeys f), t.2.1.map (ctorEntryMap f), t.2.2.map (recEntryMap f))

theorem blockSplit_map : ∀ block : List (ConstantInfo md),
    blockSplit (block.map (ConstantInfo.mapKeys f)) = (blockSplit block).map (splitMap f)
  | [] => rfl
  | .indInfo cv caps :: rest => by
    simp only [List.map_cons, ConstantInfo.mapKeys, blockSplit, blockSplit_map rest]
    rcases blockSplit rest with _ | ⟨ts, cs, rs⟩ <;> rfl
  | .ctorInfo cv nP nF :: rest => by
    simp only [List.map_cons, ConstantInfo.mapKeys, blockSplit, blockSplit_map rest]
    rcases blockSplit rest with _ | ⟨ts, cs, rs⟩ <;> rfl
  | .recInfo cv mI rP rules :: rest => by
    simp only [List.map_cons, ConstantInfo.mapKeys, blockSplit, blockSplit_map rest]
    rcases blockSplit rest with _ | ⟨ts, cs, rs⟩ <;> rfl
  | .axiomInfo _ :: _ | .defnInfo _ _ _ :: _ | .thmInfo _ _ :: _ | .projInfo _ :: _ => rfl

/-- Every entry the splitter reports is a constant of the block. -/
theorem blockSplit_mem : ∀ {block : List (ConstantInfo md)} {ts : List (ConstantVal md)}
    {cs : List (ConstantVal md × Nat × Nat)}
    {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
    blockSplit block = some (ts, cs, rs) →
      (∀ cv ∈ ts, ∃ caps, ConstantInfo.indInfo cv caps ∈ block) ∧
      (∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ block) ∧
      (∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ block) := by
  intro block
  induction block with
  | nil =>
    intro ts cs rs h
    simp only [blockSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons ci rest ih =>
    intro ts cs rs h
    cases ci with
    | indInfo cv caps =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih hr
        refine ⟨?_, fun c hc => List.mem_cons_of_mem _ (h2 c hc),
          fun r hr' => List.mem_cons_of_mem _ (h3 r hr')⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨caps, List.mem_cons_self⟩
        · obtain ⟨c, hc⟩ := h1 x hx
          exact ⟨c, List.mem_cons_of_mem _ hc⟩
    | ctorInfo cv nP nF =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih hr
        refine ⟨fun x hx => ?_, fun c hc => ?_, fun r hr' => List.mem_cons_of_mem _ (h3 r hr')⟩
        · obtain ⟨c, hc⟩ := h1 x hx
          exact ⟨c, List.mem_cons_of_mem _ hc⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 c hc)
    | recInfo cv mI rP rules =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih hr
        refine ⟨fun x hx => ?_, fun c hc => List.mem_cons_of_mem _ (h2 c hc), fun r hr' => ?_⟩
        · obtain ⟨c, hc⟩ := h1 x hx
          exact ⟨c, List.mem_cons_of_mem _ hc⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h3 r hr')
    | _ => simp [blockSplit] at h

/-! ## The recogniser's readers -/

theorem recTargetOf_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ x ∈ names, x.Good P)
    (mI : Nat) {ty : Expr md} (hty : ty.Good P) :
    recTargetOf (names.map (Key.map f)) mI (ty.mapKeys f) = recTargetOf names mI ty := by
  unfold recTargetOf
  rw [Expr.stripPis_mapKeys]
  rcases hs : ty.stripPis mI with _ | ⟨bs, b⟩
  · simp only [Option.map_none, List.length_map]
  · have hb := (Expr.stripPis_good hty hs).2
    cases b with
    | forallE dom body m =>
      simp only [Option.map_some, Expr.mapTele, Expr.mapKeys]
      rw [← Expr.mapKeys_getAppFn]
      have hd : dom.getAppFn.Good P := Expr.Good.getAppFn hb.1
      cases hfn : dom.getAppFn with
      | const n us =>
        rw [hfn] at hd
        simp only [Expr.mapKeys, findIdx?_beq_map hf hn hd, List.length_map]
      | _ => simp only [Expr.mapKeys, List.length_map]
    | _ => simp only [Option.map_some, Expr.mapTele, Expr.mapKeys, List.length_map]

theorem blockCounts?_map (nPd k nC nR : Nat) (cvT : ConstantVal md) (r : Option (Nat × Nat)) :
    blockCounts? nPd k nC nR (cvT.mapKeys f) r = blockCounts? nPd k nC nR cvT r := by
  unfold blockCounts?
  rw [ConstantVal.mapKeys_type, Expr.stripPis_mapKeys, Option.isNone_map, Expr.piBinders_mapKeys]
  rcases cvT.type.piBinders with ⟨bs, b⟩
  cases b <;> simp only [Expr.mapTele, Expr.mapKeys, Expr.mapBinders, List.length_map]

theorem find?_recTarget_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ x ∈ names, x.Good P) (m : Nat) :
    ∀ (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))), (∀ q ∈ rs, q.1.Good P) →
      ((rs.map (recEntryMap f)).find? fun q =>
          recTargetOf (names.map (Key.map f)) q.2.1 q.1.type == m).map
          (fun q => (q.2.1, q.2.2.1)) =
        (rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map fun q => (q.2.1, q.2.2.1)
  | [], _ => rfl
  | q :: rs, hq => by
    have hq1 : q.1.Good P := hq q List.mem_cons_self
    have ih := find?_recTarget_map hf hn m rs (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    have e : recTargetOf (names.map (Key.map f)) (recEntryMap f q).2.1 (recEntryMap f q).1.type =
        recTargetOf names q.2.1 q.1.type := recTargetOf_map hf hn _ hq1.2
    simp only [List.map_cons, List.find?_cons, e]
    cases recTargetOf names q.2.1 q.1.type == m
    · exact ih
    · rfl

theorem blockMemberCounts?_map (hf : InjOn f P) (nPd k nC : Nat) {names : List (Key md)}
    (hn : ∀ x ∈ names, x.Good P) {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
    (hrs : ∀ q ∈ rs, q.1.Good P) : ∀ (m : Nat) (ts : List (ConstantVal md)),
    blockMemberCounts? nPd k nC (names.map (Key.map f)) (rs.map (recEntryMap f)) m
        (ts.map (ConstantVal.mapKeys f)) = blockMemberCounts? nPd k nC names rs m ts
  | _, [] => rfl
  | m, cvT :: ts => by
    simp only [List.map_cons, blockMemberCounts?, List.length_map, blockCounts?_map,
      find?_recTarget_map hf hn m rs hrs, blockMemberCounts?_map hf nPd k nC hn hrs (m + 1) ts]

theorem ctorMember?_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ x ∈ names, x.Good P)
    (lps : List LevelParam) (nP : Nat) {c : ConstantVal md × Nat} (hc : c.1.Good P) :
    ctorMember? (names.map (Key.map f)) lps nP (c.1.mapKeys f, c.2) =
      ctorMember? names lps nP c := by
  unfold ctorMember?
  simp only [ConstantVal.mapKeys_type, Expr.stripPis_mapKeys]
  rcases hs : c.1.type.stripPis (nP + c.2) with _ | ⟨bs, b⟩
  · rfl
  · have hb := (Expr.stripPis_good hc.2 hs).2
    simp only [Option.map_some, Expr.mapTele]
    rw [← Expr.mapKeys_getAppFn, memberIdxAt?_map hf hn _ (Expr.Good.getAppFn hb)]

theorem filter_ctorMember_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ x ∈ names, x.Good P) (lps : List LevelParam) (nP m : Nat)
    {cs : List (ConstantVal md × Nat)} (hcs : CtorsGood P cs) :
    (ctorsMap f cs).filter (fun c => ctorMember? (names.map (Key.map f)) lps nP c == some m) =
      ctorsMap f (cs.filter fun c => ctorMember? names lps nP c == some m) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [ctorsGood_cons] at hcs
    simp only [ctorsMap_cons, List.filter_cons, ctorMember?_map hf hn lps nP hcs.1, ih hcs.2]
    cases ctorMember? names lps nP c == some m <;> rfl

theorem blockGroups_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ x ∈ names, x.Good P)
    (lps : List LevelParam) (nP k : Nat) {cs : List (ConstantVal md × Nat)}
    (hcs : CtorsGood P cs) :
    blockGroups (names.map (Key.map f)) lps nP k (ctorsMap f cs) =
      (blockGroups names lps nP k cs).map (ctorsMap f) := by
  unfold blockGroups
  by_cases hk : (k == 1) = true
  · rw [if_pos hk, if_pos hk]
    rfl
  · rw [if_neg hk, if_neg hk, List.map_map]
    simp only [Function.comp_def, filter_ctorMember_map hf hn lps nP _ hcs]

theorem mem_blockGroups {names : List (Key md)} {lps : List LevelParam} {nP k : Nat}
    {cs : List (ConstantVal md × Nat)} {g : List (ConstantVal md × Nat)}
    (hg : g ∈ blockGroups names lps nP k cs) {c : ConstantVal md × Nat} (hc : c ∈ g) : c ∈ cs := by
  unfold blockGroups at hg
  split at hg
  · simp only [List.mem_singleton] at hg
    subst hg
    exact hc
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hg
    exact (List.mem_filter.1 hc).1

/-! ## The recogniser's body, by named pieces -/

/-- The recogniser's guard (reserved names, levels, parameter counts). -/
def blockShapeGuard (nP : Nat) (lps : List LevelParam) (cvTs : List (ConstantVal md))
    (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) : Bool :=
  (cvTs.all fun c => reservedBasisNames.contains c.name == false) &&
    (rs.all fun r => reservedBasisNames.contains r.1.name == false) &&
    (cvTs.all fun c => c.levelParams == lps) &&
    cs.all (fun c => c.2.1 == nP && c.1.levelParams == lps &&
      reservedBasisNames.contains c.1.name == false)

/-- The block's sort, read off the first former. -/
def blockSortOf (cvT0 : ConstantVal md) (n : Nat) : Level :=
  match cvT0.type.stripPis n with
  | some (_, .sort s) => s
  | _ => .zero

/-- The elimination level, read off the first recursor. -/
def blockLargeOf (lps : List LevelParam) (cvR0 : ConstantVal md) : Option LevelParam :=
  match cvR0.levelParams with
  | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
  | [] => none

/-- The constructors with their field counts. -/
def blockCtorsOf (cs : List (ConstantVal md × Nat × Nat)) : List (ConstantVal md × Nat) :=
  cs.map fun (c : ConstantVal md × Nat × Nat) => (c.1, c.2.2)

/-- The members: formers, index counts and constructor groups. -/
def blockMembersOf (cvTs : List (ConstantVal md)) (nIdxs : List Nat)
    (groups : List (List (ConstantVal md × Nat))) : List (MemberShape md) :=
  ((cvTs.zip nIdxs).zip groups).map
    fun (a : (ConstantVal md × Nat) × List (ConstantVal md × Nat)) =>
      (⟨a.1.1, a.1.2, a.2⟩ : MemberShape md)

/-- The recursor records. -/
def blockRecsOf (names : List (Key md))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) : List (RecShape md) :=
  rs.map fun (r : ConstantVal md × Nat × Nat × List (RecRule md)) =>
    (⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type, r.2.2.2⟩ : RecShape md)

/-- The recogniser's body past the splitter. -/
def blockShapeBody (nPd : Nat) (cvT0 cvR0 : ConstantVal md) (cvTs : List (ConstantVal md))
    (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) : Option (BlockShape md) :=
  match blockMemberCounts? nPd cvTs.length cs.length (cvTs.map (·.name)) rs 0 cvTs with
  | none => none
  | some nIdxs =>
    if blockShapeGuard nPd cvT0.levelParams cvTs cs rs then
      let s := blockSortOf cvT0 (nPd + nIdxs.headD 0)
      let members := blockMembersOf cvTs nIdxs
        (blockGroups (cvTs.map (·.name)) cvT0.levelParams nPd cvTs.length (blockCtorsOf cs))
      let recsL := blockRecsOf (cvTs.map (·.name)) rs
      match blockLargeOf cvT0.levelParams cvR0 with
      | some elim => some ⟨members, recsL, nPd, elim, s, true, Level.isEquiv s .zero == some true⟩
      | none => some ⟨members, recsL, nPd, 0, s, false, Level.isEquiv s .zero == some true⟩
    else none

/-- The recogniser past the splitter, by its shape. -/
def blockShapeOf (nPd : Nat) :
    List (ConstantVal md) × List (ConstantVal md × Nat × Nat) ×
      List (ConstantVal md × Nat × Nat × List (RecRule md)) → Option (BlockShape md)
  | (cvT0 :: cvTs, cs, (cvR0, r) :: rs) =>
    blockShapeBody nPd cvT0 cvR0 (cvT0 :: cvTs) cs ((cvR0, r) :: rs)
  | _ => none

/-- The recogniser, restated by its named pieces. -/
theorem blockShape?_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockShape? nPd block = (blockSplit block).bind (blockShapeOf nPd) := by
  unfold blockShape?
  rcases blockSplit block with _ | ⟨_ | ⟨cvT0, cvTs⟩, cs, _ | ⟨⟨cvR0, mI0, rP0, rules0⟩, rs⟩⟩ <;> rfl

/-! ## The pieces at renamed arguments -/

theorem cvNames_map (cvTs : List (ConstantVal md)) :
    (cvTs.map (ConstantVal.mapKeys f)).map (·.name) = (cvTs.map (·.name)).map (Key.map f) := by
  simp only [List.map_map, Function.comp_def, ConstantVal.mapKeys_name]

theorem blockShapeGuard_map (nP : Nat) (lps : List LevelParam) (cvTs : List (ConstantVal md))
    (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    blockShapeGuard nP lps (cvTs.map (ConstantVal.mapKeys f)) (cs.map (ctorEntryMap f))
        (rs.map (recEntryMap f)) = blockShapeGuard nP lps cvTs cs rs := by
  simp only [blockShapeGuard, List.all_map, Function.comp_def, ConstantVal.mapKeys_name,
    ConstantVal.mapKeys_levelParams, reservedBasisNames_contains_map, recEntryMap_fst,
    ctorEntryMap_fst, ctorEntryMap_snd]

@[simp] theorem blockSortOf_map (cvT0 : ConstantVal md) (n : Nat) :
    blockSortOf (cvT0.mapKeys f) n = blockSortOf cvT0 n := by
  unfold blockSortOf
  rw [ConstantVal.mapKeys_type, Expr.stripPis_mapKeys]
  rcases cvT0.type.stripPis n with _ | ⟨bs, b⟩
  · rfl
  · cases b <;> rfl

@[simp] theorem blockLargeOf_map (lps : List LevelParam) (cvR0 : ConstantVal md) :
    blockLargeOf lps (cvR0.mapKeys f) = blockLargeOf lps cvR0 := rfl

theorem blockCtorsOf_map (cs : List (ConstantVal md × Nat × Nat)) :
    blockCtorsOf (cs.map (ctorEntryMap f)) = ctorsMap f (blockCtorsOf cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (c.1.mapKeys f, c.2.2) :: blockCtorsOf (cs.map (ctorEntryMap f)) =
      (c.1.mapKeys f, c.2.2) :: ctorsMap f (blockCtorsOf cs)
    rw [ih]

theorem blockMembersOf_map : ∀ (cvTs : List (ConstantVal md)) (nIdxs : List Nat)
    (groups : List (List (ConstantVal md × Nat))),
    blockMembersOf (cvTs.map (ConstantVal.mapKeys f)) nIdxs (groups.map (ctorsMap f)) =
      (blockMembersOf cvTs nIdxs groups).map (MemberShape.mapKeys f)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | cv :: cvTs, n :: ns, g :: gs => by
    show (⟨cv.mapKeys f, n, ctorsMap f g⟩ : MemberShape md') ::
        blockMembersOf (cvTs.map (ConstantVal.mapKeys f)) ns (gs.map (ctorsMap f)) =
      MemberShape.mapKeys f ⟨cv, n, g⟩ ::
        (blockMembersOf cvTs ns gs).map (MemberShape.mapKeys f)
    rw [blockMembersOf_map cvTs ns gs]
    rfl

theorem blockRecsOf_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ x ∈ names, x.Good P) :
    ∀ (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))), (∀ q ∈ rs, q.1.Good P) →
      blockRecsOf (names.map (Key.map f)) (rs.map (recEntryMap f)) =
        (blockRecsOf names rs).map (RecShape.mapKeys f)
  | [], _ => rfl
  | q :: rs, hq => by
    show (⟨q.1.mapKeys f, q.2.2.1, q.2.1,
          recTargetOf (names.map (Key.map f)) q.2.1 (q.1.mapKeys f).type,
          q.2.2.2.map (RecRule.mapKeys f)⟩ : RecShape md') ::
        blockRecsOf (names.map (Key.map f)) (rs.map (recEntryMap f)) =
      RecShape.mapKeys f ⟨q.1, q.2.2.1, q.2.1, recTargetOf names q.2.1 q.1.type, q.2.2.2⟩ ::
        (blockRecsOf names rs).map (RecShape.mapKeys f)
    rw [ConstantVal.mapKeys_type, recTargetOf_map hf hn _ (hq q List.mem_cons_self).2,
      blockRecsOf_map hf hn rs (fun q' h => hq q' (List.mem_cons_of_mem _ h))]
    rfl

theorem blockShapeBody_map (hf : InjOn f P) (nPd : Nat) {cvT0 cvR0 : ConstantVal md}
    {cvTs : List (ConstantVal md)} {cs : List (ConstantVal md × Nat × Nat)}
    {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
    (hT : ∀ cv ∈ cvTs, cv.Good P) (hC : ∀ c ∈ cs, c.1.Good P) (hR : ∀ q ∈ rs, q.1.Good P) :
    blockShapeBody nPd (cvT0.mapKeys f) (cvR0.mapKeys f) (cvTs.map (ConstantVal.mapKeys f))
        (cs.map (ctorEntryMap f)) (rs.map (recEntryMap f)) =
      (blockShapeBody nPd cvT0 cvR0 cvTs cs rs).map (BlockShape.mapKeys f) := by
  have hn : ∀ x ∈ cvTs.map (·.name), x.Good P := by
    intro x hx
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hx
    exact (hT cv hcv).1
  have hcs : CtorsGood P (blockCtorsOf cs) := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact hC c' hc'
  unfold blockShapeBody
  simp only [cvNames_map, List.length_map, blockMemberCounts?_map hf _ _ _ hn hR,
    blockShapeGuard_map, ConstantVal.mapKeys_levelParams, blockSortOf_map, blockCtorsOf_map,
    blockGroups_map hf hn _ _ _ hcs, blockMembersOf_map, blockRecsOf_map hf hn _ hR,
    blockLargeOf_map]
  cases blockMemberCounts? nPd cvTs.length cs.length (cvTs.map (·.name)) rs 0 cvTs with
  | none => rfl
  | some nIdxs =>
    cases blockShapeGuard nPd cvT0.levelParams cvTs cs rs
    · rfl
    · cases blockLargeOf cvT0.levelParams cvR0 <;> rfl

theorem blockShape?_map (hf : InjOn f P) (nPd : Nat) {block : List (ConstantInfo md)}
    (hb : ∀ c ∈ block, c.Good P) :
    blockShape? nPd (block.map (ConstantInfo.mapKeys f)) =
      (blockShape? nPd block).map (BlockShape.mapKeys f) := by
  rw [blockShape?_eq, blockShape?_eq, blockSplit_map]
  rcases hs : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rfl
  obtain ⟨hT, hC, hR⟩ := blockSplit_mem hs
  have hTg : ∀ cv ∈ cvTs, cv.Good P := by
    intro cv h
    obtain ⟨caps, hc⟩ := hT cv h
    exact (hb _ hc).1
  have hCg : ∀ c ∈ cs, c.1.Good P := fun c h => hb _ (hC c h)
  have hRg : ∀ q ∈ rs, q.1.Good P := fun q h => (hb _ (hR q h)).1
  rcases cvTs with _ | ⟨cvT0, cvTs⟩
  · rfl
  rcases rs with _ | ⟨⟨cvR0, r⟩, rs⟩
  · rfl
  exact blockShapeBody_map hf nPd hTg hCg hRg

end RenParts

open RenParts

/-- **The recogniser at a renamed block of good constants** recognises the
renamed shape. -/
theorem blockParts?_map (hf : InjOn f P) (nP : Nat) {block : List (ConstantInfo md)}
    (hb : ∀ c ∈ block, c.Good P) :
    blockParts? nP (block.map (ConstantInfo.mapKeys f)) =
      (blockParts? nP block).map (BlockParts.mapKeys f) := by
  unfold blockParts?
  rw [blockShape?_map hf nP hb]
  cases blockShape? nP block <;> rfl

namespace RenParts

/-! ## What the recogniser returns -/

theorem blockShapeBody_some {nPd : Nat} {cvT0 cvR0 : ConstantVal md}
    {cvTs : List (ConstantVal md)} {cs : List (ConstantVal md × Nat × Nat)}
    {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))} {p : BlockShape md}
    (h : blockShapeBody nPd cvT0 cvR0 cvTs cs rs = some p) :
    ∃ nIdxs : List Nat,
      p.members = blockMembersOf cvTs nIdxs
        (blockGroups (cvTs.map (·.name)) cvT0.levelParams nPd cvTs.length (blockCtorsOf cs)) ∧
      p.recs = blockRecsOf (cvTs.map (·.name)) rs := by
  unfold blockShapeBody at h
  split at h
  next => simp at h
  next nIdxs _ =>
    split at h
    next =>
      split at h <;>
        (simp only [Option.some.injEq] at h
         subst h
         exact ⟨nIdxs, rfl, rfl⟩)
    next => simp at h

theorem blockShape?_spec {nPd : Nat} {block : List (ConstantInfo md)} {p : BlockShape md}
    (h : blockShape? nPd block = some p) :
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) (nIdxs : List Nat)
      (lps : List LevelParam),
      blockSplit block = some (cvTs, cs, rs) ∧
      p.members = blockMembersOf cvTs nIdxs
        (blockGroups (cvTs.map (·.name)) lps nPd cvTs.length (blockCtorsOf cs)) ∧
      p.recs = blockRecsOf (cvTs.map (·.name)) rs := by
  rw [blockShape?_eq] at h
  rcases hs : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hs] at h
    exact absurd (show (none : Option (BlockShape md)) = some p from h) (by simp)
  rw [hs] at h
  rcases cvTs with _ | ⟨cvT0, cvTs⟩
  · exact absurd (show (none : Option (BlockShape md)) = some p from h) (by simp)
  rcases rs with _ | ⟨⟨cvR0, r⟩, rs⟩
  · exact absurd (show (none : Option (BlockShape md)) = some p from h) (by simp)
  obtain ⟨nIdxs, h1, h2⟩ := blockShapeBody_some
    (show blockShapeBody nPd cvT0 cvR0 (cvT0 :: cvTs) cs ((cvR0, r) :: rs) = some p from h)
  exact ⟨_, _, _, nIdxs, _, rfl, h1, h2⟩

theorem mem_blockMembersOf {cvTs : List (ConstantVal md)} {nIdxs : List Nat}
    {groups : List (List (ConstantVal md × Nat))} {ms : MemberShape md}
    (h : ms ∈ blockMembersOf cvTs nIdxs groups) : ms.cvT ∈ cvTs ∧ ms.ctors ∈ groups := by
  unfold blockMembersOf at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨(List.of_mem_zip (List.of_mem_zip ha).1).1, (List.of_mem_zip ha).2⟩

theorem blockShape?_good {nPd : Nat} {block : List (ConstantInfo md)}
    (hb : ∀ c ∈ block, c.Good P) {p : BlockShape md} (h : blockShape? nPd block = some p) :
    p.Good P := by
  obtain ⟨cvTs, cs, rs, nIdxs, lps, hsplit, hm, hr⟩ := blockShape?_spec h
  obtain ⟨hT, hC, hR⟩ := blockSplit_mem hsplit
  refine And.intro ?_ ?_
  · intro ms hms
    rw [hm] at hms
    obtain ⟨hcv, hg⟩ := mem_blockMembersOf hms
    obtain ⟨caps, hci⟩ := hT _ hcv
    refine And.intro (hb _ hci).1 ?_
    intro c hc
    have hc' := mem_blockGroups hg hc
    unfold blockCtorsOf at hc'
    obtain ⟨c', hc'', rfl⟩ := List.mem_map.mp hc'
    exact hb _ (hC c' hc'')
  · intro rc hrc
    rw [hr] at hrc
    unfold blockRecsOf at hrc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrc
    exact hb _ (hR q hq)

end RenParts

/-- **The recognised shape of a block of good constants is good.** -/
theorem blockParts?_good {nP : Nat} {block : List (ConstantInfo md)} {p : BlockParts md}
    (hb : ∀ c ∈ block, c.Good P) (h : blockParts? nP block = some p) : p.Good P := by
  unfold blockParts? at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact blockShape?_good hb hs

/-- **The recognised names are the block's.** -/
theorem blockParts?_names {nP : Nat} {block : List (ConstantInfo md)} {p : BlockParts md}
    (h : blockParts? nP block = some p) :
    (∀ k ∈ p.memberNames, k ∈ block.map (·.name)) ∧
      (∀ rc ∈ p.recs, rc.cvR.name ∈ block.map (·.name)) ∧
      (∀ c ∈ p.allCtors, c.1.name ∈ block.map (·.name)) := by
  unfold blockParts? at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨cvTs, cs, rs, nIdxs, lps, hsplit, hm, hr⟩ := blockShape?_spec hs
  obtain ⟨hT, hC, hR⟩ := blockSplit_mem hsplit
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hk' : k ∈ s.memberNames := hk
    unfold BlockShape.memberNames at hk'
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hk'
    rw [hm] at hms
    obtain ⟨caps, hci⟩ := hT _ (mem_blockMembersOf hms).1
    exact List.mem_map.mpr ⟨_, hci, rfl⟩
  · intro rc hrc
    have hrc' : rc ∈ s.recs := hrc
    rw [hr] at hrc'
    unfold blockRecsOf at hrc'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrc'
    exact List.mem_map.mpr ⟨_, hR q hq, rfl⟩
  · intro c hc
    have hc' : c ∈ s.allCtors := hc
    unfold BlockShape.allCtors at hc'
    obtain ⟨g, hg, hcg⟩ := List.mem_flatten.mp hc'
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
    rw [hm] at hms
    have hcc := mem_blockGroups (mem_blockMembersOf hms).2 hcg
    unfold blockCtorsOf at hcc
    obtain ⟨c', hc'', rfl⟩ := List.mem_map.mp hcc
    exact List.mem_map.mpr ⟨_, hC c' hc'', rfl⟩

/-! ## The elimination verdicts read no key -/

@[simp] theorem blockLargeElimAllowed_map (p : BlockShape md) (auxCount : Nat) (nested : Bool) :
    blockLargeElimAllowed (p.mapKeys f) auxCount nested = blockLargeElimAllowed p auxCount nested := by
  simp only [blockLargeElimAllowed, BlockShape.mapKeys_resSort, BlockShape.mapKeys_k,
    BlockShape.mapKeys_numCtors]

@[simp] theorem blockElimOnlyAtZero_map (p : BlockShape md) (auxCount : Nat) (nested : Bool)
    (single : Bool) :
    blockElimOnlyAtZero (p.mapKeys f) auxCount nested single =
      blockElimOnlyAtZero p auxCount nested single := by
  simp only [blockElimOnlyAtZero, BlockShape.mapKeys_resSort, BlockShape.mapKeys_k,
    BlockShape.mapKeys_numCtors]

@[simp] theorem recKExpected_map (p : BlockShape md) (auxCount : Nat) (member? : Option Nat) :
    recKExpected (p.mapKeys f) auxCount member? = recKExpected p auxCount member? := by
  unfold recKExpected
  rcases member? with _ | ⟨_ | m⟩
  · rfl
  · simp only [BlockShape.mapKeys_k, BlockShape.mapKeys_isProp, BlockShape.mapKeys_members]
    rcases p.members with _ | ⟨ms, _ | ⟨ms', rest⟩⟩
    · rfl
    · simp only [List.map_cons, List.map_nil, MemberShape.mapKeys_ctors]
      rcases ms.ctors with _ | ⟨⟨c, nF⟩, _ | ⟨c', rest'⟩⟩ <;> rfl
    · rfl
  · rfl

namespace RenParts

/-! ## The recursor pins -/

@[simp] theorem reservedRecKey_map (k : Key md) : reservedRecKey (k.map f) = reservedRecKey k := by
  have h1 : (natOpNames (md := md')).contains (k.map f) = (natOpNames (md := md)).contains k := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_natOpNames_map]
  have h2 : (natDivModNames (md := md')).contains (k.map f) =
      (natDivModNames (md := md)).contains k := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_natDivModNames_map]
  simp only [reservedRecKey, reservedBasisNames_contains_map, h1, h2, Key.map_beq_role]

theorem blockRecLpsOk_map (p : BlockShape md) : blockRecLpsOk (p.mapKeys f) = blockRecLpsOk p := by
  simp only [blockRecLpsOk, BlockShape.mapKeys_recs, List.all_map, Function.comp_def,
    RecShape.mapKeys_cvR, ConstantVal.mapKeys_levelParams, BlockShape.mapKeys_large,
    BlockShape.mapKeys_elim, BlockShape.mapKeys_lps]

theorem blockRecNamesUnreserved_map (p : BlockShape md) :
    blockRecNamesUnreserved (p.mapKeys f) = blockRecNamesUnreserved p := by
  simp only [blockRecNamesUnreserved, BlockShape.mapKeys_recs, List.all_map, Function.comp_def,
    RecShape.mapKeys_cvR, ConstantVal.mapKeys_name, reservedRecKey_map]

theorem recNames_map (p : BlockShape md) :
    (p.mapKeys f).recs.map (·.cvR.name) = (p.recs.map (·.cvR.name)).map (Key.map f) := by
  simp only [BlockShape.mapKeys_recs, List.map_map, Function.comp_def, RecShape.mapKeys_cvR,
    ConstantVal.mapKeys_name]

theorem ctorNames_map (cs : List (ConstantVal md × Nat)) :
    (ctorsMap f cs).map (·.1.name) = (cs.map (·.1.name)).map (Key.map f) := by
  simp only [ctorsMap, List.map_map, Function.comp_def, ConstantVal.mapKeys_name]

theorem ctorEntryNames_map (cs : List (ConstantVal md × Nat × Nat)) :
    (cs.map (ctorEntryMap f)).map (·.1.name) = (cs.map (·.1.name)).map (Key.map f) := by
  simp only [List.map_map, Function.comp_def, ctorEntryMap_fst, ConstantVal.mapKeys_name]

/-- Renaming reflects equality of lists of good keys. -/
theorem map_key_eq_iff (hf : InjOn f P) :
    ∀ {l₁ l₂ : List (Key md)}, (∀ k ∈ l₁, k.Good P) → (∀ k ∈ l₂, k.Good P) →
      (l₁.map (Key.map f) = l₂.map (Key.map f) ↔ l₁ = l₂)
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: as, b :: bs, ha, hb => by
    simp only [List.map_cons, List.cons.injEq]
    rw [Key.map_eq_map_iff hf (ha a List.mem_cons_self) (hb b List.mem_cons_self),
      map_key_eq_iff hf (fun k hk => ha k (List.mem_cons_of_mem _ hk))
        (fun k hk => hb k (List.mem_cons_of_mem _ hk))]

theorem map_key_beq (hf : InjOn f P) {l₁ l₂ : List (Key md)} (h₁ : ∀ k ∈ l₁, k.Good P)
    (h₂ : ∀ k ∈ l₂, k.Good P) : (l₁.map (Key.map f) == l₂.map (Key.map f)) = (l₁ == l₂) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact map_key_eq_iff hf h₁ h₂

end RenParts

/-- **The recursor pins at a renamed shape and block** answer alike. -/
theorem targetRecPins_sim (hf : InjOn f P) {p : BlockShape md} (hp : p.Good P)
    {block : List (ConstantInfo md)} (hb : ∀ c ∈ block, c.Good P) :
    SimV (targetRecPins (m := CheckM md) p block)
      (targetRecPins (m := CheckM md') (p.mapKeys f) (block.map (ConstantInfo.mapKeys f))) := by
  have hrn : ∀ k ∈ p.recs.map (·.cvR.name), k.Good P := by
    intro k hk
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hk
    exact (hp.rec hrc).1.1
  have han : ∀ k ∈ p.allCtors.map (·.1.name), k.Good P := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    exact (hp.allCtors c hc).1
  unfold targetRecPins
  refine SimE.ite (by rw [blockRecLpsOk_map]) (fun _ => ?_)
    (fun _ => by first | exact SimE.throw_bind | exact SimE.throw')
  refine SimE.ite (by rw [blockRecNamesUnreserved_map]) (fun _ => ?_)
    (fun _ => by first | exact SimE.throw_bind | exact SimE.throw')
  refine SimE.ite (by rw [recNames_map, nodup_map_ren hf hrn]) (fun _ => ?_)
    (fun _ => by first | exact SimE.throw_bind | exact SimE.throw')
  rw [blockSplit_map]
  rcases hs : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · exact SimE.throw'
  have hcn : ∀ k ∈ cs.map (·.1.name), k.Good P := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    exact (hb _ ((blockSplit_mem hs).2.1 c hc)).1
  refine SimE.ite ?_ (fun _ => SimV.pureT ()) (fun _ => SimE.throw')
  show _ ↔ ((cvTs.map (ConstantVal.mapKeys f)).length == (p.mapKeys f).k &&
      (rs.map (recEntryMap f)).length == (p.mapKeys f).recs.length &&
      (p.mapKeys f).allCtors.map (·.1.name) == (cs.map (ctorEntryMap f)).map (·.1.name)) = true
  rw [List.length_map, List.length_map, BlockShape.mapKeys_k, BlockShape.mapKeys_recs,
    List.length_map, BlockShape.mapKeys_allCtors, ctorNames_map, ctorEntryNames_map,
    map_key_beq hf han hcn]

end Ix.Kernel
