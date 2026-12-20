module

public import IxCK.Kernel.Verify.BinderFidelity
public import IxCK.Kernel.Verify.Cached.StreamConsts
public import IxCK.Kernel.Verify.Cached.StoredSound
public import IxCK.Kernel.Verify.Inductives.CheckDeclInv
import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxCK.Kernel.Verify.Inductives.RecStage
import IxCK.Kernel.Semantics.Bridge.DeclRun
import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayKit
import IxCK.Kernel.Model.Inductives.BlockRouteStoreInv
import IxCK.Kernel.Model.Inductives.BlockCover

@[expose] public section

/-! # Constructor fidelity for the uniform block installer

The constructor check runs after all formers have been installed. Its input
is the declared type, so the installed constructor has that type up to
annotation and zeta reduction. Both indices below are in the recognized
block, before the constructor groups are flattened for installation. -/

namespace Ix.Kernel.Cached

open Ix.Kernel.Semantics

variable {md : Mode} {F : Nat} {env after final : Env md} {p : BlockParts md}
  {q : BlockPass md (Env md)} {block : List (ConstantInfo md)} {nP : Nat}
  {ev : Evidences md} {rs : Option (BlockRecords md)}

/-- Recognition retains the whole raw constructor, including both counts. -/
theorem blockParts_ctor_member (hp : blockParts? nP block = some p)
    {ms : MemberShape md} (hm : ms ∈ p.members) {c : ConstantVal md × Nat}
    (hc : c ∈ ms.ctors) : ConstantInfo.ctorInfo c.1 nP c.2 ∈ block := by
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, hparams, hmem, _⟩ :=
    blockShape?_inv (blockParts?_inv hp)
  rw [hmem] at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hg := mem_blockGroups (List.of_mem_zip ha).2 hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have raw := (blockSplit_mem hsp).2.1 x hx
  rw [hparams x hx, hn] at raw
  exact raw

private theorem tables_keep {s : BlockShape md} {ci : ConstantInfo md} :
    ∀ {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {before after : Env md},
      checkBlockTables (m := CheckM md) s rows before = .ok after →
      ci ∈ before.consts → ci ∈ after.consts
  | [], _, _, h, hi => by cases h; exact hi
  | (ms, cs, ss, u) :: rest, _, _, h, hi => by
    unfold checkBlockTables at h
    obtain ⟨_, hx, h⟩ := exceptBind_ok h
    apply tables_keep h
    split at hx
    · split at hx
      · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv hx
        exact List.mem_cons_of_mem _ hi
      · cases hx; exact hi
    · cases hx; exact hi

/-- Later recursors and projection tables only prepend entries. -/
theorem checkBlockTail_ctor_mem
    (h : checkBlockTail (fueledOps .verified F) block q = .ok after)
    {cs : List (ConstantVal md × Nat)} {c : ConstantVal md × Nat}
    (hcs : cs ∈ q.ctorsAs) (hc : c ∈ cs) :
    ConstantInfo.ctorInfo c.1 q.p.nP c.2 ∈ after.consts := by
  obtain ⟨_, _, out', _, _, _, _, ht⟩ := checkBlockTail_inv h
  apply tables_keep ht
  let e := consBlockCtors q.p.nP q.ctorsAs q.env₁
  obtain ⟨_, he, _⟩ := Model.consBlockRecsT_consts (find? := e.find?)
    (res := (·.constsResolve e)) (q := q.p.toBlockShape) 0 out' e
  rw [he]
  apply List.mem_append_right
  rw [Model.consBlockCtors_consts]
  apply List.mem_append_left
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨c, List.mem_flatten.mpr ⟨_, hcs, hc⟩, rfl⟩)

/-- Each declared position has a checked output. The postcondition describes
the same constructor entry in the environment of interest. -/
def ConstructorFidelity (F : Nat) (p : BlockParts md) (q : BlockPass md (Env md))
    (post : ConstantInfo md → Prop) : Prop :=
  q.p.members = p.members ∧ q.p.nP = p.nP ∧
  q.cvTas.length = p.members.length ∧ q.ctorsAs.length = p.members.length ∧
  q.sortsss.length = p.members.length ∧
  ∀ (i : Nat) (ms : MemberShape md), p.members[i]? = some ms →
    ∃ (former : ConstantVal md) (cs : List (ConstantVal md × Nat)) (ss : List (List Level)),
      q.cvTas[i]? = some former ∧ q.ctorsAs[i]? = some cs ∧
      q.sortsss[i]? = some ss ∧ cs.length = ms.ctors.length ∧ ss.length = ms.ctors.length ∧
      ∀ (j : Nat) (c : ConstantVal md × Nat), ms.ctors[j]? = some c →
        ∃ (ty : Expr md) (sorts : List Level), cs[j]? = some ({ c.1 with type := ty }, c.2) ∧ ss[j]? = some sorts ∧
          checkDeclCtor (fueledOps .verified F) q.env₁ q.env₁ ms.cvT.name q.p.lps p.nP ms.nIdx
            q.p.resSort q.p.isProp q.p.large c.1 c.2 former = .ok ({ c.1 with type := ty }, sorts) ∧
          ConstantValRun .verified F q.env₁ c.1 ty ∧ AnnotOf c.1.type ty ∧
          BinderFidelity q.env₁ F 0 ty ∧
          post (.ctorInfo { c.1 with type := ty } p.nP c.2)

theorem checkBlockPassTail_constructors {isRec : Bool}
    (hp : checkBlockPass (fueledOps .verified F) env p isRec = .ok q)
    (ht : checkBlockTail (fueledOps .verified F) block q = .ok after)
    {post : ConstantInfo md → Prop} (keep : ∀ ci ∈ after.consts, post ci) :
    ConstructorFidelity F p q post := by
  obtain ⟨s, _, _, _, _, hi, hc, _, _, _, _, _, _, hq⟩ := checkBlockPass_inv hp
  have len : q.cvTas.length = p.members.length := checkBlockInds_length hi
  obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := checkBlockInds_shape hi
  have hm : q.p.members = p.members := by rw [hq, hs]; rfl
  have hn : q.p.nP = p.nP := by rw [hq, hs]; rfl
  rw [← hq, hm] at hc
  obtain ⟨lc, ls, every⟩ := checkBlockCtors_inv hc
  simp only [List.length_zip, len, Nat.min_self] at lc ls
  refine ⟨hm, hn, len, lc, ls, ?_⟩
  intro i ms hms
  have hix : i < q.cvTas.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hms).1
  have hf := List.getElem?_eq_getElem hix
  have hz : (p.members.zip q.cvTas)[i]? = some (ms, q.cvTas[i]) := by
    simp [List.getElem?_zip_eq_some, hms, hf]
  obtain ⟨cs, ss, hcs, hss, run⟩ := every i _ hz
  obtain ⟨lc', ls', each⟩ := checkDeclCtors_inv run
  refine ⟨_, cs, ss, hf, hcs, hss, lc', ls', ?_⟩
  intro j c hj
  have hj' : j < cs.length := by rw [lc']; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨⟨cv, nf⟩, hv⟩ : ∃ x, cs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj'⟩
  obtain ⟨fields, sorts, hsorts, checked⟩ := each j c _ hj hv
  change nf = c.2 at fields
  subst nf
  obtain ⟨ty, eq, _, _, front⟩ := constantValRun_of (Model.front_checkDeclCtor_core checked).1
  change cv = {c.1 with type := ty} at eq
  subst cv
  refine ⟨ty, sorts, hv, hsorts, ?_, front, ?_, front.binderFidelity, ?_⟩
  · rw [← hn]
    exact checked
  · obtain ⟨_, _, _, _, hb, hf, ha, _⟩ := front
    exact annotateCore_annotOf F ha hb (Expr.WScoped.of_not_hasFvar hf).fvarsBelow
  · apply keep
    rw [← hn]
    exact checkBlockTail_ctor_mem ht (List.mem_of_getElem? hcs) (List.mem_of_getElem? hv)

/-- Once a non-basis block is accepted, the recognized constructor groups
supply the raw declarations and their checked counterparts. -/
theorem checkDeclU_constructors
    (h : checkDeclU .verified (fueledOps .verified F) ev env (.indDecl block nP) rs = .ok after)
    (hb : basisPinHit block = none) :
    ∃ p q, blockParts? nP block = some p ∧ p.nP = nP ∧
      checkBlockPass (fueledOps .verified F) env p (blockRawRec p) = .ok q ∧
      checkBlockTail (fueledOps .verified F) block q = .ok after ∧
      ConstructorFidelity F p q (fun ci => ci ∈ after.consts) := by
  obtain ⟨_, _, _, p, hp, _, _, _, _, q, hpass, _, htail, _⟩ := checkDeclU_block_admitted h hb
  exact ⟨p, q, hp, (blockShape?_inv (blockParts?_inv hp)).1, hpass, htail,
    checkBlockPassTail_constructors hpass htail (fun _ hc => hc)⟩

/-- The suffix can add constants, but the absence of repeated names gives
a lookup of the exact checked constructor at its original name. -/
theorem checkDeclU_constructor_lookups
    (h : checkDeclU .verified (fueledOps .verified F) ev env (.indDecl block nP) rs = .ok after)
    (hb : basisPinHit block = none)
    (suffix : PushChain after (mkFEnv final)) (nd : NodupNames final) :
    ∃ p q, blockParts? nP block = some p ∧ p.nP = nP ∧
      checkBlockPass (fueledOps .verified F) env p (blockRawRec p) = .ok q ∧
      checkBlockTail (fueledOps .verified F) block q = .ok after ∧
      ConstructorFidelity F p q
        (fun ci => ci ∈ after.consts ∧ final.find? ci.name = some ci) := by
  obtain ⟨p, q, hp, hn, hpass, htail, _⟩ := checkDeclU_constructors h hb
  refine ⟨p, q, hp, hn, hpass, htail, checkBlockPassTail_constructors hpass htail ?_⟩
  intro ci hc
  refine ⟨hc, find?_of_mem_nodup nd ?_⟩
  obtain ⟨new, he⟩ := suffix.2.1
  change final.consts = _ at he
  rw [he]
  exact List.mem_append_right _ hc

variable {ds : List (Frontend.WithStored md)}

private theorem run_push (h : StoredRun .verified ev env ds final) :
    PushChain env (mkFEnv final) := by
  induction h with
  | nil => exact PushChain.refl _
  | cons _ push _ ih => exact push.trans ih

private theorem block_step (h : StoredRun .verified ev env ds final)
    (hm : (.indDecl block nP, rs) ∈ ds) :
    ∃ before after F,
      checkDeclU .verified (fueledOps .verified F) ev before (.indDecl block nP) rs = .ok after ∧
      PushChain env (mkFEnv before) ∧ PushChain after (mkFEnv final) := by
  induction h with
  | nil => simp at hm
  | cons head push tail ih =>
    rcases List.mem_cons.mp hm with he | hmem
    · cases he
      exact ⟨_, _, _, head, PushChain.refl _, run_push tail⟩
    · obtain ⟨before, after, F, step, pre, post⟩ := ih hmem
      exact ⟨before, after, F, step, push.trans pre, post⟩

/-- A reference run from the empty environment establishes the suffix and
name uniqueness needed for final lookup, with the fuel of this block. -/
theorem StoredRun.constructors (h : StoredRun .verified ev Env.empty ds final)
    (hm : (.indDecl block nP, rs) ∈ ds) (hb : basisPinHit block = none) :
    ∃ before after F p q,
      checkDeclU .verified (fueledOps .verified F) ev before (.indDecl block nP) rs = .ok after ∧
      PushChain Env.empty (mkFEnv before) ∧ PushChain after (mkFEnv final) ∧
      blockParts? nP block = some p ∧ p.nP = nP ∧
      checkBlockPass (fueledOps .verified F) before p (blockRawRec p) = .ok q ∧
      checkBlockTail (fueledOps .verified F) block q = .ok after ∧
      ConstructorFidelity F p q
        (fun ci => ci ∈ after.consts ∧ final.find? ci.name = some ci) := by
  obtain ⟨before, after, F, step, pre, post⟩ := block_step h hm
  obtain ⟨p, q, hp, hn, hpass, htail, ctors⟩ :=
    checkDeclU_constructor_lookups step hb post ((run_push h).2.2 List.nodup_nil)
  exact ⟨before, after, F, p, q, step, pre, post, hp, hn, hpass, htail, ctors⟩

/-- An indexed constructor of a recognized group was a constructor in this
very block. Its final lookup changes only the annotated type. -/
theorem ConstructorFidelity.lookup
    (h : ConstructorFidelity F p q
      (fun ci => ci ∈ after.consts ∧ final.find? ci.name = some ci))
    (hp : blockParts? nP block = some p)
    {i j : Nat} {ms : MemberShape md} {c : ConstantVal md × Nat}
    (hi : p.members[i]? = some ms) (hj : ms.ctors[j]? = some c) :
    ConstantInfo.ctorInfo c.1 nP c.2 ∈ block ∧
    ∃ ty, ConstantValRun .verified F q.env₁ c.1 ty ∧ AnnotOf c.1.type ty ∧
      BinderFidelity q.env₁ F 0 ty ∧
      ConstantInfo.ctorInfo { c.1 with type := ty } nP c.2 ∈ after.consts ∧
      final.find? c.1.name = some (.ctorInfo { c.1 with type := ty } nP c.2) := by
  refine ⟨blockParts_ctor_member hp (List.mem_of_getElem? hi) (List.mem_of_getElem? hj), ?_⟩
  obtain ⟨_, _, _, _, _, every⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, each⟩ := every i ms hi
  obtain ⟨ty, _, _, _, _, hr, ha, hf, mem, found⟩ := each j c hj
  have hn : p.nP = nP := (blockShape?_inv (blockParts?_inv hp)).1
  rw [hn] at mem found
  exact ⟨ty, hr, ha, hf, mem, found⟩

/-- The constructors in raw declaration order, retaining all fields. -/
def rawConstructors (block : List (ConstantInfo md)) : List (ConstantInfo md) :=
  block.filter fun | .ctorInfo .. => true | _ => false

private theorem splitRecs_noCtors :
    ∀ {block : List (ConstantInfo md)} {rs},
      blockSplitRecs block = some rs → rawConstructors block = []
  | [], _, _ => rfl
  | .recInfo cv i p rules :: tail, _, h => by
    obtain ⟨_, ht, _⟩ := Option.map_eq_some_iff.mp h
    exact splitRecs_noCtors (block := tail) ht
  | .ctorInfo .. :: _, _, h | .indInfo .. :: _, _, h | .axiomInfo .. :: _, _, h
  | .defnInfo .. :: _, _, h | .thmInfo .. :: _, _, h | .projInfo .. :: _, _, h => by
    simp [blockSplitRecs] at h

private theorem splitCtors_names :
    ∀ {block : List (ConstantInfo md)} {cs rs},
      blockSplitCtors block = some (cs, rs) →
      (rawConstructors block).map (·.name) = cs.map (·.1.name)
  | .ctorInfo cv np nf :: tail, _, _, h => by
    obtain ⟨⟨cs, rs⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact congrArg (List.cons cv.name) (splitCtors_names ht)
  | [], _, _, h
  | .recInfo .. :: _, _, _, h | .indInfo .. :: _, _, _, h | .axiomInfo .. :: _, _, _, h
  | .defnInfo .. :: _, _, _, h | .thmInfo .. :: _, _, _, h | .projInfo .. :: _, _, _, h => by
    simp only [blockSplitCtors] at h
    obtain ⟨_, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [splitRecs_noCtors hr]
    rfl

private theorem split_names :
    ∀ {block : List (ConstantInfo md)} {ts cs rs},
      blockSplit block = some (ts, cs, rs) →
      (rawConstructors block).map (·.name) = cs.map (·.1.name)
  | .indInfo cv caps :: tail, _, _, _, h => by
    obtain ⟨⟨ts, cs, rs⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj he).2
    exact split_names (block := tail) ht
  | [], _, _, _, h
  | .recInfo .. :: _, _, _, _, h | .ctorInfo .. :: _, _, _, _, h | .axiomInfo .. :: _, _, _, _, h
  | .defnInfo .. :: _, _, _, _, h | .thmInfo .. :: _, _, _, _, h | .projInfo .. :: _, _, _, _, h => by
    simp only [blockSplit] at h
    obtain ⟨⟨cs, rs⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj he).2
    exact splitCtors_names hr

private theorem same_by_name {xs ys : List (ConstantInfo md)}
    (names : xs.map (·.name) = ys.map (·.name)) (nd : (ys.map (·.name)).Nodup)
    (sub : xs ⊆ ys) : xs = ys := by
  apply List.ext_getElem (by simpa using congrArg List.length names)
  intro i hi hj
  have hkey : xs[i].name = ys[i].name := by
    have hi' := congrArg (fun ls => ls[i]?) names
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] using hi'
  have a := find?_name_of_mem nd (sub (List.getElem_mem hi))
  have b := find?_name_of_mem nd (List.getElem_mem hj)
  rw [hkey] at a
  exact Option.some.inj (a.symm.trans b)

/-- The recursor pin compares the names of the entire constructor sequence.
Together with distinctness and membership, it fixes the full entries in order,
so a constructor that was filtered out of every group cannot be overlooked. -/
theorem checkBlockPassTail_constructor_order {isRec : Bool}
    (parts : blockParts? nP block = some p)
    (distinct : (p.allCtors.map (·.1.name)).Nodup)
    (hp : checkBlockPass (fueledOps .verified F) env p isRec = .ok q)
    (ht : checkBlockTail (fueledOps .verified F) block q = .ok after) :
    p.allCtors.map (fun c => ConstantInfo.ctorInfo c.1 nP c.2) = rawConstructors block := by
  obtain ⟨_, _, _, _, hg, _⟩ := checkBlockTail_inv ht
  obtain ⟨stage⟩ := checkBlockRec_run hg
  obtain ⟨_, _, _, hsp, _, _, names⟩ := targetRecPins_split stage.pins
  obtain ⟨_, _, _, _, _, hi, _, _, _, _, _, _, _, hq⟩ := checkBlockPass_inv hp
  obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := checkBlockInds_shape hi
  rw [hq, hs] at names
  have hkeys : p.allCtors.map (·.1.name) = (rawConstructors block).map (·.name) :=
    names.trans (split_names hsp).symm
  refine same_by_name ?_ (hkeys ▸ distinct) ?_
  · rw [List.map_map]
    exact hkeys
  · intro ci hci
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hci
    obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp hcs
    exact List.mem_filter.mpr ⟨blockParts_ctor_member parts hm hc, rfl⟩

/-- Ordered raw coverage paired with the two-index constructor checks and
the final lookup. The suffix is independent of the block's local fuel. -/
structure ConstructorCoverage (F : Nat) (p : BlockParts md) (q : BlockPass md (Env md))
    (block : List (ConstantInfo md)) (nP : Nat) (after final : Env md) : Prop where
  parts : blockParts? nP block = some p
  params : p.nP = nP
  ordered : p.allCtors.map (fun c => ConstantInfo.ctorInfo c.1 nP c.2) = rawConstructors block
  checked : ConstructorFidelity F p q
    (fun ci => ci ∈ after.consts ∧ final.find? ci.name = some ci)

theorem checkBlockPassTail_constructor_lookups {isRec : Bool}
    (parts : blockParts? nP block = some p)
    (distinct : (p.allCtors.map (·.1.name)).Nodup)
    (hp : checkBlockPass (fueledOps .verified F) env p isRec = .ok q)
    (ht : checkBlockTail (fueledOps .verified F) block q = .ok after)
    (suffix : PushChain after (mkFEnv final)) (nd : NodupNames final) :
    ConstructorCoverage F p q block nP after final := by
  refine ⟨parts, (blockShape?_inv (blockParts?_inv parts)).1,
    checkBlockPassTail_constructor_order parts distinct hp ht,
    checkBlockPassTail_constructors hp ht ?_⟩
  intro ci hc
  refine ⟨hc, find?_of_mem_nodup nd ?_⟩
  obtain ⟨new, he⟩ := suffix.2.1
  change final.consts = _ at he
  rw [he]
  exact List.mem_append_right _ hc

/-- Raw membership alone suffices. The parameter and field counts, name
and level parameters are unchanged, including through the remaining fold. -/
theorem ConstructorCoverage.raw
    (h : ConstructorCoverage F p q block nP after final)
    {cv : ConstantVal md} {nPc nF : Nat} (hc : ConstantInfo.ctorInfo cv nPc nF ∈ block) :
    nPc = nP ∧ ∃ (i j : Nat) (ms : MemberShape md) (ty : Expr md),
      p.members[i]? = some ms ∧ ms.ctors[j]? = some (cv, nF) ∧
      ConstantValRun .verified F q.env₁ cv ty ∧ AnnotOf cv.type ty ∧
      BinderFidelity q.env₁ F 0 ty ∧
      ConstantInfo.ctorInfo { cv with type := ty } nP nF ∈ after.consts ∧
      final.find? cv.name = some (.ctorInfo { cv with type := ty } nP nF) := by
  have hr : ConstantInfo.ctorInfo cv nPc nF ∈ rawConstructors block :=
    List.mem_filter.mpr ⟨hc, rfl⟩
  rw [← h.ordered] at hr
  obtain ⟨⟨cv', nf⟩, hg, he⟩ := List.mem_map.mp hr
  obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj he
  obtain ⟨cs, hcs, hmem⟩ := List.mem_flatten.mp hg
  obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp hcs
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
  obtain ⟨_, ty, run, annot, binders, mem, found⟩ := h.checked.lookup h.parts hi hj
  exact ⟨rfl, i, j, ms, ty, hi, hj, run, annot, binders, mem, found⟩

/-- The checked pass and tail are the ones from the actual reference
step for this element of the stored stream. -/
theorem StoredRun.constructorCoverage (h : StoredRun .verified ev Env.empty ds final)
    (hm : (.indDecl block nP, rs) ∈ ds) (hb : basisPinHit block = none) :
    ∃ before after F p q,
      checkDeclU .verified (fueledOps .verified F) ev before (.indDecl block nP) rs = .ok after ∧
      PushChain Env.empty (mkFEnv before) ∧ PushChain after (mkFEnv final) ∧
      checkBlockPass (fueledOps .verified F) before p (blockRawRec p) = .ok q ∧
      checkBlockTail (fueledOps .verified F) block q = .ok after ∧
      ConstructorCoverage F p q block nP after final := by
  obtain ⟨before, after, F, step, pre, post⟩ := block_step h hm
  obtain ⟨_, _, _, p, hp, nd, _, _, _, q, hpass, _, htail, _⟩ := checkDeclU_block_admitted step hb
  exact ⟨before, after, F, p, q, step, pre, post, hpass, htail,
    checkBlockPassTail_constructor_lookups hp nd hpass htail post ((run_push h).2.2 List.nodup_nil)⟩

private theorem grouped_position {members : List (MemberShape md)} {i j : Nat}
    {ms : MemberShape md} {c : ConstantVal md × Nat}
    (hi : members[i]? = some ms) (hj : ms.ctors[j]? = some c) :
    (members.map (·.ctors)).flatten[numCtorsOf (members.take i) + j]? = some c := by
  induction members generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      simp only [List.take_zero, numCtorsOf, Nat.zero_add, List.map_cons, List.flatten_cons]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    | succ i =>
      simp only [List.take_succ_cons, numCtorsOf, List.map_cons, List.flatten_cons]
      rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right ..)]
      simpa using ih hi

/-- A member's local constructor index translates to the raw constructor
sequence by the sum of the preceding group lengths. -/
theorem ConstructorCoverage.position
    (h : ConstructorCoverage F p q block nP after final)
    {i j : Nat} {ms : MemberShape md} {c : ConstantVal md × Nat}
    (hi : p.members[i]? = some ms) (hj : ms.ctors[j]? = some c) :
    (rawConstructors block)[p.offs i + j]? = some (.ctorInfo c.1 nP c.2) := by
  rw [← h.ordered, List.getElem?_map]
  have hg : p.allCtors[p.offs i + j]? = some c := grouped_position hi hj
  rw [hg]
  rfl

end Ix.Kernel.Cached
