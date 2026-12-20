module

public import IxCK.Kernel.Verify.BinderFidelity
public import IxCK.Kernel.Verify.Cached.StreamConsts
public import IxCK.Kernel.Verify.Cached.StoredSound
public import IxCK.Kernel.Verify.Inductives.CheckDeclInv
import IxCK.Kernel.Semantics.Bridge.DeclRun
import IxCK.Kernel.Verify.Extend.Inversions
import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayAdded
import all IxCK.Kernel.Verify.Cached.UniformPush

public section

/-!
# The former installed for each member of a uniform block

The checker first annotates the declared type. If its telescope is hidden
behind reduction, the checker opens the telescope by weak head reduction
and checks the reclosed telescope afresh. In that branch the installed
annotation erases to the reclosed type.
-/

namespace Ix.Kernel.Cached

variable {md : Mode} {mode : CheckMode} {F : Nat} {env : Env md}

/-- Both stages of the type check, at the same environment and fuel. -/
@[expose] def FormerTypeOrigin (mode : CheckMode) (F : Nat) (env : Env md) (n : Nat)
    (declared installed : ConstantVal md) (s : Level) : Prop :=
  ∃ first, checkConstantVal (fueledOps mode F) env declared = .ok first ∧
    AnnotOf declared.type first.type ∧
    checkSumTele (fueledOps mode F) env declared n first = .ok (installed, s) ∧
    ((installed = first ∧ ∃ bs, first.type.stripPis n = some (bs, .sort s)) ∨
     ((∀ bs u, first.type.stripPis n ≠ some (bs, .sort u)) ∧
      ∃ bs, whnfTelescope (fueledOps mode F) env 0 n first.type = .ok (bs, s) ∧
        checkConstantVal (fueledOps mode F) env
          { declared with type := closeTelescope bs 0 (.sort s) } = .ok installed ∧
        AnnotOf (closeTelescope bs 0 (.sort s)) installed.type))

private theorem checked_type {cv cv' : ConstantVal md}
    (h : checkConstantVal (fueledOps mode F) env cv = .ok cv') :
    cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧ AnnotOf cv.type cv'.type := by
  obtain ⟨_, _, _, _, hb, hf, _, _, _, ha, _, _, _, _, rfl⟩ := checkConstantVal_inv h
  exact ⟨rfl, rfl, annotateCore_annotOf F ha hb (Expr.WScoped.of_not_hasFvar hf).fvarsBelow⟩

theorem checkBlockTele_origin {nP : Nat} {ms : MemberShape md} {cv : ConstantVal md} {s : Level}
    (h : checkBlockTele (fueledOps mode F) env nP ms = .ok (cv, s)) :
    cv.name = ms.cvT.name ∧ cv.levelParams = ms.cvT.levelParams ∧
    FormerTypeOrigin mode F env (nP + ms.nIdx) ms.cvT cv s := by
  unfold checkBlockTele at h
  obtain ⟨first, hfirst, h⟩ := exceptBind_ok h
  obtain ⟨⟨cv', s'⟩, ht, h⟩ := exceptBind_ok h
  obtain ⟨⟨bs, b⟩, _, h⟩ := exceptBind_ok h
  dsimp only at h
  split at h
  case isFalse => exact nomatch h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hn, hl, ha⟩ := checked_type hfirst
  have run := ht
  unfold checkSumTele at ht
  split at ht
  · next bs' u hst =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨hn, hl, first, hfirst, ha, run, .inl ⟨rfl, bs', hst⟩⟩
  · next hst =>
    obtain ⟨⟨bs', u⟩, hw, ht⟩ := exceptBind_ok ht
    obtain ⟨result, hc, ht⟩ := exceptBind_ok ht
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨hn', hl', ha'⟩ := checked_type hc
    exact ⟨hn', hl', first, hfirst, ha, run, .inr ⟨hst, bs', hw, hc, ha'⟩⟩


variable {p : BlockParts md} {q : BlockPass md (Env md)} {isRec : Bool}
  {block : List (ConstantInfo md)} {after final : Env md}

private theorem checked_binders {cv cv' : ConstantVal md}
    (h : checkConstantVal (fueledOps .verified F) env cv = .ok cv') :
    BinderFidelity env F 0 cv'.type := by
  obtain ⟨_, rfl, _, _, hrun⟩ := Semantics.constantValRun_of h
  exact hrun.binderFidelity

theorem FormerTypeOrigin.binders {n : Nat} {d x : ConstantVal md} {s : Level}
    (h : FormerTypeOrigin .verified F env n d x s) : BinderFidelity env F 0 x.type := by
  obtain ⟨first, hc, _, _, (⟨rfl, _⟩ | ⟨_, _, _, hc', _⟩)⟩ := h
  · exact checked_binders hc
  · exact checked_binders hc'

/-- Recognized members come from the original split in the same order. -/
theorem blockParts_formers {nP : Nat} (hp : blockParts? nP block = some p) :
    ∃ cs rs, blockSplit block = some (p.members.map (·.cvT), cs, rs) := by
  obtain ⟨_, _, _, _, _, _, _, _, ts, cs, rs, idx, hs, hl, _, hi, _, _, hm, _⟩ :=
    blockShape?_inv (blockParts?_inv hp)
  have hlen := congrArg List.length hm
  simp only [List.length_map, List.length_zip, hl, hi, Nat.min_self] at hlen
  have hmap : p.members.map (·.cvT) = ts := by
    rw [hm, List.map_map]
    change List.map (Prod.fst ∘ Prod.fst) _ = _
    rw [← List.map_map, List.map_fst_zip, List.map_fst_zip]
    · simp only [hl, hi, Nat.le_refl]
    · rw [List.length_zip, hl, hi, Nat.min_self]
      exact le_of_eq_of_le hlen (Nat.min_le_right _ _)
  exact ⟨cs, rs, by rw [hmap, hs]⟩

private theorem consBlockInds_at {cvs : List (ConstantVal md)} {cv : ConstantVal md}
    (shape : BlockShape md) (isRec : Bool) (off : Nat) (env : Env md) {i : Nat}
    (hi : cvs[i]? = some cv) :
    .indInfo cv (blockCapsAt shape (off+i) isRec) ∈ (consBlockInds shape isRec cvs off env).consts := by
  induction cvs generalizing off env i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [consBlockInds]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst cv
      obtain ⟨_, add, _⟩ := Semantics.consBlockInds_added shape isRec rest (off + 1)
      rw [add]
      exact List.mem_append_right _ List.mem_cons_self
    | succ i =>
      rw [show off + (i + 1) = off + 1 + i by omega]
      exact ih _ _ (i := i) hi

private theorem checkBlockTail_keep
    (ht : checkBlockTail (m := CheckM md) (fueledOps mode F) block q = .ok after)
    {c : ConstantInfo md} (hc : c ∈ q.env₁.consts) : c ∈ after.consts := by
  obtain ⟨_, _, _, _, hg, hs, _, htab⟩ := checkBlockTail_inv ht
  let e := consBlockCtors q.p.nP q.ctorsAs q.env₁
  have ext : PushChain e (mkFEnv after) :=
    tables_push (recs_push _ _ _ 0 _ (PushChain.refl e) (recs_fresh hg hs)) htab
  obtain ⟨_, he⟩ := ext.2.1
  obtain ⟨_, ha, _⟩ := Semantics.consBlockCtors_added q.p.nP q.ctorsAs
  change after.consts = _ at he
  rw [he]
  apply List.mem_append_right
  unfold e
  rw [ha]
  exact List.mem_append_right _ hc


/-- The checked former, its own result sort and its precise capability
record at every input position. The postcondition selects the environment
in which the entry is observed. -/
@[expose] def FormerFidelity (F : Nat) (env : Env md) (p : BlockParts md)
    (isRec : Bool) (q : BlockPass md (Env md)) (post : ConstantInfo md → Prop) : Prop :=
  q.p.members = p.members ∧ q.p.nP = p.nP ∧
  q.cvTas.length = p.members.length ∧ q.p.memberSorts.length = p.members.length ∧
  ∀ i ms, p.members[i]? = some ms →
    ∃ cv s, q.cvTas[i]? = some cv ∧ q.p.memberSorts[i]? = some s ∧
      checkBlockTele (fueledOps .verified F) env p.nP ms = .ok (cv, s) ∧
      cv.name = ms.cvT.name ∧ cv.levelParams = ms.cvT.levelParams ∧
      FormerTypeOrigin .verified F env (p.nP + ms.nIdx) ms.cvT cv s ∧
      BinderFidelity env F 0 cv.type ∧ StructTableSort (p.nP + ms.nIdx) cv s q.p.resSort ∧
      post (.indInfo cv (blockCapsAt q.p.toBlockShape i isRec))

theorem checkBlockPassTail_formers
    (hp : checkBlockPass (fueledOps .verified F) env p isRec = .ok q)
    (ht : checkBlockTail (m := CheckM md) (fueledOps .verified F) block q = .ok after)
    {post : ConstantInfo md → Prop} (keep : ∀ ci ∈ after.consts, post ci) :
    FormerFidelity F env p isRec q post := by
  obtain ⟨shape, _, _, _, _, hi, _, _, _, _, _, _, _, hq⟩ := checkBlockPass_inv hp
  obtain ⟨_, _, _, _, _, _, _, hs, hcons, _⟩ := checkBlockInds_shape hi
  obtain ⟨nSorts, atSlot⟩ := checkBlockInds_memberSorts hi
  have len : q.cvTas.length = p.members.length := checkBlockInds_length hi
  have hm : q.p.members = p.members := by rw [hq, hs]; rfl
  have hn : q.p.nP = p.nP := by rw [hq, hs]; rfl
  refine ⟨hm, hn, len, by rw [hq]; exact nSorts, ?_⟩
  intro i ms hms
  have hv : i < q.cvTas.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hms).1
  have hcv := List.getElem?_eq_getElem hv
  obtain ⟨s, hsrt, tele, ends, eqv, hz⟩ := atSlot i ms _ hms hcv
  obtain ⟨name, levels, origin⟩ := checkBlockTele_origin tele
  refine ⟨_, s, hcv, by rw [hq]; exact hsrt, tele, name, levels, origin, origin.binders,
    ⟨ends, by rw [hq]; exact eqv, by rw [hq]; exact hz⟩, ?_⟩
  apply keep
  apply checkBlockTail_keep ht
  rw [hcons, hq, BlockParts.complete_toBlockShape]
  simpa only [Nat.zero_add] using consBlockInds_at shape isRec 0 env hcv

/-- Every member of a completed pass is present in the tail's environment. -/
theorem checkBlockPassTail_former
    (hp : checkBlockPass (fueledOps .verified F) env p isRec = .ok q)
    (ht : checkBlockTail (m := CheckM md) (fueledOps .verified F) block q = .ok after) :
    FormerFidelity F env p isRec q (· ∈ after.consts) :=
  checkBlockPassTail_formers hp ht (fun _ h => h)


theorem blockParts_former_member {nP : Nat} (hp : blockParts? nP block = some p)
    {ms : MemberShape md} (hm : ms ∈ p.members) :
    ∃ caps, ConstantInfo.indInfo ms.cvT caps ∈ block := by
  obtain ⟨_, _, split⟩ := blockParts_formers hp
  exact (Semantics.blockSplit_mem split).1 _ (List.mem_map_of_mem hm)

/-- At a nonbasis entry of a fresh chain, all the installed formers
remain visible after the rest of the fold. -/
theorem checkDeclU_formers {ev : Evidences md} {nP : Nat} {records : Option (BlockRecords md)}
    (h : checkDeclU .verified (fueledOps .verified F) ev env (.indDecl block nP) records = .ok after)
    (hb : basisPinHit block = none) (suffix : PushChain after (mkFEnv final))
    (whole : PushChain Env.empty (mkFEnv final)) :
    ∃ p q, blockParts? nP block = some p ∧
      checkBlockPass (fueledOps .verified F) env p (blockRawRec p) = .ok q ∧
      checkBlockTail (m := CheckM md) (fueledOps .verified F) block q = .ok after ∧
      FormerFidelity F env p (blockRawRec p) q
        (fun ci => ci ∈ after.consts ∧ final.find? ci.name = some ci) := by
  obtain ⟨_, _, _, p, hp, _, _, _, _, q, run, _, tail, _⟩ := checkDeclU_block_admitted h hb
  refine ⟨p, q, hp, run, tail, checkBlockPassTail_formers run tail ?_⟩
  intro ci mem
  refine ⟨mem, find?_of_mem_nodup (env := final) (whole.2.2 List.nodup_nil) ?_⟩
  obtain ⟨_, he⟩ := suffix.2.1
  change final.consts = _ at he
  rw [he]
  exact List.mem_append_right _ mem

end Ix.Kernel.Cached
