import IxCK.Kernel.Verify.Cached.FormerFidelity
import IxCK.Kernel.Verify.Cached.ConstructorFidelity
import IxCK.Kernel.Admission.RecursorRead
import IxCK.Kernel.Admission.TwinFidelity
import IxCK.Kernel.Admission.MemberFidelity
import IxCK.Kernel.Admission.MemberCoverage
import IxCK.Kernel.Admission.ValueFidelity
import IxCK.Kernel.Verify.Cached.StoredRecErasure
import IxCK.Kernel.Verify.Inductives.BlockPartsInv

/-! # Indexed block reads and final recursor lookup

The order of motives selects the physical inductives. The flattened declaration
is split again by the installer. Each recursor must survive that split at
the same position, including when the recursor has a separate owner.
-/

namespace Ix.Kernel.Reader

variable {md : Mode}

def recSlot (x : CVal md × RecCounts × List (RecRule md)) :
    CVal md × Nat × Nat × List (RecRule md) :=
  let (cv, r, rules) := x
  (cv, r.params + r.motives + r.minors + r.indices, r.params + r.motives + r.minors, rules)

private def recInfoOf (x : CVal md × RecCounts × List (RecRule md)) : CInfo md :=
  let (cv, i, p, rules) := recSlot x
  .recInfo cv i p rules

private theorem split_recs (rs : List (CVal md × RecCounts × List (RecRule md))) :
    blockSplitRecs (rs.map recInfoOf) = some (rs.map recSlot) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons]
    change (blockSplitRecs (rs.map recInfoOf)).map _ = _
    rw [ih]
    rfl

private theorem split_ctors (cs : List (CVal md × Nat × Nat))
    (rs : List (CVal md × RecCounts × List (RecRule md))) :
    blockSplitCtors ((cs.map fun (cv, nP, nF) => .ctorInfo cv nP nF) ++ rs.map recInfoOf) =
      some (cs, rs.map recSlot) := by
  induction cs with
  | nil =>
    have h := split_recs rs
    cases rs with
    | nil => rfl
    | cons r rs =>
      change (blockSplitRecs _).map _ = _
      erw [h]
      rfl
  | cons c cs ih =>
    obtain ⟨cv, nP, nF⟩ := c
    simp only [List.map_cons, List.cons_append, blockSplitCtors, ih, Option.map_some]

private theorem split_all (ts cs : List (CVal md × Nat × Nat))
    (rs : List (CVal md × RecCounts × List (RecRule md))) :
    blockSplit ((ts.map fun (cv, _, _) => .indInfo cv {}) ++
      ((cs.map fun (cv, nP, nF) => .ctorInfo cv nP nF) ++ rs.map recInfoOf)) =
      some (ts.map Prod.fst, cs, rs.map recSlot) := by
  induction ts with
  | nil =>
    have h := split_ctors cs rs
    cases cs with
    | nil =>
      cases rs with
      | nil => rfl
      | cons r rs =>
        change (blockSplitCtors _).map _ = _
        erw [h]
        rfl
    | cons c cs =>
      change (blockSplitCtors _).map _ = _
      erw [h]
      rfl
  | cons t ts ih =>
    obtain ⟨cv, _, _⟩ := t
    simp only [List.map_cons, List.cons_append, blockSplit, ih, Option.map_some]

theorem BlockRead.split_bareBlock (rb : BlockRead md) :
    blockSplit rb.bareBlock =
      some (rb.types.toList.map Prod.fst, rb.ctors.toList, rb.recs.toList.map recSlot) := by
  unfold bareBlock
  rw [List.append_assoc]
  exact split_all _ _ _

end Ix.Kernel.Reader

namespace Ix.Kernel.Admission

open Reader

variable {md : Mode} {F : Nat} {before after final : Env md}
  {rb : BlockRead md} {p : BlockParts md} {q : BlockPass md (Env md)}

private theorem rec_indices (hp : blockParts? rb.numParams rb.bareBlock = some p)
    (pass : checkBlockPass (fueledOps .verified F) before p (blockRawRec p) = .ok q)
    {j : Nat} {r : CVal md × RecCounts × List (RecRule md)} (hr : rb.recs[j]? = some r) :
    q.p.majorIdxAt j = (recSlot r).2.1 ∧ q.p.rulePrefixAt j = (recSlot r).2.2.1 := by
  obtain ⟨_, _, _, _, _, _, _, _, ts, cs, rs, _, split, _, _, _, _, _, _, recs⟩ :=
    blockShape?_inv (blockParts?_inv hp)
  rw [rb.split_bareBlock] at split
  cases split
  obtain ⟨_, _, _, _, _, hi, _, _, _, _, _, _, _, eq⟩ := checkBlockPass_inv pass
  obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := checkBlockInds_shape hi
  rw [eq, hs]
  simp only [BlockShape.majorIdxAt, BlockShape.rulePrefixAt, BlockParts.complete_toBlockShape,
    BlockShape.withSorts_recs, recs, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList, hr, Option.map_some, Option.getD_some, and_self]

/-- The generated and checked recursors occupy the same slots as the reader's
recursor rows. Counts determine the major index and rule prefix. Constructor
keys and field counts agree at each position, including outside majors. -/
def RecursorsInstalled (rb : BlockRead md) (F : Nat)
    (q : BlockPass md (Env md)) (final : Env md) : Prop :=
  let e := consBlockCtors q.p.nP q.ctorsAs q.env₁
  let shape := q.p.toBlockShape
  ∃ gs xs, checkBlockRec (fueledOps .verified F) e q.p (blockNestedBit shape q.kinds)
      q.params q.tbl.toList q.rd q.cls rb.bareBlock q.cvTas = .ok gs ∧
    checkStoredRecs (m := CheckM md) e.find? shape q.rd rb.bareBlock gs = .ok xs ∧
    gs.length = rb.recs.size ∧ xs.length = rb.recs.size ∧
    ∀ j r, rb.recs[j]? = some r → ∃ g x, gs[j]? = some g ∧ xs[j]? = some x ∧
      StoredRecFidelity e.find? shape q.rd (blockHasLet shape) j (recSlot r) g x ∧
      let major := (recSlot r).2.1
      let rulePrefix := (recSlot r).2.2.1
      let rules := tgtStoredRules e.find? (·.constsResolve e) x.1 major rulePrefix x.2.1 x.2.2
      shape.majorIdxAt j = major ∧ shape.rulePrefixAt j = rulePrefix ∧
      final.find? r.1.name = some (.recInfo x.1 major rulePrefix rules) ∧
      (∀ rule ∈ rules, rule.fire ≠ .inert) ∧
      rules.length = r.2.2.length ∧
      ∀ (k : Nat) raw, r.2.2[k]? = some raw →
        ∃ installed, rules[k]? = some installed ∧ installed.ctor = raw.ctor ∧
          installed.nfields = raw.nfields ∧ AnnotOf raw.rhs installed.rhs

theorem recursorsInstalled (hp : blockParts? rb.numParams rb.bareBlock = some p)
    (pass : checkBlockPass (fueledOps .verified F) before p (blockRawRec p) = .ok q)
    (tail : checkBlockTail (fueledOps .verified F) rb.bareBlock q = .ok after)
    (keep : ∀ ci ∈ after.consts, final.find? ci.toConstantVal.name = some ci) :
    RecursorsInstalled rb F q final := by
  obtain ⟨ts, cs, rs, gs, xs, split, hg, hx, lg, lx, atSlot⟩ := checkBlockTail_recursors tail
  rw [rb.split_bareBlock] at split
  cases split
  have len : gs.length = rb.recs.size := by simpa using lg.symm
  refine ⟨gs, xs, hg, hx, len, lx.trans len, ?_⟩
  intro j r hr
  obtain ⟨g, x, gslot, xslot, checked, mem, fire⟩ := atSlot j (recSlot r)
    (by simp only [List.getElem?_map, Array.getElem?_toList, hr, Option.map_some])
  obtain ⟨hmajor, hprefix⟩ := rec_indices hp pass hr
  refine ⟨g, x, gslot, xslot, checked, hmajor, hprefix, ?_, ?_⟩
  · have found := keep _ mem
    rw [← hmajor, ← hprefix]
    have name : x.1.name = r.1.name := checked.name
    rw [← name]
    exact found
  · rw [← hmajor, ← hprefix]
    let e := consBlockCtors q.p.nP q.ctorsAs q.env₁
    refine ⟨fire, checked.ruleCount (·.constsResolve e), ?_⟩
    intro k raw hrule
    obtain ⟨c, rhs, _, _, key, fields, annot, slot⟩ :=
      checked.ruleAt (·.constsResolve e) (k := k) (r := raw) hrule
    exact ⟨_, slot, key.symm, fields.symm, annot⟩

private theorem installBasis_eq {cs : List (ConstantInfo md)}
    (h : cs.foldlM (installBasisDecl (m := CheckM md)) before = .ok after) :
    after.consts = cs.reverse ++ before.consts := by
  induction cs generalizing before with
  | nil => cases h; rfl
  | cons ci cs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid, hm, h⟩ := bind_ok h
    unfold installBasisDecl at hm
    split at hm
    · cases hm
      simpa [List.reverse_cons, List.append_assoc] using ih h
    · cases hm

private theorem basis_eq {kind : BasisKind}
    (h : checkBasisDecl (m := CheckM md) before kind = .ok after) :
    after.consts = kind.declsA.reverse ++ before.consts := by
  unfold checkBasisDecl at h
  dsimp only at h
  split at h
  · split at h
    · exact installBasis_eq h
    · cases h
  · exact installBasis_eq h

/-- Basis declarations install exactly the pin. For any other family the
actual block pass and tail determine the recursor and constructor groups. -/
def BlockInstalled (rb : BlockRead md) (b : BlockRecords md) (before after final : Env md)
    (F : Nat) : Prop :=
  (∃ kind, basisPinHit rb.bareBlock = some kind ∧
    checkBasisDecl (m := CheckM md) before kind = .ok after ∧
    after.consts = kind.declsA.reverse ++ before.consts ∧
    ∀ ci ∈ kind.declsA, final.find? ci.name = some ci) ∨
  (basisPinHit rb.bareBlock = none ∧ ∃ p q,
    blockParts? rb.numParams rb.bareBlock = some p ∧ p.nP = rb.numParams ∧
    checkBlockPass (fueledOps .verified F) before p (blockRawRec p) = .ok q ∧
    gatePass (some b) (fueledOps .verified F) rb.bareBlock q = .ok () ∧
    checkBlockTail (fueledOps .verified F) rb.bareBlock q = .ok after ∧
    gateInstalled (fueledOps .verified F) rb.bareBlock q after = .ok () ∧
    p.members.map (·.cvT) = rb.types.toList.map Prod.fst ∧
    Cached.FormerFidelity F before p (blockRawRec p) q
      (fun ci => ci ∈ after.consts ∧ final.find? ci.name = some ci) ∧
    Cached.ConstructorCoverage F p q rb.bareBlock rb.numParams after final ∧
    RecursorsInstalled rb F q final)

theorem blockInstalled {ev : Evidences md} {b : BlockRecords md}
    (h : checkDeclU .verified (fueledOps .verified F) ev before
      (.indDecl rb.bareBlock rb.numParams) (some b) = .ok after)
    (suffix : Cached.PushChain after (mkFEnv final)) (nd : NodupNames final) :
    BlockInstalled rb b before after final F := by
  have keep : ∀ ci ∈ after.consts, final.find? ci.name = some ci := by
    intro ci mem
    apply Cached.find?_of_mem_nodup nd
    obtain ⟨_, he⟩ := suffix.2.1
    change final.consts = _ at he
    change ci ∈ final.consts
    rw [he]
    exact List.mem_append_right _ mem
  rcases (checkDeclU_indDecl_inv h).2.2 with ⟨kind, pin, hb⟩ | ⟨hn, _⟩
  · have eq := basis_eq hb
    refine .inl ⟨kind, pin, hb, eq, fun ci mem => keep ci ?_⟩
    rw [eq]
    exact List.mem_append_left _ (List.mem_reverse.mpr mem)
  obtain ⟨_, _, _, p, hp, distinct, _, _, _, q, pass, gate, tail, done⟩ := checkDeclU_block_admitted h hn
  obtain ⟨_, _, hs⟩ := Cached.blockParts_formers hp
  rw [rb.split_bareBlock] at hs
  have formers := (Prod.mk.inj (Option.some.inj hs)).1.symm
  exact .inr ⟨hn, p, q, hp, (blockShape?_inv (blockParts?_inv hp)).1,
    pass, gate, tail, done, formers,
    Cached.checkBlockPassTail_formers pass tail (fun ci hci => ⟨hci, keep ci hci⟩),
    Cached.checkBlockPassTail_constructor_lookups hp distinct pass tail suffix nd,
    recursorsInstalled hp pass tail keep⟩

/-- The recursor fields read beside the declaration come from the same
ordered rows that provided its type and rule bodies. -/
def RecursorRows (cx : Ctx md)
    (ms : Array Ixon.MutConst) (shape : Reader.BlockShape) (rb : BlockRead md)
    (b : BlockRecords md) : Prop :=
  ∃ i ind, (storedIndcs shape ms).head? = some (i, ind) ∧
    rb.recs.size = shape.recs.size ∧ b.recs.length = shape.recs.size ∧
    ∀ (j : Nat) ref, shape.recs[j]? = some ref →
      ∃ entry row raw, cx.index.recs[ref]? = some entry ∧ rb.recs[j]? = some row ∧
        readRecursor cx (List.range ind.lvls.toNat) ref entry = .ok row ∧
        RecursorReadAt cx (List.range ind.lvls.toNat) ref entry row ∧
        storedRecursorAt cx ref = .ok raw ∧ b.recs[j]? = some (recRecordOf raw) ∧
        recRecordOf raw =
          ⟨false, row.2.1.k, raw.lvls.toNat, row.2.1.params, row.2.1.indices, row.2.1.motives,
            row.2.1.minors, row.2.2.map (·.nfields)⟩

theorem recursorRows {cx : Ctx md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {shape : Reader.BlockShape} {key : CName md} {b : BlockRecords md}
    (hread : BareBlockReadAt cx owner c ms shape rb)
    (hs : blockShapeOf cx.index owner ms = some shape)
    (stored : storedBlockRecords cx owner c ms = .ok (key, b)) :
    RecursorRows cx ms shape rb b := by
  obtain ⟨_, _, hs', _, _, _, _, len, _, every⟩ := storedBlockRecords_indexed stored
  cases Option.some.inj (hs'.symm.trans hs)
  obtain ⟨i, ind, head, _, rows⟩ := hread.first
  refine ⟨i, ind, head, by simpa using rows.1, len, ?_⟩
  intro j ref hj
  obtain ⟨raw, hr, hb⟩ := every j ref hj
  obtain ⟨row, hrow, entry, hin, read⟩ := rows.2 j ref (by simpa using hj)
  have data := readRecursor_spec read
  exact ⟨entry, row, raw, hin, by simpa using hrow, read, data, hr, hb, data.storedCounts hr⟩

/-- Each primary inductive record supplies the exact declaration and side
records of a successful prefix step. The indexed major determines the reader's
rule keys, which the installed rules retain in the same order. -/
def BlockFidelity (cx : Ctx .anon) (constants : Ingress.Constants)
    (ev : Evidences .anon) (ds : Array (Frontend.WithStored .anon)) (env : Env .anon) : Prop :=
  ∀ owner c ms, (owner, c) ∈ constants → c.info = .muts ms →
    ms.any (fun | .indc _ => true | _ => false) = true →
    ∃ st r shape rb key b before after F,
      cx.store owner = some c ∧ readRecordBare cx st owner c = .ok r ∧
      blockShapeOf cx.index owner ms = some shape ∧
      shape.order.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ shape.order.toList.Nodup ∧
      (∀ i : Nat, (∃ ind, ms[i]? = some (.indc ind)) ↔ ∃ j : Nat, shape.order[j]? = some i) ∧
      BareBlockReadAt cx owner c ms shape rb ∧
      r.decls.toList.head? = some (.indDecl rb.bareBlock rb.numParams) ∧
      storedBlockRecords cx owner c ms = .ok (key, b) ∧ r.records = [(key, b)] ∧
      RecursorRows cx ms shape rb b ∧
      (.indDecl rb.bareBlock rb.numParams, some b) ∈ ds.toList ∧
      checkDeclU .verified (fueledOps .verified F) ev before
        (.indDecl rb.bareBlock rb.numParams) (some b) = .ok after ∧
      Cached.PushChain Env.empty (mkFEnv before) ∧ Cached.PushChain after (mkFEnv env) ∧
      BlockInstalled rb b before after env F

variable {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {env : Env .anon}

theorem readUniform_blocks {t : RoleTable} {constants : Ingress.Constants}
    {ev : Evidences .anon} {ds : Array (Frontend.WithStored .anon)}
    (hu : readUniform hash t pre constants blobs hint = .ok (ev, ds))
    (run : Cached.StoredRun .verified ev Env.empty ds.toList env) :
    BlockFidelity (streamContext hash t pre constants blobs hint) constants ev ds env := by
  intro owner c ms hm info inds
  obtain ⟨_, _, _, _, _, idx, _, hw, _, _, _, hi, _, perm⟩ := readUniform_spec hu
  obtain ⟨_, reads, _, _⟩ := readStreamBareWithStored_spec hw
  obtain ⟨st, r, read, emitted, stored⟩ := reads.mem_input hm
  obtain ⟨shape, rb, hs, hrb, hd⟩ := readRecordBare_inductive_indexed info inds read
  obtain ⟨cv, rest, np, b, head, hstored, hr⟩ := readRecordBare_inductive_stored info inds read
  obtain ⟨horder, nd, cover⟩ := readStreamBareWithStored_order hw hm info hs
  have key := (hi cv.name b).mpr (stored _ (by simp [hr]))
  let decl := Declaration.indDecl rb.bareBlock rb.numParams
  have mem : decl ∈ r.decls := Array.mem_toList_iff.mp (List.mem_of_head? hd)
  have pair : (decl, some b) ∈ ds.toList := by
    have ha : Frontend.attachStored idx decl ∈ ds.toList := perm.mem_iff.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨decl, Array.mem_toList_iff.mpr (emitted decl mem), rfl⟩))
    have hdecl : decl = .indDecl (.indInfo cv {} :: rest) np := Option.some.inj (hd.symm.trans head)
    simpa only [hdecl, Frontend.attachStored, key] using ha
  obtain ⟨before, after, F, step, prior, post⟩ := run.at_entry pair
  exact ⟨st, r, shape, rb, cv.name, b, before, after, F,
    readStreamBareWithStored_owner hw hm, read, hs, horder, nd, cover, hrb, hd, hstored, hr,
    recursorRows hrb hs hstored, pair, step, prior, post,
    blockInstalled step post (run.extendsPrefix.2.2 List.nodup_nil)⟩

universe u

/-- A common environment and model for the decoded logical stream. In a
tiered admission the context here is the logical partition's context. -/
structure LogicalFidelity (V : Type u) [SetTheory V] (hash : ByteArray → Address)
    (t : RoleTable) (pre : Prelude .anon) (constants : Ingress.Constants)
    (blobs : Ingress.Blobs) (hint : ConstRef Address → Option ReducibilityHint)
    (cfg : Cached.FoldConfig) (env : Env .anon) (ev : Evidences .anon)
    (ds : Array (Frontend.WithStored .anon)) : Prop where
  read : readUniform hash t pre constants blobs hint = .ok (ev, ds)
  checked : Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env
  run : Cached.StoredRun .verified ev Env.empty ds.toList env
  values : ∃ m : Cached.StrongModel V env,
    DefinitionValues m (streamContext hash t pre constants blobs hint) pre.state constants ev ds
  recursors : PrimaryRecursors (streamContext hash t pre constants blobs hint) constants
  blocks : BlockFidelity (streamContext hash t pre constants blobs hint) constants ev ds env
  owner : ∀ a c, (a, c) ∈ constants → (streamContext hash t pre constants blobs hint).store a = some c

theorem readUniform_fidelity (V : Type u) [SetTheory V] {t : RoleTable}
    {constants : Ingress.Constants} {ev : Evidences .anon}
    {ds : Array (Frontend.WithStored .anon)} {cfg : Cached.FoldConfig}
    (hu : readUniform hash t pre constants blobs hint = .ok (ev, ds))
    (hc : Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env) :
    LogicalFidelity V hash t pre constants blobs hint cfg env ev ds := by
  have run := (Cached.checkDeclsStored_sound V rfl hc).2.1
  obtain ⟨_, _, _, _, _, _, _, hw, _⟩ := readUniform_spec hu
  exact ⟨hu, hc, run, readUniform_values V hu hc, readUniform_primary hu run,
    readUniform_blocks hu run,
    fun _ _ mem => readStreamBareWithStored_owner hw mem⟩

/-- The successful entry supplies the authentication, decoding and every
logical member's checked reading without a caller-provided input trace. -/
theorem checkUniformWith_fidelity (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env) :
    Authentic hash records blobs ∧ ∃ t constants ev ds,
      admitBinding hash binding = .ok t ∧ decodeRecords limits records = .ok constants ∧
      prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      LogicalFidelity V hash t pre constants blobs hint limits.fold env ev ds := by
  obtain ⟨ev, ds, hp, hc⟩ := checkUniformWith_run h
  obtain ⟨_, _, ha, t, cs, ht, hr, _, hu⟩ := prepareUniformWith_reading hp
  exact ⟨ha, t, cs, ev, ds, (admitBinding_ok_iff _ _ _).mpr ht,
    (decodeRecords_ok_iff _ _ _).mpr hr, hp, readUniform_fidelity V hu hc⟩

/-- The logical partition has the same fidelity guarantees as strict
admission. The tier has its own actual reading, freshness and typing facts. -/
theorem checkUniformTieredUsing_fidelity (V : Type u) [SetTheory V]
    {prelude : RoleTable → Except String (Prelude .anon)} {ts : List (Tier.TierConst .anon)}
    (h : checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts)) :
    Authentic hash records blobs ∧ ∃ t pre constants ev ds,
      admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok constants ∧
      LogicalFidelity V hash t pre (partitionTier constants).1 blobs hint limits.fold env ev ds ∧
      EnvWF env ∧ (∀ c ∈ ts, env.find? c.cv.name = none) ∧ EnvWF (env.extendOpaque ts) ∧
      ∃ tds, readTier (streamContext hash t pre constants blobs hint) (partitionTier constants).2 =
        .ok tds ∧ ∀ c ∈ ts, Tier.TypedIn env (tds.toList.map (·.2)) ts c := by
  obtain ⟨auth, t, pre, constants, ht, hpre, hd, checked⟩ := checkUniformTieredUsing_ok h
  obtain ⟨⟨ev, ds, hu, hc⟩, rest⟩ := checkUniformTiered_ok V checked
  exact ⟨auth, t, pre, constants, ev, ds, ht, hpre, hd, readUniform_fidelity V hu hc, rest⟩

end Ix.Kernel.Admission
