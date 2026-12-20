import Ix.HostAdmission.FamilyRecords
import Ix.HostAdmission.RecursorIndex
import IxCK.Kernel.Admission.BlockFidelity

/-! # Decoded logical values and inductive members of a host receipt -/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader Ix.RoleBinding

private def header (rule : RecRule .anon) := (rule.ctor, rule.nfields)

private def recHeader : CInfo .anon → Option (Key .anon × Nat × Nat × List (Key .anon × Nat))
  | .recInfo cv i p rules => some (cv.name, i, p, rules.map header)
  | _ => none

private theorem pinHeaders {block : List (CInfo .anon)} {kind : BasisKind}
    (hit : basisPinHit block = some kind) :
    block.map recHeader = kind.declsA.map recHeader := by
  have canon := of_decide_eq_true (Option.filter_eq_some_iff.mp hit).2
  have keep : ∀ ci : CInfo .anon, recHeader ci.canon = recHeader ci := by
    intro ci
    cases ci <;> simp [ConstantInfo.canon, recHeader, List.map_map, Function.comp_def, header,
      ConstantInfo.toConstantVal, ConstantVal.canon]
  have h := congrArg (List.map recHeader) canon
  simp only [List.map_map, Function.comp_def, keep] at h
  rw [h]
  cases kind <;> rfl

private theorem installedBodies (e : Env .anon) (cv : CVal .anon) (major rulePrefix : Nat)
    (M : TargetMajor .anon) (xs : List (Ix.Kernel.Expr .anon)) (len : M.ctors.length = xs.length) :
    (tgtStoredRules e.find? (·.constsResolve e) cv major rulePrefix M xs).map (·.rhs) = xs := by
  rw [tgtStoredRules_eq_zipWith]
  generalize M.ctors = cs at len ⊢
  induction cs generalizing xs with
  | nil => cases xs <;> first | rfl | cases len
  | cons c cs ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [List.zipWith_cons_cons, List.map_cons, ih xs (Nat.succ.inj len)]
      rfl

/-- Outside the basis, the generated terms determine the binder data in
the final type and each rule body. `WrapRel` preserves the codomain's
zero-ness predicate at both lambda and Pi binders, while allowing Lean's
domain wrapper consumption and equivalent universe expressions. -/
def RecursorTerms (rb : BlockRead .anon) (before : Env .anon) (F i : Nat)
    (cv : CVal .anon) (major rulePrefix : Nat) (rules : List (RecRule .anon)) : Prop :=
  (∃ kind, basisPinHit rb.bareBlock = some kind ∧
    Ix.Kernel.ConstantInfo.recInfo cv major rulePrefix rules ∈ kind.declsA) ∨
  (basisPinHit rb.bareBlock = none ∧ ∃ p q gs g,
    blockParts? rb.numParams rb.bareBlock = some p ∧
    checkBlockPass (fueledOps .verified F) before p (blockRawRec p) = .ok q ∧
    let e := consBlockCtors q.p.nP q.ctorsAs q.env₁
    checkBlockRec (fueledOps .verified F) e q.p (blockNestedBit q.p.toBlockShape q.kinds)
      q.params q.tbl.toList q.rd q.cls rb.bareBlock q.cvTas = .ok gs ∧
    gs[i]? = some g ∧ cv.name = g.1.name ∧ cv.levelParams = g.1.levelParams ∧
    Semantics.WrapRel e.find? g.1.type cv.type ∧
    Semantics.Forall₂ (Semantics.WrapRel e.find?) g.2.2 (rules.map (·.rhs)))

/-- The final lookup retains the declared recursor indices and ordered
constructor keys and field counts, also when a basis pin supplies the terms. -/
def RecursorLookup (rb : BlockRead .anon) (before env : Env .anon) (F i : Nat)
    (row : CVal .anon × RecCounts × List (RecRule .anon)) : Prop :=
  ∃ cv rules, env.find? row.1.name =
    some (.recInfo cv (recSlot row).2.1 (recSlot row).2.2.1 rules) ∧
    rules.map (fun r => (r.ctor, r.nfields)) = row.2.2.map (fun r => (r.ctor, r.nfields)) ∧
    RecursorTerms rb before F i cv (recSlot row).2.1 (recSlot row).2.2.1 rules

theorem recursorLookup {rb : BlockRead .anon} {b : BlockRecords .anon} {before after env : Env .anon}
    {F i : Nat} {row : CVal .anon × RecCounts × List (RecRule .anon)}
    (installed : BlockInstalled rb b before after env F) (slot : rb.recs[i]? = some row) :
    RecursorLookup rb before env F i row := by
  rcases installed with ⟨kind, hit, _, _, found⟩ | ⟨notPin, p, q, hp, _, pass, _, _, _, _, _, _, recs⟩
  · obtain ⟨cv, counts, rules⟩ := row
    let d : CInfo .anon := .recInfo cv (counts.params + counts.motives + counts.minors +
      counts.indices) (counts.params + counts.motives + counts.minors) rules
    have mem : d ∈ rb.bareBlock := List.mem_append_right _
      (List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot), rfl⟩)
    have hdr := List.mem_map_of_mem (f := recHeader) mem
    rw [pinHeaders hit] at hdr
    obtain ⟨ci, present, he⟩ := List.mem_map.mp hdr
    have lookup := found ci present
    cases ci <;> try contradiction
    simp only [recHeader, d, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨name, rfl, rfl, keys⟩ := he
    simp only [RecursorLookup, ← name]
    exact ⟨_, _, lookup, keys, .inl ⟨kind, hit, present⟩⟩
  · obtain ⟨gs, _, gen, _, _, _, every⟩ := recs
    obtain ⟨g, x, hg, _, checked, _, _, lookup, _, len, rules⟩ := every i row slot
    refine ⟨_, _, lookup, ?_, .inr ⟨notPin, p, q, gs, g, hp, pass, gen, hg, ?terms⟩⟩
    case terms =>
      obtain ⟨name, levels, _, ty, bodies⟩ := (checkStoredRec_inv checked.checked).wrap
      rw [installedBodies _ _ _ _ _ _ (checked.numCtors.symm.trans checked.numBuilt)]
      exact ⟨name, levels, ty, bodies⟩
    apply List.ext_getElem
    · simpa only [List.length_map] using len
    · intro j hj hj'
      rw [List.getElem_map, List.getElem_map]
      obtain ⟨r, hr, key, fields, _⟩ := rules j _ (List.getElem?_eq_getElem
        (by simpa only [List.length_map] using hj'))
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hr
      exact Prod.ext key fields

/-- A physical recursor in the logical stream belongs to an input family.
Its position after sorting selects both the stored side record and the
recursor in the block that the fold checked. -/
def RecursorCoverage (cx : Ctx .anon) (cs : Ingress.Constants)
    (ev : Evidences .anon) (ds : Array (Frontend.WithStored .anon)) (env : Env .anon) : Prop :=
  ∀ a c, (a, c) ∈ cs → ∀ j raw,
    ((j = 0 ∧ c.info = .recr raw) ∨ ∃ ms, c.info = .muts ms ∧ ms[j]? = some (.recr raw)) →
    let ref := ConstRef.member a j
    ∃ entry block ms shape, ∃ i : Nat, ∃ rb b row lps before after F,
      cx.index.recs[ref]? = some entry ∧ (entry.block, block) ∈ cs ∧ block.info = .muts ms ∧
      blockShapeOf cx.index entry.block ms = some shape ∧ shape.recs[i]? = some ref ∧
      BareBlockReadAt cx entry.block block ms shape rb ∧ rb.recs[i]? = some row ∧
      readRecursor cx lps ref entry = .ok row ∧ RecursorReadAt cx lps ref entry row ∧
      storedRecursorAt cx ref = .ok raw ∧ b.recs[i]? = some (recRecordOf raw) ∧
      (.indDecl rb.bareBlock rb.numParams, some b) ∈ ds.toList ∧
      checkDeclU .verified (fueledOps .verified F) ev before
        (.indDecl rb.bareBlock rb.numParams) (some b) = .ok after ∧
      BlockInstalled rb b before after env F ∧ RecursorLookup rb before env F i row

private theorem sameRecursor {cx : Ctx .anon} {a : Address} {c : Ixon.Constant} {j : Nat}
    {rc raw : Ixon.Recursor} {lps : List LevelParam} {entry : RecEntry}
    {row : CVal .anon × RecCounts × List (RecRule .anon)}
    (owner : cx.store a = some c)
    (pos : (j = 0 ∧ c.info = .recr raw) ∨ ∃ ms, c.info = .muts ms ∧ ms[j]? = some (.recr raw))
    (h : RecursorReadAt cx lps (.member a j) entry row)
    (stored : storedRecursorAt cx (.member a j) = .ok rc) : rc = raw := by
  obtain ⟨_, _, _, _, _, _, _, he, hc, hr, hs, _⟩ := h
  cases he
  cases Option.some.inj (hc.symm.trans owner)
  cases Except.ok.inj (hs.symm.trans stored)
  rcases hr with ⟨_, h⟩ | ⟨ms, h, m⟩ <;> rcases pos with ⟨_, hp⟩ | ⟨ms', hp, m'⟩ <;>
    cases h.symm.trans hp
  · rfl
  · cases m.symm.trans m'
    rfl

private theorem recursorCoverage {V : Type u} [SetTheory V]
    {hash : ByteArray → Address} {t : RoleTable} {pre : Prelude .anon}
    {cs : Ingress.Constants} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {ev : Evidences .anon}
    {ds : Array (Frontend.WithStored .anon)} {env : Env .anon} {cfg : Cached.FoldConfig}
    (f : LogicalFidelity V hash t pre cs blobs hint cfg env ev ds)
    (family : ∀ {a c ms}, (streamContext hash t pre cs blobs hint).store a = some c →
      c.info = .muts ms → ms.any (fun | .indc _ => true | _ => false) = true → (a, c) ∈ cs) :
    RecursorCoverage (streamContext hash t pre cs blobs hint) cs ev ds env := by
  intro a c mem j raw pos ref
  obtain ⟨entry, indexed⟩ := f.recursors a c mem j raw pos
  obtain ⟨block, ms, shape, stored, info, inds, atBlock, atRef⟩ := indexedFamily indexed
  have member := family stored info inds
  obtain ⟨_, _, sh, rb, _, b, before, after, F, _, _, hs, _, _, _, bare, _, _, _, rows,
    pair, step, _, _, installed⟩ := f.blocks _ _ _ member info inds
  change (streamContext hash t pre cs blobs hint).index.blocks[entry.block]? = some shape at atBlock
  unfold blockShapeOf at hs
  rw [atBlock] at hs
  cases Option.some.inj hs
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp atRef
  obtain ⟨_, ind, _, _, _, every⟩ := rows
  obtain ⟨e, row, rc, he, slot, read, data, src, side, _⟩ := every i ref hi
  cases Option.some.inj (he.symm.trans indexed)
  cases sameRecursor (f.owner _ _ mem) pos data src
  exact ⟨_, _, _, _, i, _, _, _, _, _, _, _, indexed, member, info,
    by simp [blockShapeOf, atBlock], hi, bare, slot, read, data, src, side, pair, step, installed,
    recursorLookup installed slot⟩

variable {artifact : Ixon.Env} {limits : Limits}

def Run.tierReading (run : Run artifact limits) (cs : Ingress.Constants) : Prop :=
  match run with
  | .logical _ => run.typed = []
  | .tiered receipt =>
    let p := receipt.prepared
    let cx := streamContext Address.admissionHash p.table p.pre cs p.blobs p.hints.lookup
    ∃ tds, readTier cx (partitionTier cs).2 = .ok tds ∧
      ∀ c ∈ receipt.tier, Tier.TypedIn receipt.logical (tds.toList.map Prod.snd) receipt.tier c

/-- The fold and all per-member statements use one decoding in the order
committed by the checked statement. Default preparation covers the original
raw records, including records that do not emit a separate declaration. -/
theorem Checked.fidelity (V : Type u) [SetTheory V] {statement : Statement}
    (checked : Checked statement artifact limits) :
    let run := checked.run
    let p := run.prepared
    Artifact.WholeCoverage artifact limits p ∧
    Authentic Address.admissionHash p.records p.blobs ∧
    Address.admissionHash p.binding.bytes = statement.bindingHash ∧
    Merkle.root (p.records.map Prod.fst).toArray = .ok (some statement.contentRoot) ∧
    ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
      LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
      RecursorCoverage (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup) (run.logicalRecords cs) ev ds run.logicalEnv ∧ run.tierReading cs := by
  obtain ⟨auth, binding⟩ := checked.authentic
  have root := checked.contentRoot
  rcases checked with ⟨run, _⟩
  cases run with
  | logical receipt =>
    obtain ⟨_, t, cs, ev, ds, ht, hd, _, fidelity⟩ := checkUniformWith_fidelity V receipt.checked
    cases Except.ok.inj (ht.symm.trans receipt.complete.admitted)
    exact ⟨receipt.complete, auth, binding, root, cs, ev, ds, hd, fidelity,
      recursorCoverage fidelity ((Run.logical receipt).familyStored hd), rfl⟩
  | tiered receipt =>
    obtain ⟨_, t, pre, cs, ev, ds, ht, hp, hd, fidelity, _, _, _, typed⟩ :=
      checkUniformTieredUsing_fidelity V receipt.checked
    have eq : pre = receipt.prepared.pre := by
      unfold Artifact.Prepared.preludeFor at hp
      split at hp
      · exact (Except.ok.inj hp).symm
      · cases hp
    subst pre
    cases Except.ok.inj (ht.symm.trans receipt.complete.admitted)
    exact ⟨receipt.complete, auth, binding, root, cs, ev, ds, hd, fidelity,
      recursorCoverage fidelity ((Run.tiered receipt).familyStored hd), typed⟩

end Ix.HostAdmission
