import IxCK.Kernel.Admission.BlockFidelity
import IxCK.Kernel.Admission.TheoremAt
import IxCK.Kernel.Verify.Rules.AnnotBridge

/-! # The statement and proof at a requested theorem address

A declaration is named either by its own record or by a definition projection
into a mutual block. In the latter case the address identifies the physical
slot even if the checker schedules that member at a different position.
-/

namespace Ix.Kernel.Admission

open Reader

variable {records : Records} {limits : Limits}
  {subject owner : Address} {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}
  {cs logical : Ingress.Constants} {hash : ByteArray → Address} {binding : Binding}
  {t : RoleTable} {pre : Prelude .anon} {blobs : Ingress.Blobs}
  {hint : ConstRef Address → Option ReducibilityHint} {env : Env .anon}

/-- The record at an address decodes canonically within the admission limits. -/
def OpensRecord (records : Records) (limits : Limits) (a : Address) (c : Ixon.Constant) : Prop :=
  ∃ b, (a, b) ∈ records ∧
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes b = .ok c

/-- A projection requires two openings. Its index refers to a definition
in its owner's original member array. -/
inductive TheoremOpening (records : Records) (limits : Limits) :
    Address → Ixon.Constant → Address → Ixon.Constant → Nat → Ixon.Definition → Prop where
  | single {a c d} (found : OpensRecord records limits a c) (info : c.info = .defn d)
      (kind : d.kind = .thm) : TheoremOpening records limits a c a c 0 d
  | projected {a target c p ms d}
      (found : OpensRecord records limits a target) (proj : target.info = .dPrj p)
      (block : OpensRecord records limits p.block c)
      (info : c.info = .muts ms) (slot : ms[p.idx.toNat]? = some (.defn d))
      (kind : d.kind = .thm) :
      TheoremOpening records limits a target p.block c p.idx.toNat d

private theorem readAt {rs : Records} (read : RecordsRead limits rs cs)
    {b : ByteArray} (mem : (owner, b) ∈ rs)
    (decoded : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes b = .ok c) :
    (owner, c) ∈ cs := by
  induction read with
  | nil => cases mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with same | tail
    · cases same
      cases Except.ok.inj (decoded.symm.trans
        ((Ixon.Verify.Canonical.deConstant_reads_iff ..).mpr head))
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail)

/-- The tier accepts definition members only with kind `defn`. -/
private theorem tierMember_kind {cx : Ctx .anon} {mr : MemberReader .anon} {ref : ConstRef Address}
    {s : Ix.DefinitionSafety} {out}
    (h : tierMember cx mr ref s d = .ok out) : d.kind = .defn := by
  cases k : d.kind <;> cases hs : (d.safety == s) <;>
    simp [tierMember, k, hs, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h ⊢ <;> cases h

private theorem loop_all {α σ ε : Type} {xs : Array α} {acc out : σ}
    {f : α → σ → Except ε (ForInStep σ)} (h : forIn xs acc f = .ok out)
    (P : α → Prop)
    (step : ∀ x z r, f x z = .ok r → (∃ z', r = .yield z') ∧ P x) :
    ∀ x ∈ xs, P x := by
  rw [← Array.forIn_toList] at h
  simp only [← Array.mem_toList_iff]
  generalize xs.toList = items at h ⊢
  induction items generalizing acc with
  | nil => simp
  | cons x tail ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, first, rest⟩ := bind_ok h
    obtain ⟨⟨next, rfl⟩, valid⟩ := step x acc r first
    intro y mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact valid
    · exact ih rest _ later

private theorem tierRecord_not_theorem {cx : Ctx .anon} {out}
    (read : readTierRecord cx owner c = .ok out) (slot : DefinitionAt c i d) (kind : d.kind = .thm) :
    False := by
  cases slot with
  | single info =>
    simp only [readTierRecord, info, kind] at read
    split at read
    case h_2 => cases read
    split at read
    · rename_i bad
      cases bad
    obtain ⟨_, h, _⟩ := bind_ok read
    have := tierMember_kind h
    simp [kind] at this
  | @member ms _ _ info atIndex =>
    simp only [readTierRecord, info] at read
    split at read
    case h_2 => cases read
    split at read
    case h_2 => cases read
    obtain ⟨_, loop, _⟩ := bind_ok read
    have all := loop_all loop (fun x => ∀ e, x.1 = .defn e → e.kind = .defn) (by
      rintro ⟨m, k⟩ acc result step
      split at step
      · rename_i e eq
        obtain ⟨_, ok, ret⟩ := bind_ok step
        cases ret
        refine ⟨⟨_, rfl⟩, ?_⟩
        intro v hv
        cases eq.symm.trans hv
        exact tierMember_kind ok
      · cases step)
    have hm : (Ixon.MutConst.defn d, i) ∈ ms.zipIdx := by
      rw [← Array.mem_toList_iff, Array.toList_zipIdx]
      exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using atIndex)
    have eq := all _ hm d rfl
    simp [kind] at eq

/-- Every row occurs in the logical stream or the successful typing-tier read. -/
private theorem logical_or_tier {cx : Ctx .anon}
    (partition : logical = cs ∨ logical = (partitionTier cs).1 ∧
      ∃ tds, readTier cx (partitionTier cs).2 = .ok tds)
    (mem : (owner, c) ∈ cs) :
    (owner, c) ∈ logical ∨ ∃ out, readTierRecord cx owner c = .ok out := by
  rcases partition with rfl | ⟨rfl, _, read⟩
  · exact .inl mem
  · suffices (owner, c) ∈ (partitionTier cs).1 ∨
        ∃ j, (j, owner, c) ∈ (partitionTier cs).2 by
      rcases this with ok | ⟨j, hj⟩
      · exact .inl ok
      unfold readTier at read
      obtain ⟨_, loop, _⟩ := bind_ok read
      have all := loop_all loop (fun t => ∃ result,
        readTierRecord cx t.2.1 t.2.2 = .ok result) (by
          rintro ⟨_, a, record⟩ acc result step
          dsimp only at step
          split at step
          · cases step
          · rename_i eq
            cases step
            exact ⟨⟨_, rfl⟩, _, eq⟩
          · rename_i eq
            cases step
            exact ⟨⟨_, rfl⟩, _, eq⟩)
      obtain ⟨_, one⟩ := all _ hj
      exact .inr ⟨_, one⟩
    unfold partitionTier
    dsimp only [Id.run, bind, pure]
    generalize forIn (m := Id) cs _ _ = owners
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    have item : ((owner, c), j) ∈ cs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
    generalize cs.zipIdx = xs at item ⊢
    generalize (#[], #[]) = acc
    suffices (owner, c) ∈ acc.1 ∨ (j, owner, c) ∈ acc.2 ∨ ((owner, c), j) ∈ xs → _
      from this (.inr (.inr item))
    clear item
    induction xs generalizing acc with
    | nil =>
      rintro (h | h | h)
      · exact .inl (Array.mem_toList_iff.mpr h)
      · exact .inr ⟨j, h⟩
      · cases h
    | cons x xs ih =>
      rw [List.forIn_cons]
      obtain ⟨⟨a, row⟩, n⟩ := x
      dsimp only
      split
      · intro h
        apply ih (acc.1, acc.2.push (n, a, row))
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl (Array.mem_push.mpr (.inl h)))
        · rcases List.mem_cons.mp h with eq | later
          · cases eq; exact .inr (.inl (Array.mem_push.mpr (.inr rfl)))
          · exact .inr (.inr later)
      · intro h
        apply ih (acc.1.push (a, row), acc.2)
        rcases h with h | h | h
        · exact .inl (Array.mem_push.mpr (.inl h))
        · exact .inr (.inl h)
        · rcases List.mem_cons.mp h with eq | later
          · cases eq; exact .inl (Array.mem_push.mpr (.inr rfl))
          · exact .inr (.inr later)

private theorem projection_tables {V : Type u} [SetTheory V] {ev ds}
    (fidelity : LogicalFidelity V hash t pre logical blobs hint limits.fold env ev ds)
    (partition : logical = cs ∨ logical = (partitionTier cs).1 ∧
      ∃ tds, readTier (streamContext hash t pre cs blobs hint) (partitionTier cs).2 = .ok tds)
    (mem : (subject, target) ∈ cs)
    {p} (proj : target.info = .dPrj p) : emptyTables target = true := by
  cases h : emptyTables target with
  | true => rfl
  | false =>
    have none : ∀ s, resolveSource s subject target = none := by
      intro s
      simp [resolveSource, proj, h, guard]
    rcases logical_or_tier partition mem with inLogical | ⟨_, tiered⟩
    · obtain ⟨_, _, _, _, _, _, _, hw, _⟩ := readUniform_spec fidelity.read
      obtain ⟨_, reads, _, _⟩ := readStreamBareWithStored_spec hw
      obtain ⟨_, _, read, _⟩ := reads.mem_input inLogical
      simp only [readRecordBare, readRecord, proj, none] at read
      cases read
    · simp only [readTierRecord, proj, none] at tiered
      cases tiered

private theorem TheoremOpening.facts
    (slot : TheoremOpening records limits subject target owner c i d) :
    OpensRecord records limits subject target ∧ OpensRecord records limits owner c ∧
    DefinitionAt c i d ∧ d.kind = .thm ∧
    ((∀ p, target.info = .dPrj p → emptyTables target = true) →
      ∀ store : Store, store owner = some c →
        resolveSource store subject target = some (.member owner i)) := by
  cases slot with
  | single found info kind =>
    exact ⟨found, found, .single info, kind, fun _ _ _ => by simp [resolveSource, info]⟩
  | projected found proj block info atIndex kind =>
    refine ⟨found, block, .member info atIndex, kind, ?_⟩
    intro valid store hold
    have tables := valid _ proj
    simp [resolveSource, proj, tables, hold, info, atIndex, guard]

/-- The physical slot determines the key, statement and proof. The prefix
fixes the projection rewrite before the verified declaration check. -/
def TheoremReading (V : Type u) [SetTheory V] (cx : Ctx .anon) (start : State .anon)
    (logical : Ingress.Constants) (env : Env .anon) (ev : Evidences .anon)
    (ds : Array (Frontend.WithStored .anon)) (subject : Address) (target : Ixon.Constant)
    (owner : Address) (c : Ixon.Constant) (i : Nat) (d : Ixon.Definition) : Prop :=
  resolveSource cx.store subject target = some (.member owner i) ∧
  ∃ left right st prior stored name declared raw before after F ty proof,
    let lps := singletonLps d.lvls
    let cv : CVal .anon := ⟨name, lps, declared⟩
    let effective := (projRewrite st cv raw).getD raw
    let decl := Declaration.thmDecl cv effective
    logical = left ++ (owner, c) :: right ∧
    StoredStreamRead (readRecordBare cx) start left st prior stored ∧
    cx.memberKey (.member owner i) = .ok name ∧
    (definitionMemberReader cx owner c).read d.typ = .ok declared ∧
    (definitionMemberReader cx owner c).read d.value = .ok raw ∧
    (decl, none) ∈ ds.toList ∧
    checkDeclU .verified (fueledOps .verified F) ev before decl none = .ok after ∧
    Cached.PushChain Env.empty (mkFEnv before) ∧ Cached.PushChain after (mkFEnv env) ∧
    Semantics.ConstantValRun .verified F before cv ty ∧
    Semantics.ValueFrontRun .verified F before cv effective ty proof ∧
    AnnotOf declared ty ∧ AnnotOf effective proof ∧
    BinderFidelity before F 0 ty ∧ BinderFidelity before F 0 proof ∧
    (∃ sort u, inferTypeCore .verified before F 0 ty = .ok sort ∧
      ensureSortCore .verified before F 0 sort = .ok u ∧ Level.isEquiv u .zero = some true) ∧
    env.find? name = some (.thmInfo ⟨name, lps, ty⟩ effective) ∧
    TheoremAt V env name lps declared effective

private theorem checkedMember {V : Type u} [SetTheory V] {ev ds cfg}
    (fidelity : LogicalFidelity V hash t pre logical blobs hint cfg env ev ds)
    (mem : (owner, c) ∈ logical) (pos : DefinitionAt c i d) (kind : d.kind = .thm)
    (resolved : resolveSource (streamContext hash t pre logical blobs hint).store subject target =
      some (.member owner i)) :
    TheoremReading V (streamContext hash t pre logical blobs hint) pre.state
      logical env ev ds subject target owner c i d := by
  refine ⟨resolved, ?_⟩
  obtain ⟨m, values⟩ := fidelity.values
  obtain ⟨left, right, st, prior, stored, _, decl, _, _, name, declared, raw, before, after, F,
    order, pre, _, _, _, key, typ, value, inFold, step, chain, post, asDecl, installed⟩ :=
    values owner c i d mem pos
  rw [kind] at asDecl installed
  cases asDecl
  rcases installed with ⟨bad, _⟩ | ⟨ty, proof, ht, hv, atype, aval, bt, bv, found, prop⟩
  · cases bad
  refine ⟨left, right, st, prior, stored, name, declared, raw, before, after, F, ty, proof,
    order, pre, key, typ, value, inFold, step, chain, post, ht, hv, atype, aval, bt, bv, prop, found, ?_⟩
  exact theoremAt_of_lookup m.model found
    (Rules.annotateCore_bridge ht.2.2.2.2.2.2.1) (Rules.annotateCore_bridge hv.2.2.1) (.inl rfl)

/-- Authentication covers the full stream before any tier partition.
Every accepted theorem passes the logical fold. -/
theorem LogicalFidelity.theoremAt {V : Type u} [SetTheory V] {ev ds}
    (fidelity : LogicalFidelity V hash t pre logical blobs hint limits.fold env ev ds)
    (auth : Authentic hash records blobs)
    (decoded : decodeRecords limits records = .ok cs)
    (partition : logical = cs ∨ logical = (partitionTier cs).1 ∧
      ∃ tds, readTier (streamContext hash t pre cs blobs hint) (partitionTier cs).2 = .ok tds)
    (opening : TheoremOpening records limits subject target owner c i d) :
    subject = hash (Ixon.serConstant target) ∧ owner = hash (Ixon.serConstant c) ∧
    (subject, target) ∈ cs ∧ (owner, c) ∈ logical ∧
    TheoremReading V (streamContext hash t pre logical blobs hint) pre.state
      logical env ev ds subject target owner c i d := by
  have read := (decodeRecords_ok_iff ..).mp decoded
  have hashed := read.hashed auth.1
  obtain ⟨⟨_, selected, openTarget⟩, ⟨_, parent, openParent⟩, pos, kind, resolveAt⟩ := opening.facts
  have here := readAt read selected openTarget
  have mem := readAt read parent openParent
  rcases logical_or_tier partition mem with inLogical | ⟨_, one⟩
  case inr => exact (tierRecord_not_theorem one pos kind).elim
  refine ⟨hashed _ here, hashed _ mem, here, inLogical,
    checkedMember fidelity inLogical pos kind ?_⟩
  exact resolveAt (fun _ => projection_tables fidelity partition here) _
    (fidelity.owner owner c inLogical)

/-- A direct strict kernel admission binds a requested theorem address
to a checked proof and inhabited statement in its returned environment. -/
theorem checkUniformWith_theoremAt (V : Type u) [SetTheory V]
    (accepted : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    (opening : TheoremOpening records limits subject target owner c i d) :
    Authentic hash records blobs ∧
    subject = hash (Ixon.serConstant target) ∧ owner = hash (Ixon.serConstant c) ∧
    ∃ t cs ev ds, admitBinding hash binding = .ok t ∧ decodeRecords limits records = .ok cs ∧
      prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      (subject, target) ∈ cs ∧ (owner, c) ∈ cs ∧
      LogicalFidelity V hash t pre cs blobs hint limits.fold env ev ds ∧
      TheoremReading V (streamContext hash t pre cs blobs hint) pre.state
        cs env ev ds subject target owner c i d := by
  obtain ⟨auth, t, cs, ev, ds, ht, decoded, prepared, fidelity⟩ :=
    checkUniformWith_fidelity V accepted
  obtain ⟨hs, ho, here, mem, reading⟩ := fidelity.theoremAt auth decoded (.inl rfl) opening
  exact ⟨auth, hs, ho, t, cs, ev, ds, ht, decoded, prepared, here, mem, fidelity, reading⟩

/-- Tiered admission also places the theorem in the logical environment,
independently of which other records need the typing tier. -/
theorem checkUniformTieredUsing_theoremAt (V : Type u) [SetTheory V]
    {prelude : RoleTable → Except String (Prelude .anon)} {ts : List (Tier.TierConst .anon)}
    (accepted : checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts))
    (opening : TheoremOpening records limits subject target owner c i d) :
    Authentic hash records blobs ∧
    subject = hash (Ixon.serConstant target) ∧ owner = hash (Ixon.serConstant c) ∧
    ∃ t pre cs ev ds, admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok cs ∧
      (subject, target) ∈ cs ∧ (owner, c) ∈ (partitionTier cs).1 ∧
      LogicalFidelity V hash t pre (partitionTier cs).1 blobs hint limits.fold env ev ds ∧
      TheoremReading V (streamContext hash t pre (partitionTier cs).1 blobs hint) pre.state
        (partitionTier cs).1 env ev ds subject target owner c i d := by
  obtain ⟨auth, t, pre, cs, ev, ds, ht, hp, decoded, fidelity, _, _, _, tds, read, _⟩ :=
    checkUniformTieredUsing_fidelity V accepted
  obtain ⟨hs, ho, here, mem, reading⟩ :=
    fidelity.theoremAt auth decoded (.inr ⟨rfl, tds, read⟩) opening
  exact ⟨auth, hs, ho, t, pre, cs, ev, ds, ht, hp, decoded, here, mem, fidelity, reading⟩

/-- A missing projection can still identify a member by the hash of the
projection writer's output. The owner record and its physical index are
explicit, so this identification needs no collision assumption. -/
structure OmittedTheorem (hash : ByteArray → Address) (records : Records) (limits : Limits)
    (subject : Address) (target : Ixon.Constant) (owner : Address) (c : Ixon.Constant)
    (i : Nat) (d : Ixon.Definition) : Prop where
  absent : subject ∉ records.map Prod.fst
  block : OpensRecord records limits owner c
  member : ∃ ms, c.info = .muts ms ∧ ms[i]? = some (.defn d)
  kind : d.kind = .thm
  written : Egress.writeProjection .definition (.member owner i) = .ok target
  address : subject = hash (Ixon.serConstant target)

private theorem omittedReading {V : Type u} [SetTheory V] {ev ds}
    (fidelity : LogicalFidelity V hash t pre logical blobs hint limits.fold env ev ds)
    (auth : Authentic hash records blobs)
    (decoded : decodeRecords limits records = .ok cs)
    (partition : logical = cs ∨ logical = (partitionTier cs).1 ∧
      ∃ tds, readTier (streamContext hash t pre cs blobs hint) (partitionTier cs).2 = .ok tds)
    (opening : OmittedTheorem hash records limits subject target owner c i d) :
    owner = hash (Ixon.serConstant c) ∧ subject ∉ cs.map Prod.fst ∧ (owner, c) ∈ logical ∧
    let cx := streamContext hash t pre logical blobs hint
    cx.reconstruct (.member owner i) = some subject ∧
    TheoremReading V cx pre.state logical env ev ds subject target owner c i d := by
  have read := (decodeRecords_ok_iff ..).mp decoded
  obtain ⟨absent, ⟨_, parent, openParent⟩, ⟨ms, info, idx⟩, kind, written, address⟩ := opening
  have mem := readAt read parent openParent
  have pos := DefinitionAt.member info idx
  rcases logical_or_tier partition mem with inLogical | ⟨_, one⟩
  case inr => exact (tierRecord_not_theorem one pos kind).elim
  rw [read.keys] at absent
  have hold := fidelity.owner owner c inLogical
  refine ⟨read.hashed auth.1 _ mem, absent, inLogical, ?_, checkedMember fidelity inLogical pos kind ?_⟩
  · change projectionAddress hash (streamContext hash t pre logical blobs hint).store
      (.member owner i) = some subject
    simp [projectionAddress, hold, info, idx, written, address, Except.toOption]
  · cases Egress.writeProjection_reading written
    simp [resolveSource, emptyTables, hold, info, idx, guard]

theorem checkUniformWith_omittedTheoremAt (V : Type u) [SetTheory V]
    (accepted : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    (opening : OmittedTheorem hash records limits subject target owner c i d) :
    Authentic hash records blobs ∧
    owner = hash (Ixon.serConstant c) ∧
    ∃ t cs ev ds, admitBinding hash binding = .ok t ∧ decodeRecords limits records = .ok cs ∧
      prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      subject ∉ cs.map Prod.fst ∧ (owner, c) ∈ cs ∧
      LogicalFidelity V hash t pre cs blobs hint limits.fold env ev ds ∧
      let cx := streamContext hash t pre cs blobs hint
      cx.reconstruct (.member owner i) = some subject ∧
      TheoremReading V cx pre.state cs env ev ds subject target owner c i d := by
  obtain ⟨auth, t, cs, ev, ds, ht, decoded, prepared, fidelity⟩ :=
    checkUniformWith_fidelity V accepted
  obtain ⟨ho, here, mem, reading⟩ := omittedReading fidelity auth decoded (.inl rfl) opening
  exact ⟨auth, ho, t, cs, ev, ds, ht, decoded, prepared, here, mem, fidelity, reading⟩

theorem checkUniformTieredUsing_omittedTheoremAt (V : Type u) [SetTheory V]
    {prelude : RoleTable → Except String (Prelude .anon)} {ts : List (Tier.TierConst .anon)}
    (accepted : checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts))
    (opening : OmittedTheorem hash records limits subject target owner c i d) :
    Authentic hash records blobs ∧
    owner = hash (Ixon.serConstant c) ∧
    ∃ t pre cs ev ds, admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok cs ∧
      subject ∉ cs.map Prod.fst ∧ (owner, c) ∈ (partitionTier cs).1 ∧
      LogicalFidelity V hash t pre (partitionTier cs).1 blobs hint limits.fold env ev ds ∧
      let cx := streamContext hash t pre (partitionTier cs).1 blobs hint
      cx.reconstruct (.member owner i) = some subject ∧
      TheoremReading V cx pre.state (partitionTier cs).1 env ev ds subject target owner c i d := by
  obtain ⟨auth, t, pre, cs, ev, ds, ht, hp, decoded, fidelity, _, _, _, tds, read, _⟩ :=
    checkUniformTieredUsing_fidelity V accepted
  obtain ⟨ho, here, mem, reading⟩ :=
    omittedReading fidelity auth decoded (.inr ⟨rfl, tds, read⟩) opening
  exact ⟨auth, ho, t, pre, cs, ev, ds, ht, hp, decoded, here, mem, fidelity, reading⟩

end Ix.Kernel.Admission

#guard_kernel_axioms Ix.Kernel.Admission.LogicalFidelity.theoremAt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_theoremAt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsing_theoremAt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_omittedTheoremAt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsing_omittedTheoremAt [propext, Classical.choice, Quot.sound]
