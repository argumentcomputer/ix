import Ix.Cert.CompileCorrectProof
import Ix.Cert.AcceptedKeys
import Ix.Cert.RecordTransfer
import Ix.HostAdmission.TheoremConsumer
import Ix.IxVM.Consistency.Keys

/-! # A compiled theorem in a checked host artifact

The compiler's reference fold and the host's uniform fold can process
different streams. A selected singleton needs only its own bytes, its
address and the references and literal blobs of that record. The installed
statements can differ in binder metadata, and each reader applies its own
projection rewrite to the common raw proof.
-/

namespace Ix.Cert.UniformTheorem

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission Ix.RoleBinding Ix.HostAdmission
open IxVM.Consistency (keyOf keyOf_cases)

open private Ix.HostAdmission.runInput Ix.HostAdmission.preludeSource from Ix.HostAdmission.FamilyRecords

variable {a : Address} {c : Ixon.Constant} {d : Ixon.Definition} {t : RoleTable}
  {pre : Prelude .anon} {cs : Ingress.Constants} {blobs : Ingress.Blobs}
  {hint : ConstRef Address → Option ReducibilityHint} {artifact : Ixon.Env}
  {limits : Limits} {statement : Statement}

private def AtHashes (store : Store) : Prop :=
  ∀ a c, store a = some c → a = Address.admissionHash (Ixon.serConstant c)

private theorem keyAt {cx : Ctx .anon} (roles : cx.roles = bindingsOf cx.store t)
    (checked : t.check = .ok ()) {r : ConstRef Address}
    (resolved : resolve cx.store a = some r)
    (unique : ∀ a', resolve cx.store a' = some r → a' = a) :
    cx.keyAt a = .ok (keyOf t a) := by
  rw [Ctx.keyAt_eq_ok, roles]
  rcases keyOf_cases t a with ⟨hk, free⟩ | ⟨role, bound, hk⟩
  · have absent := ReadingKeys.bindings_unbound (t := t) free unique
    simp [keyOfAddress, resolved, absent, hk, Mode.addressId?]
  · have hit := ReadingKeys.bindings_bound checked bound resolved unique
    simp [keyOfAddress, resolved, hit, hk]

private theorem keys (auth : AtHashes (streamContext Address.admissionHash t pre cs blobs hint).store)
    (checked : t.check = .ok ()) :
    ∀ x k, (streamContext Address.admissionHash t pre cs blobs hint).keyAt x = .ok k →
      k = keyOf t x := by
  intro x k found
  obtain ⟨_, resolved, _⟩ := Ctx.keyAt_ok found
  exact Except.ok.inj (found.symm.trans
    (keyAt rfl checked resolved (fun _ h => ReadingKeys.resolve_inj auth h resolved)))

private theorem logical_mem (run : Run artifact limits)
    (found : (a, c) ∈ run.logicalRecords cs) : (a, c) ∈ cs := by
  cases run with
  | logical => exact found
  | tiered =>
    change (a, c) ∈ (partitionTier cs).1 at found
    unfold partitionTier at found
    dsimp only [Id.run, bind, pure] at found
    generalize forIn (m := Id) cs _ _ = owners at found
    have initial : ∀ x ∈ cs.zipIdx, x.1 ∈ cs := by
      intro p hp
      exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    generalize cs.zipIdx = xs at initial found
    generalize eq : (#[], #[]) = acc at found
    have old : ∀ x ∈ acc.1, x ∈ cs := by rw [← eq]; simp
    clear eq
    induction xs generalizing acc with
    | nil => exact old _ (Array.mem_toList_iff.mp found)
    | cons x xs ih =>
      rw [List.forIn_cons] at found
      obtain ⟨⟨addr, row⟩, i⟩ := x
      dsimp only at found
      have later := fun y hy => initial y (List.mem_cons_of_mem _ hy)
      generalize (isTierInfo row.info || _) = tag at found
      cases tag with
      | true => exact ih later (acc.1, acc.2.push (i, addr, row)) found old
      | false =>
        apply ih later (acc.1.push (addr, row), acc.2) found
        intro y hy
        rcases Array.mem_push.mp hy with mem | rfl
        · exact old y mem
        · exact initial _ List.mem_cons_self

private theorem host_store (checked : Checked statement artifact limits)
    (decoded : decodeRecords limits checked.run.prepared.records = .ok cs) :
    let p := checked.run.prepared
    AtHashes (streamContext Address.admissionHash p.table p.pre (checked.run.logicalRecords cs)
      p.blobs p.hints.lookup).store := by
  intro p x row hr
  have all := ((decodeRecords_ok_iff ..).mp decoded).hashed checked.authentic.1.1
  apply all (x, row)
  rcases ReadingKeys.context_store hr with mem | fallback
  · exact logical_mem checked.run mem
  · obtain ⟨input, prep, eq⟩ := Ix.HostAdmission.runInput checked.run
    obtain ⟨_, _, _, _, _, _, order⟩ := Artifact.prepareRecords_wholeEnv prep
    dsimp only [p] at fallback
    rw [← eq] at decoded fallback
    cases Except.ok.inj ((Artifact.prepareRecordsAt_reading order).symm.trans decoded)
    exact (Ix.HostAdmission.preludeSource order fallback).1

private theorem singleton_key {cx : Ctx .anon} (checked : t.check = .ok ())
    (roles : cx.roles = bindingsOf cx.store t) (auth : AtHashes cx.store)
    (stored : cx.store a = some c) (info : c.info = .defn d) :
    cx.memberKey (.member a 0) = .ok (keyOf t a) ∧ cx.keyAt a = .ok (keyOf t a) := by
  rw [BlockContext.closure_memberKey auth stored (by simp [BlockContext.lone, info])]
  have resolved : resolve cx.store a = some (.member a 0) := by
    simp [resolve, stored, resolveSource, info]
  have key := keyAt roles checked resolved (fun _ h => ReadingKeys.resolve_inj auth h resolved)
  exact ⟨key, key⟩

/-- Finite sources of different readings of a single record. The tables
are compared at the selected address and the addresses in its reference
table. A blob matters only if both contexts supply one there. -/
def InputMismatch (t t' : RoleTable) (a : Address) (c : Ixon.Constant)
    (cx cx' : Ctx .anon) : Prop :=
  keyOf t a ≠ keyOf t' a ∨
  (∃ x ∈ c.refs, keyOf t x ≠ keyOf t' x) ∨
  ∃ x ∈ c.refs, ∃ b b', cx.blob x = some b ∧ cx'.blob x = some b' ∧ b ≠ b'

private theorem agree {t' : RoleTable} {cx cx' : Ctx .anon}
    (checked : t.check = .ok ())
    (one : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x)
    (two : ∀ x k, cx'.keyAt x = .ok k → k = keyOf t' x)
    (key : cx.memberKey (.member a 0) = .ok (keyOf t a))
    (key' : cx'.memberKey (.member a 0) = .ok (keyOf t' a))
    (same : ¬InputMismatch t t' a c cx cx') {expr : Ixon.Expr} {v w : CExpr .anon}
    (read : (definitionReader cx a c d).read expr = .ok v)
    (read' : (definitionReader cx' a c d).read expr = .ok w) : v = w := by
  let store : Store := fun _ => some BlockRefs.anyRecord
  let both : Ctx .anon := {
    store, roles := bindingsOf store t, index := {}, blob := fun x => cx.blob x <|> cx'.blob x }
  have total : ∀ x, both.keyAt x = .ok (keyOf t x) := by
    intro x
    apply keyAt (r := .member x 0) rfl checked rfl
    intro y h
    change some (ConstRef.member y 0) = some (.member x 0) at h
    cases h
    rfl
  have first : RecordTransfer.RefsLe c cx both := by
    constructor
    · intro x _ k hk
      rw [one x k hk]
      exact total x
    · intro x _ b h
      simp [both, h]
  have second : RecordTransfer.RefsLe c cx' both := by
    constructor
    · intro x hx k hk
      have eq : keyOf t x = keyOf t' x := by
        by_contra bad
        exact same (.inr (.inl ⟨x, hx, bad⟩))
      rw [two x k hk, ← eq]
      exact total x
    · intro x hx b hb
      cases h : cx.blob x with
      | none => simp [both, h, hb]
      | some v =>
        have eq : v = b := by
          by_contra bad
          exact same (.inr (.inr ⟨x, hx, v, b, h, hb, bad⟩))
        simp [both, h, eq]
  have eq : keyOf t a = keyOf t' a := by
    by_contra bad
    exact same (.inl bad)
  simp only [definitionReader, key, key', ← eq] at read read'
  exact Except.ok.inj ((RecordTransfer.read_le first _ _ _ read).symm.trans
    (RecordTransfer.read_le second _ _ _ read'))

private theorem reference_install {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {old : Env .anon} {cv : CVal .anon} {value : CExpr .anon}
    (ref : Cached.AcceptsRef .verified ev ds.toList old)
    (mem : Declaration.thmDecl cv value ∈ ds) :
    ∃ ty, old.find? cv.name = some (.thmInfo ⟨cv.name, cv.levelParams, ty⟩ value) ∧
      AnnotOf cv.type ty := by
  have find := AcceptedKeys.find_mem ref
  obtain ⟨F, accepted⟩ := ref
  obtain ⟨before, after, step, keeps⟩ := SourceInstalls.foldlM_steps (mode := .verified)
    (ops := fueledOps .verified F) ev ds.toList Env.empty old accepted _ (Array.mem_toList_iff.mpr mem)
  have run := Semantics.checkDeclRun_ofEnvFactsE step
  simp only [Semantics.DeclRun, Semantics.DeclThmRun] at run
  obtain ⟨ty, proof, header, _, _, eq⟩ := run
  obtain ⟨_, _, _, _, bound, closed, annotated, _⟩ := header
  exact ⟨ty, find (.thmInfo ⟨cv.name, cv.levelParams, ty⟩ value)
    (keeps _ (by rw [eq]; exact List.mem_cons_self)),
    annotateCore_annotOf F annotated bound (Expr.WScoped.of_not_hasFvar closed).fvarsBelow⟩

private theorem exact_row {referenceLimits : Limits} {records : Records}
    {bytes : ByteArray}
    (read : RecordsRead referenceLimits records cs)
    (mem : (a, bytes) ∈ records)
    (decoded : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes bytes = .ok c) :
    (a, c) ∈ cs := by
  obtain ⟨row, present, wf, enc⟩ := ReadingKeys.recordsRead_mem read mem
  have exactRead := Ixon.Verify.deConstantExact_serConstant row wf
  rw [enc] at exactRead
  have bounded := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decoded).1
  have canonical := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _ bounded).2.2
  cases Except.ok.inj (exactRead.symm.trans canonical)
  exact present

/-- The reference reader's state before the selected record. -/
def ReferencePrefix (ixe : Ixon.Env) (t : RoleTable) (rl : Limits) (order : List Address)
    (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) (st : State .anon) : Prop :=
  ∃ pre left right ds, preludeFor t = .ok pre ∧
    decodeRecords rl (recordsOf ixe order) = .ok (left ++ (a, c) :: right) ∧
    StreamRead cx pre.state left st ds

private theorem at_record {cx : Ctx .anon} {start stop : State .anon} {out : Array (CDecl .anon)}
    (read : StreamRead cx start cs stop out) (mem : (a, c) ∈ cs) :
    ∃ left right st ds r, cs = left ++ (a, c) :: right ∧ StreamRead cx start left st ds ∧
      readRecord cx st a c = .ok r ∧ ∀ decl ∈ r.decls, decl ∈ out := by
  induction read with
  | nil => cases mem
  | @cons st _ addr row r rest decls first _ ih =>
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact ⟨[], rest, st, #[], r, rfl, .nil, first, fun _ hd => Array.mem_append_left _ hd⟩
    · obtain ⟨left, right, s, ds, r', rfl, prior, current, sub⟩ := ih later
      exact ⟨(addr, row) :: left, right, s, _, r', rfl, .cons first prior, current,
        fun decl hd => Array.mem_append_right _ (sub decl hd)⟩

private theorem reference {ixe : Ixon.Env} {order : List Address} {b : Binding}
    {S : Address → Prop} {rl : Limits} {old : Env .anon} {cx : Ctx .anon}
    (table : defaultTable = .ok t) (bound : defaultBinding = .ok b)
    (fallback : RoleClosure.FallbackHashed)
    (accepted : IxonAcceptsRef b rl ixe S order old)
    (context : admissionContext b rl ixe order = some cx)
    (seed : S a) (opened : DecodedAt ixe limits a c)
    (info : c.info = .defn d) (kind : d.kind = .thm) :
    (∀ x k, cx.keyAt x = .ok k → k = keyOf t x) ∧
    cx.keyAt a = .ok (keyOf t a) ∧ cx.memberKey (.member a 0) = .ok (keyOf t a) ∧
    ∃ st declared raw ty,
      ReferencePrefix ixe t rl order cx a c st ∧
      (definitionReader cx a c d).read d.typ = .ok declared ∧
      (definitionReader cx a c d).read d.value = .ok raw ∧
      AnnotOf declared ty ∧
      let cv : CVal .anon := ⟨keyOf t a, singletonLps d.lvls, declared⟩
      old.find? (keyOf t a) = some (.thmInfo ⟨cv.name, cv.levelParams, ty⟩
        ((projRewrite st cv raw).getD raw)) := by
  obtain ⟨closure, tA, pre, ev, ds, admitted, hpre, prepared, run⟩ := accepted
  obtain rfl := ReadingKeys.admitBinding_default table bound admitted
  obtain ⟨t', rows, decls, unique, auth, ht, decoded, reading, rfl⟩ :=
    ReadingKeys.prepareWith_stages prepared
  cases Except.ok.inj (ht.symm.trans admitted)
  have hctx := ReadingKeys.admissionContext_eq (ixe := ixe) (order := order) admitted hpre decoded
  cases Option.some.inj (context.symm.trans hctx)
  have read := (decodeRecords_ok_iff ..).mp decoded
  obtain ⟨lc, existsRow, decode⟩ := opened
  have present : ixe.consts.contains a = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, existsRow]
    rfl
  have mem : (a, lc.rawBytes) ∈ recordsOf ixe order :=
    List.mem_filterMap.mpr ⟨a, (closure.complete a).mpr (.seed seed present), by
      simp only [Std.HashMap.get?_eq_getElem?, existsRow, Option.map_some]⟩
  have pos := exact_row read mem decode
  let ctx := streamContext Address.admissionHash tA pre rows (blobsOf ixe order) (hintsOf ixe)
  have store : AtHashes ctx.store :=
    fun _ _ h => ReadingKeys.context_authentic fallback hpre auth read h
  have stored : ctx.store a = some c :=
    ReaderClosureKeys.context_input tA rows.toArray (pre.records ++ pre.evidence)
      (blobsOf ixe order) pre.blobs (hintsOf ixe) (projectionAddress Address.admissionHash)
      (by rw [List.toList_toArray, ← read.keys]; exact unique.1)
      (List.mem_toArray.mpr pos)
  have check := defaultTable_check table
  obtain ⟨key, own⟩ := singleton_key check rfl store stored info
  refine ⟨keys store check, own, key, ?_⟩
  obtain ⟨_, stream, _⟩ := readStream_spec reading
  obtain ⟨left, right, st, ds, r, split, prior, current, sub⟩ := at_record stream pos
  obtain ⟨decl, seen, decls⟩ := readRecord_singleton (by simp [isSingleton, info]) current
  have inStream := sub decl (by simp [decls])
  have refPrefix : ReferencePrefix ixe tA rl order ctx a c st :=
    ⟨pre, left, right, ds, hpre, by rw [← split]; exact decoded, prior⟩
  cases seen with
  | @defn other name typ raw _ h k ht hv shape =>
    cases info.symm.trans h
    cases Except.ok.inj (k.symm.trans key)
    rw [kind] at shape
    cases shape
    obtain ⟨ty, found, annotated⟩ :=
      reference_install run (Frontend.mem_preparePrelude inStream)
    exact ⟨st, typ, raw, ty, refPrefix, ht, hv, annotated, found⟩
  | axio h | quot h => cases info.symm.trans h

/-- The quotient declaration and the two installed declarations share
the same reading of both expression slots. The reference and host streams
can differ in annotation and in the generated projection tables. -/
def Transferred (V : Type u) [SetTheory V] (ixe : Ixon.Env) (t : RoleTable)
    (q : Ix.Kernel.ConstantInfo .source) (a : Address) (c : Ixon.Constant) (d : Ixon.Definition)
    (rl : Limits) (order : List Address) (refCx hostCx : Ctx .anon)
    (hostStart : State .anon) (hostRows : Ingress.Constants) (old host : Env .anon) : Prop :=
  ∃ bundle, Ix.RoleEvidence.quotientBundle () = .ok bundle ∧
    let rename := Ix.LeanIngress.evAddr ixe bundle
    let name := keyOf t a
    let lps := singletonLps d.lvls
    q.name.map rename = name ∧
    ∃ declared raw refState hostState oldTy hostTy,
      let cv : CVal .anon := ⟨name, lps, declared⟩
      let refProof := (projRewrite refState cv raw).getD raw
      let hostProof := (projRewrite hostState cv raw).getD raw
      ReferencePrefix ixe t rl order refCx a c refState ∧
      (∃ left right ds stored, hostRows = left ++ (a, c) :: right ∧
        StoredStreamRead (readRecordBare hostCx) hostStart left hostState ds stored) ∧
      (definitionReader refCx a c d).read d.typ = .ok declared ∧
      (definitionReader hostCx a c d).read d.typ = .ok declared ∧
      (definitionReader refCx a c d).read d.value = .ok raw ∧
      (definitionReader hostCx a c d).read d.value = .ok raw ∧
      q.mapKeys rename = .thmInfo ⟨name, lps, oldTy⟩ refProof ∧
      old.find? name = some (q.mapKeys rename) ∧
      host.find? name = some (.thmInfo ⟨name, lps, hostTy⟩ hostProof) ∧
      AnnotOf declared oldTy ∧ AnnotOf declared hostTy ∧
      oldTy.resetMeta = hostTy.resetMeta ∧
      TheoremAt V host name lps declared hostProof ∧
      ((∀ s i, Frontend.lamBody raw ≠ .proj s i (.bvar 0)) →
        refProof = raw ∧ hostProof = raw)

private theorem unchanged (st : State .anon) (cv : CVal .anon) (raw : CExpr .anon)
    (h : ∀ s i, Frontend.lamBody raw ≠ .proj s i (.bvar 0)) :
    (projRewrite st cv raw).getD raw = raw := by
  unfold projRewrite
  split
  · rename_i t i eq
    exact (h t i eq).elim
  · rfl

/-- The checked compile supplies the named quotient declaration and its
actual reference run. The checked host supplies its own logical stream
and final environment. A different interpretation must be visible in
the selected record's role keys or literal blobs. -/
theorem check_singleton (V : Type u) [SetTheory V]
    {env : Ix.Environment} {roots : List Ix.Name} {ixe : Ixon.Env} {failures : Failures}
    {envQ : Env .source} {n : Ix.Name} {ci : Ix.ConstantInfo}
    (evidence : RoleClosure.roleEvidenceCheck = true)
    (table : defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun name => !failures.failed name) = true)
    (member : (n, ci) ∈ (closure env roots).consts.toList)
    (published : (ixe.named.get? n).map (·.addr) = some a)
    (ordinary : quotientKey ixe t n ≠ sorryAxName)
    (trusted : (quotientKey ixe t n).isCompilerTrust = false)
    (sourceBytes : DecodedAt ixe limits a c)
    (checked : Checked statement artifact limits)
    (hostBytes : DecodedAt artifact limits a c)
    (info : c.info = .defn d) (kind : d.kind = .thm) :
    let run := checked.run
    let p := run.prepared
    ∃ binding rl order old cx q, defaultBinding = .ok binding ∧
      IxonAcceptsRef binding rl ixe (Seed ixe (closure env roots)) order old ∧
      admissionContext binding rl ixe order = some cx ∧
      RenamesSource ixe t cx envQ old ∧ q ∈ envQ.consts ∧ q.name = quotientKey ixe t n ∧
      ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
        TheoremReading V (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
          p.blobs p.hints.lookup) p.pre.state (run.logicalRecords cs) run.logicalEnv ev ds a c a c 0 d ∧
        let hostCx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
          p.blobs p.hints.lookup
        InputMismatch t p.table a c cx hostCx ∨
        Transferred V ixe t q a c d rl order cx hostCx p.pre.state
          (run.logicalRecords cs) old run.logicalEnv := by
  obtain ⟨_, covering, _⟩ :=
    ReaderStreamsTrace.compileCorrect.checked V evidence table quotient compiled none
  obtain ⟨binding, hb, rl, order, old, cx, accepted, context, renamed, _, covers⟩ := covering
  obtain ⟨q, hq, qkey, haddr, reads⟩ := covers n ci member ordinary trusted
  obtain ⟨named, namedAt, address⟩ := Option.map_eq_some_iff.mp published
  have seed : Seed ixe (closure env roots) a :=
    ⟨n, ci, named, ReadingKeys.stored_lookup member, namedAt, address⟩
  obtain ⟨refKeys, refAt, refKey, refState, declared, raw, oldTy, refPrefix, refTyp, refVal, oldAnnot, oldFind⟩ :=
    reference table hb (RoleClosure.roleEvidenceChecks_of_check V evidence).2.1
      accepted context seed sourceBytes info kind
  obtain ⟨_, _, _, _, rows, ev, ds, decoded, _, inLogical, logical, selected⟩ :=
    checked.theoremAt V (.single hostBytes info kind)
  refine ⟨binding, rl, order, old, cx, q, hb, accepted, context, renamed, hq, qkey, rows, ev, ds,
    decoded, selected, ?_⟩
  let p := checked.run.prepared
  let hostCx := streamContext Address.admissionHash p.table p.pre (checked.run.logicalRecords rows)
    p.blobs p.hints.lookup
  by_cases mismatch : InputMismatch t p.table a c cx hostCx
  · exact .inl mismatch
  right
  have hostAuth := host_store checked decoded
  have hostChecked := ((admitBinding_ok_iff ..).mp (checked.fidelity V).1.admitted).wellFormed
  obtain ⟨hostKey, _⟩ := singleton_key hostChecked rfl hostAuth (logical.owner a c inLogical) info
  have hostKeys := keys hostAuth hostChecked
  obtain ⟨_, left, right, hostState, prior, stored, hostName, hostDeclared, hostRaw, _, _, _, hostTy, _,
    split, prefixRead, hkey, typ, value, _, _, _, _, _, _, ann, _, _, _, _, found, meaning⟩ := selected
  simp only [definitionMemberReader, info] at typ value
  cases agree (defaultTable_check table) refKeys hostKeys refKey hostKey mismatch refTyp typ
  cases agree (defaultTable_check table) refKeys hostKeys refKey hostKey mismatch refVal value
  have same : keyOf t a = keyOf p.table a := by
    by_contra h
    exact mismatch (.inl h)
  have eq : hostName = keyOf t a := (Except.ok.inj (hkey.symm.trans hostKey)).trans same.symm
  subst hostName
  obtain ⟨bundle, bundleOk, _, names⟩ := renamed
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp reads
  obtain ⟨x, k, add, kAt, expr⟩ := ReadingKeys.readingAt_eq he
  cases Option.some.inj (add.symm.trans (haddr.trans published))
  cases Except.ok.inj (kAt.symm.trans refAt)
  obtain ⟨renamedExpr, mapped⟩ := names q hq e he
  have renamedKey := (Ix.Kernel.Expr.const.inj (renamedExpr.symm.trans expr)).1
  rw [renamedKey] at mapped
  have mappedThm := Option.some.inj (mapped.symm.trans oldFind)
  refine ⟨bundle, bundleOk, renamedKey, declared, raw, refState, hostState, oldTy, hostTy,
    refPrefix, ⟨left, right, prior, stored, split, prefixRead⟩,
    refTyp, typ, refVal, value, mappedThm, mapped, found, oldAnnot, ann, ?_, meaning, ?_⟩
  · exact Eq.trans oldAnnot (Eq.symm ann)
  · intro h
    exact ⟨unchanged _ _ _ h, unchanged _ _ _ h⟩

end Ix.Cert.UniformTheorem

#guard_kernel_axioms Ix.Cert.UniformTheorem.check_singleton [propext, Classical.choice, Quot.sound]
