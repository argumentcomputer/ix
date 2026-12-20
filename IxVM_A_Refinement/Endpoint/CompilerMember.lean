import Ix.Cert.UniformTheorem
import Ix.Cert.StepsEncode
import IxVM_A_Refinement.Endpoint.HostMemberAgreement
import IxVM_A_Refinement.Endpoint.HostProjection
import IxVM_A_Refinement.RoleVal.ReaderTable

/-! # Published mutual theorems and the uniform host fold

The compiled closure and the host file can have different orders. Member
projection addresses use the physical index in the original owner record.
A different blob or binding at a common authenticated address produces
an explicit collision involving the two runs.
-/

namespace Ix.Cert.UniformTheorem

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission Ix.RoleBinding Ix.HostAdmission
open IxVM.Refinement
open IxVM.Consistency (keyOf blockSelf exprReader readCtx readCtx_keyAt)

open private Ix.Cert.UniformTheorem.host_store Ix.Cert.UniformTheorem.logical_mem
  Ix.Cert.UniformTheorem.reference_install Ix.Cert.UniformTheorem.exact_row
  Ix.Cert.UniformTheorem.at_record Ix.Cert.UniformTheorem.unchanged from Ix.Cert.UniformTheorem
open private Ix.HostAdmission.runInput Ix.HostAdmission.preludeSource
  Ix.HostAdmission.unmap from Ix.HostAdmission.FamilyRecords
open private IxVM.Refinement.Endpoint.uniform_store_exact IxVM.Refinement.Endpoint.input_wire
  from IxVM_A_Refinement.Endpoint.HostAgreement
open private IxVM.Refinement.Endpoint.blockShape from IxVM_A_Refinement.Endpoint.HostMemberAgreement
open private Ix.Kernel.Admission.readAt from IxCK.Kernel.Admission.TheoremConsumer

variable {a owner : Address} {c : Ixon.Constant} {d : Ixon.Definition} {t : RoleTable}
  {pre : Prelude .anon} {cs : Ingress.Constants} {blobs : Ingress.Blobs}
  {hint : ConstRef Address → Option ReducibilityHint} {artifact : Ixon.Env}
  {limits : Limits} {statement : Statement} {i : UInt64} {ms : Array Ixon.MutConst}

private theorem prelude_blobs (run : Run artifact limits) :
    run.prepared.pre.blobs = run.prepared.blobs := by
  obtain ⟨input, prepared, eq⟩ := Ix.HostAdmission.runInput run
  rw [← eq]
  unfold Artifact.prepareRecords Artifact.prepareRecordsFor at prepared
  cases hb : artifact.roleBinding with
  | none => simp [hb] at prepared
  | some raw =>
    simp only [hb] at prepared
    obtain ⟨_, _, rest⟩ := bind_ok prepared
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, read, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    split at rest
    case isFalse => cases rest
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_ok rest
    cases ret
    have h := Ix.HostAdmission.unmap read
    unfold readPrelude at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h

private theorem blob_origin {bs : ByteArray}
    (found : (streamContext Address.admissionHash t pre cs blobs hint).blob a = some bs) :
    (a, bs) ∈ blobs ++ pre.blobs := by
  let put := fun (m : Std.HashMap Address ByteArray) (r : Address × ByteArray) =>
    if m.contains r.1 then m else m.insert r.1 r.2
  change ((blobs ++ pre.blobs).foldl put {})[a]? = some bs at found
  suffices ∀ (rows : Ingress.Blobs) (m : Std.HashMap Address ByteArray),
      (rows.foldl put m)[a]? = some bs → m[a]? = some bs ∨ (a, bs) ∈ rows by
    simpa using this _ _ found
  intro rows
  induction rows with
  | nil => exact fun _ h => .inl h
  | cons row rows ih =>
    intro m h
    rw [List.foldl_cons] at h
    rcases ih _ h with first | tail
    · unfold put at first
      split at first
      · exact .inl first
      rw [Std.HashMap.getElem?_insert] at first
      split at first
      · rename_i eq
        exact .inr (List.mem_cons.mpr (.inl
          (Prod.ext (eq_of_beq eq).symm (Option.some.inj first).symm)))
      · exact .inl first
    · exact .inr (List.mem_cons_of_mem _ tail)

private theorem host_store_exact (checked : Checked statement artifact limits)
    (decoded : decodeRecords limits checked.run.prepared.records = .ok cs) :
    let p := checked.run.prepared
    Assembly.AuthenticExactStore (streamContext Address.admissionHash p.table p.pre
      (checked.run.logicalRecords cs) p.blobs p.hints.lookup).store := by
  intro p x row hr
  have pos : (x, row) ∈ cs := by
    rcases ReadingKeys.context_store hr with mem | fallback
    · exact Ix.Cert.UniformTheorem.logical_mem checked.run mem
    obtain ⟨input, prep, eq⟩ := Ix.HostAdmission.runInput checked.run
    obtain ⟨_, _, _, _, _, _, order⟩ := Artifact.prepareRecords_wholeEnv prep
    dsimp only [p] at fallback
    rw [← eq] at decoded fallback
    cases Except.ok.inj ((Artifact.prepareRecordsAt_reading order).symm.trans decoded)
    exact (Ix.HostAdmission.preludeSource order fallback).1
  have read := (decodeRecords_ok_iff ..).mp decoded
  have hash := read.hashed checked.authentic.1.1 (x, row) pos
  rw [Address.admissionHash_eq] at hash
  exact ⟨_, hash.symm, Ixon.Verify.deConstantExact_serConstant _
    (IxVM.Refinement.Endpoint.input_wire read _ pos)⟩

/-- Each pair of distinct bytes comes from the authenticated inputs
of the two runs at the same role binding or literal address. -/
def Conflict (b : Admission.Binding) (p : Artifact.Prepared) (c : Ixon.Constant)
    (refCx hostCx : Ctx .anon) : Prop :=
  (b.bytes ≠ p.binding.bytes ∧ Address.admissionHash b.bytes = Address.admissionHash p.binding.bytes) ∨
  (∃ x ∈ c.refs, ∃ old host, refCx.blob x = some old ∧ hostCx.blob x = some host ∧
    old ≠ host ∧ Address.admissionHash old = x ∧ Address.admissionHash host = x)

private theorem bound_table {b : Admission.Binding} (checked : Checked statement artifact limits)
    (host : admitBinding Address.admissionHash checked.run.prepared.binding =
      .ok checked.run.prepared.table)
    (reference : admitBinding Address.admissionHash b = .ok t)
    (same : b.address = statement.bindingHash) :
    (b.bytes ≠ checked.run.prepared.binding.bytes ∧
      Address.admissionHash b.bytes = Address.admissionHash checked.run.prepared.binding.bytes) ∨
    t = checked.run.prepared.table := by
  have left := (admitBinding_ok_iff ..).mp reference
  have right := (admitBinding_ok_iff ..).mp host
  by_cases eq : b.bytes = checked.run.prepared.binding.bytes
  · have h := (RoleTable.ofBytes_eq_some_iff ..).mpr left.canonical
    rw [eq, (RoleTable.ofBytes_eq_some_iff ..).mpr right.canonical] at h
    exact .inr (Option.some.inj h).symm
  · exact .inl ⟨eq, left.authentic.trans (same.trans checked.authentic.2.symm)⟩

private def marked (owners : Std.HashSet Address) (c : Ixon.Constant) :=
  isTierInfo c.info || match c.info with
    | .dPrj p => owners.contains p.block
    | _ => false

private theorem partition_rows (cs : Ingress.Constants) :
    ∃ owners : Std.HashSet Address,
      (∀ a ∈ owners, ∃ c, (a, c) ∈ cs ∧ isTierInfo c.info = true) ∧
      (partitionTier cs).1 = cs.filter (fun row => !marked owners row.2) := by
  unfold partitionTier
  dsimp only [Id.run, bind, pure]
  generalize ownersEq : forIn (m := Id) cs _ _ = owners
  refine ⟨owners, ?_, ?_⟩
  · rw [← ownersEq]
    clear ownersEq
    suffices ∀ (init : Std.HashSet Address), ∀ a ∈ Id.run (forIn (m := Id) cs init
          (fun row (acc : Std.HashSet Address) =>
            if isTierInfo row.2.info then .yield (acc.insert row.1) else .yield acc)),
        a ∈ init ∨ ∃ c, (a, c) ∈ cs ∧ isTierInfo c.info = true by
      intro a ha
      exact (this {} a ha).resolve_left (by simp)
    induction cs with
    | nil => simp
    | cons row rest ih =>
      intro init
      obtain ⟨x, y⟩ := row
      rw [List.forIn_cons]
      dsimp only
      split
      · rename_i tier
        intro a ha
        rcases ih (init.insert x) a ha with early | ⟨z, mem, hz⟩
        · rcases Std.HashSet.mem_insert.mp early with eq | mem
          · exact .inr ⟨y, List.mem_cons.mpr (.inl (Prod.ext (eq_of_beq eq).symm rfl)), tier⟩
          · exact .inl mem
        · exact .inr ⟨z, List.mem_cons_of_mem _ mem, hz⟩
      · intro a ha
        rcases ih init a ha with early | ⟨z, mem, hz⟩
        · exact .inl early
        · exact .inr ⟨z, List.mem_cons_of_mem _ mem, hz⟩
  · have rows : cs.zipIdx.map Prod.fst = cs := by simp
    conv => rhs; arg 2; rw [← rows]
    generalize cs.zipIdx = xs
    generalize eq : (#[], #[]) = acc
    have empty : acc.1 = #[] := by rw [← eq]
    clear eq
    conv => rhs; rw [← List.nil_append ((xs.map Prod.fst).filter (fun row => !marked owners row.2)),
      ← Array.toList_empty, ← empty]
    clear empty
    induction xs generalizing acc with
    | nil => simp [pure]
    | cons x xs ih =>
      obtain ⟨⟨addr, row⟩, i⟩ := x
      rw [List.forIn_cons, List.map_cons, List.filter_cons]
      dsimp only
      generalize eqFlag : (isTierInfo row.info || _) = flag
      have mark : marked owners row = flag := eqFlag
      rw [mark]
      cases flag with
      | true => exact ih (acc.1, acc.2.push (i, addr, row))
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        have result := ih (acc.1.push (addr, row), acc.2)
        simp only [Array.toList_push, List.append_assoc, List.singleton_append] at result
        exact result

abbrev projection (owner : Address) (i : UInt64) : Ixon.Constant :=
  ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩

private theorem projection_logical (run : Run artifact limits)
    (unique : (cs.map Prod.fst).Nodup)
    (block : (owner, c) ∈ run.logicalRecords cs)
    (row : (a, projection owner i) ∈ cs) :
    (a, projection owner i) ∈ run.logicalRecords cs := by
  cases run with
  | logical => exact row
  | tiered =>
    obtain ⟨owners, only, order⟩ := partition_rows cs
    simp only [Run.logicalRecords, order, List.mem_filter] at block ⊢
    have safe : isTierInfo c.info = false := by
      have h := block.2
      simp only [marked, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      exact h.1
    have outside : owners.contains owner = false := by
      apply Bool.eq_false_iff.mpr
      intro contradiction
      obtain ⟨other, mem, tier⟩ := only owner (by simpa using contradiction)
      cases ReadingKeys.eq_of_nodup_map_fst unique block.1 mem rfl
      rw [safe] at tier
      cases tier
    exact ⟨row, by simp [marked, isTierInfo, outside]⟩

private theorem cached_projection {cx : Ctx .anon}
    (atOwner : cx.store owner = some c) (info : c.info = .muts ms)
    (slot : ms[i.toNat]? = some (.defn d))
    (held : cx.store a = some (projection owner i)) :
    resolve cx.store a = some (.member owner i.toNat) := by
  simp [resolve, held, resolveSource, projection, emptyTables, atOwner, info, slot, guard]

private theorem matches_of_opened {ixe : Ixon.Env} {env : Ix.Environment} {failures : Failures}
    (compiled : compileReport env = .ok (ixe, failures))
    (opened : DecodedAt ixe limits a c) : recordAt ixe a = some c := by
  obtain ⟨lc, selected, decoded⟩ := opened
  have atAddr : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
  obtain ⟨row, cached, wf, enc, _⟩ := StepsEncode.storedCanonical_of_compile compiled [a] a
    List.mem_cons_self lc atAddr
  have exactRead := Ixon.Verify.deConstantExact_serConstant row wf
  rw [enc] at exactRead
  have bounded := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decoded).1
  have canonical := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _ bounded).2.2
  cases Except.ok.inj (exactRead.symm.trans canonical)
  simp only [recordAt, atAddr, Option.bind_some, cached]

private theorem opened_in {ixe : Ixon.Env} {rl : Limits} {order : List Address}
    (read : RecordsRead rl (recordsOf ixe order) cs)
    (present : a ∈ order) (opened : DecodedAt ixe limits a c) : (a, c) ∈ cs := by
  obtain ⟨lc, atAddr, decoded⟩ := opened
  exact Ix.Cert.UniformTheorem.exact_row read
    (List.mem_filterMap.mpr ⟨a, present, by
      simp only [Std.HashMap.get?_eq_getElem?, atAddr, Option.map_some]⟩) decoded

private theorem everyKey
    (auth : Assembly.AuthenticExactStore (streamContext Address.admissionHash t pre cs blobs hint).store)
    (checked : t.check = .ok ())
    (held : (streamContext Address.admissionHash t pre cs blobs hint).store owner = some c)
    (info : c.info = .muts ms)
    (width : ms.size < UInt64.size)
    (all : ∀ j, j < ms.size → ∃ e, ms[j]? = some (.defn e))
    (each : ∀ j, j < ms.size → (streamContext Address.admissionHash t pre cs blobs hint).store
       (Core.dprjAddr owner j) = some (projection owner j.toUInt64)) :
    ∀ j, j < ms.size →
      (streamContext Address.admissionHash t pre cs blobs hint).memberKey (.member owner j) =
        .ok (keyOf t (Core.dprjAddr owner j)) := by
  intro j lt
  obtain ⟨e, pos⟩ := all j lt
  exact Assembly.streamContext_memberKey_dprj_at auth checked held info pos (Nat.lt_trans lt width)
    (fun _ _ => ⟨_, each j lt⟩) (fun _ hit => Option.some.inj (hit.symm.trans (each j lt)))

private def BlockKeys (t : RoleTable) (cx : Ctx .anon) (owner : Address)
    (ms : Array Ixon.MutConst) : Prop :=
  ∀ j, j < ms.size → cx.memberKey (.member owner j) = .ok (keyOf t (Core.dprjAddr owner j))

private theorem member_agree {otherTable : RoleTable} {refCx hostCx : Ctx .anon} {x : Ixon.Expr} {v w : CExpr .anon}
    (checked : t.check = .ok ()) (info : c.info = .muts ms)
    (keys : ∀ x k, refCx.keyAt x = .ok k → k = keyOf t x)
    (keys' : ∀ x k, hostCx.keyAt x = .ok k → k = keyOf otherTable x)
    (refs : ∀ a ∈ c.refs, keyOf t a = keyOf otherTable a)
    (block : BlockKeys t refCx owner ms) (block' : BlockKeys t hostCx owner ms)
    (blob : ∀ a ∈ c.refs, ∀ old now, refCx.blob a = some old → hostCx.blob a = some now → old = now)
    (old : (definitionMemberReader refCx owner c).read x = .ok v)
    (now : (definitionMemberReader hostCx owner c).read x = .ok w) : v = w := by
  let merged := fun a => refCx.blob a <|> hostCx.blob a
  have left : RecordTransfer.RefsLe c refCx (readCtx t merged) := by
    constructor
    · intro a _ k lookup
      rw [keys a k lookup]
      exact readCtx_keyAt checked _ _
    · intro a _ b h
      change merged a = some b
      simp [merged, h]
  have right : RecordTransfer.RefsLe c hostCx (readCtx t merged) := by
    constructor
    · intro a mem k lookup
      rw [keys' a k lookup, ← refs a mem]
      exact readCtx_keyAt checked _ _
    · intro a mem b h
      change merged a = some b
      cases eq : refCx.blob a with
      | none => simp [merged, h, eq]
      | some bytes => simp [merged, eq, blob a mem bytes b eq h]
  have ren : (fun j => if j < ms.size then some (refCx.memberKey (.member owner j)) else none) =
      (fun j => if j < ms.size then some (hostCx.memberKey (.member owner j)) else none) := by
    funext j
    split
    · rename_i lt
      rw [block _ lt, block' _ lt]
    · rfl
  simp only [definitionMemberReader, info, ren] at old now
  exact Except.ok.inj ((RecordTransfer.read_le left _ _ _ old).symm.trans
    (RecordTransfer.read_le right _ _ _ now))

private theorem host_keys (V : Type u) [SetTheory V] {ev ds}
    (checked : Checked statement artifact limits)
    (decoded : decodeRecords limits checked.run.prepared.records = .ok cs)
    (fidelity : LogicalFidelity V Address.admissionHash checked.run.prepared.table checked.run.prepared.pre
      (checked.run.logicalRecords cs) checked.run.prepared.blobs checked.run.prepared.hints.lookup
      limits.fold checked.run.logicalEnv ev ds)
    (block : (owner, c) ∈ checked.run.logicalRecords cs)
    (info : c.info = .muts ms) (width : ms.size < UInt64.size)
    (all : ∀ j, j < ms.size → ∃ e, ms[j]? = some (.defn e))
    (rows : ∀ j, j < ms.size → DecodedAt artifact limits (Core.dprjAddr owner j)
      (projection owner j.toUInt64)) :
    let p := checked.run.prepared
    BlockKeys p.table (streamContext Address.admissionHash p.table p.pre (checked.run.logicalRecords cs)
      p.blobs p.hints.lookup) owner ms := by
  have coverage := (checked.fidelity V).1
  have well := ((admitBinding_ok_iff ..).mp coverage.admitted).wellFormed
  have read := (decodeRecords_ok_iff ..).mp decoded
  refine everyKey (host_store_exact checked decoded) well (fidelity.owner _ _ block)
    info width all ?_
  intro j lt
  obtain ⟨_, stored, opened⟩ := rows j lt
  have mem := Ix.Kernel.Admission.readAt read (coverage.at_key stored) opened
  exact fidelity.owner _ _ (projection_logical checked.run
    (by rw [← read.keys]; exact coverage.unique) block mem)

/-- Each sibling has a canonical projection in both artifacts and belongs
to the compiler's selected closure. The reference and host orders may differ. -/
def Siblings (ixe artifact : Ixon.Env) (sub : Ix.Environment) (limits : Limits)
    (owner : Address) (ms : Array Ixon.MutConst) (i : UInt64) : Prop :=
  ∀ j, j < ms.size → j ≠ i.toNat →
    Seed ixe sub (Core.dprjAddr owner j) ∧
    DecodedAt ixe limits (Core.dprjAddr owner j) (projection owner j.toUInt64) ∧
    DecodedAt artifact limits (Core.dprjAddr owner j) (projection owner j.toUInt64)

private theorem seeded {ixe : Ixon.Env} {S : Address → Prop} {order : List Address}
    (closure : ClosureOrder ixe S order) (seed : S a) (opened : DecodedAt ixe limits a c) :
    a ∈ order := by
  obtain ⟨_, stored, _⟩ := opened
  exact (closure.complete _).mpr (.seed seed (by
    rw [Std.HashMap.contains_eq_isSome_getElem?, stored]
    rfl))

private theorem reference_member {ixe : Ixon.Env} {order : List Address} {b : Admission.Binding}
    {S : Address → Prop} {rl : Limits} {old : Env .anon} {cx : Ctx .anon}
    {env : Ix.Environment} {failures : Failures}
    (compiled : compileReport env = .ok (ixe, failures))
    (table : defaultTable = .ok t) (bound : defaultBinding = .ok b)
    (accepted : IxonAcceptsRef b rl ixe S order old)
    (context : admissionContext b rl ixe order = some cx)
    (seed : S a) (opened : DecodedAt ixe limits a (projection owner i))
    (block : DecodedAt ixe limits owner c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm)
    (address : a = Core.dprjAddr owner i.toNat) (width : ms.size < UInt64.size)
    (all : ∀ j, j < ms.size → ∃ e, ms[j]? = some (.defn e))
    (each : ∀ j, j < ms.size → S (Core.dprjAddr owner j) ∧
      DecodedAt ixe limits (Core.dprjAddr owner j) (projection owner j.toUInt64)) :
    (∀ x k, cx.keyAt x = .ok k → k = keyOf t x) ∧
    cx.keyAt a = .ok (keyOf t a) ∧ BlockKeys t cx owner ms ∧
    ∃ st declared raw ty,
      ReferencePrefix ixe t rl order cx owner c st ∧
      (definitionMemberReader cx owner c).read d.typ = .ok declared ∧
      (definitionMemberReader cx owner c).read d.value = .ok raw ∧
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
  have start := seeded closure seed opened
  have parent : owner ∈ order := by
    by_cases eq : owner = a
    · exact eq.symm ▸ start
    exact (closure.complete _).mpr (.step ((closure.complete _).mp start)
      ⟨_, matches_of_opened compiled opened, .inl ⟨rfl, eq⟩⟩)
  have pos := opened_in read parent block
  let ctx := streamContext Address.admissionHash tA pre rows (blobsOf ixe order) (hintsOf ixe)
  have store := IxVM.Refinement.Endpoint.uniform_store_exact (hint := hintsOf ixe) auth read hpre
  have held : ∀ x row, (x, row) ∈ rows → ctx.store x = some row :=
    fun _ _ mem => ReaderClosureKeys.context_input tA rows.toArray (pre.records ++ pre.evidence)
      (blobsOf ixe order) pre.blobs (hintsOf ixe) (projectionAddress Address.admissionHash)
      (by rw [List.toList_toArray, ← read.keys]; exact unique.1)
      (List.mem_toArray.mpr mem)
  have check := defaultTable_check table
  have memberKeys : BlockKeys tA ctx owner ms := by
    refine everyKey store check (held _ _ pos) info width all ?_
    intro j lt
    obtain ⟨reach, row⟩ := each j lt
    exact held _ _ (opened_in read (seeded closure reach row) row)
  have own := cached_projection (held _ _ pos) info slot (held _ _ (opened_in read start opened))
  refine ⟨fun _ _ h => Assembly.streamContext_keyAt_ok_inv store check h,
    Assembly.streamContext_keyAt_eq_keyOf store check own, memberKeys, ?_⟩
  obtain ⟨_, stream, _⟩ := readStream_spec reading
  obtain ⟨left, right, st, ds, r, split, prior, current, sub⟩ :=
    Ix.Cert.UniformTheorem.at_record stream pos
  have noInd : ms.any (fun | .indc _ => true | _ => false) = false := by
    apply Bool.eq_false_iff.mpr
    intro has
    obtain ⟨j, lt, hj⟩ := Array.any_eq_true.mp has
    obtain ⟨e, pos⟩ := all j lt
    rw [(Array.getElem?_eq_some_iff.mp pos).2] at hj
    cases hj
  have bare : readRecordBare ctx st owner c = .ok r := by
    simp only [readRecordBare, info]
    split
    · rename_i h
      exact (Bool.false_ne_true (noInd.symm.trans h)).elim
    · exact current
  obtain ⟨decl, mem, heights, changed, defRead⟩ :=
    readRecordBare_definition bare (.member info slot)
  obtain ⟨name, typ, raw, hk, ht, hv, shape⟩ := readDefinition_spec defRead
  have atI := memberKeys i.toNat (Array.getElem?_eq_some_iff.mp slot).1
  rw [← address] at atI
  cases Except.ok.inj (hk.symm.trans atI)
  rw [kind] at shape
  cases shape
  obtain ⟨ty, found, annotated⟩ :=
    Ix.Cert.UniformTheorem.reference_install run (Frontend.mem_preparePrelude (sub _ mem))
  exact ⟨st, typ, raw, ty, ⟨pre, left, right, ds, hpre, by rw [← split]; exact decoded, prior⟩,
    ht, hv, annotated, found⟩

/-- Pointwise key comparison uses just the two role tables. An artifact
can omit bindings that play no part in the selected record. -/
def RecordKeys (t t' : RoleTable) (a : Address) (c : Ixon.Constant) : Prop :=
  keyOf t a = keyOf t' a ∧ ∀ x ∈ c.refs, keyOf t x = keyOf t' x

/-- The keys of sibling projections also matter for a mutual record's
internal references. -/
def MemberKeys (t t' : RoleTable) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : Prop :=
  (∀ x ∈ c.refs, keyOf t x = keyOf t' x) ∧ ∀ j, j < ms.size →
    keyOf t (Core.dprjAddr owner j) = keyOf t' (Core.dprjAddr owner j)

private theorem common_inputs (V : Type u) [SetTheory V]
    {ixe : Ixon.Env} {order : List Address} {b : Admission.Binding}
    {S : Address → Prop} {rl : Limits} {old : Env .anon} {cx : Ctx .anon}
    (checked : Checked statement artifact limits)
    (table : defaultTable = .ok t) (bound : defaultBinding = .ok b)
    (accepted : IxonAcceptsRef b rl ixe S order old)
    (context : admissionContext b rl ixe order = some cx)
    {P : RoleTable → Prop} (refl : P t)
    (same : defaultTableAddress = .ok statement.bindingHash ∨ P checked.run.prepared.table)
    (c : Ixon.Constant) (cs : Ingress.Constants) :
    let p := checked.run.prepared
    let hostCx := streamContext Address.admissionHash p.table p.pre
      (checked.run.logicalRecords cs) p.blobs p.hints.lookup
    Conflict b p c cx hostCx ∨
      P p.table ∧ ∀ x ∈ c.refs, ∀ old now, cx.blob x = some old →
        hostCx.blob x = some now → old = now := by
  intro p hostCx
  obtain ⟨table', pre, rows, refCx, ref⟩ := ReadingKeys.accepted accepted
  cases Option.some.inj (context.symm.trans ref.admission)
  cases ReadingKeys.admitBinding_default table bound ref.admitted
  have coverage := (checked.fidelity V).1
  have agree : Conflict b p c cx hostCx ∨ P p.table := by
    rcases same with same | support
    · have digest : b.address = statement.bindingHash := by
        unfold defaultBinding at bound
        obtain ⟨_, address, bound⟩ := bind_ok bound
        obtain ⟨_, _, bound⟩ := bind_ok bound
        cases bound
        exact Except.ok.inj (address.symm.trans same)
      rcases bound_table checked coverage.admitted ref.admitted digest with clash | agrees
      · exact .inl (.inl clash)
      · exact .inr (agrees ▸ refl)
    · exact .inr support
  rcases agree with already | agrees
  · exact .inl already
  by_cases conflicts : Conflict b p c cx hostCx
  · exact .inl conflicts
  refine .inr ⟨agrees, ?_⟩
  intro x mem oldBytes hostBytes refBlob hostBlob
  by_contra different
  refine conflicts (.inr ⟨x, mem, oldBytes, hostBytes, refBlob, hostBlob, different, ?_, ?_⟩)
  · rw [ref.context] at refBlob
    rcases List.mem_append.mp (blob_origin refBlob) with inp | fallback
    · exact (ref.authentic.2 _ inp).symm
    · exact (RoleVal.blob_mem_committedImages_of_fallback ref.prelude fallback).2
  · have pos := blob_origin hostBlob
    dsimp only [p] at pos
    rw [prelude_blobs checked.run] at pos
    exact (checked.authentic.1.2 _ ((List.mem_append.mp pos).elim id id)).symm

/-- The receipt can name the full default binding or a table which
agrees at the selected singleton and every address in its references. -/
theorem check_singleton_aligned (V : Type u) [SetTheory V]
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
    (same : defaultTableAddress = .ok statement.bindingHash ∨
      RecordKeys t checked.run.prepared.table a c)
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
        Conflict binding p c cx hostCx ∨
        Transferred V ixe t q a c d rl order cx hostCx p.pre.state
          (run.logicalRecords cs) old run.logicalEnv := by
  obtain ⟨b, rl, order, old, cx, q, hb, accepted, context, renamed, hq, qkey, rows, ev, ds,
    decoded, selected, result⟩ := check_singleton V evidence table quotient compiled none
      member published ordinary trusted sourceBytes checked hostBytes info kind
  refine ⟨b, rl, order, old, cx, q, hb, accepted, context, renamed, hq, qkey, rows, ev, ds,
    decoded, selected, ?_⟩
  rcases common_inputs V checked table hb accepted context
      (P := fun t' => RecordKeys t t' a c) ⟨rfl, fun _ _ => rfl⟩ same c rows with
      collision | ⟨⟨self, refs⟩, blobs⟩
  · exact .inl collision
  rcases result with (wrong | ⟨x, hx, wrong⟩ | ⟨x, hx, b, b', h, h', ne⟩) | transfer
  · exact (wrong self).elim
  · exact (wrong (refs x hx)).elim
  · exact (ne (blobs x hx b b' h h')).elim
  · exact .inr transfer

theorem check_singleton_default (V : Type u) [SetTheory V]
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
    (same : defaultTableAddress = .ok statement.bindingHash)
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
        Conflict binding p c cx hostCx ∨
        Transferred V ixe t q a c d rl order cx hostCx p.pre.state
          (run.logicalRecords cs) old run.logicalEnv := by
  exact check_singleton_aligned V evidence table quotient compiled none member published ordinary trusted
    sourceBytes checked (.inl same) hostBytes info kind

/-- The host installs the read proof exactly. The reference side has its
own prelude and prefix and can perform the projection rewrite. -/
def MemberTransferred (V : Type u) [SetTheory V] (ixe : Ixon.Env) (t : RoleTable)
    (q : Ix.Kernel.ConstantInfo .source) (a owner : Address) (i : UInt64)
    (c : Ixon.Constant) (d : Ixon.Definition)
    (rl : Limits) (order : List Address) (refCx hostCx : Ctx .anon) (old host : Env .anon) : Prop :=
  ∃ bundle, Ix.RoleEvidence.quotientBundle () = .ok bundle ∧
    let rename := Ix.LeanIngress.evAddr ixe bundle
    let name := keyOf t a
    let lps := singletonLps d.lvls
    q.name.map rename = name ∧
    refCx.memberKey (.member owner i.toNat) = .ok name ∧
    hostCx.memberKey (.member owner i.toNat) = .ok name ∧
    ∃ declared raw refState oldTy hostTy,
      let cv : CVal .anon := ⟨name, lps, declared⟩
      let refProof := (projRewrite refState cv raw).getD raw
      ReferencePrefix ixe t rl order refCx owner c refState ∧
      (definitionMemberReader refCx owner c).read d.typ = .ok declared ∧
      (definitionMemberReader hostCx owner c).read d.typ = .ok declared ∧
      (definitionMemberReader refCx owner c).read d.value = .ok raw ∧
      (definitionMemberReader hostCx owner c).read d.value = .ok raw ∧
      q.mapKeys rename = .thmInfo ⟨name, lps, oldTy⟩ refProof ∧
      old.find? name = some (q.mapKeys rename) ∧
      host.find? name = some (.thmInfo ⟨name, lps, hostTy⟩ raw) ∧
      AnnotOf declared oldTy ∧ AnnotOf declared hostTy ∧
      oldTy.resetMeta = hostTy.resetMeta ∧
      TheoremAt V host name lps declared raw ∧
      ((∀ s j, Frontend.lamBody raw ≠ .proj s j (.bvar 0)) → refProof = raw)

/-- Compare a named theorem in the compiler's mutual block with its slot
in a checked host artifact. Both readers use the physical index before
sorting the members into dependency order. -/
theorem check_member_aligned (V : Type u) [SetTheory V]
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
    {owner : Address} {i : UInt64} {ms : Array Ixon.MutConst}
    (sourceProjection : DecodedAt ixe limits a (projection owner i))
    (sourceBlock : DecodedAt ixe limits owner c)
    (checked : Checked statement artifact limits)
    (same : defaultTableAddress = .ok statement.bindingHash ∨
      MemberKeys t checked.run.prepared.table owner c ms)
    (hostProjection : DecodedAt artifact limits a (projection owner i))
    (hostBlock : DecodedAt artifact limits owner c)
    (siblings : Siblings ixe artifact (closure env roots) limits owner ms i)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm) :
    let run := checked.run
    let p := run.prepared
    ∃ binding rl order old cx q, defaultBinding = .ok binding ∧
      IxonAcceptsRef binding rl ixe (Seed ixe (closure env roots)) order old ∧
      admissionContext binding rl ixe order = some cx ∧
      RenamesSource ixe t cx envQ old ∧ q ∈ envQ.consts ∧ q.name = quotientKey ixe t n ∧
      ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
        TheoremReading V (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
          p.blobs p.hints.lookup) p.pre.state (run.logicalRecords cs) run.logicalEnv ev ds a (projection owner i) owner c i.toNat d ∧
        let hostCx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
          p.blobs p.hints.lookup
        Conflict binding p c cx hostCx ∨
        MemberTransferred V ixe t q a owner i c d rl order cx hostCx old run.logicalEnv := by
  obtain ⟨_, covering, _⟩ :=
    ReaderStreamsTrace.compileCorrect.checked V evidence table quotient compiled none
  obtain ⟨binding, hb, rl, order, old, cx, accepted, context, renamed, _, covers⟩ := covering
  obtain ⟨q, hq, qkey, haddr, reads⟩ := covers n ci member ordinary trusted
  obtain ⟨named, namedAt, address⟩ := Option.map_eq_some_iff.mp published
  have seed : Seed ixe (closure env roots) a :=
    ⟨n, ci, named, ReadingKeys.stored_lookup member, namedAt, address⟩
  obtain ⟨_, _, hash, _, rows, ev, ds, decoded, _, inLogical, logical, selected⟩ :=
    checked.theoremAt V (.projected hostProjection rfl hostBlock info slot kind)
  refine ⟨binding, rl, order, old, cx, q, hb, accepted, context, renamed, hq, qkey, rows, ev, ds,
    decoded, selected, ?_⟩
  rcases common_inputs V checked table hb accepted context
      (P := fun t' => MemberKeys t t' owner c ms) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ same c rows with
      collision | ⟨⟨refs, projKeys⟩, compat⟩
  · exact .inl collision
  right
  have addressEq : a = Core.dprjAddr owner i.toNat := by
    rw [Address.admissionHash_eq] at hash
    simpa [Core.dprjAddr, Core.projAddr] using hash
  have each : ∀ j, j < ms.size →
      Seed ixe (closure env roots) (Core.dprjAddr owner j) ∧
      DecodedAt ixe limits (Core.dprjAddr owner j) (projection owner j.toUInt64) ∧
      DecodedAt artifact limits (Core.dprjAddr owner j) (projection owner j.toUInt64) := by
    intro j lt
    by_cases eq : j = i.toNat
    · subst j
      simpa only [← addressEq, Nat.toUInt64_eq, UInt64.ofNat_toNat] using
        And.intro seed (And.intro sourceProjection hostProjection)
    · exact siblings j lt eq
  have mem := Ix.Cert.UniformTheorem.logical_mem checked.run inLogical
  have wire := (IxVM.Refinement.Endpoint.input_wire ((decodeRecords_ok_iff ..).mp decoded) _ mem).1
  change c.info.wireWF at wire
  rw [info] at wire
  have width : ms.size < UInt64.size := wire.1
  obtain ⟨_, _, _, _, _, _, _, stream, _⟩ := readUniform_spec logical.read
  obtain ⟨_, records, _⟩ := readStreamBareWithStored_spec stream
  obtain ⟨_, _, readBlock, _⟩ := records.mem_input inLogical
  obtain ⟨all, _⟩ := IxVM.Refinement.Endpoint.blockShape readBlock info slot
  have hostBlockKeys := host_keys V checked decoded logical inLogical info width all
    (fun j lt => (each j lt).2.2)
  obtain ⟨refKeys, refAt, refBlockKeys, refState, declared, raw, oldTy, refPrefix, refTyp,
    refVal, oldAnnot, oldFind⟩ :=
    reference_member (compileChecked_ok compiled).1 table hb accepted context seed sourceProjection
      sourceBlock info slot kind addressEq width all (fun j lt => ⟨(each j lt).1, (each j lt).2.1⟩)
  have well := defaultTable_check table
  let p := checked.run.prepared
  let hostCx := streamContext Address.admissionHash p.table p.pre (checked.run.logicalRecords rows)
    p.blobs p.hints.lookup
  have hostKeys : ∀ x k, hostCx.keyAt x = .ok k → k = keyOf p.table x := by
    have wellFormed := ((admitBinding_ok_iff ..).mp (checked.fidelity V).1.admitted).wellFormed
    exact fun _ _ h => Assembly.streamContext_keyAt_ok_inv (host_store_exact checked decoded) wellFormed h
  have blockKeys : BlockKeys t hostCx owner ms := by
    intro j lt
    rw [projKeys j lt]
    exact hostBlockKeys j lt
  obtain ⟨_, _, _, hostState, _, _, hostName, hostDeclared, hostRaw, _, _, _, hostTy, _,
    _, prefixRead, hkey, typ, value, _, _, _, _, _, _, ann, _, _, _, _, found, meaning⟩ := selected
  cases member_agree well info refKeys hostKeys refs refBlockKeys blockKeys compat refTyp typ
  cases member_agree well info refKeys hostKeys refs refBlockKeys blockKeys compat refVal value
  have bound := (Array.getElem?_eq_some_iff.mp slot).1
  have hostAt := blockKeys i.toNat bound
  have refName := refBlockKeys i.toNat bound
  rw [← addressEq] at hostAt refName
  have sameName := Except.ok.inj (hkey.symm.trans hostAt)
  subst hostName
  rw [checked.projRewrite_none prefixRead] at found meaning
  obtain ⟨bundle, bundleOk, _, names⟩ := renamed
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp reads
  obtain ⟨x, k, add, kAt, expr⟩ := ReadingKeys.readingAt_eq he
  cases Option.some.inj (add.symm.trans (haddr.trans published))
  cases Except.ok.inj (kAt.symm.trans refAt)
  obtain ⟨renamedExpr, mapped⟩ := names q hq e he
  have renamedKey := (Ix.Kernel.Expr.const.inj (renamedExpr.symm.trans expr)).1
  rw [renamedKey] at mapped
  exact ⟨bundle, bundleOk, renamedKey, refName, hostAt, declared, raw, refState, oldTy, hostTy,
    refPrefix, refTyp, typ, refVal, value, Option.some.inj (mapped.symm.trans oldFind), mapped,
    found, oldAnnot, ann, Eq.trans oldAnnot (Eq.symm ann), meaning,
    Ix.Cert.UniformTheorem.unchanged _ _ _⟩

theorem check_member (V : Type u) [SetTheory V]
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
    {owner : Address} {i : UInt64} {ms : Array Ixon.MutConst}
    (sourceProjection : DecodedAt ixe limits a (projection owner i))
    (sourceBlock : DecodedAt ixe limits owner c)
    (checked : Checked statement artifact limits)
    (same : defaultTableAddress = .ok statement.bindingHash)
    (hostProjection : DecodedAt artifact limits a (projection owner i))
    (hostBlock : DecodedAt artifact limits owner c)
    (siblings : Siblings ixe artifact (closure env roots) limits owner ms i)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm) :
    let run := checked.run
    let p := run.prepared
    ∃ binding rl order old cx q, defaultBinding = .ok binding ∧
      IxonAcceptsRef binding rl ixe (Seed ixe (closure env roots)) order old ∧
      admissionContext binding rl ixe order = some cx ∧
      RenamesSource ixe t cx envQ old ∧ q ∈ envQ.consts ∧ q.name = quotientKey ixe t n ∧
      ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
        TheoremReading V (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
          p.blobs p.hints.lookup) p.pre.state (run.logicalRecords cs) run.logicalEnv ev ds a (projection owner i) owner c i.toNat d ∧
        let hostCx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
          p.blobs p.hints.lookup
        Conflict binding p c cx hostCx ∨
        MemberTransferred V ixe t q a owner i c d rl order cx hostCx old run.logicalEnv := by
  exact check_member_aligned V evidence table quotient compiled none member published ordinary trusted
    sourceProjection sourceBlock checked (.inl same) hostProjection hostBlock siblings info slot kind

end Ix.Cert.UniformTheorem

#guard_kernel_axioms Ix.Cert.UniformTheorem.check_singleton_default [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.UniformTheorem.check_member [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.UniformTheorem.check_singleton_aligned [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.UniformTheorem.check_member_aligned [propext, Classical.choice, Quot.sound]
