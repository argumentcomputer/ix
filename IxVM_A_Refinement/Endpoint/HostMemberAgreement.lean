import IxVM_A_Refinement.Endpoint.HostAgreement
import IxVM_A_Refinement.Assembly.RecordReadBare

/-! # A projected theorem in uniform host admission and IxVM-A

The projection fixes a physical member even if dependency sorting schedules
it elsewhere. The other projection records fix the keys available to
`recur` in both the statement and the raw proof.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission
open IxVM.Consistency

open private IxVM.Refinement.Endpoint.input_wire IxVM.Refinement.Endpoint.uniform_store_exact
  from IxVM_A_Refinement.Endpoint.HostAgreement
open private Ix.Kernel.Admission.readAt from IxCK.Kernel.Admission.TheoremConsumer

universe u

private theorem blockShape {cx : Ctx .anon} {st : State .anon} {owner : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {r : Read .anon} {i : Nat} {d : Ixon.Definition}
    (read : readRecordBare cx st owner c = .ok r)
    (info : c.info = .muts ms) (slot : ms[i]? = some (.defn d)) :
    (∀ j, j < ms.size → ∃ e, ms[j]? = some (.defn e)) ∧ InLogic c := by
  have all : ∀ j, j < ms.size → ∃ e, ms[j]? = some (.defn e) := by
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp slot
    simp only [readRecordBare, info] at read
    split at read
    · split at read
      · cases read
      · rename_i absent
        exact (absent (Array.any_eq_true.mpr ⟨i, lt, by rw [eq]⟩)).elim
    rename_i noInd
    unfold readRecord at read
    rw [info] at read
    dsimp only at read
    rw [ite_eq_right noInd] at read
    split at read
    · rename_i recursors
      have := Array.all_eq_true.mp recursors i lt
      simp [eq] at this
    split at read
    case isFalse => cases read
    rename_i defs
    intro j hj
    have hd := Array.all_eq_true.mp defs j hj
    rw [Array.getElem?_eq_getElem hj]
    cases atJ : ms[j] <;> simp [atJ] at hd ⊢
  refine ⟨all, ?_⟩
  unfold InLogic
  rw [info]
  intro m mem
  obtain ⟨j, atJ⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
  obtain ⟨e, pos⟩ := all j (Array.getElem?_eq_some_iff.mp atJ).1
  cases Option.some.inj (atJ.symm.trans pos)
  obtain ⟨_, _, _, _, step⟩ := readRecordBare_definition read (.member info pos)
  unfold readDefinition at step
  obtain ⟨_, _, step⟩ := bind_ok step
  obtain ⟨_, _, step⟩ := bind_ok step
  obtain ⟨_, _, step⟩ := bind_ok step
  change safetyDeclineOf e.kind e.safety = none
  unfold lowerDefinition at step
  cases safe : safetyDeclineOf e.kind e.safety with
  | none => rfl
  | some reason =>
    simp [safe, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at step

/-- The role table and physical member index determine the key. Both
readers agree on the type and on the proof before the projection rewrite. -/
theorem uniform_member_reads (W : Type u) [SetTheory W]
    {b : Ix.Kernel.Admission.Binding} {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef _root_.Address → Option ReducibilityHint}
    {env : Env .anon} {t : RoleTable} {i : UInt64} {owner a : _root_.Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {d : Ixon.Definition} {V : View}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpensRecord records limits a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (block : OpensRecord records limits owner c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm)
    (siblings : ∀ j, j < ms.size → j ≠ i.toNat →
      OpensRecord records limits (Core.dprjAddr owner j)
        ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
    (heldProjection : recordOf V.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (heldBlock : recordOf V.env owner = some c)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → V.env.blobs.get? x = some bytes) :
    ∃ cs ev ds declared raw, decodeRecords limits records = .ok cs ∧
      TheoremReading W (streamContext Address.admissionHash t pre cs blobs hint) pre.state
        cs env ev ds a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ owner c i.toNat d ∧
      (streamContext Address.admissionHash t pre cs blobs hint).memberKey (.member owner i.toNat) =
        .ok (keyOf t a) ∧
      (definitionMemberReader (streamContext Address.admissionHash t pre cs blobs hint) owner c).read
        d.typ = .ok declared ∧
      (definitionMemberReader (streamContext Address.admissionHash t pre cs blobs hint) owner c).read
        d.value = .ok raw ∧
      (exprReader t (fun x => V.env.blobs.get? x) c id (blockSelf t owner ms)).read
        d.typ = .ok declared ∧
      (exprReader t (fun x => V.env.blobs.get? x) c id (blockSelf t owner ms)).read
        d.value = .ok raw ∧
      Reads t V.env a (.thmInfo ⟨keyOf t a, List.range d.lvls.toNat, declared⟩ raw) := by
  obtain ⟨auth, hash, _, table, cs, ev, ds, hadm, decode, _, selected, mem, fidelity, reading⟩ :=
    checkUniformWith_theoremAt W accepted (.projected opening rfl block info slot kind)
  obtain rfl := Except.ok.inj (hadm.symm.trans admitted)
  have checked := (Claim.admitBinding_inv hadm).2.2.2.2.1
  have read := (decodeRecords_ok_iff ..).mp decode
  have store := IxVM.Refinement.Endpoint.uniform_store_exact (hint := hint) auth read prepared
  let cx := streamContext Address.admissionHash table pre cs blobs hint
  have held : cx.store owner = some c := fidelity.owner owner c mem
  have address : a = Core.dprjAddr owner i.toNat := by
    rw [Address.admissionHash_eq] at hash
    simpa [Core.dprjAddr, Core.projAddr] using hash
  have wire := (IxVM.Refinement.Endpoint.input_wire read (owner, c) mem).1
  change c.info.wireWF at wire
  rw [info] at wire
  have width : ms.size < UInt64.size := wire.1
  obtain ⟨_, _, _, _, _, _, _, stream, _⟩ := readUniform_spec fidelity.read
  obtain ⟨_, rows, _, _⟩ := readStreamBareWithStored_spec stream
  obtain ⟨_, _, readBlock, _⟩ := rows.mem_input mem
  obtain ⟨all, logic⟩ := blockShape readBlock info slot
  have key : ∀ j, j < ms.size →
      cx.memberKey (.member owner j) = .ok (keyOf table (Core.dprjAddr owner j)) := by
    intro j lt
    obtain ⟨e, atJ⟩ := all j lt
    have proj : cx.store (Core.dprjAddr owner j) =
        some ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩ := by
      by_cases eq : j = i.toNat
      · subst j
        rw [← address]
        simpa using fidelity.owner _ _ selected
      obtain ⟨bytes, input, parsed⟩ := siblings j lt eq
      exact fidelity.owner _ _ (Ix.Kernel.Admission.readAt read input parsed)
    exact Assembly.streamContext_memberKey_dprj_at store checked held info atJ
      (Nat.lt_trans lt width) (fun _ _ => ⟨_, proj⟩)
      (fun _ hit => Option.some.inj (hit.symm.trans proj))
  have selectedKey := key i.toNat (Array.getElem?_eq_some_iff.mp slot).1
  rw [← address] at selectedKey
  have self : ∀ j k, (if j < ms.size then some (cx.memberKey (.member owner j)) else none) =
      some (.ok k) → blockSelf table owner ms j = some (.ok k) := by
    intro j k hit
    split at hit
    · rename_i lt
      obtain ⟨e, atJ⟩ := all j lt
      rw [key j lt] at hit
      rw [blockSelf, atJ]
      exact hit
    · cases hit
  have keys : ∀ x k, cx.keyAt x = .ok k → k = keyOf table x :=
    fun _ _ hk => Assembly.streamContext_keyAt_ok_inv store checked hk
  have move {e : Ixon.Expr} {v : Expr .anon}
      (h : (definitionMemberReader cx owner c).read e = .ok v) :
      (exprReader table (fun x => V.env.blobs.get? x) c id (blockSelf table owner ms)).read e =
        .ok v := by
    simp only [definitionMemberReader, info] at h
    exact ReaderReads.exprReader_mono (blob := cx.blob) blobCompat
      (ReaderReads.read_reads checked keys self h)
  have retained := reading
  obtain ⟨_, _, _, _, _, _, _, declared, raw, _, _, _, _, _, _, _, _, typ, body, _⟩ := reading
  have converted := move typ
  have proof := move body
  refine ⟨cs, ev, ds, declared, raw, decode, retained, selectedKey, typ, body, converted, proof,
    _, heldProjection, c, ms, d, ?_, declared, raw, converted, proof, ?_⟩
  · refine ⟨heldBlock, info, slot, ?_, address, logic⟩
    simp [memberProjection]
  · simp [DefnShape, kind]

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.uniform_member_reads [propext, Classical.choice, Quot.sound]
