import IxVM_A_Refinement.Ordinary.ClassAlignment

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open Ix.Kernel.Inductives.Gate
open Ix.Kernel.Reader (indRecordOf ctorRecordOf)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

private theorem fieldCounts {t : Ix.Kernel.RoleTable} {blob : _root_.Address → Option ByteArray}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {facts : BlockFacts} :
    ∀ (ctors : List Ixon.Constructor) (records : List (CtorRecord .anon)) (i : Nat),
      ctors.mapM (ctorWireAt t blob B cb ms) = some records →
      ctorPins facts i records = .ok →
      ctorFieldsOf facts.nP records = ctors.map (·.fields.toNat) := by
  intro ctors
  induction ctors with
  | nil =>
    intro records i read _
    cases read
    rfl
  | cons ct rest ih =>
    intro records i read pins
    rw [List.mapM_cons] at read
    obtain ⟨rec0, hrec, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rows, hrows, ret⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj ret
    obtain ⟨type, _, rfl⟩ := Option.map_eq_some_iff.mp hrec
    rw [ctorPins] at pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    rename_i eq
    have count : ct.fields.toNat + facts.nP = piCount type := by
      simpa [ctorRecordOf] using eq
    rw [ctorFieldsOf, List.map_cons, ih rows (i + 1) hrows pins]
    simp only [ctorRecordOf, ← count, Nat.add_sub_cancel]

private theorem zip_shapes {α β γ : Type} (f : α → β) (g : α → γ) (xs : List α) :
    (xs.map f).zip (xs.map g) = xs.map fun x => (f x, g x) := by
  induction xs <;> simp_all

private theorem ctorShapes {t : Ix.Kernel.RoleTable} {blob : _root_.Address → Option ByteArray}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {facts : BlockFacts} :
    ∀ (inds : List Ixon.Inductive) (rows : List (List (CtorRecord .anon))),
      (inds.mapM fun i => i.ctors.toList.mapM (ctorWireAt t blob (ixAddr b) c ms)) = some rows →
      ctorsPins facts rows = .ok →
      rows.map (ctorFieldsOf facts.nP) = inds.map fun i => i.ctors.toList.map (·.fields.toNat)
  | [], rows, read, _ => by cases read; rfl
  | i :: inds, rows, read, pins => by
    rw [List.mapM_cons] at read
    obtain ⟨first, hfirst, later⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail, htail, ret⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl := Option.some.inj ret
    rw [ctorsPins] at pins
    cases ok : ctorPins facts 0 first <;> rw [ok, Verdict.andThen] at pins <;> try cases pins
    rw [List.map_cons, List.map_cons, fieldCounts _ _ _ hfirst ok, ctorShapes inds tail htail pins]

/-- The original slots use member telescopes and the suffix uses
the recorded constructors of the actual container in each class. -/
def wireFacts (first : Ixon.Inductive) (inds : List Ixon.Inductive)
    (sh : List (Nat × List Nat)) (off : Nat) : BlockFacts :=
  { nP := first.params.toNat, nLvls := first.lvls.toNat
    memberIdx := inds.map (·.indices.toNat)
    auxIdx := (sh.drop inds.length).map Prod.fst
    auxCtorFields := (sh.drop inds.length).map Prod.snd
    large := off == 1, k := false }

theorem assemble {first : Ixon.Inductive} {inds : List Ixon.Inductive}
    {sh : List (Nat × List Nat)} {off : Nat}
    {rows : List (List (CtorRecord .anon))} {rs : List RecRecord}
    (len : rows.length = inds.length)
    (ip : indPins (wireFacts first inds sh off) (inds.map indRecordOf)
      (inds.map (·.indices.toNat)) = .ok)
    (cp : ctorsPins (wireFacts first inds sh off) rows = .ok)
    (counts : rows.map (ctorFieldsOf (wireFacts first inds sh off).nP) =
      inds.map (fun i => i.ctors.toList.map (·.fields.toNat)))
    (orig : sh.take inds.length = inds.map indShape)
    (rp : recPins (wireFacts first inds sh off) sh.length (totalCtors sh) rs sh = .ok) :
    classShapes (wireFacts first inds sh off) rows = sh ∧
    recordPins (wireFacts first inds sh off) (inds.map indRecordOf) rows rs = .ok := by
  let facts := wireFacts first inds sh off
  have full : classShapes facts rows = sh := by
    unfold classShapes
    rw [counts]
    change (inds.map (·.indices.toNat)).zip _ ++
      ((sh.drop inds.length).map Prod.fst).zip ((sh.drop inds.length).map Prod.snd) = sh
    rw [zip_shapes, zip_shapes]
    change inds.map indShape ++ _ = sh
    rw [← orig]
    simp
  refine ⟨full, ?_⟩
  have aux : facts.auxIdx.length = facts.auxCtorFields.length := by simp [facts, wireFacts]
  change indPins facts _ facts.memberIdx = .ok at ip
  change ctorsPins facts rows = .ok at cp
  change recPins facts sh.length (totalCtors sh) rs sh = .ok at rp
  change recordPins facts _ rows _ = .ok
  simp only [recordPins, full, List.length_map, len, aux, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, ip, cp, Verdict.andThen, rp]

private theorem sameBytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

private theorem memberBound {calls : List (Call F)} {b : ByteAddr} {block : SV}
    {input : ByteArray} {source : Ixon.Constant} {members : Array Ixon.MutConst}
    (unique : ¬ HashConflict calls)
    (hashed : Hashed calls input) (key : _root_.Address.blake3Pure input = ixAddr b)
    (decode : Ixon.deConstantExact input = .ok source) (shape : source.info = .muts members)
    (checked : CheckedOriginals calls b block) : members.size < 2 ^ 39 := by
  obtain ⟨data, c, ms, _, _, _, actual, owner, decoded, table, _, size, _⟩ := checked
  have same := sameBytes unique actual hashed (owner.trans key.symm)
  subst data
  have eq := Except.ok.inj (decoded.symm.trans decode)
  subst c
  have rows := Ixon.ConstantInfo.muts.inj (table.symm.trans shape)
  subst ms
  exact size

/-- The checked primary records and every generated class in a mutual
or nested family agree on the complete physical G1 record gate. -/
def WireGateAt (calls : List (Call F)) (block : SV) (h : Heap F)
    (a b : ByteAddr) (locator : SV) (mid : Heap F) : Prop :=
  ∃ (input : ByteArray) (source : Ixon.Constant) (members : Array Ixon.MutConst)
      (first : Ixon.Inductive) (inds : List Ixon.Inductive)
      (bytes : ByteArray)
      (c : Ixon.Constant) (rs : Array Ixon.MutConst) (flat : SV) (delta : Nat)
      (entries : List SV) (endHeap : Heap F),
    AddressRef h a block ∧ Hashed calls input ∧ _root_.Address.blake3Pure input = ixAddr a ∧
    Ixon.deConstantExact input = .ok source ∧ source.info = .muts members ∧
    members[0]? = some (.indc first) ∧ members.toList = inds.map .indc ∧
    ElimRead calls a source members first (.field (delta : F)) ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧ AddressRef mid b locator ∧
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts rs ∧ 1 < rs.size ∧
    (∀ m ∈ rs.toList, ∃ r, m = .recr r) ∧ delta ≤ 1 ∧
    Generated calls a block flat (.field (delta : F)) entries endHeap ∧
    OriginalPrefix calls a endHeap members.size entries ∧ entries.length = rs.size ∧
    (∀ (i : Nat) (r : Ixon.Recursor), rs[i]? = some (.recr r) →
      ∃ item, entries[i]? = some item ∧ TargetShape calls endHeap item r) ∧
    RecursorsPinned calls flat delta first rs ∧
    ∀ (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray),
      t.check = .ok () → BlobCoverage calls blob →
      (∀ ind ∈ inds, Former t blob a source members ind) ∧
      ∃ records, (inds.mapM fun i => i.ctors.toList.mapM (ctorWireAt t blob (ixAddr a) source members)) =
        some records ∧
        (∀ row ∈ records, ∀ rec ∈ row, CtorShape rec) ∧
        let facts := wireFacts first inds (classShapesAt rs.toList) delta
        classShapes facts records = classShapesAt rs.toList ∧
        recordPins facts (inds.map indRecordOf) records (recordRows rs.toList) = .ok

theorem Selection.wireGateAt {calls : List (Call F)} {block locator : SV} {h mid : Heap F}
    {a b : ByteAddr} (unique : ¬ HashConflict calls) (checked : CheckedOriginals calls a block)
    (selected : Selection calls block h a b locator mid) :
    WireGateAt calls block h a b locator mid := by
  obtain ⟨bytes, c, rs, flat, delta, input, source, members, first,
    base, primary, bit, hashed, key, read, shape, atZero, elimRead, hint, ref, hash, loc, decoded, table,
    large, only, _, alignment, pins⟩ := selected
  have small := memberBound unique hashed key read shape checked
  obtain ⟨data, cb, ms, head, inds, hashedInput, owner, parse, muts, order, initial, primaryRows⟩ := primary
  have same := sameBytes unique hashedInput hashed (owner.trans key.symm)
  subst data
  have eq := Except.ok.inj (parse.symm.trans read)
  subst cb
  have eqRows := Ixon.ConstantInfo.muts.inj (muts.symm.trans shape)
  subst ms
  have eqHead := Ixon.MutConst.indc.inj (Option.some.inj (initial.symm.trans atZero))
  subst head
  have ordered := alignment.originals unique hashed key read shape small order only
  obtain ⟨entries, endHeap, generated, count, selected⟩ := alignment
  obtain ⟨front, _, _, _, _⟩ := ordered
  have memberKinds : ∀ m ∈ members.toList, ∃ i, m = .indc i := by
    intro m hit
    rw [order] at hit
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hit
    exact ⟨i, rfl⟩
  have prefixProof := Generated.prefix unique hashed key read shape small memberKinds generated
  refine ⟨input, source, members, first, inds, bytes, c, rs, flat, delta,
    entries, endHeap, base, hashed, key, read, shape, atZero, order, elimRead, hint, ref, hash, loc,
    decoded, table, large, only, bit, generated, prefixProof, count, selected, pins, ?_⟩
  intro t blob ht cover
  let computed := wireFacts first inds (classShapesAt rs.toList) delta
  obtain ⟨former, ip, records, seen, len, cp, constructors⟩ := primaryRows t blob computed ht cover rfl rfl
  have fields := ctorShapes inds records seen cp
  have elim : (if computed.large then 1 else 0) = delta := by
    have : delta = 0 ∨ delta = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have rp := pins.2.2.2 computed rfl rfl elim rfl
  have size : members.size = inds.length := by
    simpa only [Array.length_toList, List.length_map] using congrArg List.length order
  rw [size] at front
  exact ⟨former, records, seen, constructors, assemble len ip cp fields front rp⟩

def WireGate (calls : List (Call F)) (block : SV) (h : Heap F) : Prop :=
  ∃ a b locator mid, WireGateAt calls block h a b locator mid

theorem RecordChecks.wireGate {calls : List (Call F)} {d : Digest} {rc block : SV} {h : Heap F}
    (facts : RecordChecks calls d) (unique : ¬ HashConflict calls)
    (member : (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls) :
    WireGate calls block h := by
  obtain ⟨a, b, locator, mid, selected⟩ := facts.2.resolve_left unique rc block h member
  have base : AddressRef h a block := by
    obtain ⟨_, _, _, _, _, _, _, _, _, address, _⟩ := selected
    exact address
  have checked := facts.1.1.1.2.resolve_left unique rc block h a base member
  exact ⟨a, b, locator, mid, Selection.wireGateAt unique checked selected⟩

def WireChecks (calls : List (Call F)) (d : Digest) : Prop :=
  RecordChecks calls d ∧
  (HashConflict calls ∨ (∃ blob, BlobCoverage calls blob) ∧
    ∀ rc block h, (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
      WireGate calls block h)

theorem wireChecks_source : SourceSoundBounded WireChecks := by
  intro d value heap calls observed bound
  have facts := recordChecks_source d value heap calls observed bound
  refine ⟨facts, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique
  exact ⟨coverage unique, fun _ _ _ inRun => facts.wireGate unique inRun⟩

theorem wireChecks_circuit : CircuitSound WireChecks :=
  circuitSound_of_bounded circuitToSource wireChecks_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.wireChecks_circuit [propext, Classical.choice, Quot.sound]
