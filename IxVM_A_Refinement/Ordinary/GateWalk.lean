import IxVM_A_Refinement.Ordinary.Normalized
import IxVM_A_Refinement.Ordinary.FamilyGraph

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core
open IxVM.Refinement.Claim
open Ix.Kernel.Inductives.Gate (classShapes recordPins)
open Ix.Kernel.Reader (indRecordOf)

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 130000

private theorem ownerStored {calls cs : List (Call F)} {env : Ixon.Env} {rc block output : SV}
    {a : ByteAddr} {h last : Heap F} (stored : LoadedReads.HashedRecordsStored calls env)
    (base : AddressRef h a block) (inside : ∀ cl ∈ cs, cl ∈ calls)
    (observed : ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h output last cs) :
    ∃ source, recordOf env (ixAddr a) = some source := by
  match Obs.«KernelModeled::check_modeled_block».obs observed with
  | .run (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    match Obs.«KernelModeled::check_family».obs check with
    | .run (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := load)
        (hc1474 := children) .. =>
      have earlier := hint.heap_extends.trans (clean.heap_extends.trans order.heap_extends)
      obtain ⟨_, bs, c, size, hash, key, exactRead, read, _⟩ :=
        Ingress.load_verified_constant_decode_bounded (Bytes.repAddressRef_heapMono₂ addrTy earlier base) load
      have hashed := Core.hashed_mono (fun cl hit => inside cl (by rw [parts, children]; simp [hit])) hash
      obtain ⟨lc, get, bytes, _⟩ := stored _ _ hashed (by simpa only [ByteArray.size, List.size_toArray] using size)
        read exactRead
      rw [key] at get
      change env.consts.get? (Core.ixAddr a) = some lc at get
      exact ⟨c, by rw [recordOf, get, Option.bind_some, bytes, exactRead]; rfl⟩

/-- Both halves of the class family are in the same run store and the
record gate reads the admitted table and the blobs of that very store. -/
def StoredGate (calls : List (Call F)) (t : Ix.Kernel.RoleTable) (env : Ixon.Env)
    (owner recAddr : ByteAddr) (block : SV) : Prop :=
  ∃ (source : Ixon.Constant) (members : Array Ixon.MutConst) (first : Ixon.Inductive)
      (inds : List Ixon.Inductive) (c : Ixon.Constant) (rs : Array Ixon.MutConst) (delta : Nat)
      (flat : SV) (entries : List SV) (endHeap : Heap F),
    recordOf env (ixAddr owner) = some source ∧ source.info = .muts members ∧
    members[0]? = some (.indc first) ∧ members.toList = inds.map .indc ∧
    recordOf env (ixAddr recAddr) = some c ∧ c.info = .muts rs ∧ 1 < rs.size ∧
    (∀ m ∈ rs.toList, ∃ r, m = .recr r) ∧ delta ≤ 1 ∧
    Generated calls owner block flat (.field (delta : F)) entries endHeap ∧
    OriginalPrefix calls owner endHeap members.size entries ∧ entries.length = rs.size ∧
    (∀ (i : Nat) (r : Ixon.Recursor), rs[i]? = some (.recr r) →
      ∃ item, entries[i]? = some item ∧ TargetShape calls endHeap item r) ∧
    RecursorsPinned calls flat delta first rs ∧
    (∀ ind ∈ inds, NormalizedFormer t (fun x => env.blobs.get? x) owner source members ind) ∧
    ∃ records,
      (inds.mapM fun i => i.ctors.toList.mapM (ctorWireAt t (fun x => env.blobs.get? x)
        (ixAddr owner) source members)) = some records ∧
      (∀ row ∈ records, StableFields first.params.toNat row) ∧
      let facts := wireFacts first inds (classShapesAt rs.toList) delta
      classShapes facts records = classShapesAt rs.toList ∧
      recordPins facts (inds.map indRecordOf) records (recordRows rs.toList) = .ok

theorem WireGateAt.stored {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {block locator : SV} {h mid : Heap F} {owner family : Ixon.Constant}
    (gate : WireGateAt calls block h a b locator mid)
    (ht : t.check = .ok ()) (store : LoadedReads.RunStore calls env)
    (firstRecord : recordOf env (ixAddr a) = some owner)
    (secondRecord : recordOf env (ixAddr b) = some family) :
    StoredGate calls t env a b block := by
  obtain ⟨input, source, members, first, inds, bytes, c, rs, flat, delta, entries, endHeap,
    _, hash, key, parse, shape, zero, order, _, _, _, hashed, loc, decode, rows, large, only,
    bit, generated, pre, size, selected, pins, checked⟩ := gate
  have eo := store.record_eq (store.recordOf_eq_recordAt _ ▸ firstRecord) hash key parse
  have er := store.record_eq (store.recordOf_eq_recordAt _ ▸ secondRecord) hashed loc decode
  subst owner family
  obtain ⟨formers, records, read, typed, split, passed⟩ := checked t (fun x => env.blobs.get? x) ht store.blobs
  exact ⟨source, members, first, inds, c, rs, delta, flat, entries, endHeap, firstRecord, shape, zero,
    order, secondRecord, rows, large, only, bit, generated, pre, size, selected, pins,
    fun ind hit => (formers ind hit).normalized, records, read, stableOfGate passed typed, split, passed⟩

def GatedTop (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (seeds : List _root_.Address) (env : Ixon.Env) (lim : Option Nat)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat) : Prop :=
  OrdinaryTop calls b t seeds env lim Top rank ∧ Typing.TopGraph t env seeds Top rank ∧
  ∀ rc block h, RCLimRep t b lim h rc →
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid recAddr owner,
      Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid recAddr locator ∧ AddressRef h owner block ∧
      WireGateAt calls block h owner recAddr locator mid ∧
      StoredGate calls t env owner recAddr block ∧
      (∃ last, CheckedRecord calls block locator recAddr owner last) ∧
      ∀ x, Typing.UsedRef env (ixAddr recAddr) x →
        RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
        (Typing.Covered t x ∨ Typing.NeedOk env x) ∧
        ∃ child, recordOf env x = some child ∧
          (LocalMember child (ixAddr owner) ∨ Typing.Covered t x ∨ Top x)

def GateWalk (calls : List (Call F)) (d : Digest) : Prop :=
  ∀ bytes c, Ix.Claim.de bytes = .ok c → packDigest (_root_.Address.blake3Pure bytes) = d →
    InScopeTyping c → ∀ V seeds, ClaimSeeds c V seeds →
    ∀ ctx, c.context? = some ctx → ∀ tb t,
      Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t →
      V.HashedCollision (bytes :: tb :: committedFootprint) calls ∨
      ∃ lim Top rank, GatedTop calls ctx.binding t seeds
        (runEnv ⟨ctx.binding, tb⟩ (t := t) calls) lim Top rank

theorem gateWalk_source : SourceSoundBounded GateWalk := by
  intro d value heap calls ev bound bytes c hde hpack hscope V seeds hseeds ctx hctx tb t hadm
  rcases ordinaryWalk_source d value heap calls ev bound bytes c hde hpack hscope V seeds
      hseeds ctx hctx tb t hadm with collision | ⟨lim, Top, rank, previous⟩
  · exact .inl collision
  obtain ⟨walk, graph⟩ := ordinaryGraph previous
  have unique : ¬ HashConflict calls := by
    rintro ⟨_, _, hx, hy, ne, same⟩
    exact ne (walk.1.runStore.hashed_inj hx hy same)
  have checked := (checkedBlocks_source d value heap calls ev bound).2.resolve_left unique
  refine .inr ⟨lim, _, rank, walk, graph, ?_⟩
  intro rc block h role member
  obtain ⟨locator, mid, last, recAddr, owner, family, hint, ref, base, rec, atRec, refs⟩ :=
    walk.2 rc block h role member
  obtain ⟨out, stop, cs, run, sub⟩ := ev.call_observed member
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out stop cs at run
  obtain ⟨_, atBlock⟩ := ownerStored walk.1.hashedStored base sub run
  have original := checked rc block h owner base member
  have selected := CheckedRecord.selection bound unique hint ref base (original.primary bound unique) rec
  have gate := selected.wireGateAt unique original
  exact ⟨locator, mid, recAddr, owner, hint, ref, base, gate,
    gate.stored walk.1.check_ok walk.1.runStore atBlock atRec, ⟨last, rec⟩, refs⟩

theorem gateWalk_circuit : CircuitSound GateWalk :=
  circuitSound_of_bounded circuitToSource gateWalk_source

def GatedExport (calls : List (Call F)) (d : Digest) : Prop :=
  Typing.ClaimExport (fun t seeds env lim top rank =>
    ∃ b, GatedTop calls b t seeds env lim top rank) calls d

theorem gatedExport_source : SourceSoundBounded GatedExport := by
  intro d value heap calls run bound bytes c parsed digest scope V seeds seed ctx hctx tb t admitted
  rcases gateWalk_source d value heap calls run bound bytes c parsed digest scope V seeds
      seed ctx hctx tb t admitted with collision | ⟨lim, top, rank, gated⟩
  · exact .inl collision
  · exact .inr ⟨_, lim, top, rank, gated.1.1.runStore, ctx.binding, gated⟩

theorem gatedExport_circuit : CircuitSound GatedExport :=
  circuitSound_of_bounded circuitToSource gatedExport_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.gateWalk_circuit [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxVM_A.Ordinary.gatedExport_circuit [propext, Classical.choice, Quot.sound]
