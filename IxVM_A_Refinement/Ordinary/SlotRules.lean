import IxVM_A_Refinement.Ordinary.TargetSize
import IxVM_A_Refinement.Ordinary.MajorPosition
import IxVM_A_Refinement.Ordinary.BlockAddress

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

/-- An authenticated projection and the actual member it targets.
All recorded rules match the constructor list in order, including length
and the field count of each position. -/
def RuleArity (calls : List (Call F)) (flat : SV) (i : Nat) (r : Ixon.Recursor) : Prop :=
  ∃ (bytes raw : ByteArray) (c : Ixon.Constant) (ip : Ixon.InductiveProj)
      (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive),
    Hashed calls raw ∧ Ixon.deConstantExact raw = .ok c ∧ c.info = .iPrj ip ∧
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ip.block ∧
    Ixon.deConstantExact bytes = .ok cb ∧ cb.info = .muts ms ∧
    ms[ip.idx.toNat]? = some (.indc ind) ∧
    r.indices.toNat = ind.indices.toNat ∧
    r.rules.toList.map (·.fields.toNat) = ind.ctors.toList.map (·.fields.toNat) ∧
    ∃ a expected aux args levels pre post checked,
      Observed Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        [flat, .field (i : F)] pre (.tuple [expected, aux, args, levels]) post ∧
      Heap.Extends post checked ∧ AddressRef checked a expected ∧ _root_.Address.blake3Pure raw = Core.ixAddr a

def TargetShape (calls : List (Call F)) (endHeap : Heap F) (entry : SV) (r : Ixon.Recursor) : Prop :=
  ∃ (a : ByteAddr) (expected aux args levels : SV)
      (bytes raw : ByteArray) (c : Ixon.Constant) (ip : Ixon.InductiveProj)
      (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive),
    entry = .tuple [expected, aux, args, levels] ∧ AddressRef endHeap a expected ∧
    Hashed calls raw ∧ _root_.Address.blake3Pure raw = Core.ixAddr a ∧
    Ixon.deConstantExact raw = .ok c ∧ c.info = .iPrj ip ∧
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ip.block ∧
    Ixon.deConstantExact bytes = .ok cb ∧ cb.info = .muts ms ∧
    ms[ip.idx.toNat]? = some (.indc ind) ∧
    r.indices.toNat = ind.indices.toNat ∧
    r.rules.toList.map (·.fields.toNat) = ind.ctors.toList.map (·.fields.toNat)

theorem CheckedSibling.targetAndArity {calls : List (Call F)} {entries : List SV} {endHeap : Heap F} {block locator rc originals flat family np bnl off : SV}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat} {r : Ixon.Recursor}
    (bounded : Bounded calls) (unique : ¬ HashConflict calls)
    (checked : CheckedSibling calls entries endHeap block locator rc originals flat family np bnl off b c ms i r) :
    RuleArity calls flat i r ∧
      ∃ item, entries[i]? = some item ∧ TargetSize calls endHeap item r.rules.size ∧
        TargetShape calls endHeap item r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, raw, _, position⟩ := checked
  obtain ⟨_, _, indexBound, _, _, indexSmallI, _, rules, _, _, _, _, represented, _, rawRules⟩ := raw
  obtain ⟨nl, ty, rp, ni, nm, nn, st, kb, uns, owner, slot, expected, aux, args, levels,
    p, ns, q, parentCalls, pnl, pty, pp, pni, nc, safe, pblk, pidx, own, lvls, elim,
    form, pre, out, post, generation, preLookup, preMajor, shape, ext, rep, postExt, ⟨_, lookup⟩,
    ⟨_, _, majorInside, major⟩, parentInside, parent, loaded, later, inside, canonical⟩ := position
  have fields := (Value.construct.inj (represented.symm.trans shape)).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨_, _, _, niEq, _, _, same, _⟩ := fields
  subst st
  obtain ⟨a, bytes, data, record, ip, cb, members, ind, base, _, pinned, hashed, exactRead, proj,
    address, hashedBlock, key, decode, muts, member, small, count, indexSmall, slotEq, sizeEq, _⟩ :=
    targetParent (RomBound.bounded_mono bounded parentInside) parent loaded
  rw [slotEq, sizeEq] at canonical
  have advance := ext.trans <| lookup.heap_extends.trans <| major.heap_extends.trans <|
    parent.heap_extends.trans later
  have lifted := Ingress.RawRulesRep.mono advance (fun _ hit => hit) rawRules
  have digest := Core.hashed_mono parentInside hashedBlock
  have ok := canonical_fields unique bounded digest key decode muts member small count lifted
    (Bytes.repAddressRef_heapMono₂ Core.addrTy later base) inside canonical
  obtain ⟨indexAt, target, targetRep, keyMatches⟩ := majorIndex unique bounded majorInside major pinned
    (Core.hashed_mono parentInside hashed) exactRead proj digest (key.trans address.symm) decode muts member
  have indexMatches : r.indices.toNat = ind.indices.toNat := by
    have eq := congrArg ZMod.val (Value.field.inj (niEq.trans indexAt))
    have majorSmall : ind.indices.toNat < 72057594037927936 := indexSmall
    rw [fval_natCast (by omega), fval_natCast (by omega)] at eq
    exact eq
  have eqLength := congrArg List.length ok
  simp only [List.length_map, Array.length_toList] at eqLength
  have atI := FlatValues.atIndex rep indexSmallI lookup
  have atEnd := parent.heap_extends.trans <| later.trans <| canonical.heap_extends.trans postExt
  refine ⟨?_, _, atI, ⟨target, expected, aux, args, levels, bytes, data, record, ip, cb, members,
    ind, rfl, Bytes.repAddressRef_heapMono₂ Core.addrTy atEnd targetRep,
    Core.hashed_mono parentInside hashed, keyMatches, exactRead, proj, digest,
    key.trans address.symm, decode, muts, member, eqLength⟩,
    target, expected, aux, args, levels, bytes, data, record, ip, cb, members, ind, rfl,
    Bytes.repAddressRef_heapMono₂ Core.addrTy atEnd targetRep,
    Core.hashed_mono parentInside hashed, keyMatches, exactRead, proj, digest,
    key.trans address.symm, decode, muts, member, indexMatches, ok⟩
  exact ⟨bytes, data, record, ip, cb, members, ind, Core.hashed_mono parentInside hashed,
    exactRead, proj, digest, key.trans address.symm, decode, muts, member,
    indexMatches, ok, target, _, _, _, _, _, _, _, ⟨_, lookup⟩, major.heap_extends, targetRep, keyMatches⟩

theorem CheckedSibling.counts {calls : List (Call F)} {entries : List SV} {endHeap : Heap F} {block locator rc originals flat family np bnl off : SV}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat} {r : Ixon.Recursor}
    {first : Ixon.Inductive} {delta : Nat}
    (checked : CheckedSibling calls entries endHeap block locator rc originals flat family np bnl off b c ms i r)
    (param : np = .field (first.params.toNat : F)) (level : bnl = .field (first.lvls.toNat : F))
    (increment : off = .field (delta : F)) (bit : delta ≤ 1)
    (l : first.lvls.toNat < 4294967296) (p : first.params.toNat < 72057594037927936) :
    r.params.toNat = first.params.toNat ∧ r.lvls.toNat = first.lvls.toNat + delta := by
  obtain ⟨_, _, _, npEq, sum, _, _, _, _, _, _, _, _, _, _, _, raw, _⟩ := checked
  obtain ⟨hl, hp, _⟩ := raw
  rw [level, increment] at sum
  have eq := Decl.evalBinOp_add_nat _ _ sum
  exact ⟨Ingress.natCast_inj_56 hp p (Value.field.inj (npEq.symm.trans param)),
    Ingress.natCast_inj_56 (by omega) (by omega) (Value.field.inj eq)⟩

def RuleChecks (calls : List (Call F)) (d : Digest) : Prop :=
  PrimaryChecks calls d ∧
  (HashConflict calls ∨ ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ (locator : SV) (mid : Heap F) (b : ByteAddr) (bytes : ByteArray)
      (c : Ixon.Constant) (ms : Array Ixon.MutConst) (flat : SV) (delta : Nat)
      (a : ByteAddr) (input : ByteArray) (source : Ixon.Constant) (members : Array Ixon.MutConst)
      (first : Ixon.Inductive),
      AddressRef h a block ∧ PrimaryPins calls a ∧ delta ≤ 1 ∧
      Hashed calls input ∧ _root_.Address.blake3Pure input = Core.ixAddr a ∧
      Ixon.deConstantExact input = .ok source ∧ source.info = .muts members ∧
      members[0]? = some (.indc first) ∧
      Observed "KernelModeled::family_locator" [block] h locator mid ∧ AddressRef mid b locator ∧
      Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
      Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ 1 < ms.size ∧
      (∀ m ∈ ms.toList, ∃ r, m = .recr r) ∧
      (∃ start after, Observed "KernelModeled::reconstruct_flat" [block, .field (delta : F)] start flat after) ∧
      ∀ (i : Nat) (r : Ixon.Recursor), ms[i]? = some (.recr r) →
        r.isUnsafe = false ∧ r.k = false ∧ r.motives.toNat = ms.size ∧
        r.params.toNat = first.params.toNat ∧ r.lvls.toNat = first.lvls.toNat + delta ∧
        RuleArity calls flat i r)

theorem ruleChecks_source : SourceSoundBounded RuleChecks := by
  intro d value heap calls observed bound
  have primary := primaryChecks_source d value heap calls observed bound
  refine ⟨primary, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique rc block h member
  obtain ⟨locator, mid, after, b, a, hint, ref, base, bytes, c, ms, clean, originals, flat, own, family, np, bnl,
    off, start, entries, hash, address, exactRead, shape, large, _, only, entrySize, checked, reconstructed, counts, _⟩ :=
    primary.1.1.2.resolve_left unique rc block h member
  have pins := primary.2.resolve_left unique |>.2 rc block h a base member
  obtain ⟨input, source, members, first, hashed, key, read, table, zero, levels, params,
    lsmall, psmall, bit, _⟩ := counts
  obtain ⟨delta, small, offset⟩ : ∃ delta : Nat, delta ≤ 1 ∧ off = .field (delta : F) := by
    rcases bit with rfl | rfl
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
  rw [offset] at reconstructed
  refine ⟨locator, mid, b, bytes, c, ms, flat, delta, a, input, source, members, first,
    base, pins, small, hashed, key, read, table, zero, hint, ref, hash, address, exactRead, shape,
    large, only, reconstructed, ?_⟩
  intro i r atI
  have row := checked i r atI
  obtain ⟨npEq, levelEq⟩ := row.counts params levels offset small lsmall psmall
  exact ⟨row.1, row.2.1, row.2.2.1, npEq, levelEq,
    (CheckedSibling.targetAndArity bound unique row).1⟩

theorem ruleChecks_circuit : CircuitSound RuleChecks :=
  circuitSound_of_bounded circuitToSource ruleChecks_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ruleChecks_circuit [propext, Classical.choice, Quot.sound]
