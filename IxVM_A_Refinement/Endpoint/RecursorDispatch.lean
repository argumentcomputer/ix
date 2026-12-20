import IxVM_A_Refinement.Endpoint.NativeReplay
import IxVM_A_Refinement.Claim.TopProj
import IxVM_A_Refinement.Claim.TopValue
import IxCK.Kernel.Audit.Axioms

/-! # Recursor K decisions in the typing walk

These observations bind the serialized flag to the actual dispatch on
the same declaration. The stored environment's firing fields are separate
from the input flag. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace IxVM.Refinement.Endpoint

open Aiur (SourceValue Heap loadValue)
open Aiur.Generic.SourceSemantics (ObsFn Call)
open IxVM.Consistency
open IxVM_A (F)

/-- The native check compared the recursor's own serialized K flag with
the verdict for the loaded parent, or the modeled arm required both
flags to be false and checked the entire family. -/
def RecursorGuard (calls : List (Call F)) (rc ci ap block : SourceValue F) (r : Ixon.Recursor) : Prop :=
  (∃ mh result final cs parentInfo parent h h',
    ObsFn IxVM_A.source.world "KernelCheck::check_recursor_member" [rc, ci, ap] mh result final cs ∧
    (∀ cl ∈ cs, cl ∈ calls) ∧ NativeReplay.NativeMember cs rc ci ap mh ∧
    NativeReplay.Replayed cs "KernelCheck::compute_k_target" [rc, parentInfo, parent]
      h (Ingress.repBoolField r.k) h') ∨
  (r.k = false ∧ r.isUnsafe = false ∧
    ∃ family mh result final cs,
      ObsFn IxVM_A.source.world "KernelModeled::check_family" [rc, family, block] mh result final cs ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧ NativeReplay.FamilyStructure cs family block)

private theorem flag_false {b : Bool} (h : Ingress.repBoolField b = .field 0) : b = false := by
  cases b
  · rfl
  · exact absurd (Aiur.Value.field.inj h) one_ne_zero

private theorem guard_of_rec {r : Ixon.Recursor}
    {rc ci ap nl ty np ni motives minors rules block pos output : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (info : ci = .construct Core.kciEnum "Rec" [nl, ty, np, ni, motives, minors, rules,
      Ingress.repBoolField r.k, Ingress.repBoolField r.isUnsafe, block, pos])
    (ev : ObsFn IxVM_A.source.world "KernelCheck::check_const" [rc, ci, ap] h output h' cs) :
    RecursorGuard cs rc ci ap block r := by
  match Obs.«KernelCheck::check_const».obs ev with
  | .Axiom_n1 (hv37 := shape) ..
  | .Axiom_other_n0 (hv37 := shape) ..
  | .Axiom_other_other (hv37 := shape) ..
  | .Defn (hv269 := shape) ..
  | .Thm (hv526 := shape) ..
  | .Opaque (hv825 := shape) ..
  | .Quot (hv1076 := shape) ..
  | .Induct_n0 (hv1240 := shape) ..
  | .Induct_other_n0 (hv1240 := shape) ..
  | .Induct_other_other (hv1240 := shape) ..
  | .Ctor_n0_n0 (hv1989 := shape) ..
  | .Ctor_n0_other (hv1989 := shape) ..
  | .Ctor_other_n0 (hv1989 := shape) ..
  | .Ctor_other_other (hv1989 := shape) .. =>
    exact absurd (Aiur.Value.construct.inj (info.symm.trans shape)).2.1 (by decide)
  | .Rec_n0 (ev3068 := member) (hc3093 := children) .. =>
    have native := NativeReplay.native_member member
    have keep := native
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      shape, _, _, _, _, compute, _⟩ := native
    have fields := (Aiur.Value.construct.inj (info.symm.trans shape)).2.2
    simp only [List.cons.injEq] at fields
    obtain ⟨_, _, _, _, _, _, _, k, _⟩ := fields
    rw [← k] at compute
    exact .inl ⟨_, _, _, _, _, _, _, _, member,
      fun _ hx => by rw [children]; simp [hx], keep, compute⟩
  | .Rec_other (hv2727 := shape) (heq3124 := k) (heq3151 := safe) (ev3157 := family)
      (hc3182 := children) .. =>
    have fields := (Aiur.Value.construct.inj (info.symm.trans shape)).2.2
    simp only [List.cons.injEq] at fields
    obtain ⟨_, _, _, _, _, _, _, hk, hu, hb, _⟩ := fields
    subst hb
    exact .inr ⟨flag_false (hk.trans k), flag_false (hu.trans safe), _, _, _, _, _, family,
      fun _ hx => by rw [children]; simp [hx], NativeReplay.family_structure family⟩

/-- The independently decoded record, or the projected member of its
owner. The physical index and the associated recursor belong to the same
walk store as the check. -/
def RecursorSlot (E : Ixon.Env) (c : Ixon.Constant) (r : Ixon.Recursor) : Prop :=
  c.info = .recr r ∨
    ∃ p owner ms, c.info = .rPrj p ∧ recordOf E p.block = some owner ∧
      owner.info = .muts ms ∧ ms[p.idx.toNat]? = some (.recr r)

def RecursorChecked (calls : List (Call F)) (binding : Address) (t : Ix.Kernel.RoleTable)
    (lim : Option Nat) (a : Address) (r : Ixon.Recursor) : Prop :=
  ∃ rc ap ptr ci ty rules block position h m after result loads checks,
    Claim.RCLimRep t binding lim m rc ∧ Core.BaseSeams.addr h ap a ∧
    ObsFn IxVM_A.source.world "Ingress::get_ci" [ap] h ptr m loads ∧
    (∀ cl ∈ loads, cl ∈ calls) ∧ loadValue m ptr = .ok ci ∧
    ci = .construct Core.kciEnum "Rec"
      [.field (r.lvls.toNat : F), ty, .field (r.params.toNat : F), .field (r.indices.toNat : F),
        .field (r.motives.toNat : F), .field (r.minors.toNat : F), rules, Ingress.repBoolField r.k,
        Ingress.repBoolField r.isUnsafe, block, .field position] ∧
    ObsFn IxVM_A.source.world "KernelCheck::check_const" [rc, ci, ap] m result after checks ∧
    (∀ cl ∈ checks, cl ∈ calls) ∧ RecursorGuard checks rc ci ap block r

/-- The recursor bit is checked on the actual loaded declaration, for both
standalone recursors and projections into a mutual recursor block. -/
theorem recursor_checked {calls : List (Call F)} {E : Ixon.Env}
    {binding : Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {a : Address} {c : Ixon.Constant} {r : Ixon.Recursor}
    (bound : Bounded calls) (store : LoadedReads.RunStore calls E)
    (record : recordOf E a = some c) (slot : RecursorSlot E c r)
    (checked : Claim.CheckedLimAt calls binding t a lim) :
    RecursorChecked calls binding t lim a r := by
  obtain ⟨h, m, after, rc, ap, ptr, ci, result, loads, checks, _, context, ⟨wa, addr, eq⟩,
    _, ev, _, sub, loaded, verify, _, inside⟩ := checked
  obtain ⟨_, _, _, _, hashed, atKey, exactRead, _, _, _, raw⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono bound sub) addr ev
  have same := store.record_eq ((store.recordOf_eq_recordAt _).symm.trans record)
    (Core.hashed_mono sub hashed) (atKey.trans eq) exactRead
  rw [same] at raw
  have finish {refs addrs univs shares blobs b i}
      (payload : Ingress.RawRecrValRep refs addrs univs shares blobs m r b i ci) :
      RecursorChecked calls binding t lim a r := by
    obtain ⟨_, _, _, _, _, _, ty, rules, block, _, _, _, shape, _⟩ := payload
    exact ⟨rc, ap, ptr, ci, ty, rules, block, _, h, m, after, result, loads, checks,
      context, ⟨wa, addr, eq⟩, ev, sub, loaded, shape, verify, inside, guard_of_rec shape verify⟩
  unfold Ingress.GetCIRawResult at raw
  rcases slot with single | ⟨p, owner, ms, projected, ownerAt, info, atIndex⟩
  · rw [single] at raw
    obtain ⟨_, held, payload⟩ := raw
    rw [← Except.ok.inj (loaded.symm.trans held)] at payload
    exact finish payload
  · rw [projected] at raw
    obtain ⟨_, _, _, _, _, _, seen, hash, de, _, block, member, held, payload⟩ := raw
    have equalOwner := store.record_eq ((store.recordOf_eq_recordAt _).symm.trans ownerAt)
      (Core.hashed_mono sub seen) hash de
    subst equalOwner
    obtain rfl := Ixon.ConstantInfo.muts.inj (block.symm.trans info)
    rw [Array.getElem?_toList, atIndex] at member
    obtain rfl := Ixon.MutConst.recr.inj (Option.some.inj member)
    rw [← Except.ok.inj (loaded.symm.trans held)] at payload
    exact finish payload

theorem walked_recursor_checked {calls : List (Call F)} {E : Ixon.Env}
    {binding : Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List Address} {Top : Address → Prop} {rank : Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {a : Address} {c : Ixon.Constant} {r : Ixon.Recursor}
    (reached : Top a) (record : recordOf E a = some c) (slot : RecursorSlot E c r) :
    RecursorChecked calls binding t lim a r := by
  obtain ⟨_, hc, checked⟩ := walk.checked a reached
  obtain rfl := Option.some.inj (hc.symm.trans record)
  refine recursor_checked bound walk.runStore hc slot (checked.resolve_left ?_)
  rintro ⟨_, block, _⟩
  rcases slot with single | ⟨_, _, _, proj, _⟩
  · rw [single] at block; cases block
  · rw [proj] at block; cases block

/-- A recursor in a top-walked mutual block is checked at its actual
projection address, even when the projection was not itself a seed. -/
theorem walked_member_recursor_checked {calls : List (Call F)} {E : Ixon.Env}
    {binding : Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List Address} {Top : Address → Prop} {rank : Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {B : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {k : Nat} {r : Ixon.Recursor}
    (reached : Top B) (record : recordOf E B = some c)
    (block : c.info = .muts ms) (atSlot : ms[k]? = some (.recr r)) :
    RecursorChecked calls binding t lim (memberAddr B k (.recr r)) r := by
  obtain ⟨_, hc, checked⟩ := walk.checked B reached
  obtain rfl := Option.some.inj (hc.symm.trans record)
  obtain ⟨_, info, all⟩ := checked.resolve_right (Claim.checked_not_block walk.runStore hc block)
  obtain rfl := Ixon.ConstantInfo.muts.inj (info.symm.trans block)
  have member := all k (Array.getElem?_eq_some_iff.mp atSlot).1
  obtain ⟨lt, recAt⟩ := LoadedReads.memberCheckedLimAt_record bound walk.runStore walk.hashedStored
    member atSlot
  have proj := walk.runStore.recordOf_of_recordAt recAt
  refine recursor_checked bound walk.runStore proj (.inr ⟨⟨k.toUInt64, B⟩, _, _, rfl, hc, info, ?_⟩)
    (Typing.memberCheckedLimAt_checkedLimAt bound member atSlot)
  have eq : k.toUInt64.toNat = k := by
    change (UInt64.ofNat k).toNat = k
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt lt
  simpa only [eq] using atSlot

/-- K metadata of every recursor inspected by the top walk. These are
facts about the serialized bit and the checking calls, independent of
how the kernel fills the remaining rule fields. -/
def RecursorGuards (calls : List (Call F)) (binding : Address) (t : Ix.Kernel.RoleTable)
    (lim : Option Nat) (E : Ixon.Env) (Top : Address → Prop) : Prop :=
  (∀ a c r, Top a → recordOf E a = some c → RecursorSlot E c r →
    RecursorChecked calls binding t lim a r) ∧
  (∀ B c ms k r, Top B → recordOf E B = some c → c.info = .muts ms →
    ms[k]? = some (.recr r) → RecursorChecked calls binding t lim (memberAddr B k (.recr r)) r)

theorem recursor_guards {calls : List (Call F)} {E : Ixon.Env}
    {binding : Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List Address} {Top : Address → Prop} {rank : Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank) :
    RecursorGuards calls binding t lim E Top :=
  ⟨fun _ _ _ => walked_recursor_checked bound walk,
    fun _ _ _ _ _ => walked_member_recursor_checked bound walk⟩

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.recursor_guards [propext, Classical.choice, Quot.sound]
