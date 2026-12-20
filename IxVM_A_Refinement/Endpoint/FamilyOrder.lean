import IxVM_A_Refinement.Endpoint.NativeReplay
import IxVM_A_Refinement.Ordinary.RecordPins
import IxVM_A_Refinement.Ordinary.FlatMembers
import IxVM_A_Refinement.Ordinary.Trace
import IxVM_A_Refinement.Ordinary.OrdinaryBinding
import IxVM_A_Refinement.Ordinary.OrdinaryBindingDischarge
import IxVM_A_Refinement.Ordinary.DeclaredExport
import IxVM_A_Refinement.Ordinary.ElimStored
import Ix.Cert.RecordTransfer

/-! # Family order across independent binding runs

A family record can have several possible locations. For a given inductive
block the elimination offset and original member slots are determined by the
block record and blobs alone, while each run retains its generated class list,
recursor pins, and wire gate. Equality across runs uses the bytes each run
hashed, with no agreement premise on their payloads.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (RoleTable)
open IxVM_A.Ordinary (ByteAddr SV AddressRef FlatValues Generated OriginalPrefix
  RecursorsPinned TargetShape LargeOK WireGateAt StoredGate OrdinaryGateAt
  OrdinaryGroupClosure OrdinaryBindingRun ordinaryFamOf ordinaryRecordGate_source
  ordinaryBindingClaimExport classShapesAt recordRows indShape CheckedOriginals
  checkedBlocks_source ObservedIn)

private theorem recordOf_some {E : Ixon.Env} {a : Address} {c : Ixon.Constant}
    (h : recordOf E a = some c) :
    ∃ lc, E.consts.get? a = some lc ∧ Ixon.deConstantExact lc.rawBytes = .ok c := by
  unfold recordOf at h
  cases hget : E.consts.get? a with
  | none => rw [hget] at h; cases h
  | some lc =>
    rw [hget] at h
    cases hde : Ixon.deConstantExact lc.rawBytes with
    | error _ => rw [Option.bind_some, hde] at h; cases h
    | ok c' =>
      rw [Option.bind_some, hde] at h
      have hc : c' = c := Option.some.inj h
      exact ⟨lc, rfl, by rw [← hc]; exact hde⟩

private theorem endsAt_unique {n : Nat} {e : Core.KExpr} {u₁ u₂ : Core.KLevel}
    (h₁ : IxVM_A.Ordinary.EndsAt n e u₁) (h₂ : IxVM_A.Ordinary.EndsAt n e u₂) : u₁ = u₂ := by
  induction h₁ with
  | sort => cases h₂; rfl
  | pi _ ih => cases h₂ with | pi rest => exact ih rest

private theorem exprReader_agree {t : RoleTable}
    {blob₁ blob₂ : Address → Option ByteArray}
    (hagree : ∀ x b₁ b₂, blob₁ x = some b₁ → blob₂ x = some b₂ → b₁ = b₂)
    {src : Ixon.Constant} {param : Nat → Ix.Kernel.LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {e : Ixon.Expr} {v₁ v₂ : Ix.Kernel.Reader.CExpr .anon}
    (h₁ : (exprReader t blob₁ src param self).read e = .ok v₁)
    (h₂ : (exprReader t blob₂ src param self).read e = .ok v₂) : v₁ = v₂ := by
  let blobU : Address → Option ByteArray := fun x => (blob₁ x).orElse fun _ => blob₂ x
  have hle₁ : ∀ x b, blob₁ x = some b → blobU x = some b := fun x b hx => by
    show ((blob₁ x).orElse fun _ => blob₂ x) = some b
    rw [hx]; rfl
  have hle₂ : ∀ x b, blob₂ x = some b → blobU x = some b := fun x b hx => by
    show ((blob₁ x).orElse fun _ => blob₂ x) = some b
    cases h : blob₁ x with
    | none => simp [Option.orElse, hx]
    | some b₁ =>
      have eq := hagree x b₁ b h hx
      subst eq
      rfl
  have r₁ : (exprReader t blobU src param self).read e = .ok v₁ :=
    Ix.Cert.RecordTransfer.read_le
      (cx := readCtx t blob₁) (cx' := readCtx t blobU)
      ⟨fun _ _ _ hk => hk, fun a _ b hbl => hle₁ a b hbl⟩ param self e h₁
  have r₂ : (exprReader t blobU src param self).read e = .ok v₂ :=
    Ix.Cert.RecordTransfer.read_le
      (cx := readCtx t blob₂) (cx' := readCtx t blobU)
      ⟨fun _ _ _ hk => hk, fun a _ b hbl => hle₂ a b hbl⟩ param self e h₂
  exact Except.ok.inj (r₁.symm.trans r₂)

private theorem largeOK_delta_eq {t : RoleTable}
    {blob₁ blob₂ : Address → Option ByteArray}
    (hagree : ∀ x b₁ b₂, blob₁ x = some b₁ → blob₂ x = some b₂ → b₁ = b₂)
    {a₁ a₂ : ByteAddr} {B : Address} (ha₁ : Core.ixAddr a₁ = B) (ha₂ : Core.ixAddr a₂ = B)
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {first : Ixon.Inductive}
    {d₁ d₂ n₁ n₂ : Nat} (hd₁ : d₁ ≤ 1) (hd₂ : d₂ ≤ 1)
    (h₁ : LargeOK t blob₁ a₁ c ms first d₁ n₁)
    (h₂ : LargeOK t blob₂ a₂ c ms first d₂ n₂) : d₁ = d₂ := by
  obtain ⟨dec₁, u₁, read₁, end₁, bit₁, _⟩ := h₁
  obtain ⟨dec₂, u₂, read₂, end₂, bit₂, _⟩ := h₂
  rw [ha₁] at read₁
  rw [ha₂] at read₂
  have hdec := exprReader_agree hagree read₁ read₂
  subst hdec
  have hu := endsAt_unique end₁ end₂
  subst hu
  have hbit : (d₁ == 1) = (d₂ == 1) := bit₁.trans bit₂.symm
  have h1 : d₁ = 0 ∨ d₁ = 1 := by omega
  have h2 : d₂ = 0 ∨ d₂ = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at hbit ⊢

/-- A selected ordinary family at elimination offset `off` and original
inductive entries `origs`. The stored recursor block aligns with the
constructor-generated list, passes the recursor pins, and satisfies the
declared record gate. -/
def OrderedFamilyAt (calls : List (Call F)) (t : RoleTable) (E : Ixon.Env)
    (B rb : Address) (off : Nat) (origs : List (Address × Nat × List Nat)) : Prop :=
  ∃ (cb crb : Ixon.Constant) (ms rs : Array Ixon.MutConst) (first : Ixon.Inductive)
      (inds : List Ixon.Inductive) (owner recAddr : ByteAddr)
      (block flat : SV) (entries : List SV) (endHeap : Aiur.Heap F),
    LoadedBy calls E ∧
    Core.ixAddr owner = B ∧ Core.ixAddr recAddr = rb ∧
    recordOf E B = some cb ∧ cb.info = .muts ms ∧ ms[0]? = some (.indc first) ∧
    ms.toList = inds.map .indc ∧
    recordOf E rb = some crb ∧ crb.info = .muts rs ∧ 1 < rs.size ∧
    (∀ m ∈ rs.toList, ∃ r, m = .recr r) ∧
    off ≤ 1 ∧
    origs = inds.mapIdx (fun i ind => (Core.iprjAddr B i, indShape ind)) ∧
    LargeOK t (fun x => E.blobs.get? x) owner cb ms first off rs.size ∧
    Generated calls owner block flat (.field (off : F)) entries endHeap ∧
    OriginalPrefix calls owner endHeap ms.size entries ∧
    entries.length = rs.size ∧
    (classShapesAt rs.toList).take ms.size = inds.map indShape ∧
    (∀ (i : Nat) (r : Ixon.Recursor), rs[i]? = some (.recr r) →
      ∃ item, entries[i]? = some item ∧ TargetShape calls endHeap item r) ∧
    RecursorsPinned calls flat off first rs ∧
    IxVM_A.Ordinary.Declared.BlockAt calls t E owner recAddr block

def OrderedFamily (calls : List (Call F)) (t : RoleTable) (E : Ixon.Env) (B rb : Address) : Prop :=
  ∃ off origs, OrderedFamilyAt calls t E B rb off origs

/-- Two independently chosen locators for the same block and binding
share one elimination offset and ordered original entries. Each record
retains its own generated class list and recursor pins. -/
theorem ordered_family_same_binding
    {calls₁ calls₂ : List (Call F)} {t₁ t₂ : RoleTable} {E₁ E₂ : Ixon.Env}
    {binding B rb₁ rb₂ : Address} {tb₁ tb₂ : ByteArray}
    (h₁ : Hashed calls₁ tb₁) (h₂ : Hashed calls₂ tb₂)
    (adm₁ : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨binding, tb₁⟩ = .ok t₁)
    (adm₂ : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨binding, tb₂⟩ = .ok t₂)
    (loaded₂ : LoadedBy calls₂ E₂)
    (one : OrderedFamily calls₁ t₁ E₁ B rb₁) (two : OrderedFamily calls₂ t₂ E₂ B rb₂) :
    (∃ x y, Hashed calls₁ x ∧ Hashed calls₂ y ∧ x ≠ y ∧ Address.blake3Pure x = Address.blake3Pure y) ∨
      (t₁ = t₂ ∧ ∃ off origs, OrderedFamilyAt calls₁ t₁ E₁ B rb₁ off origs ∧
        OrderedFamilyAt calls₂ t₂ E₂ B rb₂ off origs) := by
  by_cases eq : tb₁ = tb₂
  · subst tb₂
    obtain rfl := Except.ok.inj (adm₁.symm.trans adm₂)
    obtain ⟨off₁, origs₁, first⟩ := one
    obtain ⟨off₂, origs₂, second⟩ := two
    apply Classical.or_iff_not_imp_left.mpr
    intro noCol
    have hfirst_saved := first
    have hsecond_saved := second
    obtain ⟨cb₁, crb₁, ms₁, rs₁, ind₀₁, inds₁, owner₁, rec₁, block₁, flat₁, entries₁, heap₁,
      loaded₁, hown₁, _, hrec₁, hmuts₁, hzero₁, hinds₁, _, _, _, _, hoff₁, horigs₁, hlarge₁, _⟩ := first
    obtain ⟨cb₂, crb₂, ms₂, rs₂, ind₀₂, inds₂, owner₂, rec₂, block₂, flat₂, entries₂, heap₂,
      _, hown₂, _, hrec₂, hmuts₂, hzero₂, hinds₂, _, _, _, _, hoff₂, horigs₂, hlarge₂, _⟩ := second
    have hrecAgree : ∀ x c d, recordOf E₁ x = some c → recordOf E₂ x = some d → c = d := by
      intro x c d ha hb
      obtain ⟨lc, hc, dc⟩ := recordOf_some ha
      obtain ⟨ld, hd, dd⟩ := recordOf_some hb
      obtain ⟨hashed, addr⟩ := loaded₁.1 x _ hc
      obtain ⟨hashed', addr'⟩ := loaded₂.1 x _ hd
      have same : lc.rawBytes = ld.rawBytes :=
        Classical.byContradiction fun ne => noCol ⟨_, _, hashed, hashed', ne, addr.trans addr'.symm⟩
      rw [same, dd] at dc
      exact (Except.ok.inj dc).symm
    have hblobAgree : ∀ x b d, E₁.blobs.get? x = some b → E₂.blobs.get? x = some d → b = d := by
      intro x b d hb hd
      obtain ⟨hashed, addr⟩ := loaded₁.2 x _ hb
      obtain ⟨hashed', addr'⟩ := loaded₂.2 x _ hd
      exact Classical.byContradiction fun ne => noCol ⟨_, _, hashed, hashed', ne, addr.trans addr'.symm⟩
    have hcb : cb₁ = cb₂ := hrecAgree B cb₁ cb₂ hrec₁ hrec₂
    subst hcb
    have hms : ms₁ = ms₂ := Ixon.ConstantInfo.muts.inj (hmuts₁.symm.trans hmuts₂)
    subst hms
    have hfirst : ind₀₁ = ind₀₂ := Ixon.MutConst.indc.inj (Option.some.inj (hzero₁.symm.trans hzero₂))
    subst hfirst
    have hinds : inds₁ = inds₂ :=
      List.map_injective_iff.mpr (fun _ _ h => Ixon.MutConst.indc.inj h) (hinds₁.symm.trans hinds₂)
    subst hinds
    have horigs : origs₁ = origs₂ := horigs₁.trans horigs₂.symm
    have hoff : off₁ = off₂ :=
      largeOK_delta_eq hblobAgree hown₁ hown₂ hoff₁ hoff₂ hlarge₁ hlarge₂
    subst horigs hoff
    exact ⟨rfl, off₁, origs₁, hfirst_saved, hsecond_saved⟩
  · exact .inl ⟨tb₁, tb₂, h₁, h₂, eq,
      (Claim.admitBinding_inv adm₁).1.trans (Claim.admitBinding_inv adm₂).1.symm⟩

/-- Each non-basis group has an ordinary closure, and each selected block
carries its ordered family witness, full record gate, and a replayable
`KernelModeled::check_family` invocation. -/
def FamilyOrder (calls : List (Call F)) (bAddr : Address) (t : RoleTable) (E : Ixon.Env) : Prop :=
  ∀ g, 6 ≤ g → g < 80 →
    (∃ recs, OrdinaryGroupClosure calls bAddr t E g recs) ∧
    ∀ B rb, ordinaryFamOf calls bAddr t g B = some rb →
      OrderedFamily calls t E B rb ∧
      OrdinaryGateAt calls t E B rb ∧
      ∃ h h' rc xb xrb result cs,
        Claim.RCLimRep t bAddr (some (RoleVal.groupValLimit g)) h rc ∧
        Core.BaseSeams.addr h xb B ∧
        ObsFn IxVM_A.source.world "KernelModeled::check_family" [rc, xb, xrb] h result h' cs ∧
        (⟨"KernelModeled::check_family", [rc, xb, xrb], h⟩ : Call F) ∈ calls ∧
        (∀ cl ∈ cs, cl ∈ calls) ∧ NativeReplay.FamilyStructure cs xb xrb

/-- A successful binding fixes the checked order of every selected
family in its non-basis groups, up to a collision in the hashed inputs. -/
def BindingFamilyOrderSpec (calls : List (Call F)) (d : IxVM.Refinement.Digest) : Prop :=
  ∀ (bytes : ByteArray) (spec a : Address), Ix.Claim.de bytes = .ok (.binding spec a) →
    packDigest (Address.blake3Pure bytes) = d →
    GenuineCollision { env := default } (bytes :: committedFootprint) calls ∨
    ∃ tb t E Rs, Hashed calls tb ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t ∧
      AllBound t ∧ LoadedBy calls E ∧
      OrdinaryBindingRun calls a t E Rs ∧
      FamilyOrder calls a t E

private theorem emptyViewSelfHashed : SelfHashed { env := default } := by
  refine ⟨fun a lc h => ?_, fun a b h => ?_, fun rb h => ?_⟩
  · change (∅ : Std.HashMap _ _).get? a = some lc at h
    simp at h
  · change (∅ : Std.HashMap _ _).get? a = some b at h
    simp at h
  · cases h

private theorem orderedFamily_of_gate {calls : List (Call F)} {t : RoleTable} {E : Ixon.Env}
    {B rb : Address} {owner recAddr : ByteAddr} {block locator : SV} {h mid : Aiur.Heap F}
    (ht : t.check = .ok ()) (bound : Bounded calls)
    (store : LoadedReads.RunStore calls E)
    (hown : Core.ixAddr owner = B) (hrec : Core.ixAddr recAddr = rb)
    (checked : CheckedOriginals calls owner block)
    (gate : WireGateAt calls block h owner recAddr locator mid)
    (stored : StoredGate calls t E owner recAddr block)
    (blockAt : IxVM_A.Ordinary.Declared.BlockAt calls t E owner recAddr block) :
    OrderedFamily calls t E B rb := by
  obtain ⟨source, members, first, inds, c, rs, delta, flat, entries, endHeap,
    atBlock, kind, atZero, order, atRec, shape, many, only, bit, generated, prefixProof,
    len, selected, pins, _⟩ := stored
  have large := gate.large ht store bound checked atBlock kind atZero atRec shape pins
  have origAligned : (classShapesAt rs.toList).take members.size = inds.map indShape := by
    have unique : ¬ IxVM_A.Ordinary.HashConflict calls := by
      rintro ⟨x, y, hx, hy, ne, eq⟩
      exact ne (store.hashed_inj hx hy eq)
    obtain ⟨input, src, ms, _, _, _, _, _, _, _, _, _, _, hashed, key, decode, info, _, _, _, _, _, _⟩ := gate
    have same := store.record_eq (store.recordOf_eq_recordAt _ ▸ atBlock) hashed key decode
    subst src
    have sameMs := Ixon.ConstantInfo.muts.inj (info.symm.trans kind)
    subst ms
    have small : members.size < 2 ^ 39 := by
      obtain ⟨data, c', ms', _, _, _, actual, ownerKey, decoded, table, _, size, _⟩ := checked
      have sameD := store.hashed_inj actual hashed (ownerKey.trans key.symm)
      subst data
      have ec := Except.ok.inj (decoded.symm.trans decode)
      subst c'
      have em := Ixon.ConstantInfo.muts.inj (table.symm.trans kind)
      subst ms'
      exact size
    exact (IxVM_A.Ordinary.Aligned.originals unique hashed key decode kind small order only
      ⟨entries, endHeap, generated, len, selected⟩).1
  rw [hown] at atBlock
  rw [hrec] at atRec
  refine ⟨delta, inds.mapIdx (fun i ind => (Core.iprjAddr B i, indShape ind)),
    source, c, members, rs, first, inds, owner, recAddr, block, flat, entries, endHeap,
    store.loaded, hown, hrec, atBlock, kind, atZero, order, atRec, shape, many, only, bit,
    rfl, large, generated, prefixProof, len, origAligned, selected, pins, blockAt⟩

theorem binding_family_order_source : SourceSoundBounded BindingFamilyOrderSpec := by
  intro d value heap calls run bound bytes spec a decoded digest
  have empty := emptyViewSelfHashed
  have checked := ordinaryBindingClaimExport d value heap calls run bound
  have checkedBlocks := checkedBlocks_source d value heap calls run bound
  rcases checked bytes spec a decoded digest { env := default } with col |
    ⟨tb, t, hashed, admitted, allBound, E, Rs, loaded, _, _, binding⟩
  · exact .inl (hashedCollision_genuine empty col)
  refine .inr ⟨tb, t, E, Rs, hashed, admitted, allBound, loaded, binding, ?_⟩
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp admitted).wellFormed
  have store := binding.collisionFree.runStore
  have unique : ¬ IxVM_A.Ordinary.HashConflict calls := by
    rintro ⟨x, y, hx, hy, ne, eq⟩
    exact ne (store.hashed_inj hx hy eq)
  have origChecks := checkedBlocks.2.resolve_left unique
  intro g lower upper
  refine ⟨binding.closures g lower upper, ?_⟩
  intro B rb chosen
  have gateAt := binding.gates g lower upper B rb chosen
  obtain ⟨rc, block, h, locator, mid, owner, recAddr, member, hint, base, hB, ref, hrb,
    wireGate, storedGate, blockAt⟩ := gateAt
  have ordered := orderedFamily_of_gate ht bound store hB hrb
    (origChecks rc block h owner base member) wireGate storedGate blockAt
  obtain ⟨_, _, rc', block', h', locator', mid', _, owner', _, hrc', member', _, base', hB', _⟩ :=
    IxVM_A.Ordinary.ordinaryFamOf_spec chosen
  obtain ⟨out, stop, csBlk, obsRun, subBlk⟩ := run.call_observed member'
  change ObsFn Core.W "KernelModeled::check_modeled_block" [rc', block'] h' out stop csBlk at obsRun
  match Obs.«KernelModeled::check_modeled_block».obs obsRun with
  | .run (v_duavfotk := locObs) (m_dndliurh := hFam) (cs53 := csFam)
      (ev_wnggyske := hintObs) (ev55 := famObs) (hc80 := parts) .. =>
    have famMem : (⟨"KernelModeled::check_family", [rc', block', locObs], hFam⟩ : Call F) ∈ calls :=
      subBlk _ (by rw [parts]; simp)
    have famSub : ∀ cl ∈ csFam, cl ∈ calls :=
      fun cl hcl => subBlk cl (by rw [parts]; simp [hcl])
    refine ⟨ordered, binding.gates g lower upper B rb chosen, hFam, stop, rc', block', locObs, out, csFam,
      hrc'.mono hintObs.heap_extends,
      ⟨owner', Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hintObs.heap_extends base', hB'⟩,
      famObs, famMem, famSub, NativeReplay.family_structure famObs⟩

theorem circuit_binding_family_order : CircuitSound BindingFamilyOrderSpec :=
  circuitSound_of_bounded circuitToSource binding_family_order_source

/-! ## Replayed flat-list order agreement -/

private theorem level_list_struct_eq_bit {a b r : SV} {h h' : Aiur.Heap F} {cs : List (Call F)}
    (ev : ObsFn Core.W "KernelCheck::level_list_struct_eq" [a, b] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  have hmain : ∀ (fname : String) (args : List SV) (h : Aiur.Heap F) (r : SV) (h' : Aiur.Heap F)
      (cs : List (Call F)),
      ObsFn Core.W fname args h r h' cs → fname = "KernelCheck::level_list_struct_eq" →
      ∀ a b, args = [a, b] → r = .field 0 ∨ r = .field 1 :=
    ObsFn.strong_induction (world := Core.W)
      (fun fname args _ r _ _ => fname = "KernelCheck::level_list_struct_eq" →
        ∀ a b, args = [a, b] → r = .field 0 ∨ r = .field 1)
      (fun fname args h r h' cs ev ih hfn a b hargs => by
        subst hfn hargs
        cases Obs.«KernelCheck::level_list_struct_eq».obs ev with
        | Nil_Nil _ _ hr _ _ => exact .inr hr
        | Nil_other _ _ _ _ hr _ _ => exact .inl hr
        | Cons_Nil _ _ _ _ hr _ _ => exact .inl hr
        | Cons_Cons_other _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact .inl hr
        | Cons_Cons_n1 _ _ _ _ _ _ csTail _ _ _ tail hc =>
          have hlt : csTail.length < cs.length := by rw [hc]; simp; omega
          exact ih _ _ _ _ _ _ hlt tail rfl _ _ rfl)
  exact hmain _ _ _ _ _ _ ev rfl a b rfl

private theorem spec_params_zeta_eq_bit {a b r : SV} {h h' : Aiur.Heap F} {cs : List (Call F)}
    (ev : ObsFn Core.W "KernelCheck::spec_params_zeta_eq" [a, b] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  have hmain : ∀ (fname : String) (args : List SV) (h : Aiur.Heap F) (r : SV) (h' : Aiur.Heap F)
      (cs : List (Call F)),
      ObsFn Core.W fname args h r h' cs → fname = "KernelCheck::spec_params_zeta_eq" →
      ∀ a b, args = [a, b] → r = .field 0 ∨ r = .field 1 :=
    ObsFn.strong_induction (world := Core.W)
      (fun fname args _ r _ _ => fname = "KernelCheck::spec_params_zeta_eq" →
        ∀ a b, args = [a, b] → r = .field 0 ∨ r = .field 1)
      (fun fname args h r h' cs ev ih hfn a b hargs => by
        subst hfn hargs
        cases Obs.«KernelCheck::spec_params_zeta_eq».obs ev with
        | Nil_Nil _ _ hr _ _ => exact .inr hr
        | Nil_other _ _ _ _ hr _ _ => exact .inl hr
        | Cons_Nil _ _ _ _ hr _ _ => exact .inl hr
        | Cons_Cons_other _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact .inl hr
        | Cons_Cons_n1 _ _ _ _ _ _ csTail _ _ _ tail hc =>
          have hlt : csTail.length < cs.length := by rw [hc]; simp; omega
          exact ih _ _ _ _ _ _ hlt tail rfl _ _ rfl)
  exact hmain _ _ _ _ _ _ ev rfl a b rfl

/-- Two flat-list entries match at every component checked by
`KernelModeled::aux_all_in`: equal auxiliary flag, equal addresses,
zeta-equivalent specialized parameter lists, and structurally equal
universe level lists. -/
def FlatSlotMatch (calls : List (Call F)) (v w : SV) : Prop :=
  ∃ a₁ k s₁ u₁ a₂ s₂ u₂,
    v = .tuple [a₁, k, s₁, u₁] ∧ w = .tuple [a₂, k, s₂, u₂] ∧
    (∃ h₁ h₂, ObservedIn calls "Bytes::address_eq" [a₁, a₂] h₁ (.field 1) h₂ ∧
      ∀ b₁ b₂, AddressRef h₁ b₁ a₁ → AddressRef h₁ b₂ a₂ → b₁ = b₂) ∧
    (∃ h₁ h₂, ObservedIn calls "KernelCheck::spec_params_zeta_eq" [s₁, s₂] h₁ (.field 1) h₂) ∧
    (∃ h₁ h₂, ObservedIn calls "KernelCheck::level_list_struct_eq" [u₁, u₂] h₁ (.field 1) h₂)

private theorem flatSlotMatch_mono {calls₁ calls₂ : List (Call F)} {v w : SV}
    (sub : ∀ cl ∈ calls₁, cl ∈ calls₂) (m : FlatSlotMatch calls₁ v w) :
    FlatSlotMatch calls₂ v w := by
  obtain ⟨a₁, k, s₁, u₁, a₂, s₂, u₂, hv, hw, ⟨ha, hb, oa, had⟩, ⟨hs, ht, os⟩, ⟨hu, hv', ou⟩⟩ := m
  exact ⟨a₁, k, s₁, u₁, a₂, s₂, u₂, hv, hw,
    ⟨ha, hb, oa.mono sub, had⟩, ⟨hs, ht, os.mono sub⟩, ⟨hu, hv', ou.mono sub⟩⟩

private theorem aux_all_in_match :
    ∀ {xs ys : List SV} {xd xf : SV} {h h' : Aiur.Heap F} {cs : List (Call F)},
      ObsFn Core.W "KernelModeled::aux_all_in" [xd, xf] h (.field 1) h' cs →
      FlatValues h xs xd → FlatValues h ys xf →
      List.Forall₂ (FlatSlotMatch cs) xs ys
  | [], ys, xd, xf, h, h', cs, ev, hd, hf => by
    match Obs.«KernelModeled::aux_all_in».obs ev with
    | .Nil_Nil (ld_neljdsge := ld2) .. =>
      obtain rfl := Lib.rep_nil_of_load hf ld2
      exact .nil
    | .Nil_other (he_bwthzoys := hr) .. => exact absurd (Aiur.Value.field.inj hr) (by decide)
    | .Cons_Nil (ld12 := ld1) .. | .Cons_Cons_n1 (ld12 := ld1) ..
    | .Cons_Cons_other (ld12 := ld1) .. =>
      obtain ⟨_, _, hcons, -, -⟩ := Lib.rep_cons_of_load hd ld1
      cases hcons
  | x :: xr, ys, xd, xf, h, h', cs, ev, hd, hf => by
    match Obs.«KernelModeled::aux_all_in».obs ev with
    | .Nil_Nil (ld12 := ld1) .. | .Nil_other (ld12 := ld1) .. =>
      cases Lib.rep_nil_of_load hd ld1
    | .Cons_Nil (he_igwiafed := hr) .. => exact absurd (Aiur.Value.field.inj hr) (by decide)
    | .Cons_Cons_other (he_cjmqmowm := hr) .. => exact absurd (Aiur.Value.field.inj hr) (by decide)
    | .Cons_Cons_n1 (x_a := xa1) (x_is_aux := xk1) (x_s := xs1) (x_u := xu1)
        (x_a2 := xa2) (x_is_aux2 := xk2) (x_s2 := xs2) (x_u2 := xu2)
        (v_grufbhou := vkind) (x_mxmctsss := vaeq) (x_orleijfx := v1)
        (y_tqgswuqv := vsp) (x_umqdidld := v2) (y_iaebpxtj := vus)
        (cs_ahdmbbjt := csAeq) (cs_kzvygire := csSp) (cs_igxalovg := csUs) (cs_einggfpt := csRec)
        (ld12 := ld1) (ld_uplwbryy := ld2)
        (sg_ifmfdpfc := sg) (ev_woqiuyxz := evaeq) (op_wetvvjfd := op1)
        (ev_dfliojir := evsp) (op_yjodglud := op2) (ev_wxxbloog := evus)
        (op_hcqhjrdx := op3) (ev_zzxrtlvt := evrec) (hc_llamfqbn := hc) .. =>
      obtain ⟨x', xr', h1, hx, hxr⟩ := Lib.rep_cons_of_load hd ld1
      injection h1 with h1x h1r; subst h1x h1r
      obtain ⟨y, yr, rfl, hy, hyr⟩ := Lib.rep_cons_of_load hf ld2
      have hxEq : x = .tuple [xa1, xk1, xs1, xu1] := hx
      have hyEq : y = .tuple [xa2, xk2, xs2, xu2] := hy
      have hspBit := spec_params_zeta_eq_bit evsp
      have husBit := level_list_struct_eq_bit evus
      cases sg with
      | other _ _ _ hr hh _ =>
        subst hr hh
        cases vaeq with
        | field f0 =>
          simp only [Aiur.evalBinOp, mul_zero, Except.ok.injEq] at op1
          subst op1
          rcases hspBit with rfl | rfl <;>
          · simp only [Aiur.evalBinOp, zero_mul, Except.ok.injEq] at op2
            subst op2
            rcases husBit with rfl | rfl <;> simp [Aiur.evalBinOp] at op3
        | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.evalBinOp] at op1
      | n0 ops hr hh _ =>
        subst hr hh
        have hka : xk1 = xk2 := by
          cases xk1 with
          | field fk1 =>
            cases xk2 with
            | field fk2 =>
              simp only [Aiur.evalBinOp, Except.ok.injEq] at ops
              exact congrArg Aiur.Value.field (sub_eq_zero.mp (Aiur.Value.field.inj ops))
            | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.evalBinOp] at ops
          | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.evalBinOp] at ops
        rcases hspBit with rfl | rfl
        · cases v1 with
          | field f1 =>
            simp only [Aiur.evalBinOp, mul_zero, Except.ok.injEq] at op2
            subst op2
            rcases husBit with rfl | rfl <;> simp [Aiur.evalBinOp] at op3
          | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.evalBinOp] at op2
        · rcases husBit with rfl | rfl
          · cases v2 with
            | field f2 => simp [Aiur.evalBinOp] at op3
            | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.evalBinOp] at op3
          · have haeq1 : vaeq = .field 1 := by
              cases vaeq with
              | field f0 =>
                simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op1
                subst op1
                simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op2
                subst op2
                simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op3
                exact congrArg Aiur.Value.field (Aiur.Value.field.inj op3)
              | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.evalBinOp] at op1
            subst haeq1
            have hsubAeq : ∀ cl ∈ csAeq, cl ∈ cs := fun cl hcl => by rw [hc]; simp [hcl]
            have hsubSp : ∀ cl ∈ csSp, cl ∈ cs := fun cl hcl => by rw [hc]; simp [hcl]
            have hsubUs : ∀ cl ∈ csUs, cl ∈ cs := fun cl hcl => by rw [hc]; simp [hcl]
            have hsubRec : ∀ cl ∈ csRec, cl ∈ cs := fun cl hcl => by rw [hc]; simp [hcl]
            have hhead : FlatSlotMatch cs x y := by
              refine ⟨xa1, xk1, xs1, xu1, xa2, xs2, xu2, hxEq, by rw [hka]; exact hyEq,
                ⟨_, _, ⟨_, evaeq, by rw [hc]; simp, hsubAeq⟩, ?_⟩,
                ⟨_, _, ⟨_, evsp, by rw [hc]; simp, hsubSp⟩⟩,
                ⟨_, _, ⟨_, evus, by rw [hc]; simp, hsubUs⟩⟩⟩
              intro b₁ b₂ r₁ r₂
              have eq := (Lib.address_eq_spec evaeq r₁ r₂).1
              by_contra ne
              rw [ite_eq_right ne] at eq
              exact one_ne_zero (Aiur.Value.field.inj eq)
            have ext := evaeq.heap_extends.trans (evsp.heap_extends.trans evus.heap_extends)
            have htail := aux_all_in_match evrec (FlatValues.mono ext hxr) (FlatValues.mono ext hyr)
            exact .cons hhead (htail.imp fun _ _ m => flatSlotMatch_mono hsubRec m)

/-- At the two heaps where the record-driven and constructor-driven lists
are returned, their represented `FlatValues` match slot-for-slot under
`KernelModeled::aux_all_in`. -/
def ReplayedOrder (calls : List (Call F)) (block locator : Aiur.SourceValue F) : Prop :=
  ∃ offset start flat mid real h₁ derived h₂,
    NativeReplay.Replayed calls "KernelCheck::build_flat_block" [locator, block, offset] start flat mid ∧
    NativeReplay.Replayed calls "KernelModeled::reconstruct_flat" [block, offset] mid derived h₂ ∧
    NativeReplay.Replayed calls "KernelCheck::build_flat_originals" [block, offset] mid real h₁ ∧
    NativeReplay.Replayed calls "KernelModeled::nested_walk" [block, real, .field 0] h₁ derived h₂ ∧
    ∀ (xs ys : List SV),
      FlatValues mid xs flat →
      FlatValues h₂ ys derived →
      List.Forall₂ (FlatSlotMatch calls) ys xs

private theorem replayedOrder_of_family {cs : List (Call F)} {block locator : Aiur.SourceValue F}
    (replay : NativeReplay.FamilyStructure cs block locator) :
    ReplayedOrder cs block locator := by
  obtain ⟨off, h, flat, mid, _, real, h₁, derived, h₂, _, _, _, build, _, gen, reals, walk,
    ⟨_, _, countD, _⟩, ⟨_, _, countF, _⟩, ⟨csCmp, _, compare, inside, _⟩⟩ := replay
  refine ⟨off, h, flat, mid, real, h₁, derived, h₂, build, gen, reals, walk, ?_⟩
  intro xs ys hf hd
  obtain ⟨_, _, er, _⟩ := reals
  obtain ⟨_, _, ew, _⟩ := walk
  have ext := countD.heap_extends.trans countF.heap_extends
  have hmatch := aux_all_in_match compare
    (FlatValues.mono ext hd)
    (FlatValues.mono (er.heap_extends.trans (ew.heap_extends.trans ext)) hf)
  exact hmatch.imp fun _ _ m => flatSlotMatch_mono inside m

/-- Both list producers replay at every family check observed in a
verified claim, with the record's order enforced by the comparison. -/
def FamilyOrderTrace (calls : List (Call F)) (_d : IxVM.Refinement.Digest) : Prop :=
  ∀ rc block locator h,
    (⟨"KernelModeled::check_family", [rc, block, locator], h⟩ : Call F) ∈ calls →
    ∃ result final cs, ObsFn IxVM_A.source.world "KernelModeled::check_family"
      [rc, block, locator] h result final cs ∧ (∀ cl ∈ cs, cl ∈ calls) ∧
      ReplayedOrder cs block locator

theorem replayed_family_order_source : SourceSoundBounded FamilyOrderTrace := by
  intro _ _ _ _ run _ rc block locator h mem
  obtain ⟨result, final, cs, ev, sub⟩ := run.call_observed mem
  exact ⟨result, final, cs, ev, sub, replayedOrder_of_family (NativeReplay.family_structure ev)⟩

theorem circuit_replayed_family_order : CircuitSound FamilyOrderTrace :=
  circuitSound_of_bounded circuitToSource replayed_family_order_source

open Ix.Kernel.Inductives.Gate (BlockFacts recPins totalCtors)

/-- G1's recursor check against each generated position, using field
counts at the actual projected inductives. -/
def BindingRecPinsSpec (calls : List (Call F)) (d : IxVM.Refinement.Digest) : Prop :=
  ∀ (bytes : ByteArray) (spec a : Address), Ix.Claim.de bytes = .ok (.binding spec a) →
    packDigest (Address.blake3Pure bytes) = d →
    GenuineCollision { env := default } (bytes :: committedFootprint) calls ∨
    ∃ tb t, Hashed calls tb ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t ∧ AllBound t ∧
      let E := Claim.runEnv ⟨a, tb⟩ (t := t) calls
      LoadedBy calls E ∧
      ∀ g, 6 ≤ g → g < 80 → ∀ B rb, ordinaryFamOf calls a t g B = some rb →
        ∃ (cb crb : Ixon.Constant) (ms rs : Array Ixon.MutConst)
            (first : Ixon.Inductive) (delta : Nat) (flat : SV),
          recordOf E B = some cb ∧ cb.info = .muts ms ∧ ms[0]? = some (.indc first) ∧
          recordOf E rb = some crb ∧ crb.info = .muts rs ∧
          delta ≤ 1 ∧ RecursorsPinned calls flat delta first rs ∧
          let sh := classShapesAt rs.toList
          ∀ facts : BlockFacts, facts.nP = first.params.toNat → facts.nLvls = first.lvls.toNat →
            (if facts.large then 1 else 0) = delta → facts.k = false →
            recPins facts sh.length (totalCtors sh) (recordRows rs.toList) sh = .ok

theorem binding_recPins_source : SourceSoundBounded BindingRecPinsSpec := by
  intro d value heap calls run bound bytes spec a decoded digest
  let V : View := { env := default }
  have empty := emptyViewSelfHashed
  rcases IxVM_A.Ordinary.BindingAux.bindingClaimDecodes_of_run run bytes spec a decoded digest V with
    col | checked
  · exact .inl (hashedCollision_genuine empty col)
  obtain ⟨tb, t, _, _, _, _, _, hash, admitted, _, _, allBound, validations⟩ :=
    IxVM_A.Ordinary.BindingAux.validated_of_validateBinding
      IxVM_A.Ordinary.BindingAux.loadedTableAdmits checked
  rcases ordinaryRecordGate_source d value heap calls run bound a tb t admitted validations
      V (bytes :: committedFootprint) empty with col | ⟨loaded, groups⟩
  · exact .inl col
  refine .inr ⟨tb, t, hash, admitted, allBound, loaded, ?_⟩
  intro g lower upper B rb chosen
  obtain ⟨_, _, _, _, _, owner, recAddr, _, _, _, hB, _, hrb, _, storedGate, _⟩ :=
    (groups g lower upper).2 B rb chosen
  obtain ⟨source, members, first, _, c, rs, delta, flat, _, _,
    atBlock, kind, atZero, _, atRec, shape, _, _, bit, _, _, _, _, pins, _⟩ := storedGate
  rw [hB] at atBlock
  rw [hrb] at atRec
  exact ⟨source, c, members, rs, first, delta, flat, atBlock, kind, atZero, atRec, shape,
    bit, pins, pins.2.2.2⟩

theorem circuit_binding_recPins : CircuitSound BindingRecPinsSpec :=
  circuitSound_of_bounded circuitToSource binding_recPins_source

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.ordered_family_same_binding [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxVM.Refinement.Endpoint.circuit_binding_family_order [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxVM.Refinement.Endpoint.circuit_replayed_family_order [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxVM.Refinement.Endpoint.circuit_binding_recPins [propext, Classical.choice, Quot.sound]
