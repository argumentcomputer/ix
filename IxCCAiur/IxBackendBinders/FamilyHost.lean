import IxBackendBinders.DefinitionSource
import IxCK.Kernel.Audit.Axioms

/-! # Opening a host inductive member under its physical index -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Ix.Cert.BackendAgreement.Family

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Refinement IxVM.Consistency
open private IxVM.Refinement.Endpoint.input_wire IxVM.Refinement.Endpoint.uniform_store_exact from IxVM_A_Refinement.Endpoint.HostAgreement
open private Ix.Kernel.Admission.readAt from IxCK.Kernel.Admission.TheoremConsumer

variable {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {env : Env .anon} {t : RoleTable} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {view : View} {b : Binding}

def OpenBlock (limits : Limits) (records : Records) (owner : Address)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) : Prop :=
  OpensRecord records limits owner c ∧ c.info = .muts ms ∧
  (∀ (i : Nat) m, ms[i]? = some m →
    OpensRecord records limits (memberAddr owner i m) (IxVM.Consistency.memberProjection owner i m)) ∧
  (∀ (i j : Nat) ind ct, ms[i]? = some (.indc ind) → ind.ctors[j]? = some ct →
    OpensRecord records limits (ctorAddr owner i j) (constructorProjection owner i j))

private theorem keyAt {cs : Ix.Kernel.Ingress.Constants} {a : Address}
    {q : ConstRef Address} {k : Key .anon} {record : Ixon.Constant}
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (mem : (a, record) ∈ cs)
    (exactStore : Assembly.AuthenticExactStore
      (streamContext Address.admissionHash t pre cs blobs hint).store)
    (resolved : resolve (streamContext Address.admissionHash t pre cs blobs hint).store a = some q)
    (read : (streamContext Address.admissionHash t pre cs blobs hint).memberKey q = .ok k) :
    k = keyOf t a := by
  let cx := streamContext Address.admissionHash t pre cs blobs hint
  have checked := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  have unique : ∀ a', resolve cx.store a' = some q → a' = a :=
    fun _ hit => exactStore.resolve_inj resolved hit
  by_cases bound : ∃ r, (r, a) ∈ t.bound.toList
  · obtain ⟨r, row⟩ := bound
    have role : cx.roles.names[q]? = some (.role r) :=
      Ix.Cert.ReadingKeys.bindings_bound checked row resolved unique
    change cx.memberKey q = .ok k at read
    unfold Ctx.memberKey at read
    rw [role] at read
    cases read
    exact (Assembly.keyOf_eq_of_bound checked row).symm
  rcases Assembly.streamContext_memberKey_addressKey admitted mem resolved unique read with
      rfl | ⟨t', r, image, atRole, rfl⟩
  · exact (Assembly.keyOf_eq_of_unbound fun r h => bound ⟨r, h⟩).symm
  have canonical : RoleTable.ofBytes b.bytes = some t :=
    (RoleTable.ofBytes_eq_some_iff b.bytes t).mpr ((admitBinding_ok_iff ..).mp admitted).canonical
  cases Option.some.inj (image.symm.trans canonical)
  exact (Core.keyOf_of_addressOf (Binding.wf_of_check checked) atRole).symm

private theorem noPin {block : List (Ix.Kernel.ConstantInfo .anon)} {ci : Ix.Kernel.ConstantInfo .anon}
    (member : ci ∈ block) (ordinary : reservedBasisNames.contains ci.name = false) :
    basisPinHit block = none := by
  cases h : basisPinHit block with
  | none => rfl
  | some k =>
    unfold basisPinHit at h
    obtain ⟨find, _⟩ := Option.filter_eq_some_iff.mp h
    have eq : (k.decls (md := .anon)).map (·.name) = block.map (·.name) :=
      beq_iff_eq.mp (by simpa using List.find?_some find)
    have names : ci.name ∈ (k.decls (md := .anon)).map (·.name) := eq.symm ▸ List.mem_map_of_mem member
    have all : ∀ k : BasisKind,
        ((k.decls (md := .anon)).map (·.name)).all (fun n => reservedBasisNames.contains n) = true := by
      intro basis
      cases basis <;> decide
    exact (Bool.false_ne_true (ordinary.symm.trans (List.all_eq_true.mp (all k) _ names))).elim

private theorem formerResolve {store : Store} {i : Nat} {m : Ixon.MutConst}
    (held : store owner = some c) (info : c.info = .muts ms) (atI : ms[i]? = some m)
    (small : i < UInt64.size)
    (record : store (memberAddr owner i m) = some (IxVM.Consistency.memberProjection owner i m)) :
    resolve store (memberAddr owner i m) = some (.member owner i) := by
  change i < 18446744073709551616 at small
  unfold resolve resolveSource
  cases m <;> simp [record, IxVM.Consistency.memberProjection, emptyTables, held, info, Nat.mod_eq_of_lt small, atI]

private theorem ctorResolve {store : Store} {i j : Nat} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    (held : store owner = some c) (info : c.info = .muts ms) (atI : ms[i]? = some (.indc ind))
    (atJ : ind.ctors[j]? = some ct) (idx : ct.cidx.toNat = j) (small : i < UInt64.size)
    (record : store (ctorAddr owner i j) = some (constructorProjection owner i j)) :
    resolve store (ctorAddr owner i j) = some (.ctor owner i j) := by
  subst j
  change i < 18446744073709551616 at small
  unfold resolve resolveSource
  simp [record, constructorProjection, emptyTables, held, info, Nat.mod_eq_of_lt small, atI, atJ]

abbrev Term := Ix.Kernel.Expr .anon
abbrev Info := Ix.Kernel.ConstantInfo .anon

inductive Slot where
  | former
  | ctor (np nf : Nat)

def Slot.Matches : Slot → Info → Prop
  | .former, .indInfo .. => True
  | .ctor np nf, .ctorInfo _ p f => np = p ∧ nf = f
  | _, _ => False

/-- A hidden telescope is rechecked after weak-head reduction. -/
def Reopened (raw stored : Term) : Prop :=
  ∃ (before : Env .anon) (F n : Nat) (first : Term), ∃ bs s,
    AnnotOf raw first ∧ (∀ bs' u, first.stripPis n ≠ some (bs', .sort u)) ∧
    whnfTelescope (fueledOps .verified F) before 0 n first = .ok (bs, s) ∧
    AnnotOf (closeTelescope bs 0 (.sort s)) stored

def Installed (env : Env .anon) (key : Key .anon) (slot : Slot)
    (params : List LevelParam) (ty : Term) : Prop :=
  ty.looseBVarsBounded 0 = true ∧ ty.hasFvar = false ∧
  ∃ ci, env.find? key = some ci ∧ slot.Matches ci ∧ ci.toConstantVal.levelParams = params ∧
    (AnnotOf ty ci.toConstantVal.type ∨ slot = .former ∧ Reopened ty ci.toConstantVal.type)

variable {rb : BlockRead .anon} {before after : Env .anon}
    {data : BlockRecords .anon} {fuel : Nat}

private theorem storedFormer {row : Ix.Kernel.ConstantVal .anon} {np ni : Nat} {j : Nat}
    (installed : BlockInstalled rb data before after env fuel)
    (found : rb.types[j]? = some (row, np, ni)) (ordinary : reservedBasisNames.contains row.name = false) :
    Installed env row.name .former row.levelParams row.type := by
  rcases installed with ⟨_, pin, _⟩ | ⟨_, p, q, _, _, _, _, _, _, order, formers, _⟩
  · have member : Ix.Kernel.ConstantInfo.indInfo row {} ∈ rb.bareBlock := by
      unfold BlockRead.bareBlock
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩))
    rw [noPin member ordinary] at pin
    cases pin
  · have slot : (p.members.map (·.cvT))[j]? = some row := by
      rw [order, List.getElem?_map, Array.getElem?_toList, found]
      rfl
    rw [List.getElem?_map] at slot
    obtain ⟨ms, atJ, rfl⟩ := Option.map_eq_some_iff.mp slot
    obtain ⟨cv, s, _, _, _, name, levels, checked, _, _, _, result⟩ := formers.2.2.2.2 j ms atJ
    obtain ⟨first, input, firstAnn, _, branch⟩ := checked
    obtain ⟨_, _, _, _, bound, free, _⟩ := checkConstantVal_inv input
    change env.find? cv.name = _ at result
    rw [name] at result
    refine ⟨bound, free, _, result, trivial, levels, ?_⟩
    rcases branch with ⟨rfl, _⟩ | ⟨hidden, bs, whnf, _, finalAnn⟩
    · exact .inl firstAnn
    exact .inr ⟨rfl, before, fuel, _, first.type, bs, s, firstAnn, hidden, whnf, finalAnn⟩

private theorem storedCtor {row : Ix.Kernel.ConstantVal .anon} {np nf : Nat} {j : Nat}
    (installed : BlockInstalled rb data before after env fuel)
    (found : rb.ctors[j]? = some (row, np, nf)) (ordinary : reservedBasisNames.contains row.name = false) :
    Installed env row.name (.ctor np nf) row.levelParams row.type := by
  have member : Ix.Kernel.ConstantInfo.ctorInfo row np nf ∈ rb.bareBlock := by
    unfold BlockRead.bareBlock
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩))
  rcases installed with ⟨_, pin, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, constructors, _⟩
  · rw [noPin member ordinary] at pin
    cases pin
  obtain ⟨same, _, _, _, _, _, _, cv, ann, _, _, result⟩ := constructors.raw member
  exact ⟨cv.2.2.2.2.1, cv.2.2.2.2.2.1, _, result, ⟨same, rfl⟩, rfl, .inl ann⟩

def HostInput (view : View) (t : RoleTable) (owner : Address)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) (env : Env .anon)
    (a : Address) (typ : Ixon.Expr) (params : List LevelParam) (slot : Slot) : Prop :=
  reservedBasisNames.contains (keyOf t a) = false →
  ∃ ty, (exprReader t (fun x => view.env.blobs.get? x) c id (blockSelf t owner ms)).read typ = .ok ty ∧
    Installed env (keyOf t a) slot params ty

/-- Every motive position and its flat constructor segment come from the
    corresponding physical member of the same accepted owner block. -/
theorem host (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpenBlock limits records owner c ms)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    {i : Nat} {ind : Ixon.Inductive} (slot : ms[i]? = some (.indc ind)) :
    HostInput view t owner c ms env (memberAddr owner i (.indc ind)) ind.typ
      (singletonLps ind.lvls) .former ∧
    ∀ (j : Nat) ct, ind.ctors[j]? = some ct →
      ct.cidx.toNat = j ∧ HostInput view t owner c ms env (ctorAddr owner i j) ct.typ
        (singletonLps ct.lvls) (.ctor ct.params.toNat ct.fields.toNat) := by
  obtain ⟨auth, _, cs, _, _, hadm, decode, _, fidelity⟩ := checkUniformWith_fidelity W accepted
  cases Except.ok.inj (hadm.symm.trans admitted)
  have checked := (Claim.admitBinding_inv hadm).2.2.2.2.1
  have read := (decodeRecords_ok_iff ..).mp decode
  obtain ⟨⟨_, row, image⟩, info, all, ctors⟩ := opening
  have mem := Ix.Kernel.Admission.readAt read row image
  have store := IxVM.Refinement.Endpoint.uniform_store_exact (hint := hint) auth read prepared
  let cx := streamContext Address.admissionHash t pre cs blobs hint
  have held : cx.store owner = some c := fidelity.owner owner c mem
  have wire := (IxVM.Refinement.Endpoint.input_wire read (owner, c) mem).1
  change c.info.wireWF at wire
  rw [info] at wire
  have width : ms.size < UInt64.size := wire.1
  have mk : ∀ j m k, ms[j]? = some m → cx.memberKey (.member owner j) = .ok k →
      k = keyOf t (memberAddr owner j m) := by
    intro j m k pos opened
    obtain ⟨_, record, ok⟩ := all j m pos
    have here := Ix.Kernel.Admission.readAt read record ok
    exact keyAt admitted here store (formerResolve held info pos
      (Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).1 width) (fidelity.owner _ _ here)) opened
  have keys : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x :=
    fun _ _ hk => Assembly.streamContext_keyAt_ok_inv store checked hk
  have self : ∀ j k, (if j < ms.size then some (cx.memberKey (.member owner j)) else none) =
      some (.ok k) → blockSelf t owner ms j = some (.ok k) := by
    intro j k hit
    split at hit
    · rename_i lt
      have pos := Array.getElem?_eq_getElem lt
      have key := mk j _ k pos (Option.some.inj hit)
      rw [key, blockSelf, pos]
      rfl
    cases hit
  have move {e : Ixon.Expr} {v : Term}
      (h : (storedReader cx owner c ms).read e = .ok v) :
      (exprReader t (fun x => view.env.blobs.get? x) c id (blockSelf t owner ms)).read e =
        .ok v := ReaderReads.exprReader_mono (blob := cx.blob) blobCompat
          (ReaderReads.read_reads checked keys self h)
  have has : ms.any (fun | .indc _ => true | _ => false) = true :=
    Array.any_eq_true.mpr ⟨i, (Array.getElem?_eq_some_iff.mp slot).1, by
      rw [(Array.getElem?_eq_some_iff.mp slot).2]⟩
  obtain ⟨_, _, shape, rows, _, _, _, _, _, _, _, shapeAt, _, _, cover, input, _, stored, _, _,
    _, _, _, _, installed⟩ := fidelity.blocks owner c ms mem info has
  obtain ⟨idx, atIdx⟩ := (cover i).mp ⟨ind, slot⟩
  obtain ⟨ind', cv, _, pos, former, ⟨name, levels, type, _⟩, _, _, _, _, _, ctRows⟩ :=
    input.storedMember shapeAt stored atIdx
  cases Ixon.MutConst.indc.inj (Option.some.inj (pos.symm.trans slot))
  constructor
  · intro ordinary
    have k := mk i _ _ slot name
    rw [← k] at ordinary
    exact ⟨cv.type, move type, by
      rw [← k]
      change Installed env cv.name .former (List.range ind.lvls.toNat) _
      rw [← levels]
      exact storedFormer installed former ordinary⟩
  · intro j ct atJ
    obtain ⟨ctor, rowAt, ⟨fixed, _, key, params, type, counts, _⟩, _⟩ := ctRows j ct atJ
    refine ⟨fixed, ?_⟩
    intro ordinary
    obtain ⟨_, record, ok⟩ := ctors i j ind ct slot atJ
    have here := Ix.Kernel.Admission.readAt read record ok
    have k := keyAt admitted here store (ctorResolve held info slot atJ fixed
      (Nat.lt_trans (Array.getElem?_eq_some_iff.mp slot).1 width) (fidelity.owner _ _ here)) key
    rw [← k] at ordinary
    refine ⟨ctor.type, move type, ?_⟩
    rw [← k]
    change Installed env ctor.name _ (List.range ct.lvls.toNat) _
    rw [← params]
    exact storedCtor installed rowAt ordinary

end Ix.Cert.BackendAgreement.Family
