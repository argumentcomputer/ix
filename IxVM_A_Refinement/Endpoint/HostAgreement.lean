import IxCK.Kernel.Admission.TheoremConsumer
import IxVM_A_Refinement.Assembly.AdmittedStore
import IxVM_A_Refinement.StatementRel.ReadsMono
import IxVM_A_Refinement.Claim.RoleTable
import IxCK.Kernel.Audit.Axioms

/-! # The same singleton theorem in uniform admission and IxVM-A

The reader converts the statement and proof under the stream's keys and
literal blobs. IxVM-A reads the raw proof, which precedes the host's
optional projection rewrite. The common reading therefore uses that raw
proof and retains the host's full checked reading separately.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission
open IxVM.Consistency

universe u

private theorem input_wire {limits : Limits} {records : Records} {cs : Ix.Kernel.Ingress.Constants}
    (read : RecordsRead limits records cs) :
    ∀ x ∈ cs, x.2.wireWF := by
  induction read with
  | nil => simp
  | cons head _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact head.wire
    · exact ih _ tail

private theorem uniform_store_exact
    {limits : Limits} {records : Records} {cs : Ix.Kernel.Ingress.Constants}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef _root_.Address → Option ReducibilityHint}
    {t : RoleTable} {pre : Prelude .anon}
    (auth : Authentic Address.admissionHash records blobs)
    (read : RecordsRead limits records cs) (prepared : preludeFor t = .ok pre) :
    Assembly.AuthenticExactStore (streamContext Address.admissionHash t pre cs blobs hint).store := by
  intro a c hc
  refine ⟨Ixon.serConstant c, ?_⟩
  have h : a = Address.admissionHash (Ixon.serConstant c) ∧ c.wireWF := by
    rcases Assembly.streamContext_store_mem hc with fromInput | fallback
    · exact ⟨read.hashed auth.1 (a, c) fromInput, input_wire read (a, c) fromInput⟩
    · exact Ix.Cert.FallbackStore.fallback_authentic RoleVal.fallbackHashed prepared fallback
  rw [Address.admissionHash_eq] at h
  exact ⟨h.1.symm, Ixon.Verify.deConstantExact_serConstant _ h.2⟩

/-- The target's expression conversions commute with the change of store:
a successful key lookup must have used the admitted role table, and a
successful self reference can only name this singleton. -/
private theorem singleton_reads {V : View} {t : RoleTable} {pre : Prelude .anon}
    {cs : Ix.Kernel.Ingress.Constants} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef _root_.Address → Option ReducibilityHint}
    {a : _root_.Address} {c : Ixon.Constant} {d : Ixon.Definition}
    {declared raw : Expr .anon}
    (checked : t.check = .ok ())
    (auth : Assembly.AuthenticExactStore (streamContext Address.admissionHash t pre cs blobs hint).store)
    (stored : (streamContext Address.admissionHash t pre cs blobs hint).store a = some c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (held : recordOf V.env a = some c)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → V.env.blobs.get? x = some bytes)
    (typ : (definitionMemberReader (streamContext Address.admissionHash t pre cs blobs hint) a c).read
      d.typ = .ok declared)
    (body : (definitionMemberReader (streamContext Address.admissionHash t pre cs blobs hint) a c).read
      d.value = .ok raw) :
    Reads t V.env a (.thmInfo ⟨keyOf t a, List.range d.lvls.toNat, declared⟩ raw) := by
  let cx := streamContext Address.admissionHash t pre cs blobs hint
  have key : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x :=
    fun _ _ hk => Assembly.streamContext_keyAt_ok_inv auth checked hk
  have owner := Assembly.streamContext_memberKey_singleton auth checked stored (by rw [info]; trivial)
  have self : ∀ i k,
      (if (i == 0) = true then some (cx.memberKey (.member a 0)) else none) = some (.ok k) →
      soloSelf t a i = some (.ok k) := by
    intro i k hi
    unfold soloSelf
    change cx.memberKey (.member a 0) = _ at owner
    rw [owner] at hi
    exact hi
  have move {e : Ixon.Expr} {v : Expr .anon}
      (h : (definitionMemberReader cx a c).read e = .ok v) :
      (exprReader t (fun x => V.env.blobs.get? x) c id (soloSelf t a)).read e = .ok v := by
    simp only [definitionMemberReader, info, definitionReader] at h
    exact ReaderReads.exprReader_mono (blob := cx.blob) blobCompat
      (ReaderReads.read_reads checked key self h)
  refine ReadsIn.of_defn held info ?_ ⟨declared, raw, move typ, move body, ?_⟩
  · simp [InLogic, info, safetyDecline, safetyDeclineOf, kind]
  · simp [DefnShape, kind]

/-- Uniform host admission and IxVM-A select the same theorem statement and
raw proof from a canonical singleton opening, for arbitrary expressions. -/
theorem uniform_singleton_reads (W : Type u) [SetTheory W]
    {b : Ix.Kernel.Admission.Binding} {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef _root_.Address → Option ReducibilityHint}
    {env : Env .anon} {t : RoleTable} {a : _root_.Address} {c : Ixon.Constant}
    {d : Ixon.Definition} {V : View}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpensRecord records limits a c) (info : c.info = .defn d) (kind : d.kind = .thm)
    (held : recordOf V.env a = some c)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → V.env.blobs.get? x = some bytes) :
    ∃ cs ev ds declared raw, decodeRecords limits records = .ok cs ∧
      TheoremReading W (streamContext Address.admissionHash t pre cs blobs hint) pre.state
        cs env ev ds a c a c 0 d ∧
      (streamContext Address.admissionHash t pre cs blobs hint).memberKey (.member a 0) =
        .ok (keyOf t a) ∧
      (definitionMemberReader (streamContext Address.admissionHash t pre cs blobs hint) a c).read
        d.typ = .ok declared ∧
      (definitionMemberReader (streamContext Address.admissionHash t pre cs blobs hint) a c).read
        d.value = .ok raw ∧
      Reads t V.env a (.thmInfo ⟨keyOf t a, List.range d.lvls.toNat, declared⟩ raw) := by
  obtain ⟨auth, _, _, table, cs, ev, ds, hadm, decode, _, mem, _, fidelity, reading⟩ :=
    checkUniformWith_theoremAt W accepted (.single opening info kind)
  obtain rfl := Except.ok.inj (hadm.symm.trans admitted)
  have checked := (Claim.admitBinding_inv hadm).2.2.2.2.1
  have store := uniform_store_exact (hint := hint) auth ((decodeRecords_ok_iff ..).mp decode) prepared
  have owner := Assembly.streamContext_memberKey_singleton store checked (fidelity.owner a c mem)
    (by rw [info]; trivial)
  have retained := reading
  obtain ⟨_, _, _, _, _, _, _, declared, raw, _, _, _, _, _, _, _, _, typ, body, _⟩ := reading
  exact ⟨cs, ev, ds, declared, raw, decode, retained, owner, typ, body,
    singleton_reads checked store (fidelity.owner a c mem) info kind held blobCompat typ body⟩

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.uniform_singleton_reads [propext, Classical.choice, Quot.sound]
