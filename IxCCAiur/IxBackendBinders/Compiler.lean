import IxBackendBinders
import IxVM_A_Refinement.Endpoint.CompilerMember

/-! # Tracking the compiler's source statement through the three checkers

The reference run and uniform checker can store distinct proof bodies.
For the statement, the host lookup identifies the same renamed source
type with each annotated VM type.
-/

set_option autoImplicit false

namespace Ix.Cert.BackendAgreement

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Consistency IxVM.Refinement
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics MutualMemberSemantics
open IxCC.AiurBackend.IxVMCertChain
open Aiur.Generic.SourceSemantics (ObsFn)

variable {W : Type} [SetTheory W] {ixe : Ixon.Env} {t : RoleTable}
    {q : Ix.Kernel.ConstantInfo .source} {a owner : Address} {c : Ixon.Constant}
    {d : Ixon.Definition} {rl : Limits} {order : List Address} {refCx hostCx : Ctx .anon}
    {start : State .anon} {rows : Ix.Kernel.Ingress.Constants} {old host : Env .anon}

/-- The quotient declaration is renamed by the bundle the compiler
checks. Its source and host lookups may differ in proof representation. -/
def NamedStatement (ixe : Ixon.Env) (q : Ix.Kernel.ConstantInfo .source)
    (old host : Env .anon) (name : Key .anon) (lps : List LevelParam) : Prop :=
  ∃ bundle, Ix.RoleEvidence.quotientBundle () = .ok bundle ∧
    let rename := Ix.LeanIngress.evAddr ixe bundle
    q.name.map rename = name ∧
    ∃ sourceType sourceProof hostType hostProof,
      q.mapKeys rename = .thmInfo ⟨name, lps, sourceType⟩ sourceProof ∧
      old.find? name = some (q.mapKeys rename) ∧
      host.find? name = some (.thmInfo ⟨name, lps, hostType⟩ hostProof) ∧
      sourceType.resetMeta = hostType.resetMeta

theorem named_singleton (h : UniformTheorem.Transferred W ixe t q a c d rl order refCx hostCx
    start rows old host) :
    NamedStatement ixe q old host (keyOf t a) (singletonLps d.lvls) := by
  obtain ⟨bundle, ok, name, _, _, _, _, _, _, _, _, _, _, _, _, renamed, oldAt, hostAt,
    _, _, equal, _⟩ := h
  exact ⟨bundle, ok, name, _, _, _, _, renamed, oldAt, hostAt, equal⟩

theorem named_member {i : UInt64} (h : UniformTheorem.MemberTransferred W ixe t q a owner i c d
    rl order refCx hostCx old host) :
    NamedStatement ixe q old host (keyOf t a) (singletonLps d.lvls) := by
  obtain ⟨bundle, ok, name, _, _, _, _, _, _, _, _, _, _, _, _, renamed, oldAt, hostAt,
    _, _, equal, _⟩ := h
  exact ⟨bundle, ok, name, _, _, _, _, renamed, oldAt, hostAt, equal⟩

def SameSource (ixe : Ixon.Env) (q : Ix.Kernel.ConstantInfo .source)
    (old host native compiled : Env .anon) (name : Key .anon) (lps : List LevelParam) : Prop :=
  ∃ bundle, Ix.RoleEvidence.quotientBundle () = .ok bundle ∧
    let rename := Ix.LeanIngress.evAddr ixe bundle
    q.name.map rename = name ∧
    ∃ sourceType sourceProof hostType hostProof nativeType nativeProof compiledType compiledProof,
      q.mapKeys rename = .thmInfo ⟨name, lps, sourceType⟩ sourceProof ∧
      old.find? name = some (q.mapKeys rename) ∧
      host.find? name = some (.thmInfo ⟨name, lps, hostType⟩ hostProof) ∧
      native.find? name = some (.thmInfo ⟨name, lps, nativeType⟩ nativeProof) ∧
      compiled.find? name = some (.thmInfo ⟨name, lps, compiledType⟩ compiledProof) ∧
      sourceType.resetMeta = hostType.resetMeta ∧
      sourceType.resetMeta = nativeType.resetMeta ∧
      sourceType.resetMeta = compiledType.resetMeta ∧
      AnnotOf hostProof nativeProof ∧ AnnotOf hostProof compiledProof

theorem NamedStatement.compare {native compiled : Env .anon} {name lps declared proof}
    (source : NamedStatement ixe q old host name lps)
    (inHost : Binders.Installed W host host name lps declared (Eq proof))
    (inNative : Binders.Installed W native (claimedEnv native) name lps declared (AnnotOf proof))
    (inCompiled : Binders.Installed W compiled compiled name lps declared (AnnotOf proof)) :
    SameSource ixe q old host native compiled name lps := by
  obtain ⟨bundle, ok, named, s, sv, h, hv, rename, oldAt, hostAt, same⟩ := source
  obtain ⟨_, _, _, found, ha, hp, _⟩ := inHost
  cases Option.some.inj (hostAt.symm.trans found)
  cases hp
  obtain ⟨_, _, _, nativeAt, na, np, _⟩ := inNative
  obtain ⟨_, _, _, compiledAt, ca, cp, _⟩ := inCompiled
  exact ⟨bundle, ok, named, _, _, _, _, _, _, _, _, rename, oldAt, hostAt, nativeAt, compiledAt,
    same, same.trans (ha.trans na.symm), same.trans (ha.trans ca.symm), np, cp⟩

theorem BinderAgreement.named {view : View} {ctx : ClaimContext} {b : Binding} {rt : WRoleTable}
    {p : VerifyParams} {target : Ixon.Constant} {raw : ByteArray} {i : Nat}
    {root : LoadedEnv → RootConvCtx}
    (h : BinderAgreement W host view ctx b t rt p a target raw c i d root)
    (source : NamedStatement ixe q old host (keyOf t a) (singletonLps d.lvls)) :
    let claim := (Claim.check ctx a none).ser
    let bind := (Claim.binding ctx.spec b.address).ser
    ∃ valueB heapB callsB valueA heapA callsA,
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure bind))]
        [] valueB heapB callsB ∧
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure claim))]
        [] valueA heapA callsA ∧
      (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
        ClaimBytesCollision p claim ∨ RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) b.bytes ∨
        ConstBytesCollision p (Ixon.serConstant target) ∨ ConstBytesCollision p raw ∨
        ∃ st eC eA declared proof,
          let cv : Ix.Kernel.ConstantVal .anon := ⟨keyOf t a, singletonLps d.lvls, declared⟩
          Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof ∧
          CheckRun p rt st eC ∧ Nonempty (Model W (claimedEnv eA)) ∧
          TheoremSlots W eC (keyOf t a) (root st) (2 * i) (ofIxonDef d) ∧
          (Literal.Clash p view c st.blobs ∨
            SameSource ixe q old host eA eC (keyOf t a) (singletonLps d.lvls))) := by
  intro claim bind
  obtain ⟨vb, hb, cb, va, ha, ca, ob, oa, result⟩ := h
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  rcases result with col | col | col | col | col |
    ⟨st, eC, declared, proof, _, run, kept, slots, _, _, _, _, hh, ⟨eA, an⟩, last⟩
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inr (.inr (.inl col))
  · exact .inr (.inr (.inr (.inl col)))
  · exact .inr (.inr (.inr (.inr (.inl col))))
  refine .inr (.inr (.inr (.inr (.inr ⟨st, eC, eA, declared, proof, kept, run, an.1, slots, ?_⟩))))
  rcases last with col | ⟨_, _, _, _, cn⟩
  · exact .inl col
  exact .inr (source.compare hh an cn)

#guard_kernel_axioms BinderAgreement.named [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement
