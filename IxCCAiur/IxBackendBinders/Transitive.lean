import IxBackendBinders.Families

/-! # Following references from a selected theorem

A walk starts at its stored statement. Subsequent steps follow the stored
type, a definition body or a recursor rule. Each step preserves the full expression tree
after binder metadata reset, with let substitution already performed by
the kernel. A walk can stop at the first reference without common
coverage, or at a concrete record or blob collision.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Consistency IxVM.Refinement
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics VerifySemantics
open MutualMemberSemantics IxCC.AiurBackend.IxVMCertChain
open Aiur.Generic.SourceSemantics (ObsFn)

namespace Dependencies

abbrev NameKey := Key .anon
abbrev Term := Ix.Kernel.Expr .anon

/-- Constants include the structure key on a projection. -/
def mentions (k : NameKey) : Term → Prop
  | .const x _ => x = k
  | .app f a | .lam f a _ | .forallE f a _ => mentions k f ∨ mentions k a
  | .proj x _ v => x = k ∨ mentions k v
  | .letE t v b _ => mentions k t ∨ mentions k v ∨ mentions k b
  | _ => False

structure Reading where
  params : List LevelParam
  type : Term
  body : Option Term
  rules : List (Ix.Kernel.RecRule .anon)

/-- Proof bodies are excluded from statement dependencies. -/
def lookup (env : Env .anon) (k : NameKey) : Option Reading :=
  match env.find? k with
  | some (.axiomInfo cv) | some (.thmInfo cv _) | some (.indInfo cv _) |
      some (.ctorInfo cv ..) => some ⟨cv.levelParams, cv.type.resetMeta, none, []⟩
  | some (.recInfo cv _ _ rules) => some ⟨cv.levelParams, cv.type.resetMeta, none, rules⟩
  | some (.defnInfo cv value _) => some ⟨cv.levelParams, cv.type.resetMeta, some value.resetMeta, []⟩
  | _ => none

/-- The list tracks visited keys in reverse order, excluding the root. -/
inductive Walk (env : Env .anon) (root : NameKey) : List NameKey → NameKey → Prop where
  | start : Walk env root [] root
  | step {path k dep r} (prefixWalk : Walk env root path k) (found : lookup env k = some r)
      (edge : mentions dep r.type ∨ (∃ v, r.body = some v ∧ mentions dep v) ∨
        ∃ rule ∈ r.rules, rule.ctor = dep ∨ mentions dep rule.rhs) :
      Walk env root (dep :: path) dep

def Same (host native compiled : Env .anon) (k : NameKey) : Prop :=
  ∃ r, lookup host k = some r ∧ lookup native k = some r ∧ lookup compiled k = some r

open DefinitionSource (Present Common CommonMember Stored)

/-- A common opening requires only input membership, the named source
slot and the presence of a definition at that key in both VMs. -/
inductive Opening (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (native compiled : Env .anon) : NameKey → ByteArray → ByteArray → Ixon.Constant → Prop where
  | single {a raw c d}
      (row : (a, raw) ∈ records)
      (read : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .defn d) (kind : d.kind = .defn) (safe : d.safety = .safe)
      (held : recordOf view.env a = some c)
      (atA : Present native (keyOf t a)) (atC : Present compiled (keyOf t a)) :
      Opening limits records view t native compiled (keyOf t a) raw raw c
  | member {owner raw c d ms} {i : UInt64}
      (row : (owner, raw) ∈ records)
      (read : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .defn)
      (siblings : ∀ j, j < ms.size → OpensRecord records limits (Core.dprjAddr owner j)
        ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
      (held : recordOf view.env owner = some c)
      (projection : recordOf view.env (Core.dprjAddr owner i.toNat) =
        some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
      (atA : Present native (keyOf t (Core.dprjAddr owner i.toNat)))
      (atC : Present compiled (keyOf t (Core.dprjAddr owner i.toNat))) :
      Opening limits records view t native compiled (keyOf t (Core.dprjAddr owner i.toNat))
        raw (Ixon.serConstant (ProjectionIndex.record i owner)) c

def Stop (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (native compiled : Env .anon) (k : NameKey) : Prop :=
  (¬ ∃ raw image c, Opening limits records view t native compiled k raw image c) ∨
  ∃ raw image c, Opening limits records view t native compiled k raw image c ∧
    (ConstBytesCollision p raw ∨ ConstBytesCollision p image ∨ Literal.Clash p view c st.blobs)

variable {host native compiled : Env .anon} {k root : NameKey}
    {limits : Limits} {records : Records} {view : View} {t : RoleTable}
    {p : VerifyParams} {st : LoadedEnv}

private theorem definitionLookup {env : Env .anon} {params ty val}
    (h : Stored env k params ty val) :
    lookup env k = some ⟨params, ty.zeta.resetMeta, some val.zeta.resetMeta, []⟩ := by
  obtain ⟨_, _, _, atKey, ht, hv⟩ := h
  unfold AnnotOf at ht hv
  simp only [lookup, atKey, ht, hv]

private theorem inspect (common : Common limits records view t p st host native compiled)
    (members : CommonMember limits records view t p st host native compiled) (k : NameKey) :
    Same host native compiled k ∨ Stop limits records view t p st native compiled k := by
  by_cases opened : ∃ raw image c, Opening limits records view t native compiled k raw image c
  · obtain ⟨raw, image, c, slot⟩ := opened
    have conflict : ConstBytesCollision p raw ∨ ConstBytesCollision p image ∨
        Literal.Clash p view c st.blobs → Stop limits records view t p st native compiled k :=
      fun h => .inr ⟨raw, image, c, slot, h⟩
    cases slot with
    | single row read info kind safe held atA atC =>
      rcases common _ _ _ _ row read info kind safe held atA atC with col | col |
        ⟨_, _, _, h, a, c⟩
      · exact .inr (conflict (.inl col))
      · exact .inr (conflict (.inr (.inr col)))
      exact .inl ⟨_, definitionLookup h, definitionLookup a, definitionLookup c⟩
    | member row read info index kind siblings held projection atA atC =>
      rcases members _ _ _ _ _ _ row read info index kind siblings held projection atA atC with
        col | col | col | ⟨_, _, _, h, a, c⟩
      · exact .inr (conflict (.inr (.inl col)))
      · exact .inr (conflict (.inl col))
      · exact .inr (conflict (.inr (.inr col)))
      exact .inl ⟨_, definitionLookup h, definitionLookup a, definitionLookup c⟩
  · exact .inr (.inl opened)

/-- Every host walk either reaches the same reading in all three stores,
or reaches the same boundary key along the same prefix in both VMs. -/
def FollowThrough (stop : NameKey → Prop) (host native compiled : Env .anon)
    (root : NameKey) : Prop :=
  ∀ path k, Walk host root path k →
    (Walk native root path k ∧ Walk compiled root path k ∧ Same host native compiled k) ∨
    ∃ rest bad prior, path = rest ++ bad :: prior ∧
      Walk host root (bad :: prior) bad ∧ Walk native root (bad :: prior) bad ∧
      Walk compiled root (bad :: prior) bad ∧ stop bad

private theorem followThrough {stop : NameKey → Prop} (same : Same host native compiled root)
    (nextKey : ∀ k, Same host native compiled k ∨ stop k) :
    FollowThrough stop host native compiled root := by
  intro path k walk
  induction walk with
  | start => exact .inl ⟨.start, .start, same⟩
  | @step path k dep r previous found edge ih =>
    rcases ih with ⟨a, c, _, h, aRead, cRead⟩ | ⟨rest, bad, prior, eq, boundary⟩
    · cases Option.some.inj (h.symm.trans found)
      have ha := Walk.step a aRead edge
      have hc := Walk.step c cRead edge
      rcases nextKey dep with next | stop
      · exact .inl ⟨ha, hc, next⟩
      · exact .inr ⟨[], dep, path, rfl, .step previous found edge, ha, hc, stop⟩
    · exact .inr ⟨dep :: rest, bad, prior, congrArg (dep :: ·) eq, boundary⟩

def Follow (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) (root : NameKey) : Prop :=
  FollowThrough (Stop limits records view t p st native compiled) host native compiled root

theorem follow (same : Same host native compiled root)
    (common : Common limits records view t p st host native compiled)
    (members : CommonMember limits records view t p st host native compiled) :
    Follow limits records view t p st host native compiled root := by
  exact followThrough same (inspect common members)

open DefinitionSource (StoredHeader CommonHeader CommonMemberHeader HasHeader Pins
  CommonAxiom HasAxiom StoredAxiom Standard)

inductive HeaderOpening (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (native compiled : Env .anon) : NameKey → ByteArray → ByteArray → Ixon.Constant → Prop where
  | standard {a raw c ax}
      (row : (a, raw) ∈ records)
      (read : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .axio ax) (std : Standard (keyOf t a))
      (held : recordOf view.env a = some c)
      (atA : HasAxiom native (keyOf t a)) (atC : HasAxiom compiled (keyOf t a)) :
      HeaderOpening limits records view t native compiled (keyOf t a) raw raw c
  | single {a raw c d}
      (row : (a, raw) ∈ records)
      (read : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .defn d) (kind : d.kind ≠ .defn) (safe : safetyDecline d = none)
      (allow : d.kind = .opaq → (keyOf t a).isCompilerTrustOpaque = false)
      (held : recordOf view.env a = some c)
      (atA : HasHeader native (keyOf t a) d.kind) (atC : HasHeader compiled (keyOf t a) d.kind) :
      HeaderOpening limits records view t native compiled (keyOf t a) raw raw c
  | member {owner raw c d ms} {i : UInt64}
      (row : (owner, raw) ∈ records)
      (read : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind ≠ .defn)
      (allow : d.kind = .opaq → (keyOf t (Core.dprjAddr owner i.toNat)).isCompilerTrustOpaque = false)
      (siblings : ∀ j, j < ms.size → OpensRecord records limits (Core.dprjAddr owner j)
        ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
      (held : recordOf view.env owner = some c)
      (projection : recordOf view.env (Core.dprjAddr owner i.toNat) =
        some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
      (atA : HasHeader native (keyOf t (Core.dprjAddr owner i.toNat)) d.kind)
      (atC : HasHeader compiled (keyOf t (Core.dprjAddr owner i.toNat)) d.kind) :
      HeaderOpening limits records view t native compiled (keyOf t (Core.dprjAddr owner i.toNat))
        raw (Ixon.serConstant (ProjectionIndex.record i owner)) c

def HeaderStop (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (native compiled : Env .anon) (k : NameKey) : Prop :=
  (¬ ∃ raw image c, HeaderOpening limits records view t native compiled k raw image c) ∨
  ∃ raw image c, HeaderOpening limits records view t native compiled k raw image c ∧
    (ConstBytesCollision p raw ∨ ConstBytesCollision p image ∨ Literal.Clash p view c st.blobs)

private theorem headerLookup {env : Env .anon} {kind params ty}
    (h : StoredHeader kind env k params ty) :
    lookup env k = some ⟨params, ty.zeta.resetMeta, none, []⟩ := by
  obtain ⟨ci, atKey, tag, lps, ann⟩ := h
  unfold AnnotOf at ann
  cases kind <;> cases ci <;> cases tag <;>
    simp only [lookup, atKey, ← lps, ← ann, Ix.Kernel.ConstantInfo.toConstantVal]

private theorem axiomLookup {env : Env .anon} {params ty}
    (h : StoredAxiom env k params ty) :
    lookup env k = some ⟨params, ty.zeta.resetMeta, none, []⟩ := by
  obtain ⟨cv, found, lps, tyEq⟩ := h
  unfold AnnotOf at tyEq
  simp only [lookup, found, lps, tyEq]

private theorem inspectHeader (axioms : CommonAxiom limits records view t p st host native compiled)
    (common : CommonHeader limits records view t p st host native compiled)
    (members : CommonMemberHeader limits records view t p st host native compiled) (k : NameKey) :
    Same host native compiled k ∨ HeaderStop limits records view t p st native compiled k := by
  by_cases opened : ∃ raw image c, HeaderOpening limits records view t native compiled k raw image c
  · obtain ⟨raw, image, c, slot⟩ := opened
    have conflict : ConstBytesCollision p raw ∨ ConstBytesCollision p image ∨
        Literal.Clash p view c st.blobs → HeaderStop limits records view t p st native compiled k :=
      fun h => .inr ⟨raw, image, c, slot, h⟩
    cases slot with
    | standard row read info std held atA atC =>
      rcases axioms _ _ _ _ row read info std held atA atC with col | col | ⟨_, _, h, a, c⟩
      · exact .inr (conflict (.inl col))
      · exact .inr (conflict (.inr (.inr col)))
      exact .inl ⟨_, axiomLookup h, axiomLookup a, axiomLookup c⟩
    | single row read info kind safe allow held atA atC =>
      rcases common _ _ _ _ row read info kind safe allow held atA atC with col | col |
        ⟨_, _, h, a, c⟩
      · exact .inr (conflict (.inl col))
      · exact .inr (conflict (.inr (.inr col)))
      exact .inl ⟨_, headerLookup h, headerLookup a, headerLookup c⟩
    | member row read info index kind allow siblings held projection atA atC =>
      rcases members _ _ _ _ _ _ row read info index kind allow siblings held projection atA atC with
        col | col | col | ⟨_, _, h, a, c⟩
      · exact .inr (conflict (.inr (.inl col)))
      · exact .inr (conflict (.inl col))
      · exact .inr (conflict (.inr (.inr col)))
      exact .inl ⟨_, headerLookup h, headerLookup a, headerLookup c⟩
  · exact .inr (.inl opened)

/-- The host and compiled checker can install different subsets of the
    kernel basis. A shared key fixes the entire stored declaration. -/
def SharedPin (host compiled : Env .anon) (k : NameKey) : Prop :=
  reservedBasisNames.contains k = true ∧ (host.find? k).isSome = true ∧
    (compiled.find? k).isSome = true

def ExactBasis (host native compiled : Env .anon) : Prop :=
  ∀ k, SharedPin host compiled k →
    host.find? k = some (pinnedInfo k) ∧ native.find? k = some (pinnedInfo k) ∧
      compiled.find? k = some (pinnedInfo k)

private theorem pinOf {W : Type} [SetTheory W] {env : Env .anon}
    (m : Cached.StrongModel W env) (reserved : reservedBasisNames.contains k = true)
    (present : (env.find? k).isSome = true) : env.find? k = some (pinnedInfo k) := by
  obtain ⟨ci, lookup⟩ := Option.isSome_iff_exists.mp present
  exact lookup.trans (congrArg some (m.internal.base2.basis_pinnedL _ _ lookup reserved).1)

theorem exactBasis (W : Type) [SetTheory W]
    {pre : Prelude .anon} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {b : Binding} {rt : WRoleTable}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (pins : Pins native) (run : CheckRun p rt st compiled) :
    ExactBasis host native compiled := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mH, _⟩ := checkUniformWith_values W accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, checked, _⟩ := run
  obtain ⟨mC⟩ := (Soundness.runCertifiedKernelTrie_bundle W checked).1
  intro k shared
  exact ⟨pinOf mH shared.1 shared.2.1, pins k shared.1, pinOf mC shared.1 shared.2.2⟩

private theorem pinSame (basis : ExactBasis host native compiled) (shared : SharedPin host compiled k) :
    Same host native compiled k := by
  obtain ⟨hh, ha, hc⟩ := basis _ shared
  have res := List.contains_iff_mem.mp shared.1
  have noProj : ∀ tbl, pinnedInfo k ≠ .projInfo tbl := by
    intro tbl
    simp only [reservedBasisNames, List.mem_cons, List.not_mem_nil, or_false] at res
    rcases res with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nofun
  simp only [Same, lookup, hh, ha, hc]
  cases e : pinnedInfo k <;> first | exact ⟨_, rfl, rfl, rfl⟩ | exact (noProj _ e).elim

/-- A boundary requires all three ways of continuing the comparison to fail. -/
def Boundary (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) (k : NameKey) : Prop :=
  ¬ SharedPin host compiled k ∧ Stop limits records view t p st native compiled k ∧
    HeaderStop limits records view t p st native compiled k

private theorem inspectValue
    (common : Common limits records view t p st host native compiled)
    (members : CommonMember limits records view t p st host native compiled)
    (axioms : CommonAxiom limits records view t p st host native compiled)
    (headers : CommonHeader limits records view t p st host native compiled)
    (blocks : CommonMemberHeader limits records view t p st host native compiled)
    (basis : ExactBasis host native compiled) :
    ∀ k, Same host native compiled k ∨ Boundary limits records view t p st host native compiled k := by
  intro k
  by_cases pin : SharedPin host compiled k
  · exact .inl (pinSame basis pin)
  rcases inspect common members k with ok | missing
  · exact .inl ok
  rcases inspectHeader axioms headers blocks k with ok | stopped
  · exact .inl ok
  exact .inr ⟨pin, missing, stopped⟩

theorem followValues (same : Same host native compiled root)
    (common : Common limits records view t p st host native compiled)
    (members : CommonMember limits records view t p st host native compiled)
    (axioms : CommonAxiom limits records view t p st host native compiled)
    (headers : CommonHeader limits records view t p st host native compiled)
    (blocks : CommonMemberHeader limits records view t p st host native compiled)
    (basis : ExactBasis host native compiled) :
    FollowThrough (Boundary limits records view t p st host native compiled)
      host native compiled root := by
  exact followThrough same (inspectValue common members axioms headers blocks basis)

private theorem familyLookup {env : Env .anon} {ls ty} (header : Family.HeaderIn env k ls ty) :
    lookup env k = some ⟨ls, ty.zeta.resetMeta, none, []⟩ := by
  obtain ⟨ci, member, found, levels, ann⟩ := header
  unfold AnnotOf at ann
  cases ci <;> cases member <;>
    simp only [lookup, found, ← levels, ← ann, Ix.Kernel.ConstantInfo.toConstantVal]

theorem followFamilies {rt : WRoleTable} (same : Same host native compiled root)
    (common : Common limits records view t p st host native compiled)
    (members : CommonMember limits records view t p st host native compiled)
    (axioms : CommonAxiom limits records view t p st host native compiled)
    (headers : CommonHeader limits records view t p st host native compiled)
    (blocks : CommonMemberHeader limits records view t p st host native compiled)
    (basis : ExactBasis host native compiled)
    (families : Family.Common limits records view p rt st host native compiled) :
    FollowThrough (fun k => Boundary limits records view t p st host native compiled k ∧
      Family.Stop limits records view p rt st host native compiled k)
      host native compiled root := by
  apply followThrough same
  intro k
  rcases inspectValue common members axioms headers blocks basis k with value | stopped
  · exact .inl value
  rcases families k with ⟨ls, ty, h, a, c⟩ | stop
  · exact .inl ⟨_, familyLookup h, familyLookup a, familyLookup c⟩
  exact .inr ⟨stopped, stop⟩

end Dependencies

open private Ix.Cert.BackendAgreement.Binders.host
  Ix.Cert.BackendAgreement.Binders.compiled
  Ix.Cert.BackendAgreement.Binders.Opening.tables
  Ix.Cert.BackendAgreement.Binders.Opening.read
  Ix.Cert.BackendAgreement.Binders.tables from IxBackendBinders

variable {W : Type} [SetTheory W] {env : Env .anon}
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {p : VerifyParams} {a owner : Address}
    {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}
    {t : RoleTable} {rt : WRoleTable} {b : Binding} {root : LoadedEnv → RootConvCtx}

private theorem theorem_lookup {e modelEnv : Env .anon} {name lps declared proofAt}
    (installed : Binders.Installed W e modelEnv name lps declared proofAt) :
    Dependencies.lookup e name = some ⟨lps, declared.zeta.resetMeta, none, []⟩ := by
  obtain ⟨_, _, _, found, eq, _⟩ := installed
  unfold AnnotOf at eq
  simp only [Dependencies.lookup, found, eq]

private theorem native_lookup {e : Env .anon} {name lps declared proof}
    (scope : Binders.Closed declared)
    (installed : ∃ stored body, e.find? name = some (.thmInfo stored body) ∧
      StoredAs (.thmInfo stored body) (.thmInfo ⟨name, lps, declared⟩ proof)) :
    Dependencies.lookup e name = some ⟨lps, declared.zeta.resetMeta, none, []⟩ := by
  obtain ⟨⟨n, params, type⟩, body, found, ⟨_, eq, ann⟩, _⟩ := installed
  change params = lps at eq
  change Annotates type declared at ann
  have typeEq := (Decl.annot_of_annotates ann scope.2 scope.1 0).annotOf scope.1
    (fvarsBelow_zero_of_hasFvar_false scope.2)
  unfold AnnotOf at typeEq
  simp only [Dependencies.lookup, found, eq, typeEq]

/-- The selected theorem and all walks use one pair of VM environments.
The statement itself is the root, including its universe parameters.
A step follows a reference in a stored type, a definition body or a recursor rule. -/
theorem Agreement.transitiveValues {self : Binders.Self}
    (h : Agreement W env pre limits records blobs hint view ctx b t rt p a target owner raw c i d root)
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (opening : Binders.Opening view.env a c d t rt owner root self) (kind : d.kind = .thm)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    let claim := (Claim.check ctx a none).ser
    let bind := (Claim.binding ctx.spec b.address).ser
    let name := keyOf t a
    let lps := singletonLps d.lvls
    ∃ valueB heapB callsB valueA heapA callsA,
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure bind))]
        [] valueB heapB callsB ∧
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure claim))]
        [] valueA heapA callsA ∧
      (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
        ClaimBytesCollision p claim ∨ RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) b.bytes ∨
        ConstBytesCollision p (Ixon.serConstant target) ∨ ConstBytesCollision p raw ∨
        ∃ st eC eA declared proof,
          let cv : Ix.Kernel.ConstantVal .anon := ⟨name, lps, declared⟩
          let data : Dependencies.Reading := ⟨lps, declared.zeta.resetMeta, none, []⟩
          Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof ∧
          CheckRun p rt st eC ∧ Nonempty (Model W eC) ∧ Nonempty (Model W (claimedEnv eA)) ∧
          TheoremSlots W eC name (root st) (2*i) (ofIxonDef d) ∧
          Dependencies.lookup env name = some data ∧ Dependencies.lookup eA name = some data ∧
          (Literal.Clash p view c st.blobs ∨
            Dependencies.lookup eC name = some data ∧
            Dependencies.Follow limits records view t p st env eA eC name ∧
            Dependencies.ExactBasis env eA eC ∧
            Dependencies.FollowThrough (fun k =>
              Dependencies.Boundary limits records view t p st env eA eC k ∧
              Family.Stop limits records view p rt st env eA eC k) env eA eC name)) := by
  intro claim bind name lps
  obtain ⟨hash, _, _, _, _, declared, body, _, reading, key, typ, value, read,
    vb, hb, cb, va, ha, ca, ob, oa, result⟩ := h
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  rcases result with col | col | col | col | col |
    ⟨st, eC, kept, run, auth, valid, hashed, prepared, hashTable, tableInView, _, model, keys,
      ⟨pc, parse, projected⟩, slots, _⟩
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inr (.inr (.inl col))
  · exact .inr (.inr (.inr (.inl col)))
  · exact .inr (.inr (.inr (.inr (.inl col))))
  by_cases collision : GenuineCollision view (claim :: bind :: committedFootprint) (ca ++ cb)
  · exact .inl collision
  obtain ⟨eA, modelA, origin, headers, pins, atA⟩ :=
    DefinitionSource.nativeValues W hashed collision hashTable admitted tableInView kept
  obtain ⟨typeScope, proofScope, host⟩ :=
    Ix.Cert.BackendAgreement.Binders.host prepared reading key typ value
  have hostRead := theorem_lookup host
  have nativeRead := native_lookup typeScope atA
  refine .inr (.inr (.inr (.inr (.inr ⟨st, eC, eA, declared, body,
    kept, run, model, modelA, slots, hostRead, nativeRead, ?_⟩))))
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  have checked := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  have wf := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.1
  obtain ⟨tyRead, proofRead⟩ := Ix.Cert.BackendAgreement.Binders.Opening.read opening kind read
  have bytes := byteListOk_ofByteArray raw
  have width : owner.hash.size = 32 := hash ▸ (Blake3.Pure.hash raw).property
  obtain ⟨rootTable, blobEq, digests, refs, levels, selfKeys⟩ :=
    Ix.Cert.BackendAgreement.Binders.Opening.tables opening st width parse bytes projected keys
  have table := Ix.Cert.BackendAgreement.Binders.tables refs levels parse bytes projected wf keys
  have literals := Literal.align valid hashed (blobEq.symm ▸ auth) (blobEq.symm ▸ clash)
    parse bytes projected digests
  have small : (ofIxonConstant c).sharing.length < 4^16 := by
    rw [projected]
    exact Sharing.count bytes parse
  obtain ⟨_, ty⟩ := Binders.readRoot checked tyRead table selfKeys literals levels parse bytes projected
  obtain ⟨_, val⟩ := Binders.readRoot checked proofRead table selfKeys literals levels parse bytes projected
  have compiledRead := theorem_lookup
    (Ix.Cert.BackendAgreement.Binders.compiled slots typeScope proofScope ty val rootTable small)
  have defs := DefinitionSource.compare W accepted admitted prepared blobCompat hashed origin run valid auth keys
  have members := DefinitionSource.compareMember W accepted admitted prepared blobCompat hashed origin run valid auth keys
  have basis := Dependencies.exactBasis W accepted pins run
  have same : Dependencies.Same env eA eC name := ⟨_, hostRead, nativeRead, compiledRead⟩
  exact .inr ⟨compiledRead, Dependencies.follow same defs members, basis,
    Dependencies.followFamilies same defs members
      (DefinitionSource.compareAxiom W accepted admitted prepared blobCompat hashed headers run valid auth keys)
      (DefinitionSource.compareHeader W accepted admitted prepared blobCompat hashed headers run valid auth keys)
      (DefinitionSource.compareMemberHeader W accepted admitted prepared blobCompat hashed headers run valid auth keys)
      basis (Family.common W accepted admitted prepared blobCompat hashed headers run valid auth keys)⟩

theorem Agreement.transitive {self : Binders.Self}
    (h : Agreement W env pre limits records blobs hint view ctx b t rt p a target owner raw c i d root)
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (opening : Binders.Opening view.env a c d t rt owner root self) (kind : d.kind = .thm)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    let claim := (Claim.check ctx a none).ser
    let bind := (Claim.binding ctx.spec b.address).ser
    let name := keyOf t a
    let lps := singletonLps d.lvls
    ∃ valueB heapB callsB valueA heapA callsA,
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure bind))]
        [] valueB heapB callsB ∧
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure claim))]
        [] valueA heapA callsA ∧
      (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
        ClaimBytesCollision p claim ∨ RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) b.bytes ∨
        ConstBytesCollision p (Ixon.serConstant target) ∨ ConstBytesCollision p raw ∨
        ∃ st eC eA declared proof,
          let cv : Ix.Kernel.ConstantVal .anon := ⟨name, lps, declared⟩
          let data : Dependencies.Reading := ⟨lps, declared.zeta.resetMeta, none, []⟩
          Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof ∧
          CheckRun p rt st eC ∧ Nonempty (Model W eC) ∧ Nonempty (Model W (claimedEnv eA)) ∧
          TheoremSlots W eC name (root st) (2*i) (ofIxonDef d) ∧
          Dependencies.lookup env name = some data ∧ Dependencies.lookup eA name = some data ∧
          (Literal.Clash p view c st.blobs ∨
            Dependencies.lookup eC name = some data ∧
            Dependencies.Follow limits records view t p st env eA eC name)) := by
  obtain ⟨vb, hb, cb, va, ha, ca, ob, oa, result⟩ :=
    h.transitiveValues accepted admitted decode opening kind blobCompat
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  exact result.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (by
    rintro ⟨st, eC, eA, declared, proof, kept, run, model, modelA, slots, hRead, aRead, last⟩
    exact ⟨st, eC, eA, declared, proof, kept, run, model, modelA, slots, hRead, aRead,
      last.imp_right (fun h => ⟨h.1, h.2.1⟩)⟩)))))

#guard_kernel_axioms Agreement.transitiveValues [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Agreement.transitive [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement
