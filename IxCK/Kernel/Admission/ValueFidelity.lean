import IxCK.Kernel.Admission.UniformFidelity
import IxCK.Kernel.Ixon.DefinitionRead
import IxCK.Kernel.Verify.BinderFidelity

/-! # Definition values in a uniform byte admission

The Ixon value, its possible projection rewrite, the annotation checked by
inference and the value retained in the environment have distinct roles.
The stream prefix fixes the state in which the projection rewrite runs.
-/

namespace Ix.Kernel.Reader

/-- The state used to read a record comes from the same stream's preceding
records. Its declarations occur in the complete output even for a reordered block. -/
theorem StoredStreamRead.at_record {md : Mode}
    {read : State md → Address → Ixon.Constant → ReadM (Read md)}
    {start stop : State md} {xs : List (Address × Ixon.Constant)}
    {decls : Array (CDecl md)} {stored : List (CName md × BlockRecords md)}
    (h : StoredStreamRead read start xs stop decls stored)
    {a : Address} {c : Ixon.Constant} (hm : (a, c) ∈ xs) :
    ∃ left right st ds rs r,
      xs = left ++ (a, c) :: right ∧ StoredStreamRead read start left st ds rs ∧
      read st a c = .ok r ∧ ∀ d ∈ r.decls, d ∈ decls := by
  induction h with
  | nil => cases hm
  | @cons st _ a' c' r rest out ks hr _ ih =>
    rcases List.mem_cons.mp hm with h | hm
    · cases h
      exact ⟨[], rest, st, #[], [], r, rfl, .nil, hr, fun _ hd => Array.mem_append_left _ hd⟩
    · obtain ⟨l, t, s, ds, rs, r', rfl, hl, hread, all⟩ := ih hm
      exact ⟨(a', c') :: l, t, s, _, _, r', rfl, .cons hr hl, hread,
        fun d hd => Array.mem_append_right _ (all d hd)⟩

end Ix.Kernel.Reader

namespace Ix.Kernel.Cached

open Ix.Kernel.Semantics

universe u
variable {md : Mode} {V : Type u} [SetTheory V]
    {ev : Evidences md} {ds : List (Frontend.WithStored md)} {final : Env md}

/-- The checked annotation and the final lookup for each kind of definition.
Theorems store the effective proof before annotation. Opaques expose only
their header, except for a compiler-trust opaque which installs nothing. -/
def ValueInstalled (m : StrongModel V final) (before after : Env md) (F : Nat)
    (cv : ConstantVal md) (raw : Expr md) (rewrite : Option (Expr md)) (kind : Ix.DefKind)
    (decl : Declaration md) : Prop :=
  let value := if kind == .opaq then raw else rewrite.getD raw
  (kind = .opaq ∧ cv.name.isCompilerTrustOpaque = true ∧ after = before) ∨
    ∃ ty checked, ConstantValRun .verified F before cv ty ∧
      ValueFrontRun .verified F before cv value ty checked ∧
      AnnotOf cv.type ty ∧ AnnotOf value checked ∧
      BinderFidelity before F 0 ty ∧ BinderFidelity before F 0 checked ∧
      match kind with
      | .defn => ∃ hint, decl = .defnDecl cv value hint ∧
          final.find? cv.name = some (.defnInfo { cv with type := ty } checked hint) ∧
          ∀ φ ρ, Denotes m.model.cval final φ ρ checked (m.model.cval cv.name φ)
      | .thm => final.find? cv.name = some (.thmInfo { cv with type := ty } value) ∧
          ∃ sort u, inferTypeCore .verified before F 0 ty = .ok sort ∧
            ensureSortCore .verified before F 0 sort = .ok u ∧ Level.isEquiv u .zero = some true
      | .opaq => final.find? cv.name = some (.axiomInfo { cv with type := ty })

private theorem value_facts {cv : ConstantVal md} {before : Env md}
    {F : Nat} {ty value checked : Expr md}
    (hc : ConstantValRun .verified F before cv ty)
    (hv : ValueFrontRun .verified F before cv value ty checked) :
    AnnotOf cv.type ty ∧ AnnotOf value checked := by
  obtain ⟨_, _, _, _, hb, hf, ha, _⟩ := hc
  obtain ⟨hb', hf', ha', _⟩ := hv
  exact ⟨annotateCore_annotOf F ha hb (Expr.WScoped.of_not_hasFvar hf).fvarsBelow,
    annotateCore_annotOf F ha' hb' (Expr.WScoped.of_not_hasFvar hf').fvarsBelow⟩

private theorem StoredRun.find_head (h : StoredRun .verified ev Env.empty ds final)
    {before after : Env md} {ci : ConstantInfo md} (post : PushChain after (mkFEnv final))
    (he : after = ⟨ci :: before.consts⟩) :
    final.find? ci.toConstantVal.name = some ci := by
  apply find?_of_mem_nodup (h.extendsPrefix.2.2 List.nodup_nil)
  obtain ⟨_, hnew⟩ := post.2.1
  change final.consts = _ at hnew
  change ci ∈ final.consts
  rw [hnew, he]
  exact List.mem_append_right _ List.mem_cons_self

theorem StoredRun.definition (h : StoredRun .verified ev Env.empty ds final)
    (m : StrongModel V final) {cv : ConstantVal md} {raw : Expr md}
    {rw : Option (Expr md)} {kind : Ix.DefKind} {decl : Declaration md}
    (hd : Reader.DefinitionDecl cv raw rw kind decl)
    (hm : (decl, none) ∈ ds) :
    ∃ before after F, checkDeclU .verified (fueledOps .verified F) ev before decl none = .ok after ∧
      PushChain Env.empty (mkFEnv before) ∧ PushChain after (mkFEnv final) ∧
      ValueInstalled m before after F cv raw rw kind decl := by
  obtain ⟨before, after, F, step, pre, post⟩ := h.at_entry hm
  refine ⟨before, after, F, step, pre, post, ?_⟩
  have ha := checkDeclU_anchor step
  have run : checkDecl .verified (fueledOps .verified F) ev before decl = .ok after := by
    change decl.anchorMismatch? = none at ha
    cases hd <;> simpa only [checkDeclU, ha] using step
  have hr := checkDeclRun_ofEnvFactsE run
  cases hd with
  | defn hint =>
    obtain ⟨ty, checked, hc, hv, he, _⟩ := hr
    obtain ⟨ht, hv'⟩ := value_facts hc hv
    have found := h.find_head post he
    exact .inr ⟨ty, checked, hc, hv, ht, hv', hc.binderFidelity, hv.binderFidelity,
      hint, rfl, found, m.defn_value (cv := { cv with type := ty }) (hint := hint) (List.mem_of_find?_eq_some found)⟩
  | thm =>
    obtain ⟨ty, checked, hc, prop, hv, he⟩ := hr
    obtain ⟨ht, hv'⟩ := value_facts hc hv
    exact .inr ⟨ty, checked, hc, hv, ht, hv', hc.binderFidelity, hv.binderFidelity,
      h.find_head post he, prop⟩
  | opaq =>
    rcases hr with ⟨hi, he⟩ | ⟨ty, checked, hc, hv, he⟩
    · exact .inl ⟨rfl, hi, he⟩
    obtain ⟨ht, hv'⟩ := value_facts hc hv
    exact .inr ⟨ty, checked, hc, hv, ht, hv', hc.binderFidelity, hv.binderFidelity,
      h.find_head post he⟩

end Ix.Kernel.Cached

namespace Ix.Kernel.Admission

open Ix.Kernel.Reader Ix.Kernel.Frontend

universe u

/-- Every physical definition slot has its own reading, checked value and
lookup. The proof of the reading retains the state of the preceding records,
including earlier projection tables. The model is shared by all slots. -/
def DefinitionValues {V : Type u} [SetTheory V] {env : Env .anon}
    (m : Cached.StrongModel V env) (cx : Ctx .anon) (start : State .anon)
    (constants : Ingress.Constants) (ev : Evidences .anon) (ds : Array (WithStored .anon)) : Prop :=
  ∀ owner c i d, (owner, c) ∈ constants → DefinitionAt c i d →
    ∃ left right st prior stored r decl heights changed key ty raw before after F,
      constants = left ++ (owner, c) :: right ∧
      StoredStreamRead (readRecordBare cx) start left st prior stored ∧
      readRecordBare cx st owner c = .ok r ∧ decl ∈ r.decls ∧
      readDefinition cx st heights (.member owner i) (singletonLps d.lvls)
        (definitionMemberReader cx owner c) d = .ok (decl, changed) ∧
      cx.memberKey (.member owner i) = .ok key ∧
      (definitionMemberReader cx owner c).read d.typ = .ok ty ∧
      (definitionMemberReader cx owner c).read d.value = .ok raw ∧
      (decl, none) ∈ ds.toList ∧
      checkDeclU .verified (fueledOps .verified F) ev before decl none = .ok after ∧
      Cached.PushChain Env.empty (mkFEnv before) ∧ Cached.PushChain after (mkFEnv env) ∧
      let cv : CVal .anon := ⟨key, singletonLps d.lvls, ty⟩
      DefinitionDecl cv raw (projRewrite st cv raw) d.kind decl ∧
      Cached.ValueInstalled m before after F cv raw (projRewrite st cv raw) d.kind decl

variable {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {env : Env .anon}

theorem readUniform_values (V : Type u) [SetTheory V]
    {t : RoleTable} {constants : Ingress.Constants} {ev : Evidences .anon}
    {ds : Array (WithStored .anon)} {cfg : Cached.FoldConfig}
    (hu : readUniform hash t pre constants blobs hint = .ok (ev, ds))
    (hc : Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env) :
    ∃ m : Cached.StrongModel V env,
      DefinitionValues m (streamContext hash t pre constants blobs hint) pre.state constants ev ds := by
  obtain ⟨⟨⟨base, _⟩, _⟩, run, _⟩ := Cached.checkDeclsStored_sound V rfl hc
  let m : Cached.StrongModel V env := ⟨base⟩
  refine ⟨m, ?_⟩
  intro a c i d hm hd
  obtain ⟨_, _, _, _, _, idx, _, hw, _, _, _, _, _, hperm⟩ := readUniform_spec hu
  obtain ⟨_, reads, _, _⟩ := readStreamBareWithStored_spec hw
  obtain ⟨l, t', st, prior, stored, r, parts, pref, hr, emitted⟩ := reads.at_record hm
  obtain ⟨decl, hdecl, heights, changed, hread⟩ := readRecordBare_definition hr hd
  obtain ⟨key, ty, raw, hk, ht, hv, kind⟩ := readDefinition_spec hread
  have hp : attachStored idx decl ∈ ds.toList := hperm.mem_iff.mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨decl, Array.mem_toList_iff.mpr (emitted decl hdecl), rfl⟩))
  have mem : (decl, none) ∈ ds.toList := by
    generalize d.kind = k at kind
    cases kind <;> exact hp
  obtain ⟨before, after, F, step, b, e, val⟩ := run.definition m kind mem
  exact ⟨l, t', st, prior, stored, r, decl, heights, changed, key, ty, raw, before, after, F,
    parts, pref, hr, hdecl, hread, hk, ht, hv, mem, step, b, e, kind, val⟩

theorem checkUniformWith_values (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env) :
    Authentic hash records blobs ∧ ∃ t constants ev ds,
      admitBinding hash binding = .ok t ∧ decodeRecords limits records = .ok constants ∧
      prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds limits.fold = .ok env ∧
      ∃ m : Cached.StrongModel V env,
        DefinitionValues m (streamContext hash t pre constants blobs hint) pre.state constants ev ds := by
  obtain ⟨ev, ds, hp, hc⟩ := checkUniformWith_run h
  obtain ⟨_, _, ha, t, cs, ht, hr, _, hu⟩ := prepareUniformWith_reading hp
  exact ⟨ha, t, cs, ev, ds, (admitBinding_ok_iff _ _ _).mpr ht,
    (decodeRecords_ok_iff _ _ _).mpr hr, hp, hc, readUniform_values V hu hc⟩

/-- The tiered byte verdict gives value fidelity for the logical partition.
Typing-only declarations are checked in the full stream's own context. -/
theorem checkUniformTieredUsing_values (V : Type u) [SetTheory V]
    {prelude : RoleTable → Except String (Prelude .anon)} {ts : List (Tier.TierConst .anon)}
    (h : checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts)) :
    Authentic hash records blobs ∧ ∃ t pre constants ev ds,
      admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok constants ∧
      readUniform hash t pre (partitionTier constants).1 blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds limits.fold = .ok env ∧
      (∃ m : Cached.StrongModel V env,
        DefinitionValues m (streamContext hash t pre (partitionTier constants).1 blobs hint)
          pre.state (partitionTier constants).1 ev ds) ∧
      ∃ tds, readTier (streamContext hash t pre constants blobs hint) (partitionTier constants).2 =
        .ok tds ∧ ∀ c ∈ ts, Tier.TypedIn env (tds.toList.map (·.2)) ts c := by
  obtain ⟨auth, t, pre, constants, ht, hpre, hd, checked⟩ := checkUniformTieredUsing_ok h
  obtain ⟨⟨ev, ds, hu, hc⟩, _, _, _, tier⟩ := checkUniformTiered_ok V checked
  exact ⟨auth, t, pre, constants, ev, ds, ht, hpre, hd, hu, hc, readUniform_values V hu hc, tier⟩

end Ix.Kernel.Admission
