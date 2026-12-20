import IxVM_A_Refinement.Endpoint.DisplayedEvidence
import IxVM_A_Refinement.Endpoint.TheoremConsumer
import IxVM_A_Refinement.Endpoint.ApplicationReading
import IxVM_A_Refinement.Endpoint.RecursorDispatch
import IxVM_A_Refinement.Endpoint.AnnotationSemantics
import IxVM_A_Refinement.Claim.TopReach

/-! # Displayed theorem, dependencies and binding checks on one pair of runs

A dependency is followed through references the record actually uses and
through projection owners. Table-covered references are stored by the
binding environment. The caller can supply any subset of the records and
blobs. Agreement is asserted wherever both readings have data.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open IxVM.Consistency
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM_A (F)
open Ix.Kernel (RoleTable ConstantVal Expr SetTheory)
open Ix.Kernel.SetTheory

private theorem empty_preimage {x : Address} {b : ByteArray}
    (h : ({ env := default } : View).Preimage x b) : False := by
  rcases h with ⟨lc, found, _⟩ | found | ⟨rb, found, _⟩ | ⟨_, mem, _⟩
  · change (∅ : Std.HashMap _ _).get? x = some lc at found
    simp at found
  · change (∅ : Std.HashMap _ _).get? x = some b at found
    simp at found
  · cases found
  · cases mem

private theorem lift_collision {cb ca : List (Call F)} {V : View} {bs : List ByteArray}
    {head : ByteArray} (h : GenuineCollision { env := default } bs cb) :
    GenuineCollision V (head :: bs) (ca ++ cb) := by
  have sub : ∀ cl ∈ cb, cl ∈ ca ++ cb := fun _ hm => List.mem_append_right _ hm
  have held {x} (hx : ({ env := default } : View).Preimage (Address.blake3Pure x) x ∨
      x ∈ bs ∨ Hashed cb x) :
      V.Preimage (Address.blake3Pure x) x ∨ x ∈ head :: bs ∨ Hashed (ca ++ cb) x := by
    rcases hx with bad | hm | run
    · exact (empty_preimage bad).elim
    · exact .inr (.inl (List.mem_cons_of_mem _ hm))
    · exact .inr (.inr (hashed_mono sub run))
  rcases h with ⟨x, y, seen, run, diff, eq⟩ | ⟨x, image, seen, projection, diff, eq⟩ |
      ⟨bytes, seen, eq⟩
  · exact .inl ⟨x, y, held seen, hashed_mono sub run, diff, eq⟩
  · obtain ⟨block, c, ms, run, rest⟩ := projection
    exact .inr (.inl ⟨x, image, held seen, ⟨block, c, ms, hashed_mono sub run, rest⟩, diff, eq⟩)
  · exact .inr (.inr ⟨bytes, .inr (hashed_mono sub (seen.resolve_left empty_preimage)), eq⟩)

private theorem walk_agrees {V : View} {E R : Ixon.Env} {t : RoleTable} {seeds : List Address}
    {calls : List (Call F)} {binding : Address} {lim : Option Nat}
    {Top : Address → Prop} {rank : Address → Nat}
    (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    (agree : ∀ x c d, storeOver E R x = some c → recordOf V.env x = some d → c = d) :
    ∀ x, Claim.TopReach t V.env seeds x → Top x := by
  have copy {a c} (top : Top a) (found : recordOf V.env a = some c) : recordOf E a = some c := by
    obtain ⟨d, hd⟩ := walk.record _ top
    rw [hd, agree a d c (by simp [storeOver, hd]) found]
  intro x reached
  induction reached with
  | seed mem => exact walk.seedsTop _ mem
  | ref _ used outside ih =>
    obtain ⟨c, i, hc, hi, hx⟩ := used
    exact ((walk.closed _ _ ih ⟨c, i, copy ih hc, hi, hx⟩).resolve_right outside).1
  | owner _ found proj ih => exact (walk.owner _ _ ih (copy ih found) proj).1

/-- The caller's dependency walk agrees with the verified walk, and each
covered role is stored under its role key in the final environment. -/
structure DependencyFacts (V : View) (t : RoleTable) (seeds : List Address)
    (ca : List (Call F)) (E R run : Ixon.Env) (env : Ix.Kernel.Env .anon)
    (Top : Address → Prop) : Prop where
  reachable : ∀ x, Claim.TopReach t V.env seeds x → Top x
  opening : ∀ x, Claim.TopReach t V.env seeds x → ∀ lc, V.env.consts.get? x = some lc →
    Hashed ca lc.rawBytes ∧ ∃ c, Ixon.deConstantExact lc.rawBytes = .ok c ∧ recordOf run x = some c
  supplied : ∀ x, Typing.Covered t x → Typing.StoredAt t env x
  records : ∀ x c d, storeOver E R x = some c → recordOf V.env x = some d → c = d
  blobs : ∀ x b b', blobOver E R x = some b → V.env.blobs.get? x = some b' → b = b'
  readings : ∀ x ci ci', ReadsIn t (storeOver E R) (blobOver E R) x ci → Reads t V.env x ci' →
    SameReading ci ci'

/-- The binding group checks and wrapper bodies come from one claimed
binding and one set of hashed bytes, even if a table address has multiple
candidate openings in the input. -/
def BindingEvidence (cb : List (Call F)) (binding : Ix.Kernel.Admission.Binding) (t : RoleTable) : Prop :=
  Hashed cb binding.bytes ∧ AllBound t ∧
    (∃ E Rs, LoadedBy cb E ∧
      IxVM_A.Ordinary.OrdinaryBindingRun cb binding.address t E Rs ∧
      FamilyOrder cb binding.address t E) ∧
    ∀ (role : Ix.Kernel.Role) (n : Nat), role.spec (md := .anon) = .wrapper n →
      ∃ a raw c, t.addressOf? role = some a ∧ Hashed cb raw ∧ Address.blake3Pure raw = a ∧
        Ixon.deConstantExact raw = .ok c ∧ WrapperLoad cb a n ∧
        WrapperWalk cb binding.address t role a raw c

private theorem binding_evidence {ca cb : List (Call F)} {V : View}
    {spec : Address} {binding : Ix.Kernel.Admission.Binding} {t : RoleTable}
    {bytes : ByteArray} {d : Digest}
    (wf : (Ix.Claim.binding spec binding.address).WF)
    (facts : ObservedFacts ca cb d
      (packDigest (Address.blake3Pure (Ix.Claim.binding spec binding.address).ser)))
    (admit : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t)
    (hashed : Hashed cb binding.bytes)
    (noCol : ¬ GenuineCollision V
      (bytes :: (Ix.Claim.binding spec binding.address).ser :: committedFootprint) (ca ++ cb)) :
    BindingEvidence cb binding t := by
  have matchTable {tb t'} (hh : Hashed cb tb)
      (ha : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨binding.address, tb⟩ = .ok t') :
      t' = t := by
    have eq : tb = binding.bytes := by
      by_contra ne
      have images := (Claim.admitBinding_inv ha).1.trans (Claim.admitBinding_inv admit).1.symm
      have right : ∀ x ∈ cb, x ∈ ca ++ cb := fun _ h => List.mem_append_right _ h
      exact noCol (.inl ⟨binding.bytes, tb, .inr (.inr (hashed_mono right hashed)),
        hashed_mono right hh, ne, images⟩)
    subst tb
    exact Except.ok.inj (ha.symm.trans admit)
  have decoded := Ix.Claim.de_ser _ wf
  obtain ⟨tb, table, E, Rs, ht, ha, all, loaded, run, order⟩ :=
    (facts.families _ _ _ decoded rfl).resolve_left (fun h => noCol (lift_collision h))
  obtain ⟨tb', table', ht', ha', _, wrappers⟩ :=
    (facts.wrappers _ _ _ decoded rfl).resolve_left (fun h => noCol (lift_collision h))
  rw [matchTable ht ha] at all run order
  rw [matchTable ht' ha'] at wrappers
  exact ⟨hashed, all, ⟨E, Rs, loaded, run, order⟩, wrappers⟩

/-- The installed type and body are tied to the caller's reading.
Any two annotations of that reading coincide after erasing binder data.
A second annotation denotes the same set at assignments with matching
binder regimes. For a let-free statement this includes the raw reading. -/
def TheoremFidelity (V : View) (t : RoleTable) (ca cb : List (Call F))
    (binding : Address) (seeds : List Address) (seed target : Address)
    (cv : ConstantVal .anon) (proof : Expr .anon) : Prop :=
  ∃ (R E run : Ixon.Env) (envT env : Ix.Kernel.Env .anon) (lim : Option Nat)
      (Top : Address → Prop) (rank : Address → Nat) (stored : ConstantVal .anon) (body : Expr .anon),
    LoadedBy cb R ∧ TableShape.{0} t (fun _ => True) R envT ∧
    Claim.TopWalkCore ca binding t seeds run lim Top rank ∧
    DependencyFacts V t seeds ca E R run env Top ∧
    RecursorGuards ca binding t lim run Top ∧
    LoadedBy ca E ∧ SeedConstant E seed target ∧
    env.find? (keyOf t target) = some (.thmInfo stored body) ∧
    ReadsIn t (storeOver E R) (blobOver E R) target (.thmInfo cv proof) ∧
    stored.name = cv.name ∧ stored.levelParams = cv.levelParams ∧
    Annotates stored.type cv.type ∧ Annotates body proof ∧
    (∀ alt, Annotates alt cv.type → stored.type.erasePw = alt.erasePw) ∧
    (∀ alt, Annotates alt proof → body.erasePw = alt.erasePw) ∧
    (∀ c d, recordOf V.env target = some c → c.info = .defn d → d.kind = .thm →
      ApplicationReading.Shape d.typ → stored.type = cv.type) ∧
    (∀ (W : Type) [SetTheory W], Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
    ∀ (W : Type) [SetTheory W] (M : Ix.Kernel.Model W (claimedEnv env))
      (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
      ∃ T, Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ stored.type T ∧
        M.cval cv.name φ ∈ˢ T ∧
        (∀ alt, Annotates alt cv.type → SameRegimes φ stored.type alt →
          Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ alt T) ∧
        (Decl.noLetExpr cv.type = true → SameRegimes φ stored.type cv.type →
          Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ cv.type T)

private theorem strengthen {V : View} {t : RoleTable} {ca cb : List (Call F)}
    {binding : Ix.Kernel.Admission.Binding} {seeds : List Address} {seed target : Address}
    {cv : ConstantVal .anon} {proof : Expr .anon} {extra : List ByteArray}
    (read : Reads t V.env target (.thmInfo cv proof))
    (selfHashed : SelfHashed V)
    (hasBinding : V.env.roleBinding = some ⟨binding.address, binding.bytes⟩)
    (admitted : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t)
    (hashed : Hashed cb binding.bytes)
    (noCol : ¬ GenuineCollision V extra (ca ++ cb))
    (bounded : Bounded ca)
    (atTarget : TheoremAt V t ca cb binding.address seeds seed target cv proof) :
    TheoremFidelity V t ca cb binding.address seeds seed target cv proof := by
  obtain ⟨R, E, run, envT, env, lim, Top, rank, _, stored, body,
    loadB, table, walk, _, _, _, loadA, covered, _, extendsT, _, found, reading, name, params,
    typ, ann, models, semantics⟩ := atTarget
  obtain ⟨_, _, records, blobs, readings⟩ :=
    noCollision_agrees_with_view selfHashed noCol loadA loadB hashed admitted hasBinding rfl admitted
  obtain ⟨_, _, runAgree, _, _⟩ :=
    noCollision_agrees_with_view selfHashed noCol walk.runStore.loaded loadB hashed admitted
      hasBinding rfl admitted
  have reached := walk_agrees walk runAgree
  have wf := (Claim.admitBinding_inv admitted).2.2.2.2
  refine ⟨R, E, run, envT, env, lim, Top, rank, stored, body, loadB, table, walk,
    ⟨reached, ?_, ?_, records, blobs, readings⟩, recursor_guards bounded walk,
    loadA, covered, found, reading, name, params,
    typ, ann, fun _ h => Binding.annotates_erasePw_eq typ h,
    fun _ h => Binding.annotates_erasePw_eq ann h, ?_, models, ?_⟩
  · intro x path lc held
    obtain ⟨c, record⟩ := walk.record x (reached x path)
    obtain ⟨entry, atRun, dec⟩ := Typing.recordOf_some record
    obtain ⟨seen, addr⟩ := walk.runStore.loaded.1 x entry atRun
    have hx := selfHashed.1 x lc held
    have bytes : entry.rawBytes = lc.rawBytes := by
      by_contra ne
      exact noCol (.inl ⟨lc.rawBytes, entry.rawBytes, .inl (.inl ⟨lc, hx.symm ▸ held, rfl⟩),
        hashed_mono (fun _ h => List.mem_append_left _ h) seen, ne, addr.trans hx.symm⟩)
    rw [← bytes]
    exact ⟨seen, c, dec, record⟩
  · intro x h
    obtain ⟨ci, mem, eq⟩ := Typing.covered_stored table wf.2 h
    exact ⟨ci, extendsT ci mem, eq⟩
  · intro c d held info kind shape
    exact (shape.statement wf.1 held info kind read).annotates typ
  · intro W _ M φ ρ
    obtain ⟨T, den, member⟩ := semantics W M φ ρ
    exact ⟨T, den, member, fun _ alt same => annotation_denotes typ alt same den,
      fun noLet same => annotation_denotes typ (Decl.annotates_refl_of_noLetExpr noLet) same den⟩

/-- One pair of displayed observations simultaneously certifies the
binding checks, dependency openings and theorem reading. -/
theorem displayed_theorem_fidelity
    {spec : Address} {binding : Ix.Kernel.Admission.Binding} {c : Ix.Claim}
    {V : View} {t : RoleTable} {seeds : List Address}
    {seed target : Address} {cv : ConstantVal .anon} {proof : Expr .anon}
    (evidence : Ix.Cert.IxVMBridge.DisplayedEvidence spec binding.address c)
    (selfHashed : SelfHashed V)
    (hasBinding : V.env.roleBinding = some ⟨binding.address, binding.bytes⟩)
    (admitted : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t)
    (roots : ClaimSeeds c V seeds) (mem : seed ∈ seeds)
    (covered : SeedConstant V.env seed target) (read : Reads t V.env target (.thmInfo cv proof)) :
    let b := Ix.Claim.binding spec binding.address
    let da := packDigest (Address.blake3Pure c.ser)
    let db := packDigest (Address.blake3Pure b.ser)
    ∃ vb hb cb va ha ca,
      ObsFn IxVM_A.source.world verifyClaim [digestValue db] [] vb hb cb ∧
      ObsFn IxVM_A.source.world verifyClaim [digestValue da] [] va ha ca ∧
      ObservedFacts ca cb da db ∧
      (GenuineCollision V (c.ser :: b.ser :: committedFootprint) (ca ++ cb) ∨
        (BindingEvidence cb binding t ∧
          TheoremAt V t ca cb binding.address seeds seed target cv proof ∧
          TheoremFidelity V t ca cb binding.address seeds seed target cv proof)) := by
  intro b da db
  obtain ⟨wfB, wfA, scope, ctx, context, same, vb, hb, cb, va, ha, ca, runB, runA, facts⟩ := evidence
  refine ⟨vb, hb, cb, va, ha, ca, runB, runA, facts, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro noCol
  have result := facts.composed _ _ _ (Ix.Claim.de_ser _ wfB) rfl _ _ (Ix.Claim.de_ser _ wfA)
    rfl scope ctx context same V seeds roots
  obtain ⟨hashed, _, installed⟩ :=
    (observed_theorem (spec := spec) runA result wfA scope context same selfHashed hasBinding
      admitted roots mem covered read).resolve_left noCol
  exact ⟨binding_evidence wfB facts admitted hashed noCol, installed,
    strengthen read selfHashed hasBinding admitted hashed noCol facts.boundedA installed⟩

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.displayed_theorem_fidelity [propext, Classical.choice, Quot.sound]
