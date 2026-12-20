module

public import IxCK.Kernel.Admission.Tier
public import IxCK.Kernel.Admission.Except
public import IxCK.Kernel.Cached.UniformFold
public import IxCK.Kernel.Ixon.PreludeStored

@[expose] public section

namespace Ix.Kernel.Admission

open Ix.Kernel.Reader
open Ix.Kernel.Frontend (WithStored)
open Ix.Kernel.Cached (AxiomPolicy FoldConfig checkDeclsStored)

abbrev StoredBatch := Evidences .anon × Array (WithStored .anon)

/-- An empty mutual block vacuously satisfies the reader's test for a
recursor-only record, but contributes neither a declaration nor a recursor. -/
def emptyMutual (c : Ixon.Constant) : Bool :=
  match c.info with
  | .muts ms => ms.isEmpty
  | _ => false

/-- The prelude's records come from its own context. A stream copy is read against
the stream context and cannot inherit an absent field from the prelude. -/
def readUniform (hash : ByteArray → Address) (t : RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) : Except Error StoredBatch := do
  if let some i := constants.findIdx? (fun (_, c) => emptyMutual c) then
    throw (.read i (.malformed "empty mutual block"))
  let (ev, ds, stored) ← readStreamBareWithStored hash t pre constants blobs hint
  let (_, pinned) ← (readPreludeWithStored (md := .anon) t pre.records pre.evidence pre.blobs).mapError .prelude
  match Frontend.preparePreludeWithStored pre.ix pinned ds stored with
  | .error key =>
    let pos := ds.findIdx fun d => Frontend.preludeKey d == some key
    throw (.kernel (.invalid s!"duplicate stored inductive records for {key}") pos)
  | .ok pairs => pure (ev, pairs)

/-- Authenticate the original bytes and decode canonically before selecting any records. -/
def prepareUniformWith (hash : ByteArray → Address) (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) : Except Error StoredBatch := do
  (preflight limits records blobs).mapError Error.ofBytes
  (uniqueKeys records blobs).mapError Error.ofBytes
  (authenticate hash records blobs).mapError Error.ofBytes
  let t ← (admitBinding hash binding).mapError .binding
  let constants ← (decodeWithin limits records).mapError Error.ofBytes
  readUniform hash t pre constants blobs hint

def checkUniformWith (hash : ByteArray → Address) (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) : Except Error (Env .anon) := do
  let (ev, ds) ← prepareUniformWith hash binding pre limits records blobs hint
  (checkDeclsStored .verified .strict ev ds limits.fold).mapError fun (e, i) => .kernel e i

def finishUniformUnder (policy : AxiomPolicy) (t : RoleTable) (batch : StoredBatch)
    (cfg : FoldConfig) : Except Error (Env .anon × List (ConstantVal .anon)) := do
  admitAxiomPolicy policy t
  let env ← (checkDeclsStored .verified policy batch.1 batch.2 cfg).mapError fun (e,i) => .kernel e i
  pure (env, preparedUserAxioms (batch.2.map Prod.fst))

theorem finishUniformUnder_strict_of_nil {policy : AxiomPolicy} {t : RoleTable}
    {batch : StoredBatch} {cfg : FoldConfig} {env : Env .anon}
    (h : finishUniformUnder policy t batch cfg = .ok (env, [])) :
    checkDeclsStored .verified .strict batch.1 batch.2 cfg = .ok env := by
  unfold finishUniformUnder at h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases hc : checkDeclsStored .verified policy batch.1 batch.2 cfg with
  | error => simp [hc, Except.mapError, bind, Except.bind] at h
  | ok e =>
    simp only [hc, Except.mapError, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    rw [← Cached.checkDeclsStored_strict_of_nil .verified policy batch.1 batch.2 cfg h.2]
    exact hc.trans (congrArg Except.ok h.1)

def checkUniformUnder (policy : AxiomPolicy) (hash : ByteArray → Address) (binding : Binding)
    (pre : Prelude .anon) (limits : Limits) (records : Records) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) :
    Except Error (Env .anon × List (ConstantVal .anon)) := do
  let batch ← prepareUniformWith hash binding pre limits records blobs hint
  let t ← (admitBinding hash binding).mapError .binding
  finishUniformUnder policy t batch limits.fold

theorem checkUniformUnder_strict_of_nil {policy : AxiomPolicy} {hash : ByteArray → Address}
    {binding : Binding} {pre : Prelude .anon} {limits : Limits}
    {records : Records} {blobs : Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {env : Env .anon}
    (h : checkUniformUnder policy hash binding pre limits records blobs hint = .ok (env, [])) :
    checkUniformWith hash binding pre limits records blobs hint = .ok env := by
  unfold checkUniformUnder at h
  obtain ⟨⟨ev, ds⟩, hp, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hc := finishUniformUnder_strict_of_nil h
  simp only at hc
  simp only [checkUniformWith, hp, bind, Except.bind, hc, Except.mapError]

end Ix.Kernel.Admission
