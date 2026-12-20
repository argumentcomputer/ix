import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Audit.FinalAudit
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Verify.Cached.NativeRef
import IxCK.Kernel.Verify.Cached.NativeABIRef
import IxCK.Kernel.Checker.NativeABI

/-! # Raw-Ixon-bytes ZFC capstone for the shard-immutable `FinalEnv` kernel

Additive raw-byte soundness bridge mirroring `Ix.Kernel.Admission.checkBytes_has_model`
(`IxCK/Kernel/Admission/Theorems.lean`) on top of `Ix.Kernel.Cached.checkDeclsTrieFinal_strongModel`,
`Ix.Kernel.checkDeclsTrieFinal_no_proof_of_False`, and
`Ix.Kernel.checkDeclsTrieFinal_no_proof_of_Empty` (`IxCK/Kernel/Audit/FinalAudit.lean`).

Leaves the existing `checkBytes` / `checkBytes_has_model` definitions, theorems, and frozen
root audits completely untouched. Also exposes a checker-parametric `checkBytesSilent` bridge
so any `SilentM` kernel fold (including pure-`Array` cached `Native`) inherits raw-byte
ZFC model existence, `ValueClauses`, consistency (`False` / `Empty`), authentication, binding
admission, and resource bounds from a single `StrongModel` lemma.
-/

namespace Ix.Kernel.Admission

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader

universe u

/-! ## Generic raw-Ixon-bytes admission for `SilentM` checkers -/

/-- Failure of raw-Ixon-bytes admission backed by an error-erased `SilentM` checker:
either an admission-stage failure (limits, duplicate keys, authentication, binding,
decoding, prelude, or Ixon reader) or a silent kernel rejection (`SilentM.error ()`). -/
inductive FinalBytesError where
  | admission (error : Error)
  | kernel

instance : ToString FinalBytesError where
  toString
    | .admission e => toString e
    | .kernel => "kernel rejected"

/-- Lift a `SilentM .anon` result into `Except FinalBytesError`. -/
def liftSilent {α : Type} : Ix.Kernel.SilentM .anon α → Except FinalBytesError α
  | .ok a => .ok a
  | .error _ => .error .kernel

/-- Raw-Ixon-bytes entry over an explicit prelude `pre` and any `SilentM` kernel fold `chk`:
runs the full certified byte, binding, decoding, and Ixon-reader pipeline (`prepareWith`),
then passes the resolved evidence and prepared declarations to `chk`. -/
def checkBytesSilentWith
    (chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon))
    (hash : ByteArray → Address) (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) := do
  let (ev, decls) ← (prepareWith hash binding pre limits records blobs hint).mapError
    FinalBytesError.admission
  liftSilent (chk ev decls.toList)

/-- `checkBytesSilentWith` over a prelude source `prelude` for the admitted role table. -/
def checkBytesSilentUsing
    (prelude : Ix.Kernel.RoleTable → Except String (Prelude .anon))
    (chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon))
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) := do
  let t ← (admitBinding hash binding).mapError (fun e => FinalBytesError.admission (.binding e))
  let pre ← (prelude t).mapError (fun e => FinalBytesError.admission (.prelude e))
  checkBytesSilentWith chk hash binding pre limits records blobs hint

/-- Raw-Ixon-bytes entry behind the committed prelude (`preludeFor`) for any `SilentM`
kernel fold `chk`. -/
def checkBytesSilent
    (chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon))
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) :=
  checkBytesSilentUsing preludeFor chk hash binding limits records blobs hint

/-! ## Decomposition and byte-stage fidelity lemmas -/

/-- Every accepting run of `prepareWith` satisfies batch limits, key uniqueness,
authentication, binding admission, canonical record decoding, hashed records,
distinct decoded keys, and exact record-by-record stream reading behind the prelude. -/
theorem prepareWith_reading
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {ev : Ix.Kernel.Evidences .anon} {decls : Array (Ix.Kernel.Declaration .anon)}
    (h : prepareWith hash binding pre limits records blobs hint = .ok (ev, decls)) :
    WithinBatch limits records blobs ∧ UniqueKeys records blobs ∧ Authentic hash records blobs ∧
      ∃ t constants st' rawDecls,
        BindingAdmitted hash binding t ∧
        RecordsRead limits records constants ∧
        Hashed hash constants ∧
        (constants.map Prod.fst).Nodup ∧
        StreamRead (streamContext hash t pre constants blobs hint) pre.state constants st' rawDecls ∧
        ev = evidenceOf (streamContext hash t pre constants blobs hint) st' t ∧
        decls = Ix.Kernel.Frontend.preparePrelude pre.ix rawDecls := by
  unfold prepareWith at h
  cases hf : preflight limits records blobs with
  | error e => simp [hf, Except.mapError, bind, Except.bind] at h
  | ok u =>
    cases hu : uniqueKeys records blobs with
    | error e => simp [hf, hu, Except.mapError, bind, Except.bind] at h
    | ok v =>
      cases ha : authenticate hash records blobs with
      | error e => simp [hf, hu, ha, Except.mapError, bind, Except.bind] at h
      | ok w =>
        cases hb : admitBinding hash binding with
        | error e => simp [hf, hu, ha, hb, Except.mapError, bind, Except.bind] at h
        | ok t =>
          cases hd : decodeWithin limits records with
          | error e => simp [hf, hu, ha, hb, hd, Except.mapError, bind, Except.bind] at h
          | ok constants =>
            cases hr : readStream hash t pre constants blobs hint with
            | error e => simp [hf, hu, ha, hb, hd, hr, Except.mapError, bind, Except.bind] at h
            | ok p =>
              obtain ⟨ev', rawDecls⟩ := p
              simp only [hf, hu, ha, hb, hd, hr, Except.mapError, bind, Except.bind,
                pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have authentic := (Ix.Kernel.Admission.authenticate_ok_iff _ _ _).mp ha
              have reading := (Ix.Kernel.Admission.decodeRecords_ok_iff _ _ _).mp
                (decodeWithin_decodeRecords hd)
              obtain ⟨st', hs, hev, -⟩ := readStream_spec hr
              exact ⟨(Ix.Kernel.Admission.preflight_ok_iff _ _ _).mp hf,
                (Ix.Kernel.Admission.uniqueKeys_ok_iff _ _).mp hu, authentic,
                t, constants, st', rawDecls,
                (admitBinding_ok_iff _ _ _).mp hb, reading, reading.hashed authentic.1,
                readStream_nodup hr, hs, hev, rfl⟩

/-- Every accept of `checkBytesSilentWith` is an accept of `chk` on the prepared
evidence and declaration list. -/
theorem checkBytesSilentWith_check
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilentWith chk hash binding pre limits records blobs hint = .ok env) :
    ∃ ev decls, prepareWith hash binding pre limits records blobs hint = .ok (ev, decls) ∧
      chk ev decls.toList = .ok env := by
  unfold checkBytesSilentWith at h
  cases hp : prepareWith hash binding pre limits records blobs hint with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at h
  | ok p =>
    obtain ⟨ev, decls⟩ := p
    simp only [hp, Except.mapError, bind, Except.bind] at h
    cases hc : chk ev decls.toList with
    | error _ => simp [hc, liftSilent] at h
    | ok env' =>
      simp only [hc, liftSilent, Except.ok.injEq] at h
      exact ⟨ev, decls, rfl, h ▸ hc⟩

/-- `checkBytesSilentUsing` reduces to `checkBytesSilentWith` at the admitted role table
and its prelude. -/
theorem checkBytesSilentUsing_with
    {prelude : Ix.Kernel.RoleTable → Except String (Prelude .anon)}
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilentUsing prelude chk hash binding limits records blobs hint = .ok env) :
    ∃ t pre, admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      checkBytesSilentWith chk hash binding pre limits records blobs hint = .ok env := by
  unfold checkBytesSilentUsing at h
  cases ht : admitBinding hash binding with
  | error e => simp [ht, Except.mapError, bind, Except.bind] at h
  | ok t =>
    cases hq : prelude t with
    | error e => simp [ht, hq, Except.mapError, bind, Except.bind] at h
    | ok pre =>
      simp only [ht, hq, Except.mapError, bind, Except.bind] at h
      exact ⟨t, pre, rfl, hq, h⟩

/-- `checkBytesSilent` reduces to `checkBytesSilentWith` at the committed prelude (`preludeFor`). -/
theorem checkBytesSilent_with
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilent chk hash binding limits records blobs hint = .ok env) :
    ∃ t pre, admitBinding hash binding = .ok t ∧ preludeFor t = .ok pre ∧
      checkBytesSilentWith chk hash binding pre limits records blobs hint = .ok env :=
  checkBytesSilentUsing_with h

/-- Generic `StrongModel` lift for any `SilentM` checker `chk` with a `StrongModel` soundness theorem. -/
theorem checkBytesSilent_strongModel_of (V : Type u) [Ix.Kernel.SetTheory V]
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    (hsound : ∀ {ev ds env}, chk ev ds = .ok env → Nonempty (Ix.Kernel.Cached.StrongModel V env))
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilent chk hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Cached.StrongModel V env) := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesSilent_with h
  obtain ⟨_, _, _, hc⟩ := checkBytesSilentWith_check hw
  exact hsound hc

/-- Generic `Ix.Kernel.Model` existence lift for any `StrongModel`-sound `SilentM` checker. -/
theorem checkBytesSilent_has_model_of (V : Type u) [Ix.Kernel.SetTheory V]
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    (hsound : ∀ {ev ds env}, chk ev ds = .ok env → Nonempty (Ix.Kernel.Cached.StrongModel V env))
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilent chk hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨m⟩ := checkBytesSilent_strongModel_of V hsound h
  exact ⟨m.model⟩

/-- Generic consistency (`False`) lift for any `StrongModel`-sound `SilentM` checker. -/
theorem checkBytesSilent_no_proof_of_False_of (V : Type u) [Ix.Kernel.SetTheory V]
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    (hsound : ∀ {ev ds env}, chk ev ds = .ok env → Nonempty (Ix.Kernel.Cached.StrongModel V env))
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilent chk hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False := by
  obtain ⟨m⟩ := checkBytesSilent_strongModel_of V hsound h
  exact fun ci hci hty => Ix.Kernel.Model.no_constant_of_False m.internal ci hci hty

/-- Generic consistency (`Empty`) lift for any `StrongModel`-sound `SilentM` checker. -/
theorem checkBytesSilent_no_proof_of_Empty_of (V : Type u) [Ix.Kernel.SetTheory V]
    {chk : Ix.Kernel.Evidences .anon → List (Ix.Kernel.Declaration .anon) →
      Ix.Kernel.SilentM .anon (Ix.Kernel.Env .anon)}
    (hsound : ∀ {ev ds env}, chk ev ds = .ok env → Nonempty (Ix.Kernel.Cached.StrongModel V env))
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesSilent chk hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .empty) [] → False := by
  obtain ⟨m⟩ := checkBytesSilent_strongModel_of V hsound h
  exact fun ci hci hty => Ix.Kernel.Model.no_constant_of_Empty m.internal ci hci hty

/-! ## Raw-Ixon-bytes `FinalEnv` entry (`checkBytesFinal*`) -/

/-- Raw-Ixon-bytes entry backed by the shard-immutable `FinalEnv` kernel
(`Ix.Kernel.checkDeclsTrieFinal`), over an explicit prelude `pre`. -/
def checkBytesFinalWith (fuel : Nat) (preAnnotated : Bool)
    (hash : ByteArray → Address) (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (planned : List (Ix.Kernel.ConstantInfo .anon))
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) :=
  checkBytesSilentWith
    (fun ev ds => Ix.Kernel.checkDeclsTrieFinal fuel preAnnotated ev planned ds)
    hash binding pre limits records blobs hint

/-- `checkBytesFinal` over a prelude source `prelude` for the admitted role table. -/
def checkBytesFinalUsing
    (prelude : Ix.Kernel.RoleTable → Except String (Prelude .anon))
    (fuel : Nat) (preAnnotated : Bool)
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (planned : List (Ix.Kernel.ConstantInfo .anon))
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) :=
  checkBytesSilentUsing prelude
    (fun ev ds => Ix.Kernel.checkDeclsTrieFinal fuel preAnnotated ev planned ds)
    hash binding limits records blobs hint

/-- **The raw-Ixon-bytes `FinalEnv` entry**: checks raw canonical Ixon record bytes
behind the committed prelude (`preludeFor`) using `Ix.Kernel.checkDeclsTrieFinal`, after
batch limits, key uniqueness, authentication under `hash`, role-table admission,
bounded canonical decoding, and Ixon stream reading. -/
def checkBytesFinal (fuel : Nat) (preAnnotated : Bool)
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (planned : List (Ix.Kernel.ConstantInfo .anon))
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) :=
  checkBytesFinalUsing preludeFor fuel preAnnotated hash binding limits records blobs planned hint

/-! ## Soundness, consistency, and fidelity theorems for `checkBytesFinalWith` -/

/-- Every accept of `checkBytesFinalWith` is an accept of `checkDeclsTrieFinal` on the
prepared evidence and declaration list. -/
theorem checkBytesFinalWith_checkDeclsTrieFinal
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∃ ev decls, prepareWith hash binding pre limits records blobs hint = .ok (ev, decls) ∧
      Ix.Kernel.checkDeclsTrieFinal fuel preAnnotated ev planned decls.toList = .ok env :=
  checkBytesSilentWith_check h

/-- **Strong model existence** for `checkBytesFinalWith` (any hash, role table, and prelude). -/
theorem checkBytesFinalWith_strongModel (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    Nonempty (Ix.Kernel.Cached.StrongModel V env) := by
  obtain ⟨_, _, _, hc⟩ := checkBytesFinalWith_checkDeclsTrieFinal h
  exact Ix.Kernel.Cached.checkDeclsTrieFinal_strongModel V hc

/-- **Model existence** for `checkBytesFinalWith` (any hash, role table, and prelude). -/
theorem checkBytesFinalWith_has_model (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨m⟩ := checkBytesFinalWith_strongModel V h
  exact ⟨m.model⟩

/-- **Model existence with `ValueClauses`** for `checkBytesFinalWith`. -/
theorem checkBytesFinalWith_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, Ix.Kernel.Cached.ValueClauses M := by
  obtain ⟨m⟩ := checkBytesFinalWith_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- **Model existence with definition values** for `checkBytesFinalWith`, mirroring
`checkBytesWith_has_model_values`. -/
theorem checkBytesFinalWith_has_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ∀ cv value hint',
      Ix.Kernel.ConstantInfo.defnInfo cv value hint' ∈ env.consts →
      ∀ φ ρ, Ix.Kernel.Denotes M.cval env φ ρ value (M.cval cv.name φ) := by
  obtain ⟨M, hvc⟩ := checkBytesFinalWith_model_values V h
  exact ⟨M, hvc.1⟩

/-- **No proof of `False`** for `checkBytesFinalWith`, at `False`'s role key. -/
theorem checkBytesFinalWith_no_proof_of_False (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False := by
  obtain ⟨_, _, _, hc⟩ := checkBytesFinalWith_checkDeclsTrieFinal h
  exact Ix.Kernel.checkDeclsTrieFinal_no_proof_of_False V hc

/-- **No proof of `Empty`** for `checkBytesFinalWith`, at `Empty`'s role key. -/
theorem checkBytesFinalWith_no_proof_of_Empty (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .empty) [] → False := by
  obtain ⟨_, _, _, hc⟩ := checkBytesFinalWith_checkDeclsTrieFinal h
  exact Ix.Kernel.checkDeclsTrieFinal_no_proof_of_Empty V hc

/-- **Byte and stream fidelity** for `checkBytesFinalWith`. -/
theorem checkBytesFinalWith_reading
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    WithinBatch limits records blobs ∧ UniqueKeys records blobs ∧ Authentic hash records blobs ∧
      ∃ t constants st' rawDecls,
        BindingAdmitted hash binding t ∧
        RecordsRead limits records constants ∧
        Hashed hash constants ∧
        (constants.map Prod.fst).Nodup ∧
        StreamRead (streamContext hash t pre constants blobs hint) pre.state constants st' rawDecls ∧
        Ix.Kernel.checkDeclsTrieFinal fuel preAnnotated
          (evidenceOf (streamContext hash t pre constants blobs hint) st' t) planned
          (Ix.Kernel.Frontend.preparePrelude pre.ix rawDecls).toList = .ok env := by
  obtain ⟨ev, decls, hp, hc⟩ := checkBytesFinalWith_checkDeclsTrieFinal h
  obtain ⟨hwithin, huniq, hauth, t, constants, st', rawDecls, hb, hread, hhash, hnodup, hstream, hev, hdecls⟩ :=
    prepareWith_reading hp
  subst hev
  subst hdecls
  exact ⟨hwithin, huniq, hauth, t, constants, st', rawDecls, hb, hread, hhash, hnodup, hstream, hc⟩

/-- **Authentication** for `checkBytesFinalWith`. -/
theorem checkBytesFinalWith_authentic
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    Authentic hash records blobs ∧ hash binding.bytes = binding.address := by
  obtain ⟨_, _, ha, _, _, _, _, hb, _⟩ := checkBytesFinalWith_reading h
  exact ⟨ha, hb.authentic⟩

/-- **Role-table admission** for `checkBytesFinalWith`. -/
theorem checkBytesFinalWith_binding
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∃ t, BindingAdmitted hash binding t := by
  obtain ⟨_, _, _, t, _, _, _, hb, _⟩ := checkBytesFinalWith_reading h
  exact ⟨t, hb⟩

/-- **Resource bounds** for `checkBytesFinalWith`. -/
theorem checkBytesFinalWith_resources
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env) :
    ∃ constants, RecordsRead limits records constants ∧
      resourceUnits constants ≤ 2 * limits.maxTotalBytes + limits.maxRecords * limits.maxRecordUnivNodes := by
  obtain ⟨within, _, _, _, constants, _, _, _, reading, _⟩ := checkBytesFinalWith_reading h
  have resources := reading.resourceUnits_le
  obtain ⟨recordCount, _, totalBytes⟩ := within
  have countProduct := Nat.mul_le_mul_right limits.maxRecordUnivNodes recordCount
  exact ⟨constants, reading, by omega⟩

/-! ## Public raw-Ixon-bytes capstones for `checkBytesFinal` -/

/-- `checkBytesFinal` reduces to `checkBytesFinalWith` at the committed prelude (`preludeFor`). -/
theorem checkBytesFinal_with
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ t pre, admitBinding hash binding = .ok t ∧ preludeFor t = .ok pre ∧
      checkBytesFinalWith fuel preAnnotated hash binding pre limits records blobs planned hint = .ok env :=
  checkBytesSilent_with h

/-- **Strong model existence for `checkBytesFinal`**: every environment accepted from raw
Ixon bytes by `checkBytesFinal`, at any hash and any role table, has a `StrongModel` in
every set theory. -/
theorem checkBytesFinal_strongModel (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    Nonempty (Ix.Kernel.Cached.StrongModel V env) := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_strongModel V hw

/-- **Model existence for the raw-Ixon-bytes `FinalEnv` entry**: mirrors
`Ix.Kernel.Admission.checkBytes_has_model` (`IxCK/Kernel/Admission/Theorems.lean`). Every
environment `checkBytesFinal` accepts, at any hash and any role table, has a model in every
set theory. -/
theorem checkBytesFinal_has_model (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_has_model V hw

/-- **Model existence with `ValueClauses` for `checkBytesFinal`**. -/
theorem checkBytesFinal_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, Ix.Kernel.Cached.ValueClauses M := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_model_values V hw

/-- **Model existence with definition values for `checkBytesFinal`**, mirroring
`checkBytes_has_model_values`. -/
theorem checkBytesFinal_has_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ∀ cv value hint',
      Ix.Kernel.ConstantInfo.defnInfo cv value hint' ∈ env.consts →
      ∀ φ ρ, Ix.Kernel.Denotes M.cval env φ ρ value (M.cval cv.name φ) := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_has_model_values V hw

/-- **No proof of `False` for `checkBytesFinal`**: for every hash and every role table,
no constant of an accepted environment has `False`'s role key as its type. -/
theorem checkBytesFinal_no_proof_of_False (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_no_proof_of_False V hw

/-- **No proof of `Empty` for `checkBytesFinal`**: for every hash and every role table,
no constant of an accepted environment has `Empty`'s role key as its type. -/
theorem checkBytesFinal_no_proof_of_Empty (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .empty) [] → False := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_no_proof_of_Empty V hw

/-- **Fidelity for `checkBytesFinal`**. -/
theorem checkBytesFinal_reading
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ t pre, admitBinding hash binding = .ok t ∧ preludeFor t = .ok pre ∧
      WithinBatch limits records blobs ∧ UniqueKeys records blobs ∧ Authentic hash records blobs ∧
        ∃ constants st' rawDecls,
          BindingAdmitted hash binding t ∧
          RecordsRead limits records constants ∧
          Hashed hash constants ∧
          (constants.map Prod.fst).Nodup ∧
          StreamRead (streamContext hash t pre constants blobs hint) pre.state constants st' rawDecls ∧
          Ix.Kernel.checkDeclsTrieFinal fuel preAnnotated
            (evidenceOf (streamContext hash t pre constants blobs hint) st' t) planned
            (Ix.Kernel.Frontend.preparePrelude pre.ix rawDecls).toList = .ok env := by
  obtain ⟨t, pre, ht, hq, hw⟩ := checkBytesFinal_with h
  obtain ⟨hwithin, huniq, hauth, t', constants, st', rawDecls, hb, hread, hhash, hnodup, hstream, hc⟩ :=
    checkBytesFinalWith_reading hw
  have ht' : t' = t := by
    rw [(admitBinding_ok_iff _ _ _).mpr hb] at ht
    exact Except.ok.inj ht
  subst ht'
  exact ⟨t', pre, (admitBinding_ok_iff _ _ _).mpr hb, hq, hwithin, huniq, hauth,
    constants, st', rawDecls, hb, hread, hhash, hnodup, hstream, hc⟩

/-- **Authentication for `checkBytesFinal`**. -/
theorem checkBytesFinal_authentic
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    Authentic hash records blobs ∧ hash binding.bytes = binding.address := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_authentic hw

/-- **Role-table admission for `checkBytesFinal`**. -/
theorem checkBytesFinal_binding
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ t, BindingAdmitted hash binding t := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_binding hw

/-- **Resource bounds for `checkBytesFinal`**. -/
theorem checkBytesFinal_resources
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ constants, RecordsRead limits records constants ∧
      resourceUnits constants ≤ 2 * limits.maxTotalBytes + limits.maxRecords * limits.maxRecordUnivNodes := by
  obtain ⟨_, _, _, _, hw⟩ := checkBytesFinal_with h
  exact checkBytesFinalWith_resources hw

/-! ## Exact axiom audits (`[propext, Classical.choice, Quot.sound]` ONLY) -/

#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_has_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_binding [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_resources [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_strongModel_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_has_model_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_no_proof_of_False_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_no_proof_of_Empty_of [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Admission

/-! ## Pure-`Array` cached `Native` `StrongModel` & raw-Ixon-bytes ZFC capstones -/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- Every accepting run of Mode-1 `checkDeclsNative` has a `StrongModel`. -/
theorem checkDeclsNative_strongModel (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsNative fuel pre ev planned ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsNative_sound V h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for Mode-1 `checkDeclsNative`. -/
theorem checkDeclsNative_model_values (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsNative fuel pre ev planned ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsNative_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- Compositional `StrongModel` preservation for Mode-1 `checkDeclsNativeFrom`. -/
theorem checkDeclsNativeFrom_strongModel {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsNativeFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    Nonempty (StrongModel V env') := by
  obtain ⟨⟨u, _⟩, _⟩ := checkDeclsNativeFrom_envModelTU h0 h
  exact ⟨⟨u.mp⟩⟩

/-- Compositional `ValueClauses` preservation for Mode-1 `checkDeclsNativeFrom`. -/
theorem checkDeclsNativeFrom_model_values {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsNativeFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    ∃ M : Ix.Kernel.Model V env', ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsNativeFrom_strongModel h0 h
  exact ⟨m.model, m.valueClauses⟩

/-- Every accepting run of Mode-2 sequential `checkDeclsNativeSeq` has a `StrongModel`. -/
theorem checkDeclsNativeSeq_strongModel (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsNativeSeq fuel pre ev ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsNativeSeq_sound V h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for Mode-2 sequential `checkDeclsNativeSeq`. -/
theorem checkDeclsNativeSeq_model_values (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsNativeSeq fuel pre ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsNativeSeq_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

#guard_module_axioms
  IxCK.Kernel.Checker.NativeTypes
  IxCK.Kernel.Checker.Native
  IxCK.Kernel.Checker.NativeABI
  IxCK.Kernel.Verify.NativeTypes
  IxCK.Kernel.Verify.NativeCore
  IxCK.Kernel.Verify.Native
  IxCK.Kernel.Verify.Cached.NativeRef
  IxCK.Kernel.Verify.Cached.NativeABIRef

namespace Ix.Kernel

/-- **End-to-end `StrongModel` for `NativeABI` (Root 3 `nativeCheckBatch`).**
Covers `mode = 0`, `mode = 1`, and `mode = 2` for any list of `CFK1` chunks. -/
theorem nativeABI_strongModel (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  obtain ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABI_envModelT V hcap hload hchk hpass
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, ⟨⟨mp⟩⟩⟩

/-- **End-to-end `ValueClauses` for `NativeABI` (Root 3 `nativeCheckBatch`).** -/
theorem nativeABI_model_values (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      ∃ M : Ix.Kernel.Model V envMod, Ix.Kernel.Cached.ValueClauses M := by
  obtain ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, ⟨sm⟩⟩ :=
    nativeABI_strongModel V hcap hload hchk hpass
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, sm.model, sm.valueClauses⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Positive Lean-side non-vacuity witness for `nativeABI_strongModel`: the genuine
`mode = 2` polymorphic identity chunk (`cfSelfTestChunk 1`, 176 bytes) satisfies
`hload ∧ hchk ∧ hpass` by kernel reduction (zero `native_decide`). -/
theorem nativeABI_strongModel_selftest_witness (V : Type w) [SetTheory V] :
    let env := nativeLoadChunks (nativeEnvEmpty 16) [(cfSelfTestChunk 1, 176)]
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  exact nativeABI_strongModel V (capHint := 16) (fuel := 100000)
    (chunks := [(cfSelfTestChunk 1, 176)])
    (by decide) rfl (by decide) (by decide)

/-- **End-to-end `StrongModel` for persistent-cache `NativeABI` (Root 6 `nativeCheckBatchCached`).** -/
theorem nativeABICached_strongModel (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  obtain ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABICached_envModelT V hcap hload hchk hpass
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, ⟨⟨mp⟩⟩⟩

/-- **End-to-end `ValueClauses` for persistent-cache `NativeABI` (Root 6).** -/
theorem nativeABICached_model_values (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      ∃ M : Ix.Kernel.Model V envMod, Ix.Kernel.Cached.ValueClauses M := by
  obtain ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, ⟨sm⟩⟩ :=
    nativeABICached_strongModel V hcap hload hchk hpass
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, heq, sm.model, sm.valueClauses⟩

end Ix.Kernel

#guard_kernel_axioms Ix.Kernel.nativeABI_of_tasksAccepted [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_strongModel_selftest_witness [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABICached_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABICached_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABICached_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABICached_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkHDeclPairCachedExpected_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeEnvAddBatch_trace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeEnvAddBatch_oversized_byteLen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeCheckBatch_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeCheckBatchCached_sound [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms Ix.Kernel.checkDeclsNative_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNative_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeSeq_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeSeq_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNative_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNative_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeSeq_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeSeq_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclNative_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeBatch_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclNativeSeq_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeSeqLoop_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkHDeclPairCached_sound [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached

namespace Ix.Kernel.Admission

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader

universe u

/-- Raw-Ixon-bytes entry backed by Mode-1 pure-`Array` cached `Native`
(`Ix.Kernel.checkDeclsNative`), behind the committed prelude (`preludeFor`). -/
def checkBytesNative (fuel : Nat) (preAnnotated : Bool)
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (planned : List (Ix.Kernel.ConstantInfo .anon))
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) :=
  checkBytesSilent (fun ev ds => Ix.Kernel.checkDeclsNative fuel preAnnotated ev planned ds)
    hash binding limits records blobs hint

/-- Raw-Ixon-bytes entry backed by Mode-2 sequential pure-`Array` cached `NativeSeq`
(`Ix.Kernel.checkDeclsNativeSeq` — no upfront `planned` list required!), behind `preludeFor`. -/
def checkBytesNativeSeq (fuel : Nat) (preAnnotated : Bool)
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except FinalBytesError (Ix.Kernel.Env .anon) :=
  checkBytesSilent (fun ev ds => Ix.Kernel.checkDeclsNativeSeq fuel preAnnotated ev ds)
    hash binding limits records blobs hint

/-- **End-to-end raw-Ixon-bytes `StrongModel` for Mode-1 `checkBytesNative`**. -/
theorem checkBytesNative_strongModel (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    Nonempty (Ix.Kernel.Cached.StrongModel V env) :=
  checkBytesSilent_strongModel_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNative_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes ZFC model existence for Mode-1 `checkBytesNative`**. -/
theorem checkBytesNative_has_model (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  checkBytesSilent_has_model_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNative_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes `ValueClauses` for Mode-1 `checkBytesNative`**. -/
theorem checkBytesNative_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, Ix.Kernel.Cached.ValueClauses M := by
  obtain ⟨m⟩ := checkBytesNative_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- **End-to-end raw-Ixon-bytes consistency (`False`) for Mode-1 `checkBytesNative`**. -/
theorem checkBytesNative_no_proof_of_False (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False :=
  checkBytesSilent_no_proof_of_False_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNative_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes consistency (`Empty`) for Mode-1 `checkBytesNative`**. -/
theorem checkBytesNative_no_proof_of_Empty (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {planned : List (Ix.Kernel.ConstantInfo .anon)}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .empty) [] → False :=
  checkBytesSilent_no_proof_of_Empty_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNative_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes `StrongModel` for Mode-2 sequential `checkBytesNativeSeq`**. -/
theorem checkBytesNativeSeq_strongModel (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Cached.StrongModel V env) :=
  checkBytesSilent_strongModel_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNativeSeq_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes ZFC model existence for Mode-2 sequential `checkBytesNativeSeq`**. -/
theorem checkBytesNativeSeq_has_model (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  checkBytesSilent_has_model_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNativeSeq_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes `ValueClauses` for Mode-2 sequential `checkBytesNativeSeq`**. -/
theorem checkBytesNativeSeq_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, Ix.Kernel.Cached.ValueClauses M := by
  obtain ⟨m⟩ := checkBytesNativeSeq_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- **End-to-end raw-Ixon-bytes consistency (`False`) for Mode-2 sequential `checkBytesNativeSeq`**. -/
theorem checkBytesNativeSeq_no_proof_of_False (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False :=
  checkBytesSilent_no_proof_of_False_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNativeSeq_strongModel V hc) h

/-- **End-to-end raw-Ixon-bytes consistency (`Empty`) for Mode-2 sequential `checkBytesNativeSeq`**. -/
theorem checkBytesNativeSeq_no_proof_of_Empty (V : Type u) [Ix.Kernel.SetTheory V]
    {fuel : Nat} {preAnnotated : Bool}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .empty) [] → False :=
  checkBytesSilent_no_proof_of_Empty_of V
    (fun hc => Ix.Kernel.Cached.checkDeclsNativeSeq_strongModel V hc) h

#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_no_proof_of_Empty [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Admission
