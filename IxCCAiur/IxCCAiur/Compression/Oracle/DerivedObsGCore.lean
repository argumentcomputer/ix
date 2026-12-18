import Ix.Cert.MultiStarkSource.Obs.Names
import Ix.Cert.MultiStarkSource.Obs.ExtDerive
import Aiur.Generic.Derive.ObsG
import Aiur.Generic.Refinement.ObsG
import Aiur.Generic.Derive.Elab

set_option autoImplicit false

/-! # Derived oracle-parameterized path lemmas for core verifier functions

Derives `«f».PathG` and `«f».obsG` (together with the hash-suffixed `«f».SegG_*` and
`«f».segG_*` for the two functions with a segmented `let`-bound match:
`Transcript::pinned_fiat_shamir` (`SegG_tebqvwlu`/`segG_tebqvwlu`) and
`StarkVerifier::verify_batch` (`SegG_pgmiovbd`/`segG_pgmiovbd`)) in `MultiStarkSource.Aggregate.Obs` for the 21 small and medium
monomorphic core verifier functions of `MultiStarkSource.Aggregate.source` that transitively reach
the three oracle primitives (`Transcript::ch_sample8`, `Pcs::leaf_hash_at`, `Mmcs::mmcs_compress`),
reusing the existing world `W` and `Names.*` declarations from
`Ix.Cert.MultiStarkSource.Obs.Names`.

The three oracle primitives themselves are excluded, as are `Pcs::pcs_fri_verify` and
`StarkVerifier::verify_shard`, which are derived separately. No declarations are added to
`MultiStarkSource.Aggregate.Obs.Names`.

Functions derived:
* **Transcript (6):** `Transcript::ch_sample_field`, `Transcript::ch_sample_ext`,
  `Transcript::ch_sample_bits`, `Transcript::batch_fiat_shamir`,
  `Transcript::shard_fiat_shamir`, `Transcript::pinned_fiat_shamir`.
* **MMCS (4):** `Mmcs::frontier_level`, `Mmcs::frontier_fold`, `Mmcs::frontier_leaves`,
  `Mmcs::mmcs_verify_multi`.
* **PCS (7):** `Pcs::compress_ordered`, `Pcs::inject_maybe`, `Pcs::sample_ext_n`,
  `Pcs::pcs_check_witness`, `Pcs::pcs_betas`, `Pcs::sample_query_indices`,
  `Pcs::verify_commit_multi`.
* **StarkVerifier (4):** `StarkVerifier::verify_shards`, `StarkVerifier::batch_challenges`,
  `StarkVerifier::verify_batch_at`, `StarkVerifier::verify_batch`.
-/

namespace MultiStarkSource.Aggregate.Obs.CoreGDerive

open Lean Elab Command
open Aiur.Generic.Derive
open MultiStarkSource.Derive

private def transcriptFns : List String :=
  [ "Transcript::ch_sample_field",
    "Transcript::ch_sample_ext",
    "Transcript::ch_sample_bits",
    "Transcript::batch_fiat_shamir",
    "Transcript::shard_fiat_shamir",
    "Transcript::pinned_fiat_shamir" ]

private def mmcsFns : List String :=
  [ "Mmcs::frontier_level",
    "Mmcs::frontier_fold",
    "Mmcs::frontier_leaves",
    "Mmcs::mmcs_verify_multi" ]

private def pcsFns : List String :=
  [ "Pcs::compress_ordered",
    "Pcs::inject_maybe",
    "Pcs::sample_ext_n",
    "Pcs::pcs_check_witness",
    "Pcs::pcs_betas",
    "Pcs::sample_query_indices",
    "Pcs::verify_commit_multi" ]

private def starkVerifierFns : List String :=
  [ "StarkVerifier::verify_shards",
    "StarkVerifier::batch_challenges",
    "StarkVerifier::verify_batch_at",
    "StarkVerifier::verify_batch" ]

/-- Run `Aiur.Generic.Derive.ObsG` on `names` under `extTarget names`, verifying that every named
function is derived with no skips or failures, and elaborate the emitted declarations. -/
private def deriveGroup (label : String) (names : List String) : CommandElabM Unit := do
  let _ : Target MultiStark.F := extTarget names
  let table ← match ObsG.nameTable MultiStark.F with
    | .ok table => pure table
    | .error e => throwError "ObsG path lemmas ({label}): {e}"
  let run := ObsG.run table MultiStarkSource.Aggregate.source (names.contains ·)
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
    throwError
      "ObsG path lemmas ({label}): incomplete derivation: {run.report} / {run.failures.toList}"
  elabText s!"ObsG path lemmas ({label})" (ObsG.text MultiStark.F run)

/-- Verify that every derived declaration is present, safe, and uses only standard axioms, and that
no declaration was added under `MultiStarkSource.Aggregate.Obs.Names`. -/
private def checkDerived : CommandElabM Unit := do
  let env ← getEnv
  let obsNs : Name := `MultiStarkSource.Aggregate.Obs
  let namesNs : Name := `MultiStarkSource.Aggregate.Obs.Names
  let helperNs : Name := `MultiStarkSource.Aggregate.Obs.CoreGDerive
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let allFns := transcriptFns ++ mmcsFns ++ pcsFns ++ starkVerifierFns
  let segDecls : List Name :=
    [ (obsNs.str "Transcript::pinned_fiat_shamir").str "SegG_tebqvwlu",
      (obsNs.str "Transcript::pinned_fiat_shamir").str "segG_tebqvwlu",
      (obsNs.str "StarkVerifier::verify_batch").str "SegG_pgmiovbd",
      (obsNs.str "StarkVerifier::verify_batch").str "segG_pgmiovbd" ]
  let mut required : List Name := segDecls
  for f in allFns do
    required := required ++ [(obsNs.str f).str "PathG", (obsNs.str f).str "obsG"]
  for d in required do
    let some ci := env.find? d
      | throwError "missing derived declaration `{d}`"
    if ci.isUnsafe then
      throwError "derived declaration `{d}` is unsafe"
    let axs ← Lean.collectAxioms d
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom `{a}` in `{d}` (axioms: {axs.toList})"
  let added := env.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if obsNs.isPrefixOf n && !helperNs.isPrefixOf n then acc.push (n, ci) else acc
  for (n, ci) in added do
    if namesNs.isPrefixOf n then
      throwError "unexpected declaration added under `{namesNs}`: `{n}`"
    unless allFns.any fun f => (obsNs.str f).isPrefixOf n do
      throwError "unexpected declaration added under `{obsNs}`: `{n}`"
    if ci.isUnsafe then
      throwError "derived declaration `{n}` is unsafe"

end MultiStarkSource.Aggregate.Obs.CoreGDerive

section

set_option maxHeartbeats 8000000

run_cmd do
  MultiStarkSource.Aggregate.Obs.CoreGDerive.deriveGroup "Transcript"
    MultiStarkSource.Aggregate.Obs.CoreGDerive.transcriptFns

run_cmd do
  MultiStarkSource.Aggregate.Obs.CoreGDerive.deriveGroup "MMCS"
    MultiStarkSource.Aggregate.Obs.CoreGDerive.mmcsFns

run_cmd do
  MultiStarkSource.Aggregate.Obs.CoreGDerive.deriveGroup "PCS"
    MultiStarkSource.Aggregate.Obs.CoreGDerive.pcsFns

run_cmd do
  MultiStarkSource.Aggregate.Obs.CoreGDerive.deriveGroup "StarkVerifier"
    MultiStarkSource.Aggregate.Obs.CoreGDerive.starkVerifierFns

run_cmd MultiStarkSource.Aggregate.Obs.CoreGDerive.checkDerived

end

/-! ## Axiom checks -/

section AxiomChecks

/--
info: 'MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obsG

/--
info: 'MultiStarkSource.Aggregate.Obs.«Mmcs::mmcs_verify_multi».obsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«Mmcs::mmcs_verify_multi».obsG

/--
info: 'MultiStarkSource.Aggregate.Obs.«Pcs::verify_commit_multi».obsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«Pcs::verify_commit_multi».obsG

/--
info: 'MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».obsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».obsG

end AxiomChecks
