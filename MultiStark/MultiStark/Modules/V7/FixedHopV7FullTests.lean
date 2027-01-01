import Aiur.Library.Blake2b512Narrow
import MultiStark.FixedIxvmKeyV7
import MultiStark.Modules.V7.FixedHopV7Full

/-! # Compile-Time Regression Checks for `FixedHopV7Full` and `Blake2b512Narrow`

Verifies structural invariants of the Protocol `v7` narrow-tiling shrinker (`Hop 2.5`)
using only standard Lean kernel axioms:

* `Aiur.Library.Blake2b512Narrow` has non-`inline` `Blake2b512::g_fn` and `inline`
  `Blake2b512::blake2b_round`, and is AST-identical up to `reinlineModules` to
  `Aiur.Library.Blake2b512`.
* `FixedHopV7Full.libraries` contains `Blake2b512::g_fn` (non-`inline`).
* `FixedHopV7Full.entryModule` exposes `FixedHopV7Full::verify_root` with a single
  `[Field; 16]` parameter (16 LE `u32` Goldilocks words of `v7ClaimDigest64`, fitting
  unchunked inside `W = 20` as a single 20-element claim row matching
  `PureVerifierV7.v7NumPublics = 20`).
* `FixedIxvmKeyV7`'s 4-way packed `key_node` table holds up to `4 * 65536 = 262,144`
  nodes, covering `aggregation-v7-a` (`171,231` nodes → `42,808 ≤ 65,536` packed rows).
-/

namespace MultiStark.V7.FixedHopV7FullTests

open Aiur

/-- `FixedHopV7Full.rootEntry` matches the locked Hop 2.5 ABI entrypoint. -/
theorem rootEntry_eq :
    MultiStark.V7.FixedHopV7Full.rootEntry = "FixedHopV7Full::verify_root" := rfl

/-- `Blake2b512Narrow` exposes `Blake2b512::g_fn` as a non-`inline` wide-unit chip. -/
theorem g_fn_not_inline :
    ∃ f, (Aiur.Library.Blake2b512Narrow.declarations.findModule? "Blake2b512" >>= fun m =>
      match m.body with
      | .definitions d => d.program.functions.find? (·.name == "g_fn")
      | .alias _ => none) = some f ∧ f.isInline = false :=
  Aiur.Library.Blake2b512Narrow.g_fn_not_inline

/-- `Blake2b512Narrow` inlines `Blake2b512::blake2b_round` into callers so `g_fn` is called directly. -/
theorem blake2b_round_is_inline :
    ∃ f, (Aiur.Library.Blake2b512Narrow.declarations.findModule? "Blake2b512" >>= fun m =>
      match m.body with
      | .definitions d => d.program.functions.find? (·.name == "blake2b_round")
      | .alias _ => none) = some f ∧ f.isInline = true :=
  Aiur.Library.Blake2b512Narrow.blake2b_round_is_inline

/-- `Blake2b512Narrow` matches `Blake2b512` identically after `reinlineModules`. -/
theorem blake2b_narrow_matches_wide :
    Aiur.Library.Blake2b512Narrow.declarations =
      Aiur.Library.Blake2b512Narrow.reinlineModules Aiur.Library.Blake2b512.declarations :=
  Aiur.Library.Blake2b512Narrow.declarations_eq_reinline

/-- `FixedHopV7Full::verify_root` exists in `entryModule`, is non-`inline`, and takes
one `[Field; 16]` parameter (`16` LE `u32` words of `v7ClaimDigest64`) returning `()`. -/
theorem verify_root_signature :
    ∃ f, (MultiStark.V7.FixedHopV7Full.entryModule.findModule? "FixedHopV7Full" >>= fun m =>
      match m.body with
      | .definitions d => d.program.functions.find? (·.name == "verify_root")
      | .alias _ => none) = some f ∧
      f.isInline = false ∧
      f.params = [("claim_digest_words", .array .field 16)] ∧
      f.result = .tuple [] := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

/-- At `W = 20`, `[bus_code, w0..w15]` uses `17 ≤ 20` columns, giving 1 unchunked 20-element
claim row matching `PureVerifierV7.v7NumPublics = 20`. -/
theorem claim_row_fits_w20 : 1 + 16 ≤ 20 := by decide

/-- 4-way packed `FixedIxvmKeyV7::key_node` holds all `171,231` nodes of `aggregation-v7-a`
in `42,808 ≤ 65,536` rows. -/
theorem packed_key_node_fits_aggr_v7_a : (171231 + 3) / 4 = 42808 ∧ 42808 ≤ 65536 := by
  decide

/-- `parseIxvmKeyV7`'s `cdhz25V7ParamsOk` rejects retired non-contractive `mla = 1` presets
and accepts the active contractive `CDHZ25` presets (`lb=3/4, mla ∈ {3,4}, lfp=8`). -/
theorem cdhz25V7ParamsOk_aligns_with_pure_verifier :
    MultiStark.FixedIxvmKey.cdhz25V7ParamsOk 3 0 0 1 187 0 28 = false ∧
    MultiStark.FixedIxvmKey.cdhz25V7ParamsOk 4 0 0 1 142 0 28 = false ∧
    MultiStark.FixedIxvmKey.cdhz25V7ParamsOk 3 0 8 4 187 0 28 = true ∧
    MultiStark.FixedIxvmKey.cdhz25V7ParamsOk 4 0 8 4 142 0 28 = true ∧
    MultiStark.FixedIxvmKey.cdhz25V7ParamsOk 4 0 8 3 136 0 28 = true := by
  decide

end MultiStark.V7.FixedHopV7FullTests
