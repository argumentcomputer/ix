import IxCCAiur.TypedBackward
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.Blake3Spec
import IxCCAiur.WitnessIO
import IxCC.Recheck.Proof.StructuredFront

set_option linter.unusedTactic false

/-! # Specification-Level Bound Chip Soundness (`BoundSound`) and `Blake3` Instantiation

Implements the specification-level chip link rule (`BoundSound`) for binding selected
`Fir` functions (`g : Fir.FunId`) to hand-tuned verified Formal Aiur library chips
(`chip : String`, e.g. `Blake3::*`) without editing `TypedBackward.lean`.

## Key Components

1. **Specification-level link rule (`ChipSpec`, `BoundSound`)**:
   - `ChipSpec P cert world g chip firSpec`: every `EvalFn world chip` on `TVRs`-related,
     shape-valid inputs returns a `TVR`-related result satisfying `firSpec`.
   - `BoundSound P cert world g chip`: bundles `firSpec`, `chip_spec`, `body_spec`
     (`firSpec vs v → ∃ k, Fir.run P k g vs = .ok v`), and `redirect` (calls to
     `Prog::f<g>` evaluate via `chip`).
   - `body_spec_of_front_fir_nat`, `body_spec_of_front_fir_obs`, `body_spec_of_front_fir_obs_of_vr`,
     `body_spec_of_front_fir_rel`, `body_spec_of_front_fir_rel_of_vr`,
     `body_spec_of_front_fir_clocked`, and `body_spec_of_front_fir_clocked_of_vr`:
     discharge `body_spec` directly from `IxCC.Recheck.front_fir_structured_forward_vr` /
     `front_fir_structured_forward_vr_eq` (`IxCC.Fir.Proof.vr_obsV_injective`) and any
     translator totality theorem.
2. **`BoundLoweredWorld` and world masking (`maskBoundWorld`)**:
   - `maskBoundWorld world boundFids` masks bound `Prog::f<g>` / `Prog::f<g>_slow` entries
     to `.error`, discharging `TypedLoweredWorld P cert sched lp (maskBoundWorld ...)`
     so every non-call helper proof in `TypedBackward` (`eval_coerceE`, `eval_tArgE`,
     `eval_tArgEs`, `eval_tRhsE_noncall`) is reused directly as a black box.
   - `evalExprN_transfer_closed`: depth-preserving closed-callset transfer for `EvalExprN`.
3. **Master bound backward simulation (`typed_backward_sound_bound`)**:
   - Calls to bound functions `(g, chip) ∈ bindings` discharge via `BoundSound` in place
     of the call-depth induction hypothesis; unbound functions discharge via `tCodeE`
     backward simulation (including lifted join points and `ptrEq` fast-path wrappers).
4. **`Blake3` `ChipSpec` instantiations via `Blake3Spec.Blake3Contracts`**:
   - `blake3_pack_word_chipSpec` (`"Blake3::pack_word"`, `.w32 → .nat b`),
   - `blake3_pack_digest_chipSpec` (`"Blake3::pack_digest"`, `8 × U32 → 8 × Field`),
   - `blake3_hash_cv_chipSpec` (`"Blake3::hash"`, `Stream → vecV (hashModel bytes)`),
   - `blake3_hash_words_chipSpec` (composed `Blake3::hash` + `Blake3::pack_digest`
     returning an 8-word Fir `DigestWords` constructor under `TVR`),
   - `blake3_hash_boundSound_of_check` (combining `Blake3Contracts.ofCheck64`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BoundLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun JoinId Var Arg Rhs Code Alt CtorInfo Env
  evalArgs evalRhs evalCall bindAll)
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.Backward
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.World
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldSub evalFn_of_worldSub isProgQName qualified_inj)
open IxCC.AiurBackend.InlineFuseDriverBridge
open IxCC.AiurBackend.Blake3Spec
open IxCC.AiurBackend.Schedule

/-! ## Section 1: Specification-Level Link Rule (`ChipSpec` and `BoundSound`) -/

section LinkRule

variable {F : Type} [Field F] [DecidableEq F]

/-- Parameter representation list of a `Fir.Fun` in `P` under `cert`. -/
def funParamReps (P : Program) (cert : ShapeCert) (f : FunId) (fd : Fun) : List Rep :=
  (fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)

/-- Return representation of `f` in `P` under `cert`. -/
def funRetRep (P : Program) (cert : ShapeCert) (f : FunId) : Rep :=
  repOf P cert (scanFeatures P) (cert.fn f).ret

/-- Chip-level behavioral contract connecting an external/library Aiur chip `chip`
to a relational Fir specification `firSpec` under `TVRs` / `TVR`. -/
structure ChipSpec (P : Program) (cert : ShapeCert) (world : World F)
    (g : FunId) (chip : String) (firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop) : Prop where
  chip_spec : ∀ (fd : Fun), P.fun? g = some fd →
    ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F),
      TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws →
      ValsOk cert dummyEnc (cert.fn g).params vs →
      EvalFn world chip ws h r h' →
      ∃ v, firSpec vs v ∧ TVR P cert (scanFeatures P) h' (funRetRep P cert g) v r

/-- Specification-level link rule for binding a compiled Fir function `g` to an
external/library Aiur chip `chip`:
- `firSpec`: relational specification on Fir values;
- `chip_spec`: `EvalFn world chip` produces a `TVR`-related value satisfying `firSpec`;
- `body_spec`: every `(vs, v)` satisfying `firSpec` is computed by `Fir.run P k g vs = .ok v`;
- `redirect`: calls to `Prog::f<g>` in `world` evaluate via `chip`. -/
def BoundSound (P : Program) (cert : ShapeCert) (world : World F)
    (g : FunId) (chip : String) : Prop :=
  ∃ (firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
        (r : SourceValue F) (h' : Heap F),
        TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws →
        ValsOk cert dummyEnc (cert.fn g).params vs →
        EvalFn world chip ws h r h' →
        ∃ v, firSpec vs v ∧ TVR P cert (scanFeatures P) h' (funRetRep P cert g) v r) ∧
    (∀ (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec vs v → ∃ k, IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFn world (qualified (funName g)) ws h r h' → EvalFn world chip ws h r h')

/-- Assemble `BoundSound` from a decoupled `ChipSpec`, a `body_spec`, and a `redirect`. -/
theorem BoundSound.ofChipAndBody {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hbody : ∀ vs v, firSpec vs v → ∃ k, IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ ws h r h', EvalFn world (qualified (funName g)) ws h r h' →
      EvalFn world chip ws h r h') :
    BoundSound P cert world g chip :=
  ⟨firSpec, hchip.chip_spec, hbody, hred⟩

/-- Any world where `qualified (funName g)` prepares identically to `chip` satisfies `redirect`. -/
theorem BoundSound.redirect_of_prepare_eq {world : World F} {g : FunId} {chip : String}
    (hprep : ∀ args, world.prepare (qualified (funName g)) args = world.prepare chip args) :
    ∀ ws h r h', EvalFn world (qualified (funName g)) ws h r h' → EvalFn world chip ws h r h' := by
  intro ws h r h' ev
  cases ev with
  | intro hp hb => exact .intro (by rw [← hprep]; exact hp) hb
  | returned hp hb => exact .returned (by rw [← hprep]; exact hp) hb

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_vars_list :
    ∀ (pns : List String), Lower.isPlainList (pns.map fun p => (Aiur.Generic.Expr.var p : Aiur.Generic.Expr F)) = true
  | [] => rfl
  | _ :: tl => by simp [Lower.isPlainList, isPlainExpr, isPlainExpr_vars_list tl]

private theorem evalArgs_map_var {world : World F} {locals : Environment F Nat} :
    ∀ {pns : List String} {ws vs : List (SourceValue F)} {h h' : Heap F},
      pns.length = ws.length →
      (∀ p ∈ pns, locals.find? (·.1 == p) = (pns.zip ws).find? (·.1 == p)) →
      pns.Nodup →
      EvalArgs world [] locals (pns.map Aiur.Generic.Expr.var) h vs h' →
      vs = ws ∧ h' = h
  | [], [], _, _, _, _, _, _, .nil => ⟨rfl, rfl⟩
  | p :: ps, w :: ws, _, _, _, hlen, hlook, hnd, .cons hhd htl => by
    simp only [List.nodup_cons] at hnd
    cases hhd with
    | var hfound =>
      have hfp := hlook p List.mem_cons_self
      rw [hfp] at hfound
      simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true,
        Option.some.injEq, Prod.mk.injEq] at hfound
      obtain ⟨_, rfl⟩ := hfound
      have hrest : ∀ q ∈ ps, locals.find? (·.1 == q) = (ps.zip ws).find? (·.1 == q) := by
        intro q hq
        have hne : (p == q) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hq))
        have hfq := hlook q (List.mem_cons_of_mem _ hq)
        simpa [List.zip_cons_cons, List.find?_cons, hne] using hfq
      obtain ⟨rfl, rfl⟩ := evalArgs_map_var (by simpa using hlen) hrest hnd.2 htl
      exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen

/-- Any world binding `qualified (funName g)` to a direct forwarding wrapper
`fun (p0, ..., pn) => chip(p0, ..., pn)` with distinct parameter names satisfies `redirect`. -/
theorem BoundSound.redirect_of_wrapper {world : World F} {g : FunId} {chip : String}
    {pns : List String} (hnd : pns.Nodup)
    (hwf : WorldHasFn world (qualified (funName g)) pns
      (.call chip (some []) (pns.map Aiur.Generic.Expr.var))) :
    ∀ ws h r h', EvalFn world (qualified (funName g)) ws h r h' → EvalFn world chip ws h r h' := by
  intro ws h r h' ev
  have hplain : isPlainExpr (.call chip (some []) (pns.map Aiur.Generic.Expr.var) : Aiur.Generic.Expr F) = true := by
    simp [isPlainExpr, isPlainExpr_vars_list]
  obtain ⟨hlen, evBody⟩ := evalFn_plain_inv hwf hplain ev
  cases evBody with
  | call hargs hcal =>
    obtain ⟨rfl, rfl⟩ := evalArgs_map_var hlen.symm (fun _ _ => rfl) hnd hargs
    simpa [instanceName, Instance.symbol] using hcal

/-- Combine `BoundSound`'s `redirect`, `chip_spec`, and `body_spec` into a direct
`Fir.run` backward soundness step for a bound function `g`. -/
theorem BoundSound.evalFn_sound {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String}
    (hb : BoundSound P cert world g chip) {fd : Fun} (hfun : P.fun? g = some fd)
    {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (htvrs : TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (ev : EvalFn world (qualified (funName g)) ws h r h') :
    ∃ k v, IxCC.Fir.run P k g vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (funRetRep P cert g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  have evChip := hred ws h r h' ev
  obtain ⟨v, hspec, htvr⟩ := hchip fd hfun vs ws h r h' htvrs hvsOk evChip
  obtain ⟨k, hrun⟩ := hbody vs v hspec
  exact ⟨k, v, hrun, htvr⟩

/-- Discharge `BoundSound.body_spec` for a `Nat`-returning bound export directly from
`IxCC.Recheck.front_fir_structured_forward` and a total translator `Src.run` theorem. -/
theorem body_spec_of_front_fir_nat {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (htrans : ∀ vs v, firSpec vs v →
      ∃ (srcArgs : List IxCC.Src.Value) (n : Nat),
        v = .lit (.nat n) ∧
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        f.CoveredFO cfg c idx vs.length ∧
        (∀ gd, f.anf.global? g = some gd → vs.length = gd.ps.length) ∧
        ∃ kSrc vSrc, IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
          IxCC.Src.readbackAll f.src vSrc = some (.nat n)) :
    ∀ vs v, firSpec vs v → ∃ k, IxCC.Fir.run f.fir k g vs = .ok v := by
  intro vs v hspec
  obtain ⟨srcArgs, n, rfl, hargs, hcov, har, kSrc, vSrc, hSrcRun, hRb⟩ := htrans vs v hspec
  obtain ⟨kFir, w, hFirOk, hObs⟩ :=
    IxCC.Recheck.front_fir_structured_forward hf hsrc hexp hargs hcov har hSrcRun
  rw [IxCC.Recheck.srcObs_of_readbackAll_nat hRb] at hObs
  have hwEq : w = .lit (.nat n) := by
    cases w with
    | lit l =>
      cases l with
      | nat m =>
        have : some (IxCC.Sem.Obs.nat n) = some (IxCC.Sem.Obs.nat m) := hObs
        cases this; rfl
      | str _ => cases hObs
    | ctor ci fs =>
      cases hck : ci.key with
      | src cid =>
        simp only [IxCC.Fir.obsV, hck] at hObs
        cases hlo : IxCC.Fir.obsList fs with
        | none => rw [hlo] at hObs; cases hObs
        | some _ => rw [hlo] at hObs; cases hObs
      | clo _ _ | arr => simp [IxCC.Fir.obsV, hck] at hObs
    | erased => cases hObs
  exact ⟨kFir, hwEq ▸ hFirOk⟩

/-- General observation-based `body_spec` generator: whenever `Fir.obsV` is injective on
`VR`-valid Fir values matching `v`'s observation
(i.e. `(∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) → f.srcObs vSrc = IxCC.Fir.obsV w → w = v`),
`front_fir_structured_forward_vr_of_arity` discharges `BoundSound.body_spec` for arbitrary
structured return values (such as 8-word digests or `Bool` constructors). -/
theorem body_spec_of_front_fir_obs {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (htrans : ∀ vs v, firSpec vs v →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        f.CoveredFO cfg c idx vs.length ∧
        (∀ gd, f.anf.global? g = some gd → vs.length = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w → w = v)) :
    ∀ vs v, firSpec vs v → ∃ k, IxCC.Fir.run f.fir k g vs = .ok v := by
  intro vs v hspec
  obtain ⟨srcArgs, kSrc, vSrc, hargs, hcov, har, hSrcRun, hinj⟩ := htrans vs v hspec
  obtain ⟨kFir, vAnf, w, hFirOk, hvr, hObs, -⟩ :=
    IxCC.Recheck.front_fir_structured_forward_vr_of_arity hf hsrc hexp hargs hcov har hSrcRun
  exact ⟨kFir, (hinj w ⟨vAnf, hvr⟩ hObs) ▸ hFirOk⟩

/-- Direct `VR`-injective `body_spec` generator with automatic arity discharge from
`ExactDeclaredFO` (no external `har` hypothesis needed): derives `w = v` automatically from
`∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 v`, `f.srcObs vSrc = some o`, and
`IxCC.Fir.obsV v = some o` via `IxCC.Recheck.front_fir_structured_forward_vr_eq`
(`IxCC.Fir.Proof.vr_obsV_injective`). -/
theorem body_spec_of_front_fir_obs_of_vr {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (htrans : ∀ vs v, firSpec vs v →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value)
        (o : IxCC.Sem.Obs),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        IxCC.Recheck.ExactDeclaredFO f.src idx vs.length ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 v) ∧
        f.srcObs vSrc = some o ∧
        IxCC.Fir.obsV v = some o) :
    ∀ vs v, firSpec vs v → ∃ k, IxCC.Fir.run f.fir k g vs = .ok v := by
  intro vs v hspec
  obtain ⟨srcArgs, kSrc, vSrc, o, hargs, hexact, hSrcRun, hvrV, hoSrc, hoV⟩ := htrans vs v hspec
  exact IxCC.Recheck.front_fir_structured_forward_vr_eq hf hsrc hexp hargs hexact hSrcRun
    hvrV hoSrc hoV

/-- Generic `VR`-restricted injectivity discharger (`S2-2`): for any `VR`-valid Fir value `v`
with observable `IxCC.Fir.obsV v = some o` (including structured multi-field constructors such
as 8-word `DigestWords`), the `VR`-restricted injectivity premise of `body_spec_of_front_fir_obs`,
`body_spec_of_front_fir_rel`, and `body_spec_of_front_fir_clocked` holds immediately via
`IxCC.Fir.Proof.vr_obsV_injective`. -/
theorem body_spec_vr_obs_inj {A : IxCC.Anf.Program} {v : IxCC.Fir.Val} {o : IxCC.Sem.Obs}
    (hvrV : ∃ vAnf0, IxCC.Fir.Proof.VR A vAnf0 v)
    (hobsV : IxCC.Fir.obsV v = some o) :
    ∀ w, (∃ vAnf, IxCC.Fir.Proof.VR A vAnf w) →
      some o = IxCC.Fir.obsV w → w = v := by
  intro w ⟨vAnf, hvrW⟩ hobs
  obtain ⟨vAnf0, hvr0⟩ := hvrV
  exact IxCC.Fir.Proof.vr_obsV_injective hvrW hvr0 hobs.symm hobsV

/-- Compile-time non-vacuity check (`S2-2`): for any real `VR`-valid nullary constructor value
`v = Fir.Val.ctor ci []` (e.g., `Bool.true` with `CtorInfo.ofKey A.ctors (.src c) = some ci`
and `ci.arity = 0`), the `VR`-restricted injectivity premise
`∀ w, (∃ vAnf, IxCC.Fir.Proof.VR A vAnf w) → some (.ctor c []) = IxCC.Fir.obsV w → w = v`
is provably inhabited via `IxCC.Fir.Proof.vr_obsV_injective`. -/
theorem body_spec_ctor_nullary_obs_inj_nonvacuous
    {A : IxCC.Anf.Program} {c : IxCC.Src.CId} {ci : CtorInfo}
    (hci : CtorInfo.ofKey A.ctors (.src c) = some ci)
    (harity : ci.arity = 0) :
    ∀ w, (∃ vAnf, IxCC.Fir.Proof.VR A vAnf w) →
      some (IxCC.Sem.Obs.ctor c []) = IxCC.Fir.obsV w →
      w = IxCC.Fir.Val.ctor ci [] := by
  have hvrV : ∃ vAnf0, IxCC.Fir.Proof.VR A vAnf0 (.ctor ci []) :=
    ⟨.con (.src c) [], IxCC.Fir.Proof.VR.con hci .nil (by simp [harity])⟩
  have hobsV : IxCC.Fir.obsV (.ctor ci []) = some (.ctor c []) := by
    simp [IxCC.Fir.obsV, IxCC.Fir.Proof.ofKey_key hci, IxCC.Fir.obsList]
  exact body_spec_vr_obs_inj hvrV hobsV

/-- Concrete closed non-vacuity witness (`S2-2`): instantiates
`body_spec_ctor_nullary_obs_inj_nonvacuous` for a concrete `Bool.true` constructor table row
(`key = .src 1`, `tag = 1`, `arity = 0`), discharging `CtorInfo.ofKey` and `ci.arity = 0`
definitionally (`rfl`). -/
example :
    let A : IxCC.Anf.Program := {
      globals := .leaf
      size := 0
      roots := []
      ctors := [{ key := .src 1, tag := 1, arity := 0 }]
      known := {}
    }
    let ci : CtorInfo := { key := .src 1, tag := 1, nobj := 0, nscalar := 0, fieldKinds := [] }
    ∀ w, (∃ vAnf, IxCC.Fir.Proof.VR A vAnf w) →
      some (IxCC.Sem.Obs.ctor 1 []) = IxCC.Fir.obsV w →
      w = IxCC.Fir.Val.ctor ci [] :=
  body_spec_ctor_nullary_obs_inj_nonvacuous rfl rfl

omit [Field F] [DecidableEq F] in
/-- Observation injectivity for `Nat` literals (`Fir.obsV w = some (.nat n) → w = .lit (.nat n)`). -/
theorem obsV_eq_some_nat_inv {w : IxCC.Fir.Val} {n : Nat}
    (h : IxCC.Fir.obsV w = some (.nat n)) : w = .lit (.nat n) := by
  cases w with
  | lit l =>
    cases l with
    | nat m =>
      simp only [IxCC.Fir.obsV, Option.some.injEq, IxCC.Sem.Obs.nat.injEq] at h
      subst h; rfl
    | str _ => cases h
  | ctor ci fs =>
    cases hck : ci.key with
    | src cid =>
      simp only [IxCC.Fir.obsV, hck] at h
      cases hlo : IxCC.Fir.obsList fs with
      | none => rw [hlo] at h; cases h
      | some os => rw [hlo] at h; cases h
    | clo _ _ | arr => simp [IxCC.Fir.obsV, hck] at h
  | erased => cases h

omit [Field F] [DecidableEq F] in
/-- Observation injectivity for lists of `Nat` literals (`Fir.obsList`). -/
theorem obsList_eq_some_nat_inv :
    ∀ {fs : List IxCC.Fir.Val} {ns : List Nat},
      IxCC.Fir.obsList fs = some (ns.map IxCC.Sem.Obs.nat) →
      fs = ns.map (fun n => IxCC.Fir.Val.lit (.nat n))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [IxCC.Fir.obsList] at h
  | _ :: _, [], h => by
    simp only [IxCC.Fir.obsList] at h
    split at h <;> cases h
  | v :: vs, n :: ns, h => by
    simp only [List.map_cons, IxCC.Fir.obsList] at h
    cases hv : IxCC.Fir.obsV v with
    | none => rw [hv] at h; cases h
    | some ov =>
      rw [hv] at h
      cases hvs : IxCC.Fir.obsList vs with
      | none => rw [hvs] at h; cases h
      | some ovs =>
        rw [hvs] at h
        simp only [Option.some.injEq, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [obsV_eq_some_nat_inv hv, obsList_eq_some_nat_inv hvs]
        rfl

/-- Concrete `body_spec` discharger for `Bool`-as-`Nat` (`0`/`1`) bindings
(`ixvm.bytes.digest_words_eq`, `ixvm.prim.bitvec_ult`, `ixvm.prim.str_eq`), reducing `body_spec`
directly to a pure Lean predicate `pLean` and `IxCC.Src.run` agreement. -/
theorem body_spec_of_front_fir_bool_nat {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {α : Type} {encIn : List IxCC.Fir.Val → α → Prop} {pLean : α → Bool}
    (htrans : ∀ vs a, encIn vs a →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        f.CoveredFO cfg c idx vs.length ∧
        (∀ gd, f.anf.global? g = some gd → vs.length = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        IxCC.Src.readbackAll f.src vSrc = some (.nat (if pLean a then 1 else 0))) :
    ∀ vs a, encIn vs a →
      ∃ k, IxCC.Fir.run f.fir k g vs = .ok (.lit (.nat (if pLean a then 1 else 0))) := by
  intro vs a henc
  have h := body_spec_of_front_fir_nat hf hsrc hexp
    (firSpec := fun vs' v' => ∃ a', encIn vs' a' ∧ v' = .lit (.nat (if pLean a' then 1 else 0)))
    (fun vs' v' ⟨a', ha', hv'⟩ => by
      obtain ⟨srcArgs, kSrc, vSrc, hargs, hcov, har, hrun, hrb⟩ := htrans vs' a' ha'
      exact ⟨srcArgs, if pLean a' then 1 else 0, hv', hargs, hcov, har, kSrc, vSrc, hrun, hrb⟩)
    vs (.lit (.nat (if pLean a then 1 else 0))) ⟨a, henc, rfl⟩
  exact h

/-- Concrete `body_spec` discharger for pure `Nat`-returning Lean primitives
(`ixvm.prim.int_nat_abs`, `ixvm.prim.bitvec_to_nat`, `ixvm.prim.str_byte_size`,
`ixvm.prim.str_last_char`), reducing `body_spec` directly to a pure Lean function `fLean`. -/
theorem body_spec_of_front_fir_prim_nat {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {α : Type} {encIn : List IxCC.Fir.Val → α → Prop} {fLean : α → Nat}
    (htrans : ∀ vs a, encIn vs a →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        f.CoveredFO cfg c idx vs.length ∧
        (∀ gd, f.anf.global? g = some gd → vs.length = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        IxCC.Src.readbackAll f.src vSrc = some (.nat (fLean a))) :
    ∀ vs a, encIn vs a → ∃ k, IxCC.Fir.run f.fir k g vs = .ok (.lit (.nat (fLean a))) := by
  intro vs a henc
  exact body_spec_of_front_fir_nat hf hsrc hexp
    (firSpec := fun vs' v' => ∃ a', encIn vs' a' ∧ v' = .lit (.nat (fLean a')))
    (fun vs' v' ⟨a', ha', hv'⟩ => by
      obtain ⟨srcArgs, kSrc, vSrc, hargs, hcov, har, hrun, hrb⟩ := htrans vs' a' ha'
      exact ⟨srcArgs, fLean a', hv', hargs, hcov, har, kSrc, vSrc, hrun, hrb⟩)
    vs (.lit (.nat (fLean a))) ⟨a, henc, rfl⟩

/-- Concrete `body_spec` discharger for structured-return non-stub bindings (`ixvm.bytes.*`,
`ixvm.codec.*`, `ixvm.map.*`, `ixvm.prim.*`, and `Blake3.Pure` once `H1` unifies on `PureVerify`),
parameterized by the Lean specification function `fLean : α → β` and constructor/value encoder
`encOut : β → IxCC.Fir.Val`, with `VR`-restricted observation injectivity. -/
theorem body_spec_of_front_fir_rel {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {α β : Type} {encIn : List IxCC.Fir.Val → α → Prop} {encOut : β → IxCC.Fir.Val}
    {fLean : α → β}
    (htrans : ∀ vs a, encIn vs a →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        f.CoveredFO cfg c idx vs.length ∧
        (∀ gd, f.anf.global? g = some gd → vs.length = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w → w = encOut (fLean a))) :
    ∀ vs a, encIn vs a → ∃ k, IxCC.Fir.run f.fir k g vs = .ok (encOut (fLean a)) := by
  intro vs a henc
  exact body_spec_of_front_fir_obs hf hsrc hexp
    (firSpec := fun vs' v' => ∃ a', encIn vs' a' ∧ v' = encOut (fLean a'))
    (fun vs' v' ⟨a', ha', hv'⟩ => by
      subst hv'
      exact htrans vs' a' ha')
    vs (encOut (fLean a)) ⟨a, henc, rfl⟩

/-- Direct `VR`-injective relational `body_spec` discharger for structured-return bindings with
automatic arity discharge from `ExactDeclaredFO` (no external `har` hypothesis needed): derives
`w = encOut (fLean a)` automatically via `IxCC.Fir.Proof.vr_obsV_injective`. -/
theorem body_spec_of_front_fir_rel_of_vr {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program}
    {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {α β : Type} {encIn : List IxCC.Fir.Val → α → Prop} {encOut : β → IxCC.Fir.Val}
    {fLean : α → β}
    (htrans : ∀ vs a, encIn vs a →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value)
        (o : IxCC.Sem.Obs),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        IxCC.Recheck.ExactDeclaredFO f.src idx vs.length ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 (encOut (fLean a))) ∧
        f.srcObs vSrc = some o ∧
        IxCC.Fir.obsV (encOut (fLean a)) = some o) :
    ∀ vs a, encIn vs a → ∃ k, IxCC.Fir.run f.fir k g vs = .ok (encOut (fLean a)) := by
  intro vs a henc
  exact body_spec_of_front_fir_obs_of_vr hf hsrc hexp
    (firSpec := fun vs' v' => ∃ a', encIn vs' a' ∧ v' = encOut (fLean a'))
    (fun vs' v' ⟨a', ha', hv'⟩ => by
      subst hv'
      exact htrans vs' a' ha')
    vs (encOut (fLean a)) ⟨a, henc, rfl⟩

/-- Call-depth-relative specification-level link rule (`BoundSoundCallRel`, `H5` / `C3-5`):
replaces a uniform constant clock cap `B` with a call-depth-relative budget `budget : Nat → Nat`
(such as `fun d' => (slope + 1) * (d' + 1) + slack`), accommodating recursive bindings like
`skipBytesN`, `parseBytesN`, `addrNatInsert`, `constTrieInsert`, and `primBytes*`. -/
def BoundSoundCallRel (P : Program) (cert : ShapeCert) (world : World F)
    (g : FunId) (chip : String) (budget : Nat → Nat) : Prop :=
  ∃ (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (d' : Nat) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
        (r : SourceValue F) (h' : Heap F),
        TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws →
        ValsOk cert dummyEnc (cert.fn g).params vs →
        EvalFnN world d' chip ws h r h' →
        ∃ v, firSpec d' vs v ∧ TVR P cert (scanFeatures P) h' (funRetRep P cert g) v r) ∧
    (∀ (d' : Nat) (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v) ∧
    (∀ (d' : Nat) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h')

/-- Depth-indexed TVR-level behavioral contract connecting a verified Aiur chip `chip` to a
depth-indexed relational `Fir` specification `firSpec d' vs v` (allowing recursive chips to
expose input-size / step bounds derived from `EvalFnN` depth `d'`). -/
structure ChipSpecN (P : Program) (cert : ShapeCert) (world : World F) (g : FunId)
    (chip : String) (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop) : Prop where
  chip_specN : ∀ (fd : Fun), P.fun? g = some fd →
    ∀ (d' : Nat) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F),
      TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws →
      ValsOk cert dummyEnc (cert.fn g).params vs →
      EvalFnN world d' chip ws h r h' →
      ∃ v, firSpec d' vs v ∧ TVR P cert (scanFeatures P) h' (funRetRep P cert g) v r

theorem ChipSpec.toChipSpecN {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec) :
    ChipSpecN P cert world g chip (fun _ vs v => firSpec vs v) where
  chip_specN := fun fd hfun _ vs ws h r h' htvrs hvsOk evN =>
    hchip.chip_spec fd hfun vs ws h r h' htvrs hvsOk evN.toEvalFn

/-- Lift a genuine depth-indexed `ChipSpecN` into `BoundSoundCallRel`, threading the depth-derived
input/recursion bound inside `firSpec d' vs v` into `hbody`. -/
theorem BoundSoundCallRel.ofChipSpecN {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {budget : Nat → Nat}
    {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpecN P cert world g chip firSpec)
    (hbody : ∀ d' vs v, firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BoundSoundCallRel P cert world g chip budget :=
  ⟨firSpec, hchip.chip_specN, hbody, hred⟩

/-- Lift a depth-independent `ChipSpec` (for O(1) non-recursive chips) into `BoundSoundCallRel`
given a `body_spec` and depth-bounded redirect. For recursive chips whose `Fir` clock depends on
input size, use `BoundSoundCallRel.ofChipSpecN` instead so `firSpec d' vs v` carries the
`EvalFnN`-derived input bound into `hbody`. -/
theorem BoundSoundCallRel.ofChipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {budget : Nat → Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hbody : ∀ d' vs v, firSpec vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BoundSoundCallRel P cert world g chip budget :=
  BoundSoundCallRel.ofChipSpecN hchip.toChipSpecN hbody hred

/-- Depth-preserving redirect whenever `qualified (funName g)` prepares identically to `chip`. -/
theorem BoundSoundCallRel.redirect_of_prepare_eq {world : World F} {g : FunId} {chip : String}
    (hprep : ∀ args, world.prepare (qualified (funName g)) args = world.prepare chip args) :
    ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h' := by
  intro d' ws h r h' evN
  refine ⟨d', Nat.le_refl _, ?_⟩
  cases evN with
  | intro hp hb => exact .intro (by rw [← hprep]; exact hp) hb
  | returned hp hb => exact .returned (by rw [← hprep]; exact hp) hb

/-- Monotonicity of `BoundSoundCallRel` under pointwise larger call-relative budgets. -/
theorem BoundSoundCallRel.mono_budget {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {b₁ b₂ : Nat → Nat}
    (hle : ∀ d, b₁ d ≤ b₂ d)
    (hb : BoundSoundCallRel P cert world g chip b₁) :
    BoundSoundCallRel P cert world g chip b₂ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨firSpec, hchip, fun d' vs v hs => ?_, hred⟩
  obtain ⟨k, hk, hcall⟩ := hbody d' vs v hs
  exact ⟨k, hk.trans (hle d'), hcall⟩

/-- Soundness step for a call-relative binding: every `EvalFnN world d'` call to `Prog::f<g>`
simulates `Fir.evalCall P k g vs = .ok v` with `k ≤ budget d'`. -/
theorem BoundSoundCallRel.evalFnN_sound {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {budget : Nat → Nat}
    (hmono : ∀ d₁ d₂, d₁ ≤ d₂ → budget d₁ ≤ budget d₂)
    (hb : BoundSoundCallRel P cert world g chip budget) {fd : Fun} (hfun : P.fun? g = some fd)
    {d' : Nat} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (htvrs : TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (evN : EvalFnN world d' (qualified (funName g)) ws h r h') :
    ∃ k v, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (funRetRep P cert g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨d'', hd'', evChip⟩ := hred d' ws h r h' evN
  obtain ⟨v, hspec, htvr⟩ := hchip fd hfun d'' vs ws h r h' htvrs hvsOk evChip
  obtain ⟨k, hk, hcall⟩ := hbody d'' vs v hspec
  exact ⟨k, v, hk.trans (hmono d'' d' hd''), hcall, htvr⟩

/-- Any `BoundSoundCallRel` forgets its clock budget to yield `BoundSound`. -/
theorem BoundSoundCallRel.toBoundSound {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {budget : Nat → Nat}
    (hb : BoundSoundCallRel P cert world g chip budget) :
    BoundSound P cert world g chip := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨fun vs v => ∃ d', firSpec d' vs v, ?_, ?_, ?_⟩
  · intro fd hfun vs ws h r h' htvrs hvsOk ev
    obtain ⟨d', evN⟩ := EvalFnN.ofEvalFn ev
    obtain ⟨v, hs, htvr⟩ := hchip fd hfun d' vs ws h r h' htvrs hvsOk evN
    exact ⟨v, ⟨d', hs⟩, htvr⟩
  · intro vs v ⟨d', hs⟩
    obtain ⟨k, _, hcall⟩ := hbody d' vs v hs
    exact ⟨k, by rw [IxCC.Fir.run_eq]; exact hcall⟩
  · intro ws h r h' ev
    obtain ⟨d', evN⟩ := EvalFnN.ofEvalFn ev
    obtain ⟨_, _, evChip⟩ := hred d' ws h r h' evN
    exact evChip.toEvalFn

end LinkRule

/-! ## Section 2: `BoundLoweredWorld`, World Masking, and Depth-Preserving Transfer -/

section BoundWorld

variable {F : Type} [Field F] [DecidableEq F]

/-- Whether a qualified Aiur symbol belongs to a generated entrypoint wrapper
(`Prog::main*`, `Prog::params_main*`, or `IxVM::verify_claim`) that dispatches
directly to compiled Fir user functions. -/
def isEntryQName (nm : String) : Bool :=
  match nm.toList with
  | 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: 'm' :: 'a' :: 'i' :: 'n' :: _ => true
  | 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: 'p' :: 'a' :: 'r' :: 'a' :: 'm' :: 's' :: '_' :: 'm' :: 'a' :: 'i' :: 'n' :: _ => true
  | 'I' :: 'x' :: 'V' :: 'M' :: ':' :: ':' :: 'v' :: 'e' :: 'r' :: 'i' :: 'f' :: 'y' :: '_' :: 'c' :: 'l' :: 'a' :: 'i' :: 'm' :: [] => true
  | _ => false

/-- Whether a qualified Aiur symbol belongs to a compiled Fir user function (`Prog::f*`),
lifted join point (`Prog::j*`), or generated entrypoint wrapper (`Prog::main*`,
`Prog::params_main*`, `IxVM::verify_claim`). No standard-library or arithmetic/coercion
helper has one of these names. -/
def isUserFunQName (nm : String) : Bool :=
  match nm.toList with
  | 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: 'f' :: _ => true
  | 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: 'j' :: _ => true
  | _ => isEntryQName nm

/-- Whether an Aiur symbol (either plain `Prog::f*`/`Prog::j*` or a `$`-mangled
generic instance of one) refers to a compiled Fir user function or join point. -/
def isUserFunSymbol (nm : String) : Bool :=
  match (Instance.ofSymbol nm).toOption with
  | some key => isUserFunQName key.name
  | none => isUserFunQName nm

/-- Whether `nm` is the primary or slow-path qualified symbol of a bound function in `boundFids`. -/
def isBoundFunQName (boundFids : List FunId) (nm : String) : Bool :=
  boundFids.any fun fid =>
    nm == qualified (funName fid) || nm == qualified (slowFunName fid)

/-- Mask out bound function symbols (`Prog::f<g>` and `Prog::f<g>_slow` for `g ∈ boundFids`)
so the resulting world satisfies `TypedLoweredWorld` vacuously on bound functions while
agreeing verbatim with `world` on every library, helper, join-point, and unbound function. -/
def maskBoundWorld (world : World F) (boundFids : List FunId) : World F where
  prepare nm args :=
    if isBoundFunQName boundFids nm then .error (.unboundVariable nm)
    else world.prepare nm args
  typed := world.typed
  constant := world.constant
  constDepth := world.constDepth

omit [Field F] [DecidableEq F] in
theorem sameAuxWorld_maskBoundWorld (world : World F) (boundFids : List FunId) :
    SameAuxWorld (maskBoundWorld world boundFids) world :=
  ⟨rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
theorem worldSub_maskBoundWorld (world : World F) (boundFids : List FunId) :
    WorldSub (maskBoundWorld world boundFids) world := by
  refine ⟨sameAuxWorld_maskBoundWorld world boundFids, fun nm args res hprep => ?_⟩
  simp only [maskBoundWorld] at hprep
  by_cases hb : isBoundFunQName boundFids nm = true
  · simp [hb] at hprep
  · simp [hb] at hprep; exact hprep

omit [Field F] [DecidableEq F] in
theorem maskBoundWorld_prepare_of_false (world : World F) (boundFids : List FunId)
    {nm : String} (h : isBoundFunQName boundFids nm = false) (args : List (SourceValue F)) :
    (maskBoundWorld world boundFids).prepare nm args = world.prepare nm args := by
  simp [maskBoundWorld, h]

omit [Field F] [DecidableEq F] in
theorem isUserFunQName_funName (fid : FunId) :
    isUserFunQName (qualified (funName fid)) = true := by
  simp [isUserFunQName, qualified, moduleName, funName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserFunQName_slowFunName (fid : FunId) :
    isUserFunQName (qualified (slowFunName fid)) = true := by
  simp [isUserFunQName, qualified, moduleName, slowFunName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserFunQName_jpFunName (fid uid : Nat) :
    isUserFunQName (qualified (jpFunName fid uid)) = true := by
  simp [isUserFunQName, qualified, moduleName, jpFunName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserFunQName_entryName (i : Nat) :
    isUserFunQName (qualified (entryName i)) = true := by
  simp [isUserFunQName, isEntryQName, qualified, moduleName, entryName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserFunSymbol_of_noDollar {nm : String} (h : nm.toList.head? ≠ some '$') :
    isUserFunSymbol nm = isUserFunQName nm := by
  unfold isUserFunSymbol
  cases hlist : nm.toList with
  | nil =>
    simp [Instance.ofSymbol, hlist, Except.toOption]
  | cons c _ =>
    rw [hlist] at h
    have hc : c ≠ '$' := by simpa using h
    simp [Instance.ofSymbol, hlist, hc, Except.toOption]

omit [Field F] [DecidableEq F] in
theorem isUserFunSymbol_funName (fid : FunId) :
    isUserFunSymbol (qualified (funName fid)) = true := by
  rw [isUserFunSymbol_of_noDollar (by simp [qualified, moduleName, String.toList_append])]
  exact isUserFunQName_funName fid

omit [Field F] [DecidableEq F] in
theorem isUserFunSymbol_slowFunName (fid : FunId) :
    isUserFunSymbol (qualified (slowFunName fid)) = true := by
  rw [isUserFunSymbol_of_noDollar (by simp [qualified, moduleName, String.toList_append])]
  exact isUserFunQName_slowFunName fid

omit [Field F] [DecidableEq F] in
theorem isUserFunSymbol_jpFunName (fid uid : Nat) :
    isUserFunSymbol (qualified (jpFunName fid uid)) = true := by
  rw [isUserFunSymbol_of_noDollar (by simp [qualified, moduleName, String.toList_append])]
  exact isUserFunQName_jpFunName fid uid

omit [Field F] [DecidableEq F] in
theorem isUserFunSymbol_entryName (i : Nat) :
    isUserFunSymbol (qualified (entryName i)) = true := by
  rw [isUserFunSymbol_of_noDollar (by simp [qualified, moduleName, String.toList_append])]
  exact isUserFunQName_entryName i

omit [Field F] [DecidableEq F] in
theorem isBoundFunQName_false_of_not_user (boundFids : List FunId) {nm : String}
    (h : isUserFunSymbol nm = false) :
    isBoundFunQName boundFids nm = false := by
  unfold isBoundFunQName
  rw [List.any_eq_false]
  intro fid _
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  constructor
  · intro heq; subst heq; rw [isUserFunSymbol_funName] at h; cases h
  · intro heq; subst heq; rw [isUserFunSymbol_slowFunName] at h; cases h

omit [Field F] [DecidableEq F] in
theorem isUserFunSymbol_instanceName_false (types : Types) {name : String}
    (ts : Option (List Aiur.Generic.Ty))
    (hnu : isUserFunQName name = false)
    (hnd : name.toList.head? ≠ some '$') :
    isUserFunSymbol (instanceName types name ts) = false := by
  unfold instanceName
  set targs := (ts.getD []).map (Aiur.Generic.Ty.subst types)
  cases ht : targs with
  | nil =>
    have hsym : (Instance.mk name []).symbol = name := by simp [Instance.symbol]
    rw [hsym, isUserFunSymbol_of_noDollar hnd]
    exact hnu
  | cons t rest =>
    have hne : (Instance.mk name (t :: rest)).types ≠ [] := by simp
    have hof := Instance.ofSymbol_symbol_of_ne_nil ⟨name, t :: rest⟩ hne
    unfold isUserFunSymbol
    rw [hof]
    simpa [Except.toOption] using hnu

/-- World contract for a typed lowered program with externally bound functions `bindings`:
every non-bound function in `lp.program.functions` (including helpers, join points, and
unbound user functions) matches its lowered body in `world`, and non-user helper/library
functions never call compiled user functions (`Prog::f*` / `Prog::j*`). -/
structure BoundLoweredWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (bindings : List (FunId × String)) (world : World F) : Prop where
  /-- The program is the typed lowering of `P` under some profile. The profile is untrusted advice:
  it only removes `ptrEq` wrappers, so no consumer depends on which one was used. -/
  lowered : ∃ profileRows : Std.HashMap String Nat,
    TypedLower.lowerProgram P cert sched profileRows = .ok lp
  byteCheck : lp.tier ≠ .none → ByteCheckSpec world (lp.tier == .u32 || lp.tier == .u64)
  u64 : lp.tier = .u64 → U64Contracts world
  u32Lib : lp.tier = .u64 → TypedWorld.U32LibraryContracts world
  hasUnboundFn : ∀ g ∈ lp.program.functions,
    isBoundFunQName (bindings.map Prod.fst) (qualified g.name) = false →
    WorldHasFn world (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body)
  helpersClosed : ∀ nm args ts locs body,
    isUserFunSymbol nm = false →
    world.prepare nm args = .ok (ts, locs, body) →
    exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body

/-- Masking bound functions turns any `BoundLoweredWorld` into a standard `TypedLoweredWorld`
for `maskBoundWorld world (bindings.map Prod.fst)`. -/
theorem BoundLoweredWorld.toMaskWorld {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (blw : BoundLoweredWorld P cert sched lp bindings world) :
    TypedLoweredWorld P cert sched lp (maskBoundWorld world (bindings.map Prod.fst)) := by
  have hsub := worldSub_maskBoundWorld world (bindings.map Prod.fst)
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (maskBoundWorld world (bindings.map Prod.fst)) nm args h r h' →
      EvalFn world nm args h r h' :=
    fun _ _ _ _ _ _ ev => evalFn_of_worldSub hsub ev
  refine ⟨blw.lowered,
    fun hne => byteCheckSpec_transfer htr (blw.byteCheck hne),
    fun hu64 => u64Contracts_transfer htr (blw.u64 hu64),
    fun hu64 => u32LibraryContracts_transfer htr (blw.u32Lib hu64),
    fun g hg => ?_⟩
  intro args types locals expr hprep
  by_cases hb : isBoundFunQName (bindings.map Prod.fst) (qualified g.name) = true
  · simp [maskBoundWorld, hb] at hprep
  · have hbf : isBoundFunQName (bindings.map Prod.fst) (qualified g.name) = false :=
      Bool.eq_false_iff.mpr hb
    rw [maskBoundWorld_prepare_of_false world _ hbf] at hprep
    exact blw.hasUnboundFn g hg hbf args types locals expr hprep

/-- Any standard `TypedLoweredWorld` whose helpers never call user functions is a
`BoundLoweredWorld` with empty bindings `[]`. -/
theorem BoundLoweredWorld.ofTypedLoweredWorld {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world)
    (hclosed : ∀ nm args ts locs body,
      isUserFunSymbol nm = false →
      world.prepare nm args = .ok (ts, locs, body) →
      exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body) :
    BoundLoweredWorld P cert sched lp [] world :=
  ⟨lw.lowered, lw.byteCheck, lw.u64, lw.u32Lib, fun g hg _ => lw.hasFn g hg, hclosed⟩

/-- Computable check that every non-user function in `s.program.functions` never calls
any `Prog::f*` / `Prog::j*` function or `$`-prefixed raw symbol. -/
def checkHelpersNoUserCalls (s : Generic.Source F) : Bool :=
  s.program.functions.all fun sf =>
    isUserFunQName sf.name ||
      exprCallsBool (fun nm => !isUserFunQName nm && nm.toList.head? != some '$') sf.body

omit [Field F] in
/-- Soundness of `checkHelpersNoUserCalls`: discharges `BoundLoweredWorld.helpersClosed`
directly for `s.world`. -/
theorem helpersClosed_of_check {s : Generic.Source F}
    (hchk : checkHelpersNoUserCalls s = true) :
    ∀ nm args ts locs body,
      isUserFunSymbol nm = false →
      s.world.prepare nm args = .ok (ts, locs, body) →
      exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body := by
  intro nm args ts locs body hnu hprep
  simp only [Source.world, sourceWorld] at hprep
  cases hsf : s.program.sourceFunction? nm with
  | none =>
    rw [hsf] at hprep
    simp only [bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables nm args with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok cv =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      exact exprCallsSatisfy_constantExpr _ [] cv
  | some sf =>
    rw [hsf] at hprep
    simp only [SourceFunction.prepare] at hprep
    split at hprep
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      obtain ⟨key, sfn, tenv, hof, hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
      subst hsfEq
      have hmem := List.mem_of_find?_eq_some hfn
      have hname : sfn.name = key.name := by simpa using List.find?_some hfn
      have hkeyNu : isUserFunQName key.name = false := by
        simpa [isUserFunSymbol, hof] using hnu
      have hall := List.all_eq_true.mp hchk sfn hmem
      rw [hname, hkeyNu] at hall
      simp only [Bool.false_or] at hall
      refine exprCallsSatisfy_of_bool (fun cn cts hcb => ?_) hall
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hcb
      exact isUserFunSymbol_instanceName_false tenv cts hcb.1 hcb.2
    · cases hprep

/-! ### Depth-Preserving Closed-Callset Transfer (`EvalExprN`) -/

mutual

theorem evalExprN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      exprCallsSatisfy P types e →
      EvalExprN w1 d types locals e h r h' → EvalExprN w2 d types locals e h r h'
  | _, _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← haux.constant_eq]; exact hl) hi
      (evalExprN_transfer_closed haux hprep hclosed (exprCallsSatisfy_toExpr P [] _ _ hi) v)
  | _, _, _, _, _, _, _, hc, .tuple xs =>
    .tuple (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .array xs =>
    .array (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .repeat v =>
    .repeat (evalExprN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .index v hp =>
    .index (evalExprN_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, _, hc, .slice v hs =>
    .slice (evalExprN_transfer_closed haux hprep hclosed hc v) hs
  | _, _, _, _, _, _, _, hc, .builtin xs ha =>
    .builtin (evalArgsN_transfer_closed haux hprep hclosed hc xs) ha
  | _, _, _, _, _, _, _, hc, .update xs ha =>
    .update (evalArgsN_transfer_closed haux hprep hclosed hc xs) ha
  | _, _, _, _, _, _, _, hc, .record xs =>
    .record (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .member v hp =>
    .member (evalExprN_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, _, hc, .construct xs =>
    .construct (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .constructAs xs =>
    .constructAs (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .project v hp =>
    .project (evalExprN_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, _, hc, .letValue v hm b =>
    .letValue (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExprN_transfer_closed haux hprep hclosed hc.2 b)
  | _, _, _, _, _, _, _, hc, .store v =>
    .store (evalExprN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .load v hl =>
    .load (evalExprN_transfer_closed haux hprep hclosed hc v) hl
  | _, _, _, .hint _ keyExpr _, _, _, _, hc, .hint k ht =>
    .hint (evalExprN_transfer_closed (e := keyExpr) haux hprep hclosed hc k)
      (by rw [← haux.typed_eq]; exact ht)
  | _, _, _, _, _, _, _, hc, .neg v hop =>
    .neg (evalExprN_transfer_closed haux hprep hclosed hc v) hop
  | _, _, _, _, _, _, _, hc, .binary l r hop =>
    .binary (evalExprN_transfer_closed haux hprep hclosed hc.1 l)
      (evalExprN_transfer_closed haux hprep hclosed hc.2 r) hop
  | _, _, _, _, _, _, _, hc, .call hlt xs cal =>
    .call hlt (evalArgsN_transfer_closed haux hprep hclosed hc.2 xs)
      (evalFnN_transfer_closed haux hprep hclosed hc.1 cal)
  | _, _, _, _, _, _, _, hc, .matchValue v hs b =>
    let ⟨_, hmem⟩ := selectArm_mem hs
    .matchValue (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExprN_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_of_mem_arms hc.2 hmem) b)
  | _, _, _, _, _, _, _, hc, .block b =>
    .block (evalExprN_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, hc, .blockExit b =>
    .blockExit (evalExitN_transfer_closed haux hprep hclosed hc b)

theorem evalArgsN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      exprListCallsSatisfy P types es →
      EvalArgsN w1 d types locals es h vs h' → EvalArgsN w2 d types locals es h vs h'
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, hc, .cons hd tl =>
    .cons (evalExprN_transfer_closed haux hprep hclosed hc.1 hd)
      (evalArgsN_transfer_closed haux hprep hclosed hc.2 tl)

theorem evalFnN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      P nm → EvalFnN w1 d nm args h r h' → EvalFnN w2 d nm args h r h'
  | _, nm, args, _, _, _, hP, .intro hp b =>
    .intro (hprep nm args _ hP hp)
      (evalExprN_transfer_closed haux hprep hclosed (hclosed nm args _ _ _ hP hp) b)
  | _, nm, args, _, _, _, hP, .returned hp b =>
    .returned (hprep nm args _ hP hp)
      (evalExitN_transfer_closed haux hprep hclosed (hclosed nm args _ _ _ hP hp) b)

theorem evalExitN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprCallsSatisfy P types e →
      EvalExitN w1 d types locals e h t r h' → EvalExitN w2 d types locals e h t r h'
  | _, _, _, _, _, _, _, _, hc, .exit v =>
    .exit (evalExprN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .exitPayload v =>
    .exitPayload (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromBlock hd b =>
    .fromBlock hd (evalExitN_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi
      (evalExitN_transfer_closed haux hprep hclosed (exprCallsSatisfy_toExpr P [] _ _ hi) v)
  | _, _, _, _, _, _, _, _, hc, .fromTuple xs =>
    .fromTuple (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromArray xs =>
    .fromArray (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromRepeat v =>
    .fromRepeat (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromIndex v =>
    .fromIndex (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromSlice v =>
    .fromSlice (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromBuiltin xs =>
    .fromBuiltin (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromUpdate xs =>
    .fromUpdate (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromRecord xs =>
    .fromRecord (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromMember v =>
    .fromMember (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromConstruct xs =>
    .fromConstruct (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromConstructAs xs =>
    .fromConstructAs (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromProject v =>
    .fromProject (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromLetValue v =>
    .fromLetValue (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .letBody v hm b =>
    .letBody (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExitN_transfer_closed haux hprep hclosed hc.2 b)
  | _, _, _, _, _, _, _, _, hc, .fromStore v =>
    .fromStore (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromLoad v =>
    .fromLoad (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromHint v =>
    .fromHint (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromNeg v =>
    .fromNeg (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .binaryLeft v =>
    .binaryLeft (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .binaryRight l r =>
    .binaryRight (evalExprN_transfer_closed haux hprep hclosed hc.1 l)
      (evalExitN_transfer_closed haux hprep hclosed hc.2 r)
  | _, _, _, _, _, _, _, _, hc, .fromCall xs =>
    .fromCall (evalArgsExitN_transfer_closed haux hprep hclosed hc.2 xs)
  | _, _, _, _, _, _, _, _, hc, .fromMatchValue v =>
    .fromMatchValue (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .matchBody v hs b =>
    let ⟨_, hmem⟩ := selectArm_mem hs
    .matchBody (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExitN_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_of_mem_arms hc.2 hmem) b)

theorem evalArgsExitN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprListCallsSatisfy P types es →
      EvalArgsExitN w1 d types locals es h t r h' → EvalArgsExitN w2 d types locals es h t r h'
  | _, _, _, _, _, _, _, _, hc, .head v =>
    .head (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .tail hd tl =>
    .tail (evalExprN_transfer_closed haux hprep hclosed hc.1 hd)
      (evalArgsExitN_transfer_closed haux hprep hclosed hc.2 tl)

end

end BoundWorld


/-! ## Section 3: Syntactic No-User-Calls and Black-Box `TypedBackward` Wrappers -/

section NoUserCallsAndWrappers

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Private `TLowerM` Inversion Helpers (Local Mirrors of `TypedBackward` Internals) -/

omit [Field F] [DecidableEq F] in
private theorem tBind_step_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β}
    (h : (m >>= f) st = .ok (b, st')) :
    ∃ a s1, m st = .ok (a, s1) ∧ f a s1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hm : m st with
  | error e => rw [hm] at h; cases h
  | ok r =>
    rcases r with ⟨a, s1⟩
    rw [hm] at h
    exact ⟨a, s1, rfl, h⟩

omit [Field F] [DecidableEq F] in
private theorem tBind_step_eq {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st s1 st' : TState} {a : α} {b : β}
    (hm : m st = .ok (a, s1)) (hf : f a s1 = .ok (b, st')) :
    (m >>= f) st = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind, hm, hf]

omit [Field F] [DecidableEq F] in
private theorem tLift_throw_elim {α : Type} {fL : Except String α → TLowerM α}
    {err : String} {st st' : TState} {a : α}
    (h : fL (throw err) st = .ok (a, st'))
    (hfL : ∀ x s, fL x s = match x with | .ok v => .ok (v, s) | .error e => .error e) :
    False := by
  rw [hfL] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

omit [Field F] [DecidableEq F] in
private theorem tFreshLocal_step_inv {m : TLowerM String}
    {α : Type} {f : String → TLowerM α} {st st' : TState} {a : α}
    (h : (m >>= f) st = .ok (a, st'))
    (heq : ∀ s, m s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    TStateLe st { st with nextLocal := st.nextLocal + 1 } ∧
    f (localName st.nextLocal) { st with nextLocal := st.nextLocal + 1 } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, h⟩

omit [Field F] [DecidableEq F] in
private theorem tFreshJp_step_inv {m : TLowerM Nat}
    {α : Type} {f : Nat → TLowerM α} {st st' : TState} {a : α}
    (h : (m >>= f) st = .ok (a, st'))
    (heq : ∀ s, m s = .ok (s.nextJp, { s with nextJp := s.nextJp + 1 })) :
    TStateLe st { st with nextJp := st.nextJp + 1 } ∧
    f st.nextJp { st with nextJp := st.nextJp + 1 } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, h⟩

omit [Field F] [DecidableEq F] in
private theorem freshLocals_poly
    (fFL : Nat → TLowerM (List String))
    (h0 : ∀ st, fFL 0 st = .ok ([], st))
    (hS : ∀ n st, fFL (n + 1) st =
      (fFL n { st with nextLocal := st.nextLocal + 1 }).bind fun (t, s') =>
        .ok (localName st.nextLocal :: t, s')) :
    ∀ n st, fFL n st =
      .ok ((List.range n).map (fun i => localName (st.nextLocal + i)),
        { st with nextLocal := st.nextLocal + n }) := by
  intro n
  induction n with
  | zero => intro st; simpa using h0 st
  | succ n ih =>
    intro st
    rw [hS, ih]
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq, TState.mk.injEq, and_true]
    constructor
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i]
    · omega

omit [Field F] [DecidableEq F] in
private theorem tFreshLocals_step_inv {fFL : Nat → TLowerM (List String)} {n : Nat}
    {α : Type} {f : List String → TLowerM α} {st st' : TState} {a : α}
    (h : (fFL n >>= f) st = .ok (a, st'))
    (h0 : ∀ st, fFL 0 st = .ok ([], st))
    (hS : ∀ k st, fFL (k + 1) st =
      (fFL k { st with nextLocal := st.nextLocal + 1 }).bind fun (t, s') =>
        .ok (localName st.nextLocal :: t, s')) :
    TStateLe st { st with nextLocal := st.nextLocal + n } ∧
    f ((List.range n).map (fun i => localName (st.nextLocal + i)))
      { st with nextLocal := st.nextLocal + n } = .ok (a, st') := by
  have hfl := freshLocals_poly fFL h0 hS n st
  simp only [bind, StateT.bind, Except.bind, hfl] at h
  exact ⟨⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, h⟩

omit [Field F] [DecidableEq F] in
private theorem tEmitLifted_step_inv {fE : Lower.Fn → TLowerM Unit} {g : Lower.Fn}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fE g >>= f) st = .ok (a, st'))
    (heq : ∀ g s, fE g s = .ok ((), { s with lifted := s.lifted ++ [g] })) :
    TCodeStateLe st { st with lifted := st.lifted ++ [g] } ∧
    f () { st with lifted := st.lifted ++ [g] } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, fun _ hm => List.mem_append_left _ hm, DemandLe.refl _⟩, h⟩

omit [Field F] [DecidableEq F] in
private theorem markRep_poly
    (fMR : Rep → TLowerM Unit)
    (hObj : ∀ st, fMR .obj st = .ok ((), { st with demand := { st.demand with needObj := true } }))
    (hW64 : ∀ st, fMR .w64 st = .ok ((), { st with demand := { st.demand with needU64Bitwise := true } }))
    (hOther : ∀ r st, r ≠ .obj → r ≠ .w64 → fMR r st = .ok ((), st)) :
    ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.nextLocal = st.nextLocal ∧ st'.nextJp = st.nextJp ∧
      st'.lifted = st.lifted ∧ DemandLe st.demand st'.demand := by
  intro r st
  cases r with
  | obj =>
    exact ⟨_, hObj st, rfl, rfl, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
  | w64 =>
    exact ⟨_, hW64 st, rfl, rfl, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
  | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
    exact ⟨st, hOther _ st (by simp) (by simp), rfl, rfl, rfl, DemandLe.refl _⟩

omit [Field F] [DecidableEq F] in
private theorem markRep_step_inv {fMR : Rep → TLowerM Unit} {r : Rep}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fMR r >>= f) st = .ok (a, st'))
    (hObj : ∀ st, fMR .obj st = .ok ((), { st with demand := { st.demand with needObj := true } }))
    (hW64 : ∀ st, fMR .w64 st = .ok ((), { st with demand := { st.demand with needU64Bitwise := true } }))
    (hOther : ∀ r st, r ≠ .obj → r ≠ .w64 → fMR r st = .ok ((), st)) :
    ∃ s1, TStateLe st s1 ∧ s1.nextLocal = st.nextLocal ∧ s1.nextJp = st.nextJp ∧
      f () s1 = .ok (a, st') := by
  obtain ⟨s1, hm, hnl, hnj, hlf, hd⟩ := markRep_poly fMR hObj hW64 hOther r st
  simp only [bind, StateT.bind, Except.bind, hm] at h
  exact ⟨s1, ⟨hnl ▸ Nat.le_refl _, hnj ▸ Nat.le_refl _, hlf, hd⟩, hnl, hnj, h⟩

omit [Field F] [DecidableEq F] in
private theorem forIn_markRep_poly {α : Type} (g : α → Rep)
    (fMR : Rep → TLowerM Unit)
    (hMR : ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.nextLocal = st.nextLocal ∧ st'.nextJp = st.nextJp ∧
      st'.lifted = st.lifted ∧ DemandLe st.demand st'.demand) :
    ∀ (xs : List α) (st : TState),
      ∃ st',
        (forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
          StateT.pure (ForInStep.yield PUnit.unit)) : TLowerM PUnit) st = .ok (PUnit.unit, st') ∧
        st'.nextLocal = st.nextLocal ∧ st'.nextJp = st.nextJp ∧
        st'.lifted = st.lifted ∧ DemandLe st.demand st'.demand
  | [], st => ⟨st, rfl, rfl, rfl, rfl, DemandLe.refl _⟩
  | x :: xs, st => by
    obtain ⟨st1, h1, hnl1, hnj1, hlf1, hd1⟩ := hMR (g x) st
    obtain ⟨st2, h2, hnl2, hnj2, hlf2, hd2⟩ := forIn_markRep_poly g fMR hMR xs st1
    refine ⟨st2, ?_, hnl2.trans hnl1, hnj2.trans hnj1, hlf2.trans hlf1, hd1.trans hd2⟩
    simp only [forIn, List.forIn'_cons, bind, StateT.bind, StateT.pure, Except.bind, h1]
    exact h2

omit [Field F] [DecidableEq F] in
private theorem forIn_markRep_step_inv {β α : Type} {g : β → Rep} {xs : List β}
    {fMR : Rep → TLowerM Unit} {f : PUnit → TLowerM α} {st st' : TState} {a : α}
    (h : ((forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
        StateT.pure (ForInStep.yield PUnit.unit)) : TLowerM PUnit) >>= f) st = .ok (a, st'))
    (hObj : ∀ st, fMR .obj st = .ok ((), { st with demand := { st.demand with needObj := true } }))
    (hW64 : ∀ st, fMR .w64 st = .ok ((), { st with demand := { st.demand with needU64Bitwise := true } }))
    (hOther : ∀ r st, r ≠ .obj → r ≠ .w64 → fMR r st = .ok ((), st)) :
    ∃ s1, TStateLe st s1 ∧ s1.nextLocal = st.nextLocal ∧ s1.nextJp = st.nextJp ∧
      f PUnit.unit s1 = .ok (a, st') := by
  obtain ⟨s1, hm, hnl, hnj, hlf, hd⟩ :=
    forIn_markRep_poly g fMR (markRep_poly fMR hObj hW64 hOther) xs st
  simp only [bind, StateT.bind, Except.bind, hm] at h
  exact ⟨s1, ⟨hnl ▸ Nat.le_refl _, hnj ▸ Nat.le_refl _, hlf, hd⟩, hnl, hnj, h⟩

omit [Field F] [DecidableEq F] in
private theorem ite_tlower_inv {α : Type} {p : Prop} [Decidable p] {t e : TLowerM α}
    {st st' : TState} {a : α}
    (h : (if p then t else e) st = .ok (a, st')) :
    t st = .ok (a, st') ∨ e st = .ok (a, st') := by
  by_cases hp : p
  · left; simpa [hp] using h
  · right; simpa [hp] using h

/-! ### Syntactic No-User-Calls Predicate on `Lower.Expr` -/

/-- Whether an unqualified call target `nm` qualifies to a non-user, non-`$` symbol. -/
def noUserCallName (nm : String) : Bool :=
  !isUserFunQName (qualifyName nm) && (qualifyName nm).toList.head? != some '$'

/-- Syntactic check that `e : Lower.Expr` contains no call targeting `Prog::f*`, `Prog::j*`,
or any `$`-prefixed symbol. -/
def noUserCallsExpr (e : Lower.Expr) : Bool :=
  exprCallsBool noUserCallName e

/-- List-level version of `noUserCallsExpr`. -/
def noUserCallsList (es : List Lower.Expr) : Bool :=
  exprListCallsBool noUserCallName es

/-- Match-arm-level version of `noUserCallsExpr`. -/
def noUserCallsArms (arms : List (Lower.Pat × Lower.Expr)) : Bool :=
  exprArmsCallsBool noUserCallName arms

omit [Field F] [DecidableEq F] in
private theorem exprCallsBool_of_noUserCalls {e : Lower.Expr} (h : noUserCallsExpr e = true) :
    exprCallsBool noUserCallName e = true := h

omit [Field F] [DecidableEq F] in
theorem noUserCallName_of_first_char {nm : String} {c : Char} {rest : List Char}
    (hl : nm.toList = c :: rest)
    (h1 : c ≠ 'f') (h2 : c ≠ 'j') (h3 : c ≠ 'P') (h4 : c ≠ '$')
    (h5 : c ≠ 'm' := by decide) (h6 : c ≠ 'p' := by decide) (h7 : c ≠ 'I' := by decide) :
    noUserCallName nm = true := by
  unfold noUserCallName qualifyName
  split
  · simp [isUserFunQName, isEntryQName, hl, h3, h4, h7]
  · simp [isUserFunQName, isEntryQName, qualified, moduleName, String.toList_append, hl, h1, h2, h5, h6]

omit [Field F] [DecidableEq F] in
private theorem noUserCallName_dataToObjFnName (d : Nat) :
    noUserCallName (dataToObjFnName d) = true := by
  apply noUserCallName_of_first_char (c := 'c')
    (rest := "oerce_d".toList ++ natDigits d ++ "_to_obj".toList)
  · simp [dataToObjFnName, String.toList_ofList]
  all_goals decide

omit [Field F] [DecidableEq F] in
private theorem noUserCallName_objToDataFnName (d : Nat) :
    noUserCallName (objToDataFnName d) = true := by
  apply noUserCallName_of_first_char (c := 'c')
    (rest := "oerce_obj_to_d".toList ++ natDigits d)
  · simp [objToDataFnName, String.toList_ofList]
  all_goals decide

omit [Field F] [DecidableEq F] in
private theorem noUserCallName_subBorrowFnName (ra rb : Rep) :
    noUserCallName (subBorrowFnName ra rb) = true := by
  unfold subBorrowFnName
  split
  · decide
  · split
    · decide
    · split <;> decide

end NoUserCallsAndWrappers

mutual

theorem exprCallsBool_qualifyExpr (p : String → Bool) :
    ∀ (e : Lower.Expr),
      exprCallsBool p (qualifyExpr e) = exprCallsBool (fun nm => p (qualifyName nm)) e
  | .literal _ | .var _ | .global _ _ => by simp [qualifyExpr, exprCallsBool]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp [qualifyExpr, exprCallsBool, exprListCallsBool_qualifyExpr p xs]
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => by
    simp [qualifyExpr, exprCallsBool, exprCallsBool_qualifyExpr p x]
  | .letValue _ x b | .binary _ x b => by
    simp [qualifyExpr, exprCallsBool,
      exprCallsBool_qualifyExpr p x, exprCallsBool_qualifyExpr p b]
  | .call nm _ xs => by
    simp [qualifyExpr, exprCallsBool, exprListCallsBool_qualifyExpr p xs]
  | .matchValue x arms => by
    simp [qualifyExpr, exprCallsBool,
      exprCallsBool_qualifyExpr p x, exprArmsCallsBool_qualifyExpr p arms]
termination_by e => sizeOf e

theorem exprListCallsBool_qualifyExpr (p : String → Bool) :
    ∀ (xs : List Lower.Expr),
      exprListCallsBool p (xs.map qualifyExpr) =
        exprListCallsBool (fun nm => p (qualifyName nm)) xs
  | [] => rfl
  | x :: xs => by
    simp [List.map_cons, exprListCallsBool,
      exprCallsBool_qualifyExpr p x, exprListCallsBool_qualifyExpr p xs]
termination_by xs => sizeOf xs

theorem exprArmsCallsBool_qualifyExpr (p : String → Bool) :
    ∀ (arms : List (Lower.Pat × Lower.Expr)),
      exprArmsCallsBool p (arms.map fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) =
        exprArmsCallsBool (fun nm => p (qualifyName nm)) arms
  | [] => rfl
  | (_, b) :: rest => by
    simp [List.map_cons, exprArmsCallsBool,
      exprCallsBool_qualifyExpr p b, exprArmsCallsBool_qualifyExpr p rest]
termination_by arms => sizeOf arms

end

section NoUserCallsAndWrappers

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem exprCallsSatisfy_of_noUserCalls {e : Lower.Expr} (h : noUserCallsExpr e = true) :
    exprCallsSatisfy (fun c => isUserFunSymbol c = false) [] (qualifyExprF F e) := by
  have hb : exprCallsBool (fun nm => !isUserFunQName nm && nm.toList.head? != some '$')
      (qualifyExprF F e) = true := by
    unfold qualifyExprF
    rw [exprCallsBool_map, exprCallsBool_qualifyExpr]
    exact h
  refine exprCallsSatisfy_of_bool (fun cn cts hcb => ?_) hb
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hcb
  exact isUserFunSymbol_instanceName_false [] cts hcb.1 hcb.2

omit [DecidableEq F] in
theorem exprListCallsSatisfy_of_noUserCalls :
    ∀ {es : List Lower.Expr}, noUserCallsList es = true →
      exprListCallsSatisfy (fun c => isUserFunSymbol c = false) [] (es.map (qualifyExprF F))
  | [], _ => trivial
  | e :: es, h => by
    simp only [noUserCallsList, exprListCallsBool, Bool.and_eq_true] at h
    exact ⟨exprCallsSatisfy_of_noUserCalls h.1, exprListCallsSatisfy_of_noUserCalls h.2⟩

omit [Field F] [DecidableEq F] in
private theorem noUserCallsList_iff :
    ∀ {es : List Lower.Expr}, noUserCallsList es = true ↔ ∀ e ∈ es, noUserCallsExpr e = true
  | [] => by simp [noUserCallsList, exprListCallsBool]
  | e :: es => by
    simp only [noUserCallsList, exprListCallsBool, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp, ← noUserCallsList_iff]
    rfl

omit [Field F] [DecidableEq F] in
private theorem noUserCallsArms_iff :
    ∀ {arms : List (Lower.Pat × Lower.Expr)},
      noUserCallsArms arms = true ↔ ∀ arm ∈ arms, noUserCallsExpr arm.2 = true
  | [] => by simp [noUserCallsArms, exprArmsCallsBool]
  | (_, b) :: rest => by
    simp only [noUserCallsArms, exprArmsCallsBool, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp, ← noUserCallsArms_iff]
    rfl

omit [Field F] [DecidableEq F] in
private theorem noUserCallsArms_append {a b : List (Lower.Pat × Lower.Expr)}
    (ha : noUserCallsArms a = true) (hb : noUserCallsArms b = true) :
    noUserCallsArms (a ++ b) = true := by
  rw [noUserCallsArms_iff] at ha hb ⊢
  intro arm harm
  rcases List.mem_append.mp harm with h1 | h2
  · exact ha arm h1
  · exact hb arm h2

/-- Transfer any `EvalExprN world` derivation whose expression has `noUserCallsExpr e = true`
into `maskBoundWorld world (bindings.map Prod.fst)`. -/
theorem evalExprN_toMaskWorld {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (blw : BoundLoweredWorld P cert sched lp bindings world)
    {d : Nat} {locals : Environment F Nat} {e : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (hnu : noUserCallsExpr e = true)
    (ev : EvalExprN world d [] locals (qualifyExprF F e) h r h') :
    EvalExprN (maskBoundWorld world (bindings.map Prod.fst)) d [] locals
      (qualifyExprF F e) h r h' :=
  evalExprN_transfer_closed
    (SameAuxWorld.symm (sameAuxWorld_maskBoundWorld world (bindings.map Prod.fst)))
    (fun nm a _ hP hp => by
      rw [maskBoundWorld_prepare_of_false world _ (isBoundFunQName_false_of_not_user _ hP)]
      exact hp)
    blw.helpersClosed
    (exprCallsSatisfy_of_noUserCalls hnu)
    ev

/-- Transfer any `EvalArgsN world` derivation whose expressions satisfy `noUserCallsList es = true`
into `maskBoundWorld world (bindings.map Prod.fst)`. -/
theorem evalArgsN_toMaskWorld {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (blw : BoundLoweredWorld P cert sched lp bindings world)
    {d : Nat} {locals : Environment F Nat} {es : List Lower.Expr}
    {h h' : Heap F} {ws : List (SourceValue F)}
    (hnu : noUserCallsList es = true)
    (ev : EvalArgsN world d [] locals (es.map (qualifyExprF F)) h ws h') :
    EvalArgsN (maskBoundWorld world (bindings.map Prod.fst)) d [] locals
      (es.map (qualifyExprF F)) h ws h' :=
  evalArgsN_transfer_closed
    (SameAuxWorld.symm (sameAuxWorld_maskBoundWorld world (bindings.map Prod.fst)))
    (fun nm a _ hP hp => by
      rw [maskBoundWorld_prepare_of_false world _ (isBoundFunQName_false_of_not_user _ hP)]
      exact hp)
    blw.helpersClosed
    (exprListCallsSatisfy_of_noUserCalls hnu)
    ev

/-! ### Structural Characterization of `coerceE` (`CoerceShape`) and `eval_coerceE_bound` -/

/-- Exact syntactic shape of any nat-core `TypedLower.coerceE` wrapping `e1` versus `e2`. -/
private inductive CoerceShape (e1 e2 : Lower.Expr) : Lower.Expr → Lower.Expr → Prop where
  | id : CoerceShape e1 e2 e1 e2
  | checkU8 (tmp : String) :
      CoerceShape e1 e2
        (letE tmp e1 (seqE (callE "check_u8" [vE tmp]) (vE tmp)))
        (letE tmp e2 (seqE (callE "check_u8" [vE tmp]) (vE tmp)))
  | checkU16 (tmp : String) :
      CoerceShape e1 e2
        (letE tmp e1 (seqE (callE "check_u16" [vE tmp]) (vE tmp)))
        (letE tmp e2 (seqE (callE "check_u16" [vE tmp]) (vE tmp)))
  | seqErased : CoerceShape e1 e2 (seqE e1 erasedE) (seqE e2 erasedE)
  | natWrap : CoerceShape e1 e2 (natE e1) (natE e2)
  | dataToObj (d : Nat) :
      CoerceShape e1 e2 (callE (dataToObjFnName d) [e1]) (callE (dataToObjFnName d) [e2])
  | objToData (d : Nat) :
      CoerceShape e1 e2 (callE (objToDataFnName d) [e1]) (callE (objToDataFnName d) [e2])
  | matchTuple :
      CoerceShape e1 e2
        (matchE e1 [(pC "E" [], .tuple [])])
        (matchE e2 [(pC "E" [], .tuple [])])
  | matchNatBind (tmp : String) :
      CoerceShape e1 e2
        (matchE e1 [(pN (.bind tmp), vE tmp)])
        (matchE e2 [(pN (.bind tmp), vE tmp)])
  | matchConstArms (arms : List (Lower.Pat × Lower.Expr))
      (hclosed : ∀ arm ∈ arms, ∃ en cn, arm.2 = .construct en (some []) cn []) :
      CoerceShape e1 e2 (matchE e1 arms) (matchE e2 arms)

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_of_coerceShape {e1 e2 res1 res2 : Lower.Expr}
    (hs : CoerceShape e1 e2 res1 res2) :
    (noUserCallsExpr e1 = true → noUserCallsExpr res1 = true) ∧
    (noUserCallsExpr e2 = true → noUserCallsExpr res2 = true) := by
  cases hs with
  | id => exact ⟨id, id⟩
  | checkU8 _ =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, letE, seqE, callE, vE, exprCallsBool, exprListCallsBool,
        show noUserCallName "check_u8" = true by decide] using h
  | checkU16 _ =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, letE, seqE, callE, vE, exprCallsBool, exprListCallsBool,
        show noUserCallName "check_u16" = true by decide] using h
  | seqErased =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, seqE, erasedE, mk, exprCallsBool, exprListCallsBool] using h
  | natWrap =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, natE, mk, exprCallsBool, exprListCallsBool] using h
  | dataToObj d =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
        noUserCallName_dataToObjFnName d] using h
  | objToData d =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
        noUserCallName_objToDataFnName d] using h
  | matchTuple =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, matchE, exprCallsBool, exprArmsCallsBool, exprListCallsBool] using h
  | matchNatBind _ =>
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, matchE, vE, exprCallsBool, exprArmsCallsBool] using h
  | matchConstArms arms hclosed =>
    have harms : noUserCallsArms arms = true := by
      rw [noUserCallsArms_iff]
      intro arm harm
      obtain ⟨en, cn, heq⟩ := hclosed arm harm
      rw [heq]
      rfl
    constructor <;> intro h <;>
      simpa [noUserCallsExpr, matchE, exprCallsBool, show exprArmsCallsBool noUserCallName arms = true from harms] using h

private def u32ToFieldE (e : Lower.Expr) : Lower.Expr :=
  callE "UInt32::compact_field" [callE "UInt32::compact" [e]]

omit [Field F] [DecidableEq F] in
private theorem mapM_arms_closed {α : Type}
    {f : α → TLowerM (Lower.Pat × Lower.Expr)}
    (hf : ∀ k s0 a s1, f k s0 = .ok (a, s1) → ∃ en cn, a.2 = .construct en (some []) cn []) :
    ∀ {ks : List α} {s0 s1 : TState} {arms : List (Lower.Pat × Lower.Expr)},
      ks.mapM f s0 = .ok (arms, s1) →
      ∀ arm ∈ arms, ∃ en cn, arm.2 = .construct en (some []) cn []
  | [], _, _, _, h => by
    simp only [List.mapM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; intro _ hm; cases hm
  | k :: tl, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨hd, _, hhd, h⟩ := tBind_step_inv h
    obtain ⟨rest, _, htl, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    intro arm hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hf k _ _ _ hhd
    · exact mapM_arms_closed hf htl arm hmem

omit [Field F] [DecidableEq F] in
private theorem coerceE_shape {cx : TCx} {fromR toR : Rep} {e1 e2 res1 : Lower.Expr}
    {st st' : TState}
    (hco : coerceE cx fromR toR e1 st = .ok (res1, st'))
    (hcf : isNatCoreRep fromR = true) (hct : isNatCoreRep toR = true) :
    ∃ res2, coerceE cx fromR toR e2 st = .ok (res2, st') ∧ CoerceShape e1 e2 res1 res2 := by
  unfold coerceE at hco ⊢
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
    obtain ⟨rfl, rfl⟩ := hco
    exact ⟨e2, ⟨rfl, rfl⟩, .id⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco ⊢
    cases fromR <;> cases toR
    all_goals try exact absurd hcf (by decide)
    all_goals try exact absurd hct (by decide)
    all_goals try exact absurd (by decide) heq
    all_goals dsimp only at hco ⊢
    all_goals try exact False.elim (tLift_throw_elim hco (fun x s => by cases x <;> rfl))
    · -- .irr, .obj
      obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨seqE e2 erasedE, tBind_step_eq hm rfl, .seqErased⟩
    · -- .nat a, .nat b
      rename_i a b
      by_cases hab : a ≤ b <;>
        (simp only [hab, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢;
         obtain ⟨rfl, rfl⟩ := hco; exact ⟨e2, ⟨rfl, rfl⟩, .id⟩)
    · -- .nat a, .w8
      rename_i a
      by_cases ha : a ≤ 256
      · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
        obtain ⟨rfl, rfl⟩ := hco; exact ⟨e2, ⟨rfl, rfl⟩, .id⟩
      · simp only [ha, ↓reduceIte] at hco ⊢
        obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
        obtain ⟨tmp, _, hf, hco⟩ := tBind_step_inv hco
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        exact ⟨_, tBind_step_eq hm (tBind_step_eq hf rfl), .checkU8 tmp⟩
    · -- .nat a, .w16
      rename_i a
      by_cases ha : a ≤ 65536
      · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
        obtain ⟨rfl, rfl⟩ := hco; exact ⟨e2, ⟨rfl, rfl⟩, .id⟩
      · simp only [ha, ↓reduceIte] at hco ⊢
        obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
        obtain ⟨tmp, _, hf, hco⟩ := tBind_step_inv hco
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        exact ⟨_, tBind_step_eq hm (tBind_step_eq hf rfl), .checkU16 tmp⟩
    · -- .nat _, .obj
      obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨natE e2, tBind_step_eq hm rfl, .natWrap⟩
    · -- .w8, .nat _
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
      obtain ⟨rfl, rfl⟩ := hco; exact ⟨e2, ⟨rfl, rfl⟩, .id⟩
    · -- .w8, .w16
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
      obtain ⟨rfl, rfl⟩ := hco; exact ⟨e2, ⟨rfl, rfl⟩, .id⟩
    · -- .w8, .obj
      obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨natE e2, tBind_step_eq hm rfl, .natWrap⟩
    · -- .w16, .nat _
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
      obtain ⟨rfl, rfl⟩ := hco; exact ⟨e2, ⟨rfl, rfl⟩, .id⟩
    · -- .w16, .obj
      obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨natE e2, tBind_step_eq hm rfl, .natWrap⟩
    · -- .enum ind, .obj
      rename_i ind
      obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
      cases hen : cx.cert.enum? ind with
      | none =>
        simp only [hen] at hco
        exact False.elim (tLift_throw_elim hco (fun x s => by cases x <;> rfl))
      | some ks =>
        simp only [hen] at hco
        obtain ⟨arms, _, hmap, hco⟩ := tBind_step_inv hco
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hclosed := mapM_arms_closed (fun k _ _ _ hhd => by
          cases hce : cx.ctorEntry? k with
          | none =>
            simp only [hce] at hhd
            exact False.elim (tLift_throw_elim hhd (fun x s => by cases x <;> rfl))
          | some ie =>
            rcases ie with ⟨idx, entry⟩
            simp only [hce, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hhd
            obtain ⟨rfl, _⟩ := hhd
            exact ⟨objName, ctorNameOf idx entry.key, rfl⟩) hmap
        refine ⟨matchE e2 arms, ?_, .matchConstArms arms hclosed⟩
        exact tBind_step_eq hm (tBind_step_eq hmap rfl)
    · -- .data d, .obj
      rename_i d
      by_cases hv : validData cx.P cx.cert d = true
      · simp only [hv, ↓reduceIte] at hco ⊢
        obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨callE (dataToObjFnName d) [e2], tBind_step_eq hm rfl, .dataToObj d⟩
      · have hvf : validData cx.P cx.cert d = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hco
        exact False.elim (tLift_throw_elim hco (fun x s => by cases x <;> rfl))
    · -- .obj, .irr
      obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨matchE e2 [(pC "E" [], .tuple [])], tBind_step_eq hm rfl, .matchTuple⟩
    · -- .obj, .nat _
      obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
      obtain ⟨tmp, _, hf, hco⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact ⟨_, tBind_step_eq hm (tBind_step_eq hf rfl), .matchNatBind tmp⟩
    · -- .obj, .w8
      obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
      obtain ⟨tmp, _, hf, hco⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact ⟨_, tBind_step_eq hm (tBind_step_eq hf rfl), .matchNatBind tmp⟩
    · -- .obj, .w16
      obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
      obtain ⟨tmp, _, hf, hco⟩ := tBind_step_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact ⟨_, tBind_step_eq hm (tBind_step_eq hf rfl), .matchNatBind tmp⟩
    · -- .obj, .enum ind
      rename_i ind
      obtain ⟨_, _, hm, hco⟩ := tBind_step_inv hco
      cases hen : cx.cert.enum? ind with
      | none =>
        simp only [hen] at hco
        exact False.elim (tLift_throw_elim hco (fun x s => by cases x <;> rfl))
      | some ks =>
        simp only [hen] at hco
        obtain ⟨arms, _, hmap, hco⟩ := tBind_step_inv hco
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hclosed := mapM_arms_closed (fun k _ _ _ hhd => by
          cases hce : cx.ctorEntry? k with
          | none =>
            simp only [hce] at hhd
            exact False.elim (tLift_throw_elim hhd (fun x s => by cases x <;> rfl))
          | some ie =>
            rcases ie with ⟨idx, entry⟩
            simp only [hce, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hhd
            obtain ⟨rfl, _⟩ := hhd
            exact ⟨enumName ind, ctorNameOf idx entry.key, rfl⟩) hmap
        refine ⟨matchE e2 arms, ?_, .matchConstArms arms hclosed⟩
        exact tBind_step_eq hm (tBind_step_eq hmap rfl)
    · -- .obj, .data d
      rename_i d
      by_cases hv : validData cx.P cx.cert d = true
      · simp only [hv, ↓reduceIte] at hco ⊢
        obtain ⟨_, _, hm, h1⟩ := tBind_step_inv hco
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨callE (objToDataFnName d) [e2], tBind_step_eq hm rfl, .objToData d⟩
      · have hvf : validData cx.P cx.cert d = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hco
        exact False.elim (tLift_throw_elim hco (fun x s => by cases x <;> rfl))

private theorem eval_split_of_coerceShape {world : World F} {dDepth : Nat}
    {locals : Environment F Nat} {e1 res1 res2 : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (hs : CoerceShape e1 (vE "$bound_val") res1 res2)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res1) h r h') :
    ∃ w0 hm,
      EvalExprN world dDepth [] locals (qualifyExprF F e1) h w0 hm ∧
      EvalExprN world dDepth [] [("$bound_val", w0)] (qualifyExprF F res2) hm r h' := by
  cases hs with
  | id =>
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    exact ⟨r, h', ev, .var (by simp)⟩
  | checkU8 tmp =>
    simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev ⊢
    obtain ⟨w0, hm, evE, ev1⟩ := evalExprN_let_bind_inv ev
    obtain ⟨_, _, evCal, evRet⟩ := evalExprN_let_wildcard_inv ev1
    obtain ⟨_, _, _, hd', evV1, hcal⟩ := evalExprN_call1_inv evCal
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
    obtain ⟨_, rfl⟩ := hl1
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
    obtain ⟨_, rfl⟩ := hl2
    refine ⟨w0, _, evE, ?_⟩
    exact .letValue (input := w0) (bindings := [(tmp, w0)]) (.var (by simp))
      (by simp only [World.matchPattern, matchPatternWith, pure, Except.pure])
      (.letValue (bindings := [])
        (.call hd' (.cons (.var (by simp)) .nil) hcal)
        (by simp only [World.matchPattern, matchPatternWith, pure, Except.pure])
        (.var (by simp)))
  | checkU16 tmp =>
    simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev ⊢
    obtain ⟨w0, hm, evE, ev1⟩ := evalExprN_let_bind_inv ev
    obtain ⟨_, _, evCal, evRet⟩ := evalExprN_let_wildcard_inv ev1
    obtain ⟨_, _, _, hd', evV1, hcal⟩ := evalExprN_call1_inv evCal
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
    obtain ⟨_, rfl⟩ := hl1
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
    obtain ⟨_, rfl⟩ := hl2
    refine ⟨w0, _, evE, ?_⟩
    exact .letValue (input := w0) (bindings := [(tmp, w0)]) (.var (by simp))
      (by simp only [World.matchPattern, matchPatternWith, pure, Except.pure])
      (.letValue (bindings := [])
        (.call hd' (.cons (.var (by simp)) .nil) hcal)
        (by simp only [World.matchPattern, matchPatternWith, pure, Except.pure])
        (.var (by simp)))
  | seqErased =>
    simp only [seqE, erasedE, mk, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev ⊢
    obtain ⟨w0, hm, evE, evEr⟩ := evalExprN_let_wildcard_inv ev
    obtain ⟨_, hargs, rfl⟩ := evalExprN_construct_inv evEr
    cases hargs
    exact ⟨w0, _, evE,
      .letValue (input := w0) (bindings := []) (.var (by simp))
        (by simp only [World.matchPattern, matchPatternWith, pure, Except.pure])
        (.construct .nil)⟩
  | natWrap =>
    simp only [natE, mk, vE, qualifyExprF, qualifyExpr, Option.map_some,
      Aiur.Generic.Expr.map, List.map] at ev ⊢
    obtain ⟨_, hargs, rfl⟩ := evalExprN_construct_inv ev
    cases hargs with
    | cons evE htl =>
      cases htl
      exact ⟨_, _, evE, .construct (.cons (.var (by simp)) .nil)⟩
  | dataToObj _ =>
    simp only [callE, vE, qualifyExprF, qualifyExpr, Option.map_some,
      Aiur.Generic.Expr.map, List.map] at ev ⊢
    obtain ⟨_, w0, hm, hd', evE, hcal⟩ := evalExprN_call1_inv ev
    exact ⟨w0, hm, evE, .call hd' (.cons (.var (by simp)) .nil) hcal⟩
  | objToData _ =>
    simp only [callE, vE, qualifyExprF, qualifyExpr, Option.map_some,
      Aiur.Generic.Expr.map, List.map] at ev ⊢
    obtain ⟨_, w0, hm, hd', evE, hcal⟩ := evalExprN_call1_inv ev
    exact ⟨w0, hm, evE, .call hd' (.cons (.var (by simp)) .nil) hcal⟩
  | matchTuple =>
    simp only [matchE, pC, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
      qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev ⊢
    obtain ⟨w0, hm, _, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
    have ⟨_, hmem⟩ := selectArm_mem hsel
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv evB
    exact ⟨w0, _, evE, .matchValue (.var (by simp)) hsel (.tuple .nil)⟩
  | matchNatBind tmp =>
    simp only [matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
      qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev ⊢
    obtain ⟨w0, hm, _, _, evE, hsel, evB⟩ := evalExprN_match_inv ev
    have hselCopy := hsel
    cases w0 with
    | field _ | tuple _ | ptr _ _ =>
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
        pure, Except.pure] at hselCopy
    | construct en cn args =>
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
        ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hselCopy
      by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
      · simp [hcond] at hselCopy
      · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hcf0] at hselCopy
        simp only [Bool.false_eq_true, ↓reduceIte] at hselCopy
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
        obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
        rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
        simp [matchListWith, matchPatternWith] at hselCopy
        obtain ⟨rfl, rfl⟩ := hselCopy
        obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
        simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
          Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨_, rfl⟩ := hl
        exact ⟨.construct objQName "N" [x], _, evE,
          .matchValue (.var (by simp)) hsel (.var (by simp))⟩
  | matchConstArms arms hclosed =>
    simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
    obtain ⟨pat, hmem⟩ := selectArm_mem hsel
    rw [List.mem_map] at hmem
    obtain ⟨arm1, harm1, hpair1⟩ := hmem
    rw [List.mem_map] at harm1
    obtain ⟨arm0, harm0, rfl⟩ := harm1
    have hbodyEq : body = qualifyExprF F arm0.2 := by
      have := congrArg Prod.snd hpair1
      simpa [qualifyExprF] using this.symm
    obtain ⟨en, cn, harm0Eq⟩ := hclosed arm0 harm0
    rw [harm0Eq] at hbodyEq
    subst hbodyEq
    simp only [qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map_nil] at evB
    obtain ⟨_, hargs, rfl⟩ := evalExprN_construct_inv evB
    cases hargs
    exact ⟨w0, _, evE,
      .matchValue (.var (by simp)) hsel
        (by
          simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := dDepth) (types := [])
              (locals := bs ++ [("$bound_val", w0)]) (name := qualifyName en) (typeArgs := some [])
              (ctor := cn) .nil))⟩

/-- Black-box wrapper around `TypedBackward.eval_coerceE` for a `BoundLoweredWorld`:
`e` itself is evaluated in `world` (allowing calls to bound functions), while the outer
coercion wrapper (including `check_u8`, `check_u16`, and recursive `coerce_d*_to_obj` /
`coerce_obj_to_d*`) is transferred to `blw.toMaskWorld`. -/
theorem eval_coerceE_bound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F) (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hcf : isNatCoreRep fromR = true) (hct : isNatCoreRep toR = true)
    (hdem : DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ TVR P cert (scanFeatures P) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → CoerceTargetOk P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' toR v r ∧ Heap.Extends h h' := by
  obtain ⟨resVar, hcoVar, hshape⟩ := coerceE_shape (e2 := vE "$bound_val") hco hcf hct
  obtain ⟨w0, hm, evE, evVar⟩ := eval_split_of_coerceShape hshape ev
  obtain ⟨v, hQv, htvr0, ext0⟩ := he w0 hm evE
  have hnuVar : noUserCallsExpr resVar = true := (noUserCalls_of_coerceShape hshape).2 rfl
  have evVarMask := evalExprN_toMaskWorld blw hnuVar evVar
  obtain ⟨v', ⟨rfl, _⟩, htvr', ext1⟩ :=
    TypedBackward.eval_coerceE fc blw.toMaskWorld hwf hkeys hnd hdatas hcoVar hcf hct hdem
      evVarMask (Q := fun v' => v' = v ∧ Q v')
      (fun w1 hm1 evV => by
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
        obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
        simp only [List.find?_cons, beq_self_eq_true,
          Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨_, rfl⟩ := hl
        exact ⟨v, ⟨rfl, hQv⟩, htvr0, Heap.Extends.refl _⟩)
      (fun _ ⟨_, hq⟩ => hTarget _ hq)
  exact ⟨v', hQv, htvr', ext0.trans ext1⟩

/-! ### `noUserCallsExpr` for Non-Call Lowering Combinators -/

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_bytesE : ∀ bs, noUserCallsExpr (bytesE bs) = true
  | [] => rfl
  | _ :: tl => by
    simpa [bytesE, Lower.bytesConsE, noUserCallsExpr, exprCallsBool, exprListCallsBool] using
      noUserCalls_bytesE tl

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_coerceE_all {cx : TCx} {fromR toR : Rep} {e res : Lower.Expr}
    {st st' : TState}
    (hco : coerceE cx fromR toR e st = .ok (res, st'))
    (he : noUserCallsExpr e = true) :
    noUserCallsExpr res = true := by
  unfold coerceE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, _⟩ := hco
    exact he
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    have go : ∀ (fL : {α : Type} → Except String α → TLowerM α)
        (fF : TLowerM String) (fM : (Demand → Demand) → TLowerM Unit),
        (match fromR, toR with
        | .nat a, .nat b => (if a ≤ b then pure e else pure e : TLowerM Lower.Expr)
        | .w8, .nat _ | .w8, .w16 => pure e
        | .w16, .nat _ => pure e
        | .nat a, .w8 =>
          if a ≤ 256 then pure e
          else do
            fM fun d => { d with needCheckU56 := true }
            let tmp ← fF
            return letE tmp e (seqE (callE "check_u8" [vE tmp]) (vE tmp))
        | .nat a, .w16 =>
          if a ≤ 65536 then pure e
          else do
            fM fun d => { d with needCheckU16 := true }
            let tmp ← fF
            return letE tmp e (seqE (callE "check_u16" [vE tmp]) (vE tmp))
        | .nat _, .w32 | .w8, .w32 | .w16, .w32 => do
          fM fun d => { d with needU32OfField := true }
          return callE "u32_of_field" [e]
        | .w32, .nat _ | .w32, .w8 | .w32, .w16 => pure (u32ToFieldE e)
        | .nat _, .w64 | .w8, .w64 | .w16, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [e]
        | .w64, .nat _ | .w64, .w8 | .w64, .w16 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::to_field" [e]
        | .w32, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [u32ToFieldE e]
        | .w64, .w32 => do
          fM fun d => { d with needU64Bitwise := true }
          let tmp ← fF
          return letE tmp e <|
            callE "UInt32::from_bytes"
              [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]]
        | .irr, .obj => do fM fun d => { d with needObj := true }; return seqE e erasedE
        | .nat _, .obj | .w8, .obj | .w16, .obj => do
          fM fun d => { d with needObj := true }; return natE e
        | .w32, .obj => do fM fun d => { d with needObj := true }; return natE (u32ToFieldE e)
        | .w64, .obj => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          return natE (callE "UInt64::to_field" [e])
        | .enum ind, .obj => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [], mk nm [])
          return matchE e arms
        | .data d, .obj =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
            return callE (dataToObjFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | .obj, .irr => do fM fun d => { d with needObj := true }; return matchE e [(pC "E" [], .tuple [])]
        | .obj, .nat _ | .obj, .w8 | .obj, .w16 => do
          fM fun d => { d with needObj := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), vE tmp)]
        | .obj, .w32 => do
          fM fun d => { d with needObj := true, needU32OfField := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), callE "u32_of_field" [vE tmp])]
        | .obj, .w64 => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), callE "UInt64::from_field" [vE tmp])]
        | .obj, .enum ind => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (pC nm [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm [])
          return matchE e arms
        | .obj, .data d =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
            return callE (objToDataFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | _, _ => fL (throw s!"unsupported coercion from {reprStr fromR} to {reprStr toR}")) st = .ok (res, st') →
        (∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        noUserCallsExpr res = true := by
      intro fL fF fM h0 hfL hfF hfM
      have hU32Field : noUserCallsExpr (u32ToFieldE e) = true := by
        simpa [u32ToFieldE, noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt32::compact_field" = true by decide,
          show noUserCallName "UInt32::compact" = true by decide] using he
      have hmapArms : ∀ (mkArm : Nat → Lam.CtorInfo → Lower.Pat × Lower.Expr)
          (hmk : ∀ idx entry, noUserCallsExpr (mkArm idx entry).2 = true)
          (msg : String) {ls : List CtorKey} {s0 sEnd : TState} {arms : List (Lower.Pat × Lower.Expr)},
          ls.mapM (m := TLowerM) (fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw msg)
            return mkArm idx entry) s0 = .ok (arms, sEnd) →
          noUserCallsArms arms = true := by
        intro mkArm hmk msg ls
        induction ls with
        | nil =>
          intro s0 sEnd arms hm
          simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at hm
          obtain ⟨rfl, _⟩ := hm; rfl
        | cons k tl ih =>
          intro s0 sEnd arms hm
          rw [List.mapM_cons] at hm
          obtain ⟨_, _, hhd, hm⟩ := tBind_step_inv hm
          obtain ⟨_, _, htl, hm⟩ := tBind_step_inv hm
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, _⟩ := hm
          cases hce : cx.ctorEntry? k with
          | none => simp [hce, hfL, throw, throwThe, MonadExceptOf.throw] at hhd
          | some ie =>
            rcases ie with ⟨idx, entry⟩
            simp [hce, pure, StateT.pure, Except.pure] at hhd
            obtain ⟨rfl, _⟩ := hhd
            simp only [noUserCallsArms, exprArmsCallsBool, Bool.and_eq_true]
            exact ⟨hmk idx entry, ih htl⟩
      cases fromR <;> cases toR
      all_goals try (simp [hfL, throw, throwThe, MonadExceptOf.throw] at h0; done)
      · -- .irr, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, seqE, erasedE, mk, exprCallsBool, exprListCallsBool] using he
      · -- .nat a, .nat b
        rcases ite_tlower_inv h0 with h1 | h1 <;>
          (simp [pure, StateT.pure, Except.pure] at h1; obtain ⟨rfl, _⟩ := h1; exact he)
      · -- .nat a, .w8
        rcases ite_tlower_inv h0 with h1 | h1
        · simp [pure, StateT.pure, Except.pure] at h1; obtain ⟨rfl, _⟩ := h1; exact he
        · simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF] at h1
          obtain ⟨rfl, _⟩ := h1
          simpa [noUserCallsExpr, letE, seqE, callE, vE, exprCallsBool, exprListCallsBool,
            show noUserCallName "check_u8" = true by decide] using he
      · -- .nat a, .w16
        rcases ite_tlower_inv h0 with h1 | h1
        · simp [pure, StateT.pure, Except.pure] at h1; obtain ⟨rfl, _⟩ := h1; exact he
        · simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF] at h1
          obtain ⟨rfl, _⟩ := h1
          simpa [noUserCallsExpr, letE, seqE, callE, vE, exprCallsBool, exprListCallsBool,
            show noUserCallName "check_u16" = true by decide] using he
      · -- .nat _, .w32
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "u32_of_field" = true by decide] using he
      · -- .nat _, .w64
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::from_field" = true by decide] using he
      · -- .nat _, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, natE, mk, exprCallsBool, exprListCallsBool] using he
      · -- .w8, .nat _
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0; exact he
      · -- .w8, .w16
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0; exact he
      · -- .w8, .w32
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "u32_of_field" = true by decide] using he
      · -- .w8, .w64
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::from_field" = true by decide] using he
      · -- .w8, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, natE, mk, exprCallsBool, exprListCallsBool] using he
      · -- .w16, .nat _
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0; exact he
      · -- .w16, .w32
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "u32_of_field" = true by decide] using he
      · -- .w16, .w64
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::from_field" = true by decide] using he
      · -- .w16, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, natE, mk, exprCallsBool, exprListCallsBool] using he
      · -- .w32, .nat _
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0; exact hU32Field
      · -- .w32, .w8
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0; exact hU32Field
      · -- .w32, .w16
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0; exact hU32Field
      · -- .w32, .w64
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::from_field" = true by decide] using hU32Field
      · -- .w32, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, natE, mk, exprCallsBool, exprListCallsBool] using hU32Field
      · -- .w64, .nat _
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::to_field" = true by decide] using he
      · -- .w64, .w8
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::to_field" = true by decide] using he
      · -- .w64, .w16
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::to_field" = true by decide] using he
      · -- .w64, .w32
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, letE, callE, vE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt32::from_bytes" = true by decide] using he
      · -- .w64, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, natE, mk, callE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::to_field" = true by decide] using he
      · -- .enum ind, .obj
        rename_i ind
        obtain ⟨_, _, hfm, h0⟩ := tBind_step_inv h0
        rw [hfM] at hfm
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfm
        obtain ⟨_, rfl⟩ := hfm
        cases hen : cx.cert.enum? ind with
        | none => simp [hen, hfL, throw, throwThe, MonadExceptOf.throw] at h0
        | some ks =>
          simp only [hen] at h0
          obtain ⟨arms, _, hmap, h0⟩ := tBind_step_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          have ha := hmapArms (fun idx entry =>
            (Aiur.Generic.Pattern.construct (.named (enumName ind) [])
              (ctorNameOf idx entry.key) [], mk (ctorNameOf idx entry.key) []))
            (fun _ _ => rfl) "coerce enum: missing ctor" hmap
          simpa [noUserCallsExpr, matchE, exprCallsBool,
            show exprArmsCallsBool noUserCallName arms = true from ha] using he
      · -- .data d, .obj
        rename_i d
        rcases ite_tlower_inv h0 with h1 | h1
        · simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at h1
          obtain ⟨rfl, _⟩ := h1
          simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
            noUserCallName_dataToObjFnName d] using he
        · simp [hfL, throw, throwThe, MonadExceptOf.throw] at h1
      · -- .obj, .irr
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, matchE, exprCallsBool, exprArmsCallsBool, exprListCallsBool] using he
      · -- .obj, .nat _
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, matchE, vE, exprCallsBool, exprArmsCallsBool] using he
      · -- .obj, .w8
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, matchE, vE, exprCallsBool, exprArmsCallsBool] using he
      · -- .obj, .w16
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, matchE, vE, exprCallsBool, exprArmsCallsBool] using he
      · -- .obj, .w32
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, matchE, callE, vE, exprCallsBool, exprArmsCallsBool,
          exprListCallsBool, show noUserCallName "u32_of_field" = true by decide] using he
      · -- .obj, .w64
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, _⟩ := h0
        simpa [noUserCallsExpr, matchE, callE, vE, exprCallsBool, exprArmsCallsBool,
          exprListCallsBool, show noUserCallName "UInt64::from_field" = true by decide] using he
      · -- .obj, .enum ind
        rename_i ind
        obtain ⟨_, _, hfm, h0⟩ := tBind_step_inv h0
        rw [hfM] at hfm
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfm
        obtain ⟨_, rfl⟩ := hfm
        cases hen : cx.cert.enum? ind with
        | none => simp [hen, hfL, throw, throwThe, MonadExceptOf.throw] at h0
        | some ks =>
          simp only [hen] at h0
          obtain ⟨arms, _, hmap, h0⟩ := tBind_step_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          have ha := hmapArms (fun idx entry =>
            (pC (ctorNameOf idx entry.key) [],
              Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx entry.key) []))
            (fun _ _ => rfl) "coerce obj→enum: missing ctor" hmap
          simpa [noUserCallsExpr, matchE, exprCallsBool,
            show exprArmsCallsBool noUserCallName arms = true from ha] using he
      · -- .obj, .data d
        rename_i d
        rcases ite_tlower_inv h0 with h1 | h1
        · simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at h1
          obtain ⟨rfl, _⟩ := h1
          simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
            noUserCallName_objToDataFnName d] using he
        · simp [hfL, throw, throwThe, MonadExceptOf.throw] at h1
    exact go _ _ _ hco (fun x s => by cases x <;> rfl) (fun _ => rfl) (fun _ _ => rfl)

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tArgRaw {cx : TCx} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr} {r : Rep}
    (h : tArgRaw cx vm a st = .ok ((e, r), st')) :
    noUserCallsExpr e = true := by
  cases a with
  | var x =>
    unfold tArgRaw at h
    cases hlk : vm.lookup x with
    | none => simp only [hlk] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some p =>
      simp [hlk, pure, StateT.pure, Except.pure] at h
      obtain ⟨⟨rfl, _⟩, _⟩ := h; rfl
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgRaw at h
      rcases ite_tlower_inv h with h1 | h1
      · simp [pure, StateT.pure, Except.pure] at h1; obtain ⟨⟨rfl, _⟩, _⟩ := h1; rfl
      · exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
    | str s =>
      unfold tArgRaw at h
      obtain ⟨_, _, _, h⟩ := tBind_step_inv h
      simp [pure, StateT.pure, Except.pure] at h
      obtain ⟨⟨rfl, _⟩, _⟩ := h
      simpa [strE, mk, noUserCallsExpr, exprCallsBool, exprListCallsBool] using
        noUserCalls_bytesE s.toUTF8.toList
  | erased =>
    simp [tArgRaw, pure, StateT.pure, Except.pure] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h; rfl

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tArgE {cx : TCx} {vm : TVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    (h : tArgE cx vm a target st = .ok (e, st')) :
    noUserCallsExpr e = true := by
  unfold tArgE at h
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | w64 =>
        rcases ite_tlower_inv h with h1 | h1
        · obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
          simp [pure, StateT.pure, Except.pure] at h1
          obtain ⟨rfl, _⟩ := h1
          simp [u64LitExpr, noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
            show noUserCallName "UInt64::from_fields" = true by decide]
        · exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        obtain ⟨⟨_, _⟩, _, hraw, hco⟩ := tBind_step_inv h
        exact noUserCalls_coerceE_all hco (noUserCalls_tArgRaw hraw)
    | str _ =>
      obtain ⟨⟨_, _⟩, _, hraw, hco⟩ := tBind_step_inv h
      exact noUserCalls_coerceE_all hco (noUserCalls_tArgRaw hraw)
  | var _ | erased =>
    obtain ⟨⟨_, _⟩, _, hraw, hco⟩ := tBind_step_inv h
    exact noUserCalls_coerceE_all hco (noUserCalls_tArgRaw hraw)

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tArgEs {cx : TCx} {vm : TVarMap} :
    ∀ {ls : List (Arg × Rep)} {st st' : TState} {es : List Lower.Expr},
      (ls.mapM (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) st = .ok (es, st') →
      noUserCallsList es = true
  | [], _, _, _, h => by
    simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | (a, pr) :: tl, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    obtain ⟨_, _, htl, h⟩ := tBind_step_inv h
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, _⟩ := h
    simp only [noUserCallsList, exprListCallsBool, Bool.and_eq_true]
    exact ⟨noUserCalls_tArgE ha, noUserCalls_tArgEs htl⟩

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tTrapE
    {fTrap : TCx → Rep → String → TLowerM Lower.Expr}
    {cx : TCx} {r : Rep} {msg : String} {st st' : TState} {e : Lower.Expr}
    (h : fTrap cx r msg st = .ok (e, st'))
    {fDummy : Nat → TCx → Rep → TLowerM Lower.Expr}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hTrap : ∀ cx r msg, fTrap cx r msg =
      (fDummy (cx.cert.datas.length + 2) cx r >>= fun dv =>
        pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)))
    (hDef : ∀ fuel cx r, fDummy fuel cx r =
      match r with
      | .irr => pure (.tuple [])
      | .nat _ | .w8 | .w16 => pure (litE 0)
      | .w32 => pure (callE "UInt32::from_field" [litE 0])
      | .w64 => do fM fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
      | .enum ind => do
        let some (k :: _) := cx.cert.enum? ind | fL (throw s!"dummy: empty enum {ind}")
        let some (idx, e) := cx.ctorEntry? k | fL (throw "dummy: missing enum ctor")
        pure (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [])
      | .data d =>
        match fuel with
        | 0 => fL (throw s!"dummy: data {d} exceeded depth")
        | fuel' + 1 => do
          let some D := cx.cert.data? d | fL (throw s!"dummy: missing data {d}")
          let some (k, fl) := D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d)
            | fL (throw s!"dummy: data {d} has no base constructor")
          let some (idx, e) := cx.ctorEntry? k | fL (throw "dummy: missing data ctor")
          let args ← fl.mapM fun s => do
            let fr := cx.rep s
            let dv ← fDummy fuel' cx fr
            pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store dv else dv)
          let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
          pure (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node)
      | .obj => do fM fun d => { d with needObj := true }; pure erasedE)
    (hfL : ∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) :
    isTrapExpr e ∧ noUserCallsExpr e = true := by
  have hDummy : ∀ fuel cx r st st' dv, fDummy fuel cx r st = .ok (dv, st') → noUserCallsExpr dv = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro cx r st st' dv hd
      rw [hDef] at hd
      cases r with
      | irr | nat _ | w8 | w16 =>
        simp [pure, StateT.pure, Except.pure] at hd; obtain ⟨rfl, _⟩ := hd; rfl
      | w32 =>
        simp [pure, StateT.pure, Except.pure] at hd; obtain ⟨rfl, _⟩ := hd
        simp [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt32::from_field" = true by decide]
      | w64 =>
        simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at hd
        obtain ⟨rfl, _⟩ := hd
        simp [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::from_field" = true by decide]
      | «enum» ind =>
        cases h1 : cx.cert.enum? ind with
        | none => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
        | some ks =>
          cases ks with
          | nil => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
          | cons k _ =>
            cases h2 : cx.ctorEntry? k with
            | none => simp [h1, h2, hfL, throw, throwThe, MonadExceptOf.throw] at hd
            | some ie =>
              simp [h1, h2, pure, StateT.pure, Except.pure] at hd
              obtain ⟨rfl, _⟩ := hd; rfl
      | data d =>
        simp [hfL, throw, throwThe, MonadExceptOf.throw] at hd
      | obj =>
        simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at hd
        obtain ⟨rfl, _⟩ := hd; rfl
    | succ fuel' ih =>
      intro cx r st st' dv hd
      rw [hDef] at hd
      cases r with
      | irr | nat _ | w8 | w16 =>
        simp [pure, StateT.pure, Except.pure] at hd; obtain ⟨rfl, _⟩ := hd; rfl
      | w32 =>
        simp [pure, StateT.pure, Except.pure] at hd; obtain ⟨rfl, _⟩ := hd
        simp [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt32::from_field" = true by decide]
      | w64 =>
        simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at hd
        obtain ⟨rfl, _⟩ := hd
        simp [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
          show noUserCallName "UInt64::from_field" = true by decide]
      | «enum» ind =>
        cases h1 : cx.cert.enum? ind with
        | none => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
        | some ks =>
          cases ks with
          | nil => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
          | cons k _ =>
            cases h2 : cx.ctorEntry? k with
            | none => simp [h1, h2, hfL, throw, throwThe, MonadExceptOf.throw] at hd
            | some ie =>
              simp [h1, h2, pure, StateT.pure, Except.pure] at hd
              obtain ⟨rfl, _⟩ := hd; rfl
      | obj =>
        simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at hd
        obtain ⟨rfl, _⟩ := hd; rfl
      | data d =>
        cases h1 : cx.cert.data? d with
        | none => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
        | some D =>
          simp only [h1] at hd
          cases h2 : D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d) with
          | none => simp [h2, hfL, throw, throwThe, MonadExceptOf.throw] at hd
          | some kf =>
            rcases kf with ⟨k, fl⟩
            simp only [h2] at hd
            cases h3 : cx.ctorEntry? k with
            | none => simp [h3, hfL, throw, throwThe, MonadExceptOf.throw] at hd
            | some _ =>
              simp only [h3] at hd
              obtain ⟨args, _, hmap, hd⟩ := tBind_step_inv hd
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, _⟩ := hd
              have hargs : noUserCallsList args = true := by
                have haux : ∀ {ls : List Shape} {s0 sEnd : TState} {as : List Lower.Expr},
                    ls.mapM (m := TLowerM) (fun s => do
                      let fr := cx.rep s
                      let dv0 ← fDummy fuel' cx fr
                      pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store dv0 else dv0))
                      s0 = .ok (as, sEnd) →
                    noUserCallsList as = true := by
                  intro ls
                  induction ls with
                  | nil =>
                    intro s0 sEnd as hm
                    simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at hm
                    obtain ⟨rfl, _⟩ := hm; rfl
                  | cons s tl ihL =>
                    intro s0 sEnd as hm
                    rw [List.mapM_cons] at hm
                    obtain ⟨_, _, ha1, hm⟩ := tBind_step_inv hm
                    obtain ⟨_, _, htl, hm⟩ := tBind_step_inv hm
                    simp [pure, StateT.pure, Except.pure] at hm
                    obtain ⟨rfl, _⟩ := hm
                    obtain ⟨dv0, _, hdv0, ha1⟩ := tBind_step_inv ha1
                    simp [pure, StateT.pure, Except.pure] at ha1
                    obtain ⟨rfl, _⟩ := ha1
                    have hnu0 := ih cx (cx.rep s) _ _ _ hdv0
                    have hnuA : noUserCallsExpr (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep s) = true
                        then Aiur.Generic.Expr.store dv0 else dv0) = true := by
                      split <;> exact hnu0
                    simp only [noUserCallsList, exprListCallsBool, Bool.and_eq_true]
                    exact ⟨hnuA, ihL htl⟩
                exact haux hmap
              split <;> exact hargs
  rw [hTrap] at h
  obtain ⟨dv, _, hdv, h⟩ := tBind_step_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, _⟩ := h
  exact ⟨⟨msg, dv, rfl⟩,
    by simpa [noUserCallsExpr, seqE, litE, exprCallsBool, exprListCallsBool] using
      hDummy _ _ _ _ _ _ hdv⟩

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_stepDownNat
    {fStep : TCx → OffMap → Var → String → Rep → Rep → TLowerM (Lower.Expr × Option (String × Nat))}
    {cx : TCx} {offs : OffMap} {x : Var} {nx : String} {rx target : Rep}
    {st st' : TState} {e : Lower.Expr} {off? : Option (String × Nat)}
    (h : fStep cx offs x nx rx target st = .ok ((e, off?), st'))
    (hDef : ∀ cx offs x nx rx target, fStep cx offs x nx rx target =
      match offs.lookup x with
      | some (baseNm, d) =>
        if d < 256 then do
          let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE baseNm) (litE (d + 1)))
          return (e, match target with | .nat _ => some (baseNm, d + 1) | _ => none)
        else do
          let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
          return (e, match target with | .nat _ => some (nx, 1) | _ => none)
      | none => do
        let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
        return (e, match target with | .nat _ => some (nx, 1) | _ => none)) :
    noUserCallsExpr e = true := by
  rw [hDef] at h
  cases hlk : offs.lookup x with
  | none =>
    simp only [hlk] at h
    obtain ⟨_, _, hco, h⟩ := tBind_step_inv h
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h
    exact noUserCalls_coerceE_all hco rfl
  | some bd =>
    rcases bd with ⟨_, _⟩
    simp only [hlk] at h
    rcases ite_tlower_inv h with h1 | h1 <;>
      (obtain ⟨_, _, hco, h1⟩ := tBind_step_inv h1;
       simp [pure, StateT.pure, Except.pure] at h1;
       obtain ⟨⟨rfl, _⟩, _⟩ := h1;
       exact noUserCalls_coerceE_all hco rfl)

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tDivModE {isMod : Bool} {cx : TCx} {vm : TVarMap}
    {a b : Arg} {target : Rep} {st st' : TState} {e : Lower.Expr}
    (h : tDivModE isMod cx vm a b target st = .ok (e, st')) :
    noUserCallsExpr e = true := by
  unfold tDivModE at h
  obtain ⟨⟨_, ra⟩, _, hrawA, h⟩ := tBind_step_inv h
  obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
  have hxa : noUserCallsExpr xa = true := noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA)
  cases b with
  | lit l =>
    cases l with
    | nat _ =>
      rcases ite_tlower_inv h with h1 | h1
      · rcases ite_tlower_inv h1 with h2 | h2
        · rcases ite_tlower_inv h2 with h3 | h3
          · exact noUserCalls_coerceE_all h3 (by simpa [noUserCallsExpr, seqE, litE, exprCallsBool] using hxa)
          · exact noUserCalls_coerceE_all h3 hxa
        · rcases ite_tlower_inv h2 with h3 | h3
          · obtain ⟨_, _, _, h3⟩ := tBind_step_inv h3
            exact noUserCalls_coerceE_all h3 (by
              simpa [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
                show noUserCallName "divmod_u8" = true by decide] using hxa)
          · rcases ite_tlower_inv h3 with h4 | h4
            · obtain ⟨_, _, _, h4⟩ := tBind_step_inv h4
              exact noUserCalls_coerceE_all h4 (by
                simpa [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
                  show noUserCallName "divmod_256_56" = true by decide] using hxa)
            · rcases ite_tlower_inv h4 with h5 | h5
              · obtain ⟨_, _, _, h5⟩ := tBind_step_inv h5
                exact noUserCalls_coerceE_all h5 (by
                  simpa [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
                    show noUserCallName "divmod_small_56" = true by decide] using hxa)
              · obtain ⟨_, _, _, h5⟩ := tBind_step_inv h5
                exact noUserCalls_coerceE_all h5 (by
                  simpa [noUserCallsExpr, callE, litE, exprCallsBool, exprListCallsBool,
                    show noUserCallName "divmod_56" = true by decide] using hxa)
      · obtain ⟨⟨_, _⟩, _, hrawB, h1⟩ := tBind_step_inv h1
        obtain ⟨xb, _, hcoB, h1⟩ := tBind_step_inv h1
        have hxb : noUserCallsExpr xb = true := noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)
        obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
        obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
        obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
        apply noUserCalls_coerceE_all h1
        cases isMod <;>
          simp [noUserCallsExpr, letE, matchE, callE, vE, litE, exprCallsBool, exprListCallsBool,
            exprArmsCallsBool, exprCallsBool_of_noUserCalls hxa, exprCallsBool_of_noUserCalls hxb,
            show noUserCallName "divmod_56" = true by decide]
    | str _ =>
      obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
      obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
      have hxb : noUserCallsExpr xb = true := noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)
      obtain ⟨_, _, _, h⟩ := tBind_step_inv h
      obtain ⟨_, _, _, h⟩ := tBind_step_inv h
      obtain ⟨_, _, _, h⟩ := tBind_step_inv h
      apply noUserCalls_coerceE_all h
      cases isMod <;> (
        simp only [noUserCallsExpr, letE, matchE, callE, vE, litE, exprCallsBool, exprListCallsBool,
          exprArmsCallsBool, exprCallsBool_of_noUserCalls hxa, exprCallsBool_of_noUserCalls hxb,
          Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        split
        · decide
        · split <;> decide)
  | var _ | erased =>
    obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
    obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
    have hxb : noUserCallsExpr xb = true := noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    apply noUserCalls_coerceE_all h
    cases isMod <;> (
      simp only [noUserCallsExpr, letE, matchE, callE, vE, litE, exprCallsBool, exprListCallsBool,
        exprArmsCallsBool, exprCallsBool_of_noUserCalls hxa, exprCallsBool_of_noUserCalls hxb,
        Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      split
      · decide
      · split <;> decide)

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_wrapBool
    {fWrap : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
    {cx : TCx} {condExpr res : Lower.Expr} {target : Rep} {st st' : TState}
    (h : fWrap cx condExpr target st = .ok (res, st'))
    (hcond : noUserCallsExpr condExpr = true)
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hDef : ∀ cx condExpr target, fWrap cx condExpr target =
      match target with
      | .enum ind =>
        match cx.boolEnum? with
        | some (bind, tt, ff) =>
          if bind == ind then
            pure (matchE condExpr
              [(.literal 0, .construct (enumName ind) (some []) ff []),
               (.wildcard, .construct (enumName ind) (some []) tt [])])
          else fL (throw "wrapBool: enum mismatch")
        | none => fL (throw "wrapBool: Bool enum missing")
      | .obj => do
        fM fun d => { d with needObj := true }
        let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
          | fL (throw "wrapBool: Bool pins missing")
        pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
      | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}"))
    (hfL : ∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) :
    noUserCallsExpr res = true := by
  rw [hDef] at h
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at h
    | some _ =>
      simp only [hbe] at h
      rcases ite_tlower_inv h with h1 | h1
      · simp [pure, StateT.pure, Except.pure] at h1
        obtain ⟨rfl, _⟩ := h1
        simpa [noUserCallsExpr, matchE, exprCallsBool, exprArmsCallsBool, exprListCallsBool] using hcond
      · simp [hfL, throw, throwThe, MonadExceptOf.throw] at h1
  | obj =>
    simp only [bind, StateT.bind, Except.bind, hfM] at h
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at h
    | some _ =>
      simp [hbn, pure, StateT.pure, Except.pure] at h
      obtain ⟨rfl, _⟩ := h
      simpa [noUserCallsExpr, matchE, mk, exprCallsBool, exprArmsCallsBool, exprListCallsBool] using hcond
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    simp [hfL, throw, throwThe, MonadExceptOf.throw] at h

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_constSubMatch (fCS : Lower.Expr → Nat → Lower.Expr)
    (hDef : ∀ x k, fCS x k = constSubMatchE x k)
    (xExpr : Lower.Expr) (k : Nat)
    (hx : noUserCallsExpr xExpr = true) :
    noUserCallsExpr (fCS xExpr k) = true := by
  rw [hDef]
  unfold constSubMatchE
  simp only [noUserCallsExpr, matchE, exprCallsBool, Bool.and_eq_true]
  refine ⟨hx, ?_⟩
  change noUserCallsArms (((List.range k).map fun i => (.literal i, litE 0)) ++
    [(.wildcard, subE xExpr (litE k))]) = true
  apply noUserCallsArms_append
  · rw [noUserCallsArms_iff]
    intro arm harm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp harm
    rfl
  · simpa [noUserCallsArms, exprArmsCallsBool, subE, litE, noUserCallsExpr, exprCallsBool] using hx

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_boolPairExpr
    {cx : TCx} {target : Rep} {ttE ffE : Lower.Expr} {st st' : TState}
    (h : boolPairExpr cx target st = .ok ((ttE, ffE), st')) :
    noUserCallsExpr ttE = true ∧ noUserCallsExpr ffE = true := by
  unfold boolPairExpr at h
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none =>
      simp only [hbe] at h
      exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some _ =>
      simp only [hbe] at h
      rcases ite_tlower_inv h with h1 | h1
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨⟨rfl, rfl⟩, _⟩ := h1
        exact ⟨rfl, rfl⟩
      · exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
  | obj =>
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none =>
      simp only [hbn] at h
      exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some _ =>
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
      exact ⟨by simp [noUserCallsExpr, mk, exprCallsBool, exprListCallsBool],
             by simp [noUserCallsExpr, mk, exprCallsBool, exprListCallsBool]⟩
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    dsimp only at h
    exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_constCmpExpr {xExpr hitE missE : Lower.Expr} {bound : Nat}
    (hx : noUserCallsExpr xExpr = true)
    (hh : noUserCallsExpr hitE = true)
    (hm : noUserCallsExpr missE = true) :
    noUserCallsExpr (constCmpExpr xExpr bound hitE missE) = true := by
  unfold constCmpExpr
  split
  · simpa [noUserCallsExpr, seqE, exprCallsBool, Bool.and_eq_true] using ⟨hx, hm⟩
  · simp only [noUserCallsExpr, matchE, exprCallsBool, Bool.and_eq_true]
    refine ⟨hx, ?_⟩
    change noUserCallsArms (((List.range bound).map fun i => (.literal i, hitE)) ++
      [(.wildcard, missE)]) = true
    apply noUserCallsArms_append
    · rw [noUserCallsArms_iff]
      intro arm harm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp harm
      exact hh
    · simpa [noUserCallsArms, exprArmsCallsBool, noUserCallsExpr] using hm

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tPrimE {cx : TCx} {vm : TVarMap} {op : Prim} {as : List Arg}
    {target : Rep} {st st' : TState} {e : Lower.Expr}
    (hnoW : op.isWord = false)
    (h : tPrimE cx vm op as target st = .ok (e, st')) :
    noUserCallsExpr e = true := by
  cases op with
  | word _ _ => simp [Prim.isWord] at hnoW
  | arr _ =>
    unfold tPrimE at h
    dsimp only at h
    exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
  | natPred =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | _⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, _⟩, _, hraw, h⟩ := tBind_step_inv h
    obtain ⟨xf, _, hco1, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    have hxf := noUserCalls_coerceE_all hco1 (noUserCalls_tArgRaw hraw)
    exact noUserCalls_coerceE_all h (by
      simpa [noUserCallsExpr, letE, matchE, vE, litE, subE, exprCallsBool, exprArmsCallsBool] using hxf)
  | natAdd =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, _⟩, _, hrawA, h⟩ := tBind_step_inv h
    obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
    obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
    obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
    have hxa := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA))
    have hxb := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB))
    rcases ite_tlower_inv h with h1 | h1
    · exact noUserCalls_coerceE_all h1 (by simp [noUserCallsExpr, addE, exprCallsBool, hxa, hxb])
    · rcases ite_tlower_inv h1 with h2 | h2
      · exact noUserCalls_coerceE_all h2 (by simp [noUserCallsExpr, addE, exprCallsBool, hxa, hxb])
      · rcases ite_tlower_inv h2 with h3 | h3
        · obtain ⟨_, _, _, h3⟩ := tBind_step_inv h3
          exact noUserCalls_coerceE_all h3 (by
            simp [noUserCallsExpr, letE, addE, seqE, litE, subE, vE, exprCallsBool, hxa, hxb])
        · obtain ⟨_, _, _, h3⟩ := tBind_step_inv h3
          obtain ⟨_, _, _, h3⟩ := tBind_step_inv h3
          exact noUserCalls_coerceE_all h3 (by
            simp [noUserCallsExpr, letE, addE, seqE, callE, vE, exprCallsBool, exprListCallsBool,
              hxa, hxb, show noUserCallName "check_u56" = true by decide])
  | natSub =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, ra⟩, _, hrawA, h⟩ := tBind_step_inv h
    obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
    have hxa := noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA)
    have hFallback : ∀ {s0 : TState} (mMark : TLowerM Unit),
        (do
          let (eb, rb) ← tArgRaw cx vm b
          let xb ← coerceE cx rb (.nat natLimit) eb
          mMark
          let sbName := subBorrowFnName ra rb
          coerceE cx (.nat ra.fieldBound) target (.project (callE sbName [xa, xb]) 0)) s0 = .ok (e, st') →
        noUserCallsExpr e = true := by
      intro s0 _ h1
      obtain ⟨⟨_, rb⟩, _, hrawB, h1⟩ := tBind_step_inv h1
      obtain ⟨xb, _, hcoB, h1⟩ := tBind_step_inv h1
      have hxb := noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)
      obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
      exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          exprCallsBool_of_noUserCalls hxa, exprCallsBool_of_noUserCalls hxb,
          noUserCallName_subBorrowFnName ra rb])
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        cases k with
        | zero => exact noUserCalls_coerceE_all h hxa
        | succ k' =>
          rcases ite_tlower_inv h with h1 | h1
          · obtain ⟨tmp, _, _, h1⟩ := tBind_step_inv h1
            apply noUserCalls_coerceE_all h1
            simp only [noUserCallsExpr, letE, exprCallsBool, Bool.and_eq_true]
            exact ⟨exprCallsBool_of_noUserCalls hxa,
              exprCallsBool_of_noUserCalls (noUserCalls_constSubMatch _ (fun _ _ => rfl) (vE tmp) (k' + 1) rfl)⟩
          · exact hFallback _ h1
      | str _ => exact hFallback _ h
    | var _ | erased => exact hFallback _ h
  | natMul =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, _⟩, _, hrawA, h⟩ := tBind_step_inv h
    obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
    obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
    obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
    have hxa := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA))
    have hxb := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB))
    rcases ite_tlower_inv h with h1 | h1
    · exact noUserCalls_coerceE_all h1 (by simp [noUserCallsExpr, mulE, exprCallsBool, hxa, hxb])
    · obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
      exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "mul_56" = true by decide])
  | natDiv =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    exact noUserCalls_tDivModE h
  | natMod =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    exact noUserCalls_tDivModE h
  | natPow =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    obtain ⟨_, _, hb, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    exact noUserCalls_coerceE_all h (by
      simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
        show noUserCallName "pow_56" = true by decide])
  | natGcd =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    obtain ⟨_, _, hb, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    exact noUserCalls_coerceE_all h (by
      simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
        show noUserCallName "gcd_56" = true by decide])
  | natShl =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    obtain ⟨_, _, hb, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    exact noUserCalls_coerceE_all h (by
      simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
        show noUserCallName "shl_56" = true by decide])
  | natShr =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    obtain ⟨_, _, hb, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    exact noUserCalls_coerceE_all h (by
      simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
        exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
        show noUserCallName "shr_56" = true by decide])
  | natBeq =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    rcases ite_tlower_inv h with h1 | h1
    · obtain ⟨_, _, ha, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, hb, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
      exact noUserCalls_wrapBool h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
          show noUserCallName "UInt64::eq" = true by decide])
        (fun _ _ _ => rfl) (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
    · obtain ⟨_, _, ha, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, hb, h1⟩ := tBind_step_inv h1
      exact noUserCalls_wrapBool h1 (by
        simp [noUserCallsExpr, matchE, subE, litE, exprCallsBool, exprArmsCallsBool,
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb)])
        (fun _ _ _ => rfl) (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
  | natBle =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    rcases ite_tlower_inv h with h1 | h1
    · obtain ⟨_, _, ha, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, hb, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
      exact noUserCalls_wrapBool h1 (by
        simp [noUserCallsExpr, subE, litE, callE, exprCallsBool, exprListCallsBool,
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
          show noUserCallName "UInt64::sub_with_borrow" = true by decide])
        (fun _ _ _ => rfl) (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
    · cases hkb : smallLitNat? 3 b with
      | some _ =>
        simp only [hkb] at h1
        obtain ⟨⟨_, _⟩, _, hrawA, h1⟩ := tBind_step_inv h1
        obtain ⟨_, _, hcoA, h1⟩ := tBind_step_inv h1
        obtain ⟨⟨_, _⟩, _, hbp, h1⟩ := tBind_step_inv h1
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        obtain ⟨htt, hff⟩ := noUserCalls_boolPairExpr hbp
        exact noUserCalls_constCmpExpr (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA)) htt hff
      | none =>
        simp only [hkb] at h1
        cases hka : smallLitNat? 3 a with
        | some _ =>
          simp only [hka] at h1
          obtain ⟨⟨_, _⟩, _, hrawB, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, hcoB, h1⟩ := tBind_step_inv h1
          obtain ⟨⟨_, _⟩, _, hbp, h1⟩ := tBind_step_inv h1
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, _⟩ := h1
          obtain ⟨htt, hff⟩ := noUserCalls_boolPairExpr hbp
          exact noUserCalls_constCmpExpr (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)) hff htt
        | none =>
          simp only [hka] at h1
          obtain ⟨⟨_, ra⟩, _, hrawA, h1⟩ := tBind_step_inv h1
          obtain ⟨⟨_, rb⟩, _, hrawB, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, hcoA, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, hcoB, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
          exact noUserCalls_wrapBool h1 (by
            simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
              exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA)),
              exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)),
              noUserCallName_subBorrowFnName ra rb])
            (fun _ _ _ => rfl) (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
  | natBlt =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    rcases ite_tlower_inv h with h1 | h1
    · obtain ⟨_, _, ha, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, hb, h1⟩ := tBind_step_inv h1
      obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
      exact noUserCalls_wrapBool h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool,
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE ha),
          exprCallsBool_of_noUserCalls (noUserCalls_tArgE hb),
          show noUserCallName "UInt64::sub_with_borrow" = true by decide])
        (fun _ _ _ => rfl) (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
    · cases hkb : smallLitNat? 4 b with
      | some _ =>
        simp only [hkb] at h1
        obtain ⟨⟨_, _⟩, _, hrawA, h1⟩ := tBind_step_inv h1
        obtain ⟨_, _, hcoA, h1⟩ := tBind_step_inv h1
        obtain ⟨⟨_, _⟩, _, hbp, h1⟩ := tBind_step_inv h1
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        obtain ⟨htt, hff⟩ := noUserCalls_boolPairExpr hbp
        exact noUserCalls_constCmpExpr (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA)) htt hff
      | none =>
        simp only [hkb] at h1
        cases hka : smallLitNat? 3 a with
        | some _ =>
          simp only [hka] at h1
          obtain ⟨⟨_, _⟩, _, hrawB, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, hcoB, h1⟩ := tBind_step_inv h1
          obtain ⟨⟨_, _⟩, _, hbp, h1⟩ := tBind_step_inv h1
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, _⟩ := h1
          obtain ⟨htt, hff⟩ := noUserCalls_boolPairExpr hbp
          exact noUserCalls_constCmpExpr (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)) hff htt
        | none =>
          simp only [hka] at h1
          obtain ⟨⟨_, ra⟩, _, hrawA, h1⟩ := tBind_step_inv h1
          obtain ⟨⟨_, rb⟩, _, hrawB, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, hcoA, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, hcoB, h1⟩ := tBind_step_inv h1
          obtain ⟨_, _, _, h1⟩ := tBind_step_inv h1
          exact noUserCalls_wrapBool h1 (by
            simp [noUserCallsExpr, subE, litE, callE, exprCallsBool, exprListCallsBool,
              exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA)),
              exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB)),
              noUserCallName_subBorrowFnName ra rb])
            (fun _ _ _ => rfl) (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
  | natLand =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, _⟩, _, hrawA, h⟩ := tBind_step_inv h
    obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
    obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
    obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    have hxa := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA))
    have hxb := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB))
    rcases ite_tlower_inv h with h1 | h1
    · exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "UInt8::to_field" = true by decide,
          show noUserCallName "UInt8::raw_and" = true by decide])
    · exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, wordE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "UInt64::to_field" = true by decide,
          show noUserCallName "UInt64::from_field" = true by decide,
          show noUserCallName "UInt64::and" = true by decide])
  | natLor =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, _⟩, _, hrawA, h⟩ := tBind_step_inv h
    obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
    obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
    obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    have hxa := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA))
    have hxb := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB))
    rcases ite_tlower_inv h with h1 | h1
    · exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "UInt8::to_field" = true by decide,
          show noUserCallName "UInt8::raw_or" = true by decide])
    · exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, wordE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "UInt64::to_field" = true by decide,
          show noUserCallName "UInt64::from_field" = true by decide,
          show noUserCallName "UInt64::or" = true by decide])
  | natXor =>
    unfold tPrimE at h
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only at h <;>
      try exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    obtain ⟨⟨_, _⟩, _, hrawA, h⟩ := tBind_step_inv h
    obtain ⟨⟨_, _⟩, _, hrawB, h⟩ := tBind_step_inv h
    obtain ⟨xa, _, hcoA, h⟩ := tBind_step_inv h
    obtain ⟨xb, _, hcoB, h⟩ := tBind_step_inv h
    obtain ⟨_, _, _, h⟩ := tBind_step_inv h
    have hxa := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoA (noUserCalls_tArgRaw hrawA))
    have hxb := exprCallsBool_of_noUserCalls (noUserCalls_coerceE_all hcoB (noUserCalls_tArgRaw hrawB))
    rcases ite_tlower_inv h with h1 | h1
    · exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "UInt8::to_field" = true by decide,
          show noUserCallName "UInt8::raw_xor" = true by decide])
    · exact noUserCalls_coerceE_all h1 (by
        simp [noUserCallsExpr, callE, wordE, exprCallsBool, exprListCallsBool, hxa, hxb,
          show noUserCallName "UInt64::to_field" = true by decide,
          show noUserCallName "UInt64::from_field" = true by decide,
          show noUserCallName "UInt64::xor" = true by decide])

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_projE (cx : Lower.Cx) (nx : String) (c : CtorKey) (i : Nat) :
    noUserCallsExpr (Lower.projE cx nx c i) = true := by
  have hAux : ∀ (arms : List (Lower.Pat × Lower.Expr)),
      noUserCallsArms arms = true →
      noUserCallsExpr (if arms.isEmpty then trapE "projection of a missing field"
        else matchE (vE nx) arms) = true := by
    intro arms harms
    by_cases hemp : arms.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      simp [noUserCallsExpr, trapE, seqE, litE, erasedE, mk, exprCallsBool, exprListCallsBool]
    · simp only [hemp, noUserCallsExpr, matchE, vE]
      exact harms
  unfold Lower.projE
  apply hAux
  apply noUserCallsArms_append
  · cases cx.ctorEntry? c with
    | none => rfl
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      dsimp only
      by_cases hi : i < entry.arity
      · simp [hi, noUserCallsArms, exprArmsCallsBool, vE, exprCallsBool]
      · simp [hi, noUserCallsArms, exprArmsCallsBool]
  · by_cases hn : (cx.P.known.natSucc == some c && i == 0) = true
    · simp [hn, noUserCallsArms, exprArmsCallsBool, matchE, vE, trapE, seqE, litE, erasedE,
        mk, natE, subE, exprCallsBool, exprListCallsBool]
    · simp [hn, noUserCallsArms, exprArmsCallsBool]

omit [Field F] [DecidableEq F] in
private theorem noUserCalls_tRhsE_noncall {cx : TCx} {vm : TVarMap} {nz : List Var}
    {offs : OffMap} {loaded : LoadedMap} {rhs : Rhs} {target : Rep}
    {st st' : TState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    (hnoW : noWordRhs rhs = true)
    (hnotCall : ∀ f as, rhs ≠ .call f as)
    (h : tRhsE cx vm nz offs loaded rhs target st = .ok ((res, xOff?), st')) :
    noUserCallsExpr res = true := by
  cases rhs with
  | call f as => exact False.elim (hnotCall f as rfl)
  | arg _ =>
    unfold tRhsE at h
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h
    exact noUserCalls_tArgE ha
  | ctor c as =>
    unfold tRhsE at h
    cases hce : cx.ctorEntry? c.key with
    | none => simp only [hce] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some ie =>
      rcases ie with ⟨_, entry⟩
      simp only [hce] at h
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at h
        cases target with
        | «enum» _ =>
          simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h; rfl
        | data d =>
          cases hD : cx.cert.data? d with
          | none =>
            simp only [hD] at h
            obtain ⟨_, _, htr, _⟩ := tBind_step_inv h
            exact False.elim (tLift_throw_elim htr (fun x s => by cases x <;> rfl))
          | some D =>
            simp only [hD] at h
            cases hfD : D.ctors.find? (·.1 == c.key) with
            | none =>
              simp only [hfD] at h
              obtain ⟨_, _, htr, _⟩ := tBind_step_inv h
              exact False.elim (tLift_throw_elim htr (fun x s => by cases x <;> rfl))
            | some kfl =>
              rcases kfl with ⟨_, fl⟩
              simp only [hfD] at h
              obtain ⟨fes, _, hmap, h⟩ := tBind_step_inv h
              simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, _⟩, _⟩ := h
              have hfes : noUserCallsList fes = true := by
                have haux : ∀ {ls : List (Arg × Shape)} {s0 sEnd : TState} {es : List Lower.Expr},
                    ls.mapM (m := TLowerM) (fun (a, sh) => do
                      let ae ← tArgE cx vm a (cx.rep sh)
                      pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) then Aiur.Generic.Expr.store ae else ae))
                      s0 = .ok (es, sEnd) →
                    noUserCallsList es = true := by
                  intro ls
                  induction ls with
                  | nil =>
                    intro s0 sEnd es hm
                    simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at hm
                    obtain ⟨rfl, _⟩ := hm; rfl
                  | cons p tl ih =>
                    intro s0 sEnd es hm
                    rw [List.mapM_cons] at hm
                    obtain ⟨_, _, ha1, hm⟩ := tBind_step_inv hm
                    obtain ⟨_, _, htl, hm⟩ := tBind_step_inv hm
                    simp [pure, StateT.pure, Except.pure] at hm
                    obtain ⟨rfl, _⟩ := hm
                    obtain ⟨ae, _, hae, ha1⟩ := tBind_step_inv ha1
                    simp [pure, StateT.pure, Except.pure] at ha1
                    obtain ⟨rfl, _⟩ := ha1
                    have hnuAe := noUserCalls_tArgE hae
                    have hnuA : noUserCallsExpr (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep p.2) = true
                        then Aiur.Generic.Expr.store ae else ae) = true := by
                      split <;> exact hnuAe
                    simp only [noUserCallsList, exprListCallsBool, Bool.and_eq_true]
                    exact ⟨hnuA, ih htl⟩
                exact haux hmap
              split <;> exact hfes
        | irr | nat _ | w8 | w16 | w32 | w64 | obj =>
          obtain ⟨_, _, _, h⟩ := tBind_step_inv h
          obtain ⟨argEs, _, hmap, h⟩ := tBind_step_inv h
          obtain ⟨_, _, hco, h⟩ := tBind_step_inv h
          simp [pure, StateT.pure, Except.pure] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h
          have hargs : noUserCallsList argEs = true := by
            have haux : ∀ {ls : List Arg} {s0 sEnd : TState} {es : List Lower.Expr},
                ls.mapM (m := TLowerM) (fun a => do pure (Aiur.Generic.Expr.store (← tArgE cx vm a .obj)))
                  s0 = .ok (es, sEnd) →
                noUserCallsList es = true := by
              intro ls
              induction ls with
              | nil =>
                intro s0 sEnd es hm
                simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at hm
                obtain ⟨rfl, _⟩ := hm; rfl
              | cons _ tl ih =>
                intro s0 sEnd es hm
                rw [List.mapM_cons] at hm
                obtain ⟨_, _, ha1, hm⟩ := tBind_step_inv hm
                obtain ⟨_, _, htl, hm⟩ := tBind_step_inv hm
                simp [pure, StateT.pure, Except.pure] at hm
                obtain ⟨rfl, _⟩ := hm
                obtain ⟨_, _, hae, ha1⟩ := tBind_step_inv ha1
                simp [pure, StateT.pure, Except.pure] at ha1
                obtain ⟨rfl, _⟩ := ha1
                simp only [noUserCallsList, exprListCallsBool, exprCallsBool, Bool.and_eq_true]
                exact ⟨noUserCalls_tArgE hae, ih htl⟩
            exact haux hmap
          exact noUserCalls_coerceE_all hco (by
            simp only [noUserCallsExpr, mk, exprCallsBool]
            exact hargs)
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, htr, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim htr (fun x s => by cases x <;> rfl))
  | proj x c i =>
    unfold tRhsE at h
    cases hlk : vm.lookup x with
    | none => simp only [hlk] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlk] at h
      cases rx with
      | nat _ | w8 | w16 =>
        rcases ite_tlower_inv h with h1 | h1
        · rcases ite_tlower_inv h1 with h2 | h2
          · exact noUserCalls_stepDownNat h2 (fun _ _ _ _ _ _ => rfl)
          · obtain ⟨_, _, htr, h2⟩ := tBind_step_inv h2
            obtain ⟨_, _, hco, h2⟩ := tBind_step_inv h2
            simp [pure, StateT.pure, Except.pure] at h2
            obtain ⟨⟨rfl, _⟩, _⟩ := h2
            have htrNu := (noUserCalls_tTrapE htr (fun _ _ _ => rfl)
              (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
              (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).2
            exact noUserCalls_coerceE_all hco (by
              simpa [noUserCallsExpr, matchE, vE, subE, litE, exprCallsBool, exprArmsCallsBool] using htrNu)
        · obtain ⟨_, _, htr, h1⟩ := tBind_step_inv h1
          simp [pure, StateT.pure, Except.pure] at h1
          obtain ⟨⟨rfl, _⟩, _⟩ := h1
          exact (noUserCalls_tTrapE htr (fun _ _ _ => rfl)
            (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
            (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).2
      | data d =>
        cases hD : cx.cert.data? d with
        | none => simp only [hD] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
        | some D =>
          simp only [hD] at h
          cases hfD : D.ctors.find? (·.1 == c) with
          | none =>
            simp only [hfD] at h
            obtain ⟨_, _, htr, h⟩ := tBind_step_inv h
            simp [pure, StateT.pure, Except.pure] at h
            obtain ⟨⟨rfl, _⟩, _⟩ := h
            exact (noUserCalls_tTrapE htr (fun _ _ _ => rfl)
              (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
              (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).2
          | some kfl =>
            rcases kfl with ⟨_, fl⟩
            simp only [hfD] at h
            cases hce : cx.ctorEntry? c with
            | none =>
              simp only [hce] at h
              obtain ⟨_, _, htr, h⟩ := tBind_step_inv h
              simp [pure, StateT.pure, Except.pure] at h
              obtain ⟨⟨rfl, _⟩, _⟩ := h
              exact (noUserCalls_tTrapE htr (fun _ _ _ => rfl)
                (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
                (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).2
            | some _ =>
              simp only [hce] at h
              cases hfi : fl[i]? with
              | none =>
                simp only [hfi] at h
                obtain ⟨_, _, htr, h⟩ := tBind_step_inv h
                simp [pure, StateT.pure, Except.pure] at h
                obtain ⟨⟨rfl, _⟩, _⟩ := h
                exact (noUserCalls_tTrapE htr (fun _ _ _ => rfl)
                  (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
                  (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).2
              | some sh =>
                simp only [hfi] at h
                obtain ⟨q, _, _, h⟩ := tBind_step_inv h
                obtain ⟨_, _, hco, h⟩ := tBind_step_inv h
                simp [pure, StateT.pure, Except.pure] at h
                obtain ⟨⟨rfl, _⟩, _⟩ := h
                have hb0 : noUserCallsExpr
                    (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) = true
                     then Aiur.Generic.Expr.load (vE q) else vE q) = true := by
                  split <;> rfl
                have hbody := noUserCalls_coerceE_all hco hb0
                have hscrut : noUserCallsExpr
                    (if dataIsPtr cx.P cx.cert cx.feat d = true then
                      match lookupLoaded loaded x d with
                      | some vx => vE vx
                      | none => Aiur.Generic.Expr.load (vE nx)
                     else vE nx) = true := by
                  split
                  · cases lookupLoaded loaded x d <;> rfl
                  · rfl
                simp only [noUserCallsExpr, matchE, exprCallsBool, exprArmsCallsBool,
                  Bool.and_true, Bool.and_eq_true]
                exact ⟨hscrut, hbody⟩
      | obj =>
        obtain ⟨_, _, _, h⟩ := tBind_step_inv h
        obtain ⟨_, _, hco, h⟩ := tBind_step_inv h
        simp [pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨rfl, _⟩, _⟩ := h
        exact noUserCalls_coerceE_all hco (noUserCalls_projE ⟨cx.P⟩ nx c i)
      | irr | w32 | w64 | «enum» _ =>
        obtain ⟨_, _, htr, h⟩ := tBind_step_inv h
        simp [pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨rfl, _⟩, _⟩ := h
        exact (noUserCalls_tTrapE htr (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).2
  | prim op as =>
    simp only [noWordRhs, Bool.not_eq_true'] at hnoW
    unfold tRhsE at h
    have hPrimBranch : ∀ {s0 : TState},
        (do return (← tPrimE cx vm op as target, (none : Option (String × Nat)))) s0 =
          .ok ((res, xOff?), st') →
        noUserCallsExpr res = true := by
      intro s0 h1
      obtain ⟨_, _, hp, h1⟩ := tBind_step_inv h1
      simp [pure, StateT.pure, Except.pure] at h1
      obtain ⟨⟨rfl, _⟩, _⟩ := h1
      exact noUserCalls_tPrimE hnoW hp
    cases op with
    | natPred =>
      cases as with
      | cons a rest =>
        cases a with
        | var x =>
          cases rest with
          | nil =>
            cases target with
            | nat _ =>
              dsimp only at h
              rcases ite_tlower_inv h with h1 | h1
              · cases hlk : vm.lookup x with
                | none => simp only [hlk] at h1; exact hPrimBranch h1
                | some nr =>
                  rcases nr with ⟨_, _⟩
                  simp only [hlk] at h1
                  rcases ite_tlower_inv h1 with h2 | h2
                  · exact noUserCalls_stepDownNat h2 (fun _ _ _ _ _ _ => rfl)
                  · exact hPrimBranch h2
              · exact hPrimBranch h1
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hPrimBranch h
          | cons _ _ => exact hPrimBranch h
        | lit _ | erased => exact hPrimBranch h
      | nil => exact hPrimBranch h
    | natSub =>
      cases as with
      | cons a rest =>
        cases a with
        | var x =>
          cases rest with
          | cons b rest2 =>
            cases b with
            | lit l =>
              cases l with
              | nat k =>
                cases k with
                | succ k' =>
                  cases k' with
                  | zero =>
                    cases rest2 with
                    | nil =>
                      cases target with
                      | nat _ =>
                        dsimp only at h
                        rcases ite_tlower_inv h with h1 | h1
                        · cases hlk : vm.lookup x with
                          | none => simp only [hlk] at h1; exact hPrimBranch h1
                          | some nr =>
                            rcases nr with ⟨_, _⟩
                            simp only [hlk] at h1
                            rcases ite_tlower_inv h1 with h2 | h2
                            · exact noUserCalls_stepDownNat h2 (fun _ _ _ _ _ _ => rfl)
                            · exact hPrimBranch h2
                        · exact hPrimBranch h1
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hPrimBranch h
                    | cons _ _ => exact hPrimBranch h
                  | succ _ => exact hPrimBranch h
                | zero => exact hPrimBranch h
              | str _ => exact hPrimBranch h
            | var _ | erased => exact hPrimBranch h
          | nil => exact hPrimBranch h
        | lit _ | erased => exact hPrimBranch h
      | nil => exact hPrimBranch h
    | natAdd =>
      have hOffArm : ∀ (x : Var) (k : Nat),
          (match offs.lookup x with
           | some (baseNm, d) =>
             if k ≤ d then
               if k == d then pure (vE baseNm, some (baseNm, 0))
               else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
             else do return (← tPrimE cx vm .natAdd as target, none)
           | none => do return (← tPrimE cx vm .natAdd as target, none)) st = .ok ((res, xOff?), st') →
          noUserCallsExpr res = true := by
        intro x _ h1
        cases hlk : offs.lookup x with
        | none => simp only [hlk] at h1; exact hPrimBranch h1
        | some bd =>
          rcases bd with ⟨_, _⟩
          simp only [hlk] at h1
          rcases ite_tlower_inv h1 with h2 | h2
          · rcases ite_tlower_inv h2 with h3 | h3 <;>
              (simp [pure, StateT.pure, Except.pure] at h3; obtain ⟨⟨rfl, _⟩, _⟩ := h3; rfl)
          · exact hPrimBranch h2
      cases as with
      | nil => exact hPrimBranch h
      | cons a rest =>
        cases a with
        | var x =>
          cases rest with
          | nil => exact hPrimBranch h
          | cons b rest2 =>
            cases b with
            | lit l =>
              cases l with
              | nat k =>
                cases rest2 with
                | nil =>
                  cases target with
                  | nat _ => exact hOffArm x k h
                  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hPrimBranch h
                | cons _ _ => exact hPrimBranch h
              | str _ => exact hPrimBranch h
            | var _ | erased => exact hPrimBranch h
        | lit l =>
          cases l with
          | nat k =>
            cases rest with
            | nil => exact hPrimBranch h
            | cons b rest2 =>
              cases b with
              | var x =>
                cases rest2 with
                | nil =>
                  cases target with
                  | nat _ => exact hOffArm x k h
                  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hPrimBranch h
                | cons _ _ => exact hPrimBranch h
              | lit _ | erased => exact hPrimBranch h
          | str _ => exact hPrimBranch h
        | erased => exact hPrimBranch h
    | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr
    | natBeq | natBle | natBlt | natLand | natLor | natXor | word _ _ | arr _ =>
      exact hPrimBranch h

/-! ### Black-Box Wrappers Around `TypedBackward.{eval_tArgE, eval_tArgEs, eval_tRhsE_noncall}` -/

/-- Black-box wrapper around `TypedBackward.eval_tArgE` for `BoundLoweredWorld`. -/
theorem eval_tArgE_bound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F) (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    {ρ : IxCC.Fir.Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a target st = .ok (e, st'))
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (htCore : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' target v w ∧ Heap.Extends h h' :=
  TypedBackward.eval_tArgE fc blw.toMaskWorld hwf hkeys hnd hdatas ha hvmCore htCore hdem henv
    (evalExprN_toMaskWorld blw (noUserCalls_tArgE ha) ev) hTarget

/-- Black-box wrapper around `TypedBackward.eval_tArgEs` for `BoundLoweredWorld`. -/
theorem eval_tArgEs_bound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F) (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {ρ : IxCC.Fir.Env} {locals : Environment F Nat}
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    {as : List Arg} {σs : List Shape} {st st' : TState} {argEs : List Lower.Expr}
    {h h' : Heap F} {ws : List (SourceValue F)}
    (hargs : Fir.Shape.ArgsOk fsh as σs)
    (hσsCore : ∀ σ ∈ σs, isNatCoreRep (repOf P cert (scanFeatures P) σ) = true)
    (hmap : ((as.zip (σs.map fun σ => repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
      fun (a, pr) => tArgE { P, cert, feat := scanFeatures P, sched } vm a pr) st = .ok (argEs, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalArgsN world dDepth [] locals (argEs.map (qualifyExprF F)) h ws h') :
    ∃ vs, IxCC.Fir.evalArgs ρ as = some vs ∧
      ValsOk cert dummyEnc σs vs ∧
      TVRs P cert (scanFeatures P) h' (σs.map fun σ => repOf P cert (scanFeatures P) σ) vs ws ∧
      Heap.Extends h h' :=
  TypedBackward.eval_tArgEs fc blw.toMaskWorld hwf hkeys hnd hdatas hvmCore hEnvOk
    hargs hσsCore hmap hdem henv (evalArgsN_toMaskWorld blw (noUserCalls_tArgEs hmap) ev)

/-- Black-box wrapper around `TypedBackward.eval_tRhsE_noncall` for `BoundLoweredWorld`. -/
theorem eval_tRhsE_noncall_bound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F) (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {nz : List Var} {offs : OffMap}
    {loaded : LoadedMap} {rhs : Rhs} {σ : Shape}
    {st st' : TState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    {ρ : IxCC.Fir.Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoW : noWordRhs rhs = true)
    (hRhsOk : RhsOk P cert fsh rhs σ)
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (htCore : isNatCoreRep (repOf P cert (scanFeatures P) σ) = true)
    (hrhs : tRhsE { P, cert, feat := scanFeatures P, sched } vm nz offs loaded rhs
      (repOf P cert (scanFeatures P) σ) st = .ok ((res, xOff?), st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsRel ρ locals offs)
    (hloaded : LoadedRel P cert (scanFeatures P) h ρ vm locals loaded)
    (hnotCall : ∀ f as, rhs ≠ .call f as)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, IxCC.Fir.evalRhs P ρ rhs = .ok v ∧
      ValOk cert dummyEnc σ v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) σ) v r ∧
      Heap.Extends h h' ∧
      (∀ baseNm d, xOff? = some (baseNm, d) →
        (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
        ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
          ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
            n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) :=
  TypedBackward.eval_tRhsE_noncall fc blw.toMaskWorld hwf hkeys hnd hdatas hnoW hRhsOk hEnvOk
    hvmCore hlocVm htCore hrhs hdem henv hnz hoffs hloaded hnotCall
    (evalExprN_toMaskWorld blw (noUserCalls_tRhsE_noncall hnoW hnotCall hrhs) ev)

end NoUserCallsAndWrappers


/-! ## Section 4: Master Bound Backward Simulation (`typed_backward_sound_bound`) -/

section BoundBackwardSimulation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Name Separation and `BoundLoweredWorld.hasUnboundFun` -/

omit [Field F] [DecidableEq F] in
private theorem natDigits_inj' {i j : Nat} (h : natDigits i = natDigits j) : i = j :=
  localName_inj (by unfold localName; rw [h])

omit [Field F] [DecidableEq F] in
private theorem natDigits_ne_w : ∀ n c, c ∈ natDigits n → c ≠ 'w' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    have hdig : ∀ k : Fin 10, Nat.digitChar k.1 ≠ 'w' := by decide
    unfold natDigits at hc
    split at hc
    · rename_i hlt
      simp only [List.mem_singleton] at hc
      subst hc
      exact hdig ⟨n, hlt⟩
    · rename_i hge
      rcases List.mem_append.mp hc with h1 | h2
      · exact ih (n / 10) (by omega) c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hdig ⟨n % 10, Nat.mod_lt _ (by omega)⟩

omit [Field F] [DecidableEq F] in
private theorem funName_inj {f g : FunId} (h : funName f = funName g) : f = g := by
  have h1 := congrArg String.toList h
  simp only [funName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj' h1

omit [Field F] [DecidableEq F] in
private theorem slowFunName_inj {f g : FunId} (h : slowFunName f = slowFunName g) : f = g := by
  have h1 := congrArg String.toList h
  simp only [slowFunName, String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h1
  exact natDigits_inj' (List.append_cancel_right h1)

omit [Field F] [DecidableEq F] in
private theorem funName_ne_slowFunName (f g : FunId) : funName f ≠ slowFunName g := by
  intro h
  have h1 := congrArg String.toList h
  simp only [funName, slowFunName, String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h1
  have hw : 'w' ∈ natDigits g ++ ['_', 's', 'l', 'o', 'w'] := by simp
  rw [← h1] at hw
  exact natDigits_ne_w f 'w' hw rfl

omit [Field F] [DecidableEq F] in
private theorem isBoundFunQName_funName_false {boundFids : List FunId} {f : FunId}
    (h : f ∉ boundFids) :
    isBoundFunQName boundFids (qualified (funName f)) = false := by
  unfold isBoundFunQName
  rw [List.any_eq_false]
  intro g hg
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  constructor
  · intro heq; exact h (funName_inj (qualified_inj heq) ▸ hg)
  · intro heq; exact funName_ne_slowFunName f g (qualified_inj heq)

omit [Field F] [DecidableEq F] in
private theorem isBoundFunQName_slowFunName_false {boundFids : List FunId} {f : FunId}
    (h : f ∉ boundFids) :
    isBoundFunQName boundFids (qualified (slowFunName f)) = false := by
  unfold isBoundFunQName
  rw [List.any_eq_false]
  intro g hg
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  constructor
  · intro heq; exact funName_ne_slowFunName g f (qualified_inj heq).symm
  · intro heq; exact h (slowFunName_inj (qualified_inj heq) ▸ hg)

omit [Field F] [DecidableEq F] in
private theorem isBoundFunQName_j_false {boundFids : List FunId} {nm : String}
    (h : nm.toList.head? = some 'j') :
    isBoundFunQName boundFids (qualified nm) = false := by
  unfold isBoundFunQName
  rw [List.any_eq_false]
  intro g _
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  constructor
  · intro heq
    have hq := qualified_inj heq
    rw [hq] at h
    simp [funName, String.toList_ofList] at h
  · intro heq
    have hq := qualified_inj heq
    rw [hq] at h
    simp [slowFunName, String.toList_ofList] at h

omit [Field F] [DecidableEq F] in
private theorem worldHasFn_of_maskBoundWorld {world : World F} {boundFids : List FunId}
    {nm : String} {pns : List String} {body : Aiur.Generic.Expr F}
    (h : isBoundFunQName boundFids nm = false)
    (hwf : WorldHasFn (maskBoundWorld world boundFids) nm pns body) :
    WorldHasFn world nm pns body := by
  intro args types locals expr hprep
  exact hwf args types locals expr (by rw [maskBoundWorld_prepare_of_false world boundFids h]; exact hprep)

omit [Field F] [DecidableEq F] in
private theorem mapM_tArgE_lifted {cx : TCx} {vm : TVarMap} :
    ∀ {ls : List (Arg × Rep)} {st st' : TState} {es : List Lower.Expr},
      (ls.mapM (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) st = .ok (es, st') →
      st'.lifted = st.lifted
  | [], _, _, _, h => by
    simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at h
    exact congrArg TState.lifted h.2.symm
  | (a, pr) :: tl, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, _, ha, h⟩ := tBind_step_inv h
    obtain ⟨_, _, htl, h⟩ := tBind_step_inv h
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨_, rfl⟩ := h
    exact (mapM_tArgE_lifted htl).trans (tArgE_spec ha).1.lifted

omit [Field F] [DecidableEq F] in
private theorem tTrapE_lifted
    {fTrap : TCx → Rep → String → TLowerM Lower.Expr}
    {cx : TCx} {r : Rep} {msg : String} {st st' : TState} {e : Lower.Expr}
    (h : fTrap cx r msg st = .ok (e, st'))
    {fDummy : Nat → TCx → Rep → TLowerM Lower.Expr}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hTrap : ∀ cx r msg, fTrap cx r msg =
      (fDummy (cx.cert.datas.length + 2) cx r >>= fun dv =>
        pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)))
    (hDef : ∀ fuel cx r, fDummy fuel cx r =
      match r with
      | .irr => pure (.tuple [])
      | .nat _ | .w8 | .w16 => pure (litE 0)
      | .w32 => pure (callE "UInt32::from_field" [litE 0])
      | .w64 => do fM fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
      | .enum ind => do
        let some (k :: _) := cx.cert.enum? ind | fL (throw s!"dummy: empty enum {ind}")
        let some (idx, e) := cx.ctorEntry? k | fL (throw "dummy: missing enum ctor")
        pure (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [])
      | .data d =>
        match fuel with
        | 0 => fL (throw s!"dummy: data {d} exceeded depth")
        | fuel' + 1 => do
          let some D := cx.cert.data? d | fL (throw s!"dummy: missing data {d}")
          let some (k, fl) := D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d)
            | fL (throw s!"dummy: data {d} has no base constructor")
          let some (idx, e) := cx.ctorEntry? k | fL (throw "dummy: missing data ctor")
          let args ← fl.mapM fun s => do
            let fr := cx.rep s
            let dv ← fDummy fuel' cx fr
            pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store dv else dv)
          let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
          pure (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node)
      | .obj => do fM fun d => { d with needObj := true }; pure erasedE)
    (hfL : ∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) :
    st'.lifted = st.lifted := by
  have hDummy : ∀ fuel cx r st st' dv, fDummy fuel cx r st = .ok (dv, st') → st'.lifted = st.lifted := by
    intro fuel
    induction fuel with
    | zero =>
      intro cx r st st' dv hd
      rw [hDef] at hd
      cases r with
      | irr | nat _ | w8 | w16 | w32 =>
        simp [pure, StateT.pure, Except.pure] at hd; exact congrArg TState.lifted hd.2.symm
      | w64 | obj =>
        simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at hd
        obtain ⟨_, rfl⟩ := hd
        rfl
      | «enum» ind =>
        cases h1 : cx.cert.enum? ind with
        | none => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
        | some ks =>
          cases ks with
          | nil => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
          | cons k _ =>
            cases h2 : cx.ctorEntry? k with
            | none => simp [h1, h2, hfL, throw, throwThe, MonadExceptOf.throw] at hd
            | some _ => simp [h1, h2, pure, StateT.pure, Except.pure] at hd; exact congrArg TState.lifted hd.2.symm
      | data _ => simp [hfL, throw, throwThe, MonadExceptOf.throw] at hd
    | succ fuel' ih =>
      intro cx r st st' dv hd
      rw [hDef] at hd
      cases r with
      | irr | nat _ | w8 | w16 | w32 =>
        simp [pure, StateT.pure, Except.pure] at hd; exact congrArg TState.lifted hd.2.symm
      | w64 | obj =>
        simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM] at hd
        obtain ⟨_, rfl⟩ := hd
        rfl
      | «enum» ind =>
        cases h1 : cx.cert.enum? ind with
        | none => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
        | some ks =>
          cases ks with
          | nil => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
          | cons k _ =>
            cases h2 : cx.ctorEntry? k with
            | none => simp [h1, h2, hfL, throw, throwThe, MonadExceptOf.throw] at hd
            | some _ => simp [h1, h2, pure, StateT.pure, Except.pure] at hd; exact congrArg TState.lifted hd.2.symm
      | data d =>
        cases h1 : cx.cert.data? d with
        | none => simp [h1, hfL, throw, throwThe, MonadExceptOf.throw] at hd
        | some D =>
          simp only [h1] at hd
          cases h2 : D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d) with
          | none => simp [h2, hfL, throw, throwThe, MonadExceptOf.throw] at hd
          | some kf =>
            rcases kf with ⟨k, fl⟩
            simp only [h2] at hd
            cases h3 : cx.ctorEntry? k with
            | none => simp [h3, hfL, throw, throwThe, MonadExceptOf.throw] at hd
            | some _ =>
              simp only [h3] at hd
              obtain ⟨_, _, hmap, hd⟩ := tBind_step_inv hd
              simp [pure, StateT.pure, Except.pure] at hd
              obtain ⟨_, rfl⟩ := hd
              have haux : ∀ {ls : List Shape} {s0 sEnd : TState} {as : List Lower.Expr},
                  ls.mapM (m := TLowerM) (fun s => do
                    let fr := cx.rep s
                    let dv0 ← fDummy fuel' cx fr
                    pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store dv0 else dv0))
                    s0 = .ok (as, sEnd) →
                  sEnd.lifted = s0.lifted := by
                intro ls
                induction ls with
                | nil =>
                  intro s0 sEnd as hm
                  simp [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure] at hm
                  exact congrArg TState.lifted hm.2.symm
                | cons s tl ihL =>
                  intro s0 sEnd as hm
                  rw [List.mapM_cons] at hm
                  obtain ⟨_, _, ha1, hm⟩ := tBind_step_inv hm
                  obtain ⟨_, _, htl, hm⟩ := tBind_step_inv hm
                  simp [pure, StateT.pure, Except.pure] at hm
                  obtain ⟨_, rfl⟩ := hm
                  obtain ⟨_, _, hdv0, ha1⟩ := tBind_step_inv ha1
                  simp [pure, StateT.pure, Except.pure] at ha1
                  obtain ⟨_, rfl⟩ := ha1
                  exact (ihL htl).trans (ih cx (cx.rep s) _ _ _ hdv0)
              exact haux hmap
  rw [hTrap] at h
  obtain ⟨_, _, hdv, h⟩ := tBind_step_inv h
  simp [pure, StateT.pure, Except.pure] at h
  obtain ⟨_, rfl⟩ := h
  exact hDummy _ _ _ _ _ _ hdv

end BoundBackwardSimulation

mutual

private theorem tCodeE_lifted_starts_j {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {c : Code} {st st' : TState} {e : Lower.Expr},
      tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
      (∀ g ∈ st.lifted, g.name.toList.head? = some 'j') →
      ∀ g ∈ st'.lifted, g.name.toList.head? = some 'j'
  | vm, jenv, nz, offs, loaded, .bind x r k, st, st', e, h, hst => by
    unfold tCodeE at h
    obtain ⟨s1, hle1, _, _, h⟩ := markRep_step_inv h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    have hs1 : ∀ g ∈ s1.lifted, g.name.toList.head? = some 'j' := by
      rw [hle1.lifted]; exact hst
    cases hpre : preloadProj? cx vm loaded x r k with
    | some _ =>
      simp only [hpre] at h
      obtain ⟨_, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨_, _, hrhs, h⟩ := tBind_step_inv h
      obtain ⟨_, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨_, _, hk, h⟩ := tBind_step_inv h
      simp [pure, StateT.pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact tCodeE_lifted_starts_j hk (by rw [(tRhsE_spec hrhs).1.lifted]; exact hs1)
    | none =>
      simp only [hpre] at h
      obtain ⟨_, _, hrhs, h⟩ := tBind_step_inv h
      obtain ⟨_, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨_, _, hk, h⟩ := tBind_step_inv h
      simp [pure, StateT.pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact tCodeE_lifted_starts_j hk (by rw [(tRhsE_spec hrhs).1.lifted]; exact hs1)
  | vm, jenv, nz, offs, loaded, .jp j ps isRec body k, st, st', e, h, hst => by
    unfold tCodeE at h
    obtain ⟨hle1, h⟩ := tFreshJp_step_inv h (fun _ => rfl)
    obtain ⟨_, hle2, _, _, h⟩ := forIn_markRep_step_inv (g := Prod.snd) h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨_, hle3, _, _, h⟩ := forIn_markRep_step_inv (g := id) h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨_, hle4, _, _, h⟩ := markRep_step_inv h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨hle5, h⟩ := tFreshLocals_step_inv h (fun _ => rfl) (fun _ _ => rfl)
    obtain ⟨_, _, hbody, h⟩ := tBind_step_inv h
    obtain ⟨_, hk⟩ := tEmitLifted_step_inv h (fun _ _ => rfl)
    have hlePre := (((hle1.trans hle2).trans hle3).trans hle4).trans hle5
    have hs6 := tCodeE_lifted_starts_j hbody (by rw [hlePre.lifted]; exact hst)
    apply tCodeE_lifted_starts_j hk
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hs6 g h1
    · simp only [List.mem_singleton] at h2
      subst h2
      simp [jpFunName, String.toList_ofList]
  | vm, jenv, nz, offs, loaded, .jmp j as, st, st', e, h, hst => by
    unfold tCodeE at h
    cases hf : jenv.find? (·.id == j) with
    | none => simp only [hf] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some ji =>
      simp only [hf] at h
      by_cases har : (as.length == ji.paramReps.length) = true
      · simp only [har, ↓reduceIte] at h
        obtain ⟨_, _, hmap, h⟩ := tBind_step_inv h
        simp [pure, StateT.pure, Except.pure] at h
        obtain ⟨_, rfl⟩ := h
        rw [mapM_tArgE_lifted hmap]; exact hst
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, htr, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim htr (fun x s => by cases x <;> rfl))
  | vm, jenv, nz, offs, loaded, .case x alts dOpt, st, st', e, h, hst => by
    unfold tCodeE at h
    cases hlk : vm.lookup x with
    | none => simp only [hlk] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlk] at h
      have hTail : ∀ {s0 : TState} {ld0 : LoadedMap} {nm : String},
          (∀ g ∈ s0.lifted, g.name.toList.head? = some 'j') →
          (do
            let altExprs ← tAltsE cx fid fsh retR vm jenv nz offs ld0 x rx alts
            let dExpr ← tOptE cx fid fsh retR vm jenv nz offs ld0 dOpt
            tCaseE cx nm rx retR altExprs dExpr) s0 = .ok (e, st') →
          ∀ g ∈ st'.lifted, g.name.toList.head? = some 'j' := by
        intro s0 ld0 nm hs0 h1
        obtain ⟨_, _, halts, h1⟩ := tBind_step_inv h1
        obtain ⟨_, _, hopt, hcase⟩ := tBind_step_inv h1
        have hs1 := tAltsE_lifted_starts_j halts hs0
        have hs2 := tOptE_lifted_starts_j hopt hs1
        rw [(tCaseE_spec hcase).1.lifted]; exact hs2
      cases rx with
      | data did =>
        by_cases hptr : dataIsPtr cx.P cx.cert cx.feat did = true
        · simp only [hptr, ↓reduceIte] at h
          cases hll : lookupLoaded loaded x did with
          | some _ => simp only [hll] at h; exact hTail hst h
          | none =>
            simp only [hll] at h
            obtain ⟨_, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
            obtain ⟨_, _, halts, h⟩ := tBind_step_inv h
            obtain ⟨_, _, hopt, h⟩ := tBind_step_inv h
            obtain ⟨_, _, hcase, h⟩ := tBind_step_inv h
            simp [pure, StateT.pure, Except.pure] at h
            obtain ⟨_, rfl⟩ := h
            have hs1 := tAltsE_lifted_starts_j halts hst
            have hs2 := tOptE_lifted_starts_j hopt hs1
            rw [(tCaseE_spec hcase).1.lifted]; exact hs2
        · simp only [hptr, Bool.false_eq_true, ↓reduceIte] at h
          exact hTail hst h
      | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
        exact hTail hst h
  | vm, jenv, nz, offs, loaded, .ret a, st, st', e, h, hst => by
    unfold tCodeE at h
    rw [(tArgE_spec h).1.lifted]; exact hst
  | vm, jenv, nz, offs, loaded, .tcall f as, st, st', e, h, hst => by
    unfold tCodeE at h
    cases hf : cx.P.fun? f with
    | none => simp only [hf] at h; exact False.elim (tLift_throw_elim h (fun x s => by cases x <;> rfl))
    | some fd =>
      simp only [hf] at h
      by_cases hsz : f < cx.P.size
      · simp only [hsz, ↓reduceIte] at h
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at h
          obtain ⟨_, _, hmap, hco⟩ := tBind_step_inv h
          rw [(coerceE_spec hco).1.lifted, mapM_tArgE_lifted hmap]; exact hst
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, htr, _⟩ := tBind_step_inv h
          exact False.elim (tLift_throw_elim htr (fun x s => by cases x <;> rfl))
      · simp only [hsz, ↓reduceIte] at h
        obtain ⟨_, _, htr, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim htr (fun x s => by cases x <;> rfl))
  | vm, jenv, nz, offs, loaded, .trap, st, st', e, h, hst => by
    unfold tCodeE at h
    have hlf := tTrapE_lifted h (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun x s => by cases x <;> rfl) (fun _ _ => rfl)
    rw [hlf]; exact hst

private theorem tAltsE_lifted_starts_j {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {scrut : Var} {scrutR : Rep} {alts : List Alt} {st st' : TState}
      {altEs : List (CtorKey × Lower.Expr)},
      tAltsE cx fid fsh retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st') →
      (∀ g ∈ st.lifted, g.name.toList.head? = some 'j') →
      ∀ g ∈ st'.lifted, g.name.toList.head? = some 'j'
  | _, _, _, _, _, _, _, [], _, _, _, h, hst => by
    simp [tAltsE, pure, StateT.pure, Except.pure] at h
    obtain ⟨_, rfl⟩ := h; exact hst
  | _, _, _, _, _, _, _, .mk _ b :: rest, _, _, _, h, hst => by
    unfold tAltsE at h
    obtain ⟨_, _, hb, h⟩ := tBind_step_inv h
    obtain ⟨_, _, hr, h⟩ := tBind_step_inv h
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨_, rfl⟩ := h
    exact tAltsE_lifted_starts_j hr (tCodeE_lifted_starts_j hb hst)

private theorem tOptE_lifted_starts_j {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {dOpt : Option Code} {st st' : TState} {dE : Option Lower.Expr},
      tOptE cx fid fsh retR vm jenv nz offs loaded dOpt st = .ok (dE, st') →
      (∀ g ∈ st.lifted, g.name.toList.head? = some 'j') →
      ∀ g ∈ st'.lifted, g.name.toList.head? = some 'j'
  | _, _, _, _, _, none, _, _, _, h, hst => by
    simp [tOptE, pure, StateT.pure, Except.pure] at h
    obtain ⟨_, rfl⟩ := h; exact hst
  | _, _, _, _, _, some c, _, _, _, h, hst => by
    unfold tOptE at h
    obtain ⟨_, _, hc, h⟩ := tBind_step_inv h
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨_, rfl⟩ := h
    exact tCodeE_lifted_starts_j hc hst

end

section BoundBackwardSimulation

variable {F : Type} [Field F] [DecidableEq F]

/-- Extract lowered function body, lifted join points, cleanliness, and `WorldHasFn world`
for any UNBOUND function `f ∉ bindings.map Prod.fst` from a `BoundLoweredWorld`. -/
theorem BoundLoweredWorld.hasUnboundFun {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {bindings : List (FunId × String)}
    {world : World F} (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hnc : natCoreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (hunbound : f ∉ bindings.map Prod.fst) :
    let feat := scanFeatures P
    let ptrEqPlan := discoverPtrEqPlan P cert feat sched
    let cx : TCx := { P, cert, feat, sched }
    let fsh := cx.funShapes f
    let paramReps := (fd.params.map Prod.fst).map fun p => cx.rep (fsh.var p)
    let retR := cx.rep fsh.ret
    ∃ baseIdx stIn stOut body,
      let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
      let initOffs : OffMap :=
        ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
          match r with | .nat _ => some (p, (nm, 0)) | _ => none
      stIn.nextLocal = baseIdx + fd.params.length ∧
      stIn.lifted = [] ∧
      tCodeE cx f fsh retR (bindTVm [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.demand lp.demand ∧
      isCleanNoU32 body = true ∧
      (WorldHasFn world (qualified (funName f)) pns
          (qualifyExprF F (Peephole.rewriteExpr body)) ∨
        ∃ w p0 p1,
          pns.length = w.prefixLen + 2 ∧
          pns.drop w.prefixLen = [p0, p1] ∧
          w ∈ ptrEqPlan.wraps ∧
          w.fid = f ∧
          WorldHasFn world (qualified (funName f)) pns
            (qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w pns p0 p1))) ∧
          WorldHasFn world (qualified (slowFunName f)) pns
            (qualifyExprF F (Peephole.rewriteExpr body))) ∧
      (∀ g ∈ stOut.lifted,
        isCleanNoU32 g.body = true ∧
        WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
          (qualifyExprF F (Peephole.rewriteExpr g.body))) := by
  obtain ⟨baseIdx, stIn, stOut, body, hnl, hlf, hcode, hdemLp, hclean, hwfMain, hwfLifted⟩ :=
    blw.toMaskWorld.hasFun (natCoreProgram_coreProgram hnc) hfun hsz
  refine ⟨baseIdx, stIn, stOut, body, hnl, hlf, hcode, hdemLp, hclean, ?_, ?_⟩
  · rcases hwfMain with hDirect | ⟨w, p0, p1, hlen, hdrop, hwMem, hwFid, hWrap, hSlow⟩
    · left
      exact worldHasFn_of_maskBoundWorld (isBoundFunQName_funName_false hunbound) hDirect
    · right
      exact ⟨w, p0, p1, hlen, hdrop, hwMem, hwFid,
        worldHasFn_of_maskBoundWorld (isBoundFunQName_funName_false hunbound) hWrap,
        worldHasFn_of_maskBoundWorld (isBoundFunQName_slowFunName_false hunbound) hSlow⟩
  · intro g hg
    obtain ⟨hgCl, hgWf⟩ := hwfLifted g hg
    have hj : g.name.toList.head? = some 'j' :=
      tCodeE_lifted_starts_j hcode (by simp [hlf]) g hg
    exact ⟨hgCl, worldHasFn_of_maskBoundWorld (isBoundFunQName_j_false hj) hgWf⟩

/-! ### Private Local Mirrors of `TypedBackward` Code-Induction Helpers -/

omit [Field F] [DecidableEq F] in
private theorem bindTVm_mem : ∀ {vm : TVarMap} {ps : List Var} {nrs : List (String × Rep)}
    {p : Var × String × Rep}, p ∈ bindTVm vm ps nrs →
    p ∈ vm ∨ ∃ x ∈ ps, ∃ nr ∈ nrs, p = (x, nr)
  | _, [], _, _, hm => Or.inl hm
  | _, _ :: _, [], _, hm => Or.inl hm
  | vm, x :: xs, nr :: nrs, p, hm => by
    rcases bindTVm_mem (vm := (x, nr) :: vm) hm with h1 | ⟨y, hy, q, hq, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | hvm
      · exact Or.inr ⟨x, List.mem_cons_self, nr, List.mem_cons_self, rfl⟩
      · exact Or.inl hvm
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, q, List.mem_cons_of_mem _ hq, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem bindTVm_poly
    (fBV : TVarMap → List Var → List (String × Rep) → TVarMap)
    (hCons : ∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs)
    (hNil1 : ∀ vm nrs, fBV vm [] nrs = vm)
    (hNil2 : ∀ vm x xs, fBV vm (x :: xs) [] = vm) :
    ∀ vm ps nrs, fBV vm ps nrs = bindTVm vm ps nrs := by
  intro vm ps
  induction ps generalizing vm with
  | nil => intro nrs; exact hNil1 vm nrs
  | cons x xs ih =>
    intro nrs
    cases nrs with
    | nil => exact hNil2 vm x xs
    | cons nr nrs =>
      rw [hCons, ih]; rfl

omit [Field F] [DecidableEq F] in
private theorem dedupByFst_spec :
    ∀ (xs acc : List (String × Rep)),
      (acc.map Prod.fst).Nodup →
      let res := xs.foldl (init := acc) fun a p => if a.any (·.1 == p.1) then a else a ++ [p]
      (res.map Prod.fst).Nodup ∧ (∀ p ∈ res, p ∈ acc ∨ p ∈ xs)
  | [], acc, hnd => ⟨hnd, fun _ hp => Or.inl hp⟩
  | p :: xs, acc, hnd => by
    simp only [List.foldl_cons]
    by_cases hany : acc.any (·.1 == p.1) = true
    · simp only [hany, ↓reduceIte]
      obtain ⟨hnd', hmem⟩ := dedupByFst_spec xs acc hnd
      exact ⟨hnd', fun q hq => (hmem q hq).imp id (List.mem_cons_of_mem p)⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hni : p.1 ∉ acc.map Prod.fst := by
        intro hm
        obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
        exact hany (List.any_eq_true.mpr ⟨q, hq, by simp [hqp]⟩)
      have hnd1 : ((acc ++ [p]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro heq; subst heq; exact hni ha
      obtain ⟨hnd', hmem⟩ := dedupByFst_spec xs (acc ++ [p]) hnd1
      refine ⟨hnd', fun q hq => ?_⟩
      rcases hmem q hq with h1 | h2
      · rcases List.mem_append.mp h1 with ha | hp'
        · exact Or.inl ha
        · simp only [List.mem_singleton] at hp'; subst hp'; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem p h2)

omit [Field F] [DecidableEq F] in
private theorem collectJpCaptures_poly
    (fCap : TVarMap → List TJEntry → List Var → JoinId → Bool → Code → Bool → List (String × Rep))
    (fFree : TVarMap → List Var → List (JoinId × List String) → Code → List String)
    (hDef : ∀ (vm : TVarMap) (jenv : List TJEntry) (ps : List Var) (j : JoinId)
        (isRec : Bool) (body : Code) (fc : Bool),
      fCap vm jenv ps j isRec body fc =
        let allScope : List (String × Rep) :=
          ((vm.map fun (p : Var × String × Rep) => p.2) ++ jenv.flatMap TJEntry.capVars).foldl (init := [])
            fun (acc : List (String × Rep)) (p : String × Rep) => if acc.any (·.1 == p.1) then acc else acc ++ [p]
        if !fc then allScope
        else
          let initJmap :=
            let base := jenv.map fun (je : TJEntry) => (je.id, je.capVars.map Prod.fst)
            if isRec then (j, []) :: base else base
          let needed := fFree vm ps initJmap body
          allScope.filter fun (p : String × Rep) => needed.contains p.1) :
    ∀ vm jenv ps j isRec body fc,
      ((fCap vm jenv ps j isRec body fc).map Prod.fst).Nodup ∧
      ∀ p ∈ fCap vm jenv ps j isRec body fc,
        p ∈ (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars := by
  intro vm jenv ps j isRec body fc
  rw [hDef]
  set src := (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars
  obtain ⟨hnd, hmem⟩ := dedupByFst_spec src [] List.nodup_nil
  have hmem' : ∀ p ∈ src.foldl (init := [])
      (fun a p => if a.any (·.1 == p.1) then a else a ++ [p]), p ∈ src := by
    intro p hp; rcases hmem p hp with h1 | h2
    · cases h1
    · exact h2
  cases fc
  · exact ⟨hnd, hmem'⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · exact List.Nodup.sublist (List.Sublist.map Prod.fst (List.filter_sublist)) hnd
    · intro p hp
      exact hmem' p (List.mem_of_mem_filter hp)

omit [Field F] [DecidableEq F] in
private theorem paramsOk_eq_map {fsh : FunShapes} :
    ∀ {ps : List Var} {σs : List Shape},
      Fir.Shape.ParamsOk fsh ps σs → σs = ps.map fsh.var
  | _, _, .nil => rfl
  | _, _, .cons tl => congrArg (List.cons _) (paramsOk_eq_map tl)

omit [Field F] [DecidableEq F] in
private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: tl, k, v, h => by
    simp only [List.lookup_cons] at h
    by_cases hka : k = a
    · subst hka
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hb : (k == a) = false := beq_false_of_ne hka
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

omit [Field F] [DecidableEq F] in
private theorem evalCall_valOk {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {f : FunId} {k : Nat} {vs : List Fir.Val} {v : Fir.Val}
    (hsz : f < P.size) (hvs : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : IxCC.Fir.evalCall P k f vs = .ok v) :
    ValOk cert dummyEnc (cert.fn f).ret v :=
  Fir.Proof.Shape.checkSound P cert hchk f k vs v hsz hvs (by rw [Fir.run_eq]; exact hcall)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_bindTVm {n m : Nat} {vm : TVarMap} {ps : List Var}
    {nrs : List (String × Rep)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hpns : AllLocalLt m (nrs.map Prod.fst))
    (hle : n ≤ m) :
    AllLocalLt m ((bindTVm vm ps nrs).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
  · exact hvm.mono hle _ (List.mem_map.mpr ⟨p, h1, rfl⟩)
  · exact hpns _ (List.mem_map.mpr ⟨nr, hnr, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_initOffs {m : Nat} {ps : List Var} {pns : List String} {rs : List Rep}
    (hpns : AllLocalLt m pns) :
    AllLocalLt m
      (((ps.zip (pns.zip rs)).filterMap fun (p, nm, r) =>
          match r with | .nat _ => some (p, (nm, 0)) | _ => none).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  simp only [List.mem_filterMap] at hq
  obtain ⟨⟨p, nm, r⟩, hmem, hcase⟩ := hq
  cases r <;> simp at hcase
  obtain ⟨rfl, rfl⟩ := hcase
  exact hpns _ (List.of_mem_zip (List.of_mem_zip hmem).2).1

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_offs_update {n m : Nat} {vm : TVarMap} {offs : OffMap}
    {x : Var} {xOff? : Option (String × Nat)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hoffs : AllLocalLt n (offs.map fun p => p.2.1))
    (hxOff : ∀ baseNm d, xOff? = some (baseNm, d) →
      baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1))
    (hle : n ≤ m) :
    AllLocalLt m
      ((match xOff? with
        | some off => (x, off) :: offs.filter (·.1 != x)
        | none => offs.filter (·.1 != x)).map fun (p : Var × String × Nat) => p.2.1) := by
  have hfilt : AllLocalLt m ((offs.filter (·.1 != x)).map fun p => p.2.1) := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    exact hoffs.mono hle _ (List.mem_map.mpr ⟨q, List.mem_of_mem_filter hq, rfl⟩)
  cases xOff? with
  | none => exact hfilt
  | some off =>
    rcases off with ⟨b0, d0⟩
    intro s hs
    simp only [List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | htl
    · rcases hxOff s d0 rfl with hm1 | hm2
      · exact hvm.mono hle _ hm1
      · exact hoffs.mono hle _ hm2
    · exact hfilt s htl

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_loaded_filter {n m : Nat} {loaded : LoadedMap} {x : Var}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hle : n ≤ m) :
    AllLocalLt m ((loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  exact hld.mono hle _ (List.mem_map.mpr ⟨q, List.mem_of_mem_filter hq, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_loaded_insert {n k m : Nat} {loaded : LoadedMap} {x : Var} {d : Nat}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hk : k < m) (hle : n ≤ m) :
    AllLocalLt m (((x, (localName k, d)) :: loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  simp only [List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | htl
  · exact ⟨k, hk, rfl⟩
  · exact AllLocalLt_loaded_filter hld hle s htl

private theorem eval_capNames_any {world : World F} {d : Nat} {locals : Environment F Nat} :
    ∀ {nms : List String} {capWs : List (SourceValue F)} {h h' : Heap F},
      EvalArgsN world d [] locals (nms.map fun nm => qualifyExprF F (vE nm)) h capWs h' →
      EvalCapArgs locals nms capWs ∧ h' = h
  | [], _, _, _, .nil => ⟨trivial, rfl⟩
  | _ :: _, _, _, _, .cons h1 htl => by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at h1
    obtain ⟨hlook, rfl⟩ := evalExprN_var_inv h1
    obtain ⟨htlCap, rfl⟩ := eval_capNames_any htl
    exact ⟨⟨hlook, htlCap⟩, rfl⟩

private theorem evalExprN_load_ptr_data {world : World F} {dDepth : Nat}
    {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {vm : TVarMap} {ρ : IxCC.Fir.Env} {locals : Environment F Nat}
    {h h' : Heap F} {x : Var} {nx : String} {d : Nat} {node : SourceValue F}
    (hlook : vm.lookup x = some (nx, .data d))
    (hptr : dataIsPtr P cert feat d = true)
    (henv : TEnvRel P cert feat h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (Aiur.Generic.Expr.load (vE nx))) h node h') :
    h' = h ∧ ∃ v, ρ.get? x = some v ∧ TVRDataNode P cert feat h d v node := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv ev
  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
  obtain ⟨v, hρx, htvr⟩ := henv.rel x nx (.data d) vp hlook hloc
  obtain ⟨addr, nd0, rfl, hatA, hnd0⟩ := TVR_data_ptr_inv hptr htvr
  have htyEq : nd0.type = .enum (dataQName d) := by
    rcases hnd0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [Value.type]
  simp [loadValue, hatA, htyEq] at hload
  subst hload
  exact ⟨rfl, v, hρx, hnd0⟩

private theorem eval_tCaseE_scrut_loc {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {dDepth : Nat} {nx : String} {rx retR : Rep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : TState} {res : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hrxCore : isNatCoreRep rx = true)
    (hcase : tCaseE { P, cert, feat := scanFeatures P, sched } nx rx retR altEs dE st = .ok (res, st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
  unfold tCaseE at hcase
  have hExtract : ∀ {α : Type} {g : TLowerM Lower.Expr} {f : Lower.Expr → TLowerM α}
      {r0 : α} {s' : TState},
      (match dE with
       | some e => (pure e : TLowerM Lower.Expr) >>= f
       | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb, f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases dE with
    | some e => obtain ⟨fb, sFb, _, h2⟩ := tBind_step_inv h0; exact ⟨fb, sFb, h2⟩
    | none => obtain ⟨fb, sFb, _, h2⟩ := tBind_step_inv h0; exact ⟨fb, sFb, h2⟩
  obtain ⟨fb, sFb, hcase⟩ := hExtract hcase
  cases rx with
  | w32 | w64 => simp [isNatCoreRep] at hrxCore
  | irr =>
    have htrp := (noUserCalls_tTrapE hcase (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).1
    exact False.elim (evalExprN_of_isTrapExpr htrp ev)
  | nat _ | w8 | w16 =>
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
    obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
    exact ⟨w, hlx⟩
  | «enum» ind =>
    cases he : cert.enum? ind with
    | none => simp only [he] at hcase; exact False.elim (tLift_throw_elim hcase (fun x s => by cases x <;> rfl))
    | some ks =>
      simp only [he] at hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      rcases ite_tlower_inv hcase with hcase | hcase
      · have htrp := (noUserCalls_tTrapE hcase (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
        exact ⟨w, hlx⟩
  | data did =>
    cases hd : cert.data? did with
    | none => simp only [hd] at hcase; exact False.elim (tLift_throw_elim hcase (fun x s => by cases x <;> rfl))
    | some D =>
      simp only [hd] at hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      rcases ite_tlower_inv hcase with hcase | hcase
      · have htrp := (noUserCalls_tTrapE hcase (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
        exact ⟨w, hlx⟩
  | obj =>
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    dsimp only at hcase
    cases hskip : skipObjNatArm P (Lower.firstPerKey [] altEs) with
    | true =>
      simp only [hskip, ↓reduceIte] at hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
      exact ⟨w, hlx⟩
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
      exact ⟨w, hlx⟩

omit [Field F] [DecidableEq F] in
private theorem tAltsE_find_sound {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {scrut : Var} {scrutR : Rep} :
    ∀ {alts : List Alt} {st st1 : TState} {altEs : List (CtorKey × Lower.Expr)} {k : CtorKey},
      tAltsE cx fid fsh retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st1) →
      (∀ p, altEs.find? (·.1 == k) = some p →
        ∃ b stA stB,
          b.size ≤ Code.altsSize alts ∧
          tCodeE cx fid fsh retR vm jenv
            (if scrutR.isFieldNat && cx.P.known.natSucc == some k then
              if nz.contains scrut then nz else scrut :: nz
             else nz)
            offs loaded b stA = .ok (p.2, stB) ∧
          st.nextLocal ≤ stA.nextLocal ∧
          (∀ g ∈ stB.lifted, g ∈ st1.lifted) ∧
          DemandLe stB.demand st1.demand ∧
          (AltsOk cx.P cx.cert fsh alts → CodeOk cx.P cx.cert fsh b) ∧
          (altsNarrowFree cx.P cx.cert fsh alts = true → codeNarrowFree cx.P cx.cert fsh b = true) ∧
          (altsParamsNodup alts = true → codeParamsNodup b = true) ∧
          (altsNoWordPrims alts = true → codeNoWordPrims b = true) ∧
          (altsNatCoreReps cx.P cx.cert cx.feat fsh alts = true →
            codeNatCoreReps cx.P cx.cert cx.feat fsh b = true) ∧
          ∀ kc ρ J d, Fir.evalAlts cx.P kc ρ J k alts d = Fir.eval cx.P kc ρ J b) ∧
      (altEs.find? (·.1 == k) = none →
        ∀ kc ρ J d, Fir.evalAlts cx.P kc ρ J k alts d =
          match d with | some dc => Fir.eval cx.P kc ρ J dc | none => .stuck)
  | [], st, st1, altEs, k, h => by
    simp only [tAltsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hp => by simp at hp, fun _ kc ρ J d => Fir.evalAlts_nil cx.P kc ρ J k d⟩
  | .mk k' b :: rest, st, st1, altEs, k, h => by
    unfold tAltsE at h
    obtain ⟨be, sMid, hb, h⟩ := tBind_step_inv h
    obtain ⟨re, sEnd, hr, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle1 := (tCodeE_spec hb).1
    have hle2 := (tAltsE_spec hr).1
    obtain ⟨ihSome, ihNone⟩ := tAltsE_find_sound (k := k) hr
    constructor
    · intro p hp
      simp only [List.find?_cons] at hp
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp only [hbeq, Option.some.injEq] at hp
        subst hp; subst hk
        refine ⟨b, st, sMid, by simp [Code.altsSize], hb, Nat.le_refl _,
          fun g hg => hle2.lifted g hg, hle2.demand,
          fun hok => by cases hok with | cons hbOk _ => exact hbOk,
          fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1,
          fun hpn => by simp only [altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.1,
          fun hnw => by simp only [altsNoWordPrims, Bool.and_eq_true] at hnw; exact hnw.1,
          fun hcr => by simp only [altsNatCoreReps, Bool.and_eq_true] at hcr; exact hcr.1,
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp⟩
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hp
        obtain ⟨b', stA, stB, hsz, hcode, hleA, hlifB, hdemB, hokB, hnfB, hpnB, hnwB, hcrB, hev⟩ :=
          ihSome p hp
        refine ⟨b', stA, stB, by simp only [Code.altsSize]; omega, hcode,
          Nat.le_trans hle1.nextLocal hleA, hlifB, hdemB,
          fun hok => hokB (by cases hok with | cons _ hrOk => exact hrOk),
          fun hnf => hnfB (by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.2),
          fun hpn => hpnB (by simp only [altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.2),
          fun hnw => hnwB (by simp only [altsNoWordPrims, Bool.and_eq_true] at hnw; exact hnw.2),
          fun hcr => hcrB (by simp only [altsNatCoreReps, Bool.and_eq_true] at hcr; exact hcr.2),
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp only [hk, ↓reduceIte]; exact hev kc ρ J d⟩
    · intro hnone kc ρ J d
      simp only [List.find?_cons] at hnone
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp [hbeq] at hnone
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hnone
        rw [Fir.evalAlts_cons]
        simp only [hk, ↓reduceIte]
        exact ihNone hnone kc ρ J d

omit [Field F] [DecidableEq F] in
private theorem tOptE_none_inv {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {st st' : TState} {res : Option Lower.Expr}
    (h : tOptE cx fid fsh retR vm jenv nz offs loaded none st = .ok (res, st')) :
    res = none ∧ st' = st := by
  simp only [tOptE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [Field F] [DecidableEq F] in
private theorem tOptE_some_inv {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {c : Code} {st st' : TState} {res : Option Lower.Expr}
    (h : tOptE cx fid fsh retR vm jenv nz offs loaded (some c) st = .ok (res, st')) :
    ∃ ce, tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (ce, st') ∧ res = some ce := by
  unfold tOptE at h
  obtain ⟨ce, _, hc, h⟩ := tBind_step_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ce, hc, rfl⟩

/-! ### Bound Function-Step Discharge and Master Induction -/

/-- Unclocked join-environment relation local to `BoundSound`'s backward simulation
(matching the clock-free `Fir.eval` conclusion of `BoundSound.evalFn_sound`). -/
inductive BoundTJEnvRel (P : Program) (cert : ShapeCert) (feat : Features) (world : World F) :
    Nat → Heap F → FunShapes → List TJEntry → List Fir.JEntry → Environment F Nat → Prop where
  | nil {d : Nat} {h : Heap F} {fsh : FunShapes} {locals : Environment F Nat} :
      BoundTJEnvRel P cert feat world d h fsh [] [] locals
  | cons {d : Nat} {h : Heap F} {fsh : FunShapes} {ji : TJEntry} {jrest : List TJEntry}
      {je : Fir.JEntry} {Jrest : List Fir.JEntry} {locals localsDef : Environment F Nat}
      (idEq : ji.id = je.id)
      (fnQual : qualifyName ji.fnName = qualified ji.fnName)
      (paramsOk : Fir.Shape.ParamsOk fsh je.params (fsh.join je.id))
      (repsEq : ji.paramReps = je.params.map fun p => repOf P cert feat (fsh.var p))
      (retEq : ji.retRep = repOf P cert feat fsh.ret)
      (capAgree : CapAgree (ji.capVars.map Prod.fst) localsDef locals)
      (sound : ∀ d' < d, ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws r h2,
          EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          TVRs P cert feat h1 ji.paramReps vs ws →
          Fir.Shape.ValsOk cert dummyEnc (fsh.join je.id) vs →
          EvalFnN world d' (qualified ji.fnName) (capWs ++ ws) h1 r h2 →
          ∃ k v, Fir.eval P k (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v ∧
            TVR P cert feat h2 (repOf P cert feat fsh.ret) v r)
      (tail : BoundTJEnvRel P cert feat world d h fsh jrest Jrest locals) :
      BoundTJEnvRel P cert feat world d h fsh (ji :: jrest) (je :: Jrest) locals

theorem BoundTJEnvRel.extend {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {d : Nat} {h h' : Heap F} (ext : Heap.Extends h h')
    {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : BoundTJEnvRel P cert feat world d h fsh jenv J locals) :
    BoundTJEnvRel P cert feat world d h' fsh jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq ca
      (fun d' hd' h1 ext1 => snd d' hd' h1 (ext.trans ext1)) ih

private theorem BoundTJEnvRel.mono_depth {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : BoundTJEnvRel P cert feat world d₂ h fsh jenv J locals) :
    BoundTJEnvRel P cert feat world d₁ h fsh jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq ca
      (fun d' hd' => snd d' (Nat.lt_of_lt_of_le hd' hle)) ih

private theorem BoundTJEnvRel.cons_unused {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat} {nx : String} {wx : SourceValue F}
    (hfresh : nx ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst))
    (hr : BoundTJEnvRel P cert feat world d h fsh jenv J locals) :
    BoundTJEnvRel P cert feat world d h fsh jenv J ((nx, wx) :: locals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hfresh
    exact .cons idEq fnQual pOk rEq retEq (ca.cons_unused hfresh.1) snd (ih hfresh.2)

private theorem BoundTJEnvRel.of_capZip {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat} {capNames : List String} {capVals : List (SourceValue F)}
    (hnd : capNames.Nodup) (hcap : EvalCapArgs locals capNames capVals)
    (hr : BoundTJEnvRel P cert feat world d h fsh jenv J locals) :
    BoundTJEnvRel P cert feat world d h fsh jenv J (capNames.zip capVals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq (ca.of_capZip hnd hcap) snd (ih hcap)

private theorem BoundTJEnvRel.append_right {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {base extra : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst))
    (hr : BoundTJEnvRel P cert feat world d h fsh jenv J base) :
    BoundTJEnvRel P cert feat world d h fsh jenv J (base ++ extra) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq
      (ca.append_right (fun p hp hm => hdisj p hp (List.mem_append_left _ hm)))
      snd
      (ih (fun p hp hm => hdisj p hp (List.mem_append_right _ hm)))

private theorem BoundTJEnvRel.find_lookup {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : BoundTJEnvRel P cert feat world d h fsh jenv J locals)
    {j : JoinId} {ji : TJEntry} (hfind : jenv.find? (·.id == j) = some ji) :
    ∃ je Jrest localsDef,
      Fir.lookupJ j J = some (je, Jrest) ∧
      qualifyName ji.fnName = qualified ji.fnName ∧
      Fir.Shape.ParamsOk fsh je.params (fsh.join j) ∧
      ji.paramReps = je.params.map (fun p => repOf P cert feat (fsh.var p)) ∧
      CapAgree (ji.capVars.map Prod.fst) localsDef locals ∧
      (∀ d' < d, ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws r h2,
          EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          TVRs P cert feat h1 ji.paramReps vs ws →
          Fir.Shape.ValsOk cert dummyEnc (fsh.join j) vs →
          EvalFnN world d' (qualified ji.fnName) (capWs ++ ws) h1 r h2 →
          ∃ k v, Fir.eval P k (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v ∧
            TVR P cert feat h2 (repOf P cert feat fsh.ret) v r) := by
  induction hr with
  | nil => simp at hfind
  | @cons ji' jrest je' Jrest loc' locDef' idEq fnQual pOk rEq retEq ca snd _ ih =>
    simp only [List.find?_cons] at hfind
    by_cases hEq : ji'.id = j
    · have hb : (ji'.id == j) = true := beq_iff_eq.mpr hEq
      rw [hb] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      have hje : je'.id = j := idEq ▸ hEq
      rw [hje] at pOk snd
      exact ⟨je', Jrest, locDef', by simp [Fir.lookupJ, hje], fnQual, pOk, rEq, ca, snd⟩
    · have hb : (ji'.id == j) = false := beq_false_of_ne hEq
      rw [hb] at hfind
      have hneJe : je'.id ≠ j := idEq ▸ hEq
      obtain ⟨je, Jrest', locDef, hlook, hq, hpOk, hrEq, hca, hsnd⟩ := ih hfind
      exact ⟨je, Jrest', locDef, by simp [Fir.lookupJ, hneJe, hlook], hq, hpOk, hrEq, hca, hsnd⟩

/-- Unclocked function-soundness induction hypothesis local to `BoundSound`. -/
def BoundTFunSoundN (P : Program) (cert : ShapeCert) (feat : Features) (world : World F) (d : Nat) :
    Prop :=
  ∀ d' < d, ∀ (f : FunId) (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      TVRs P cert feat h ((fd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn f).var p)) vs ws →
      Fir.Shape.ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      ∃ k v, Fir.evalCall P k f vs = .ok v ∧
        TVR P cert feat h' (repOf P cert feat (cert.fn f).ret) v r

/-- Unclocked code-soundness induction hypothesis local to `BoundSound`. -/
def BoundTCodeSoundAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (world : World F) (d : Nat) : Prop :=
  ∀ (fid : FunId) (fsh : FunShapes) (retR : Rep)
    (vm : TVarMap) (jenv : List TJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : TState) (e : Lower.Expr)
    (ρ : Env) (J : List Fir.JEntry) (locals : Environment F Nat)
    (h : Heap F) (r : SourceValue F) (h' : Heap F),
    let feat := scanFeatures P
    retR = repOf P cert feat fsh.ret →
    isNatCoreRep retR = true →
    CodeOk P cert fsh c →
    codeParamsNodup c = true →
    codeNoWordPrims c = true →
    codeNatCoreReps P cert feat fsh c = true →
    codeNarrowFree P cert fsh c = true →
    (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
    (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true) →
    tCodeE { P, cert, feat, sched } fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
    DemandLe st'.demand lp.demand →
    AllLocalLt st.nextLocal (vm.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
    AllLocalLt st.nextLocal (offs.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (loaded.map fun p => p.2.1) →
    (∀ g ∈ st'.lifted,
      isCleanNoU32 g.body = true ∧
      WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
        (qualifyExprF F (Peephole.rewriteExpr g.body))) →
    EnvOk cert dummyEnc fsh ρ →
    TEnvRel P cert feat h fsh vm ρ locals →
    BoundTJEnvRel P cert feat world d h fsh jenv J locals →
    NzRel ρ nz →
    OffsRel ρ locals offs →
    LoadedRel P cert feat h ρ vm locals loaded →
    EvalExprN world d [] locals (qualifyExprF F e) h r h' →
    ∃ k v, Fir.eval P k ρ J c = .ok v ∧
      TVR P cert feat h' retR v r

/-- Derive `BoundTFunSoundN P cert (scanFeatures P) world d` for a `BoundLoweredWorld`:
calls to bound functions `(f, chip) ∈ bindings` discharge directly via `BoundSound`
(without invoking the induction hypothesis `hCode`); calls to unbound functions discharge
via `blw.hasUnboundFun` + `hCode` (including certified `ptrEq` fast-path wrappers). -/
theorem tFunSoundN_bound_of_tCodeSound {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {bindings : List (FunId × String)}
    {world : World F}
    (fc : FieldCompatible64 F)
    (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BoundSound P cert world g chip)
    (hnc : natCoreProgram P cert = true) {d : Nat}
    (hCode : ∀ d' < d, BoundTCodeSoundAt P cert sched lp world d') :
    BoundTFunSoundN P cert (scanFeatures P) world d := by
  intro d' hd' f fd hfun hsz vs ws h r h' htvrs hvsOk evFn
  by_cases hb : f ∈ bindings.map Prod.fst
  · obtain ⟨⟨g, chip⟩, hmem, hgf⟩ := List.mem_map.mp hb
    dsimp only at hgf
    subst hgf
    obtain ⟨k, v, hrun, htvr⟩ :=
      (hBound g chip hmem).evalFn_sound hfun htvrs hvsOk evFn.toEvalFn
    exact ⟨k, v, by rwa [Fir.run_eq] at hrun, htvr⟩
  · have hchk := natCoreProgram_checked hnc
    obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
    obtain ⟨hpsNodup, hcodeNd, hcodeNoW, hretCore, hparamCore, hcodeCore⟩ :=
      natCoreProgram_funInfo hnc hfun hsz
    obtain ⟨baseIdx, stIn, stOut, body, hnl, _, hcode, hdemLp, hbodyClean, hwfMain, hwfLifted⟩ :=
      blw.hasUnboundFun hnc hfun hsz hb
    set feat := scanFeatures P
    set fsh := cert.fn f
    set ps := fd.params.map Prod.fst
    set paramReps := ps.map fun p => repOf P cert feat (fsh.var p)
    set pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
    set initOffs : OffMap :=
      (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .nat _ => some (p, (nm, 0)) | _ => none
    have hpnsLen : ps.length = pns.length := by simp [ps, pns]
    have hpnsNodup : pns.Nodup :=
      List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
    have hvslen : vs.length = fd.params.length := by
      have := htvrs.length_eq
      simp only [paramReps, ps, List.length_map] at this
      omega
    have henv0 : TEnvRel P cert feat h fsh [] .leaf [] :=
      { rep_eq := fun _ _ _ h => (by cases h), rel := fun _ _ _ _ h _ => (by cases h) }
    have henv : TEnvRel P cert feat h fsh (bindTVm [] ps (pns.zip paramReps))
        (Fir.bindAll .leaf ps vs) (pns.zip ws) := by
      simpa using TEnvRel.bindTVm_append hpnsLen hpnsNodup (by simp) (by simp) henv0 htvrs
    have hvmCore : ∀ p ∈ bindTVm [] ps (pns.zip paramReps), isNatCoreRep p.2.2 = true := by
      intro p hp
      rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
      · cases h1
      · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hnr).2
        rw [← hqEq]; exact hparamCore q hq
    have hpnsLt : AllLocalLt stIn.nextLocal pns := by
      intro s hs
      simp only [pns, List.mem_map, List.mem_range] at hs
      obtain ⟨k, hk, rfl⟩ := hs
      exact ⟨baseIdx + k, by omega, rfl⟩
    have hlocVm : AllLocalLt stIn.nextLocal ((bindTVm [] ps (pns.zip paramReps)).map fun p => p.2.1) := by
      apply AllLocalLt_bindTVm (n := 0) (by intro s hs; cases hs) _ (Nat.zero_le _)
      intro s hs
      obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
      exact hpnsLt _ (List.of_mem_zip hnr).1
    have hlocJ : AllLocalLt stIn.nextLocal (([] : List TJEntry).flatMap fun je => je.capVars.map Prod.fst) := by
      intro s hs; simp at hs
    have hlocOffs : AllLocalLt stIn.nextLocal (initOffs.map fun p => p.2.1) :=
      AllLocalLt_initOffs hpnsLt
    have hEnvOk : EnvOk cert dummyEnc fsh (Fir.bindAll .leaf ps vs) :=
      Fir.Proof.Shape.envOk_bindAll ps fsh.params vs .leaf (Fir.Proof.Shape.envOk_leaf cert dummyEnc fsh)
        hpsOk hvsOk
    have hoffs : OffsRel (Fir.bindAll .leaf ps vs) (pns.zip ws) initOffs := by
      have h0 : OffsRel (Fir.bindAll .leaf ps vs) (([] : Environment F Nat) ++ pns.zip ws) initOffs :=
        OffsRel.of_initOffs (P := P) (cert := cert) (feat := feat) (h := h) (fsh := fsh)
          (ps := ps) (pns := pns) (vs := vs) (ws := ws) (ρ := .leaf) (base := ([] : Environment F Nat))
          hpsNodup hpnsLen hpnsNodup (fun _ _ hm => by simp at hm) htvrs
      rwa [List.nil_append] at h0
    have hlocLoaded : AllLocalLt stIn.nextLocal (([] : LoadedMap).map fun p => p.2.1) := by
      intro s hs; simp at hs
    have hnz : NzRel (Fir.bindAll .leaf ps vs) [] := fun _ hx => by cases hx
    have hRunBody : ∀ (dBody : Nat), dBody < d →
        EvalExprN world dBody [] (pns.zip ws) (qualifyExprF F body) h r h' →
        ∃ k v, Fir.evalCall P k f vs = .ok v ∧ TVR P cert feat h' (repOf P cert feat fsh.ret) v r := by
      intro dBody hdBody evBody
      obtain ⟨k, v, heval, htvr⟩ := hCode dBody hdBody f fsh (repOf P cert feat fsh.ret)
        (bindTVm [] ps (pns.zip paramReps)) [] [] initOffs [] fd.body stIn stOut body
        (Fir.bindAll .leaf ps vs) [] (pns.zip ws) h r h'
        rfl hretCore hbodyOk hcodeNd hcodeNoW hcodeCore
        (coreProgram_codeNarrowFree (natCoreProgram_coreProgram hnc) hfun hsz) hvmCore (fun _ hm => by cases hm)
        hcode hdemLp hlocVm hlocJ hlocOffs hlocLoaded hwfLifted hEnvOk henv .nil hnz hoffs .nil evBody
      refine ⟨k + 1, v, ?_, htvr⟩
      rw [Fir.evalCall_of P (k + 1) hfun]
      simp only [Fir.callFun, hvslen, ↓reduceIte, Sem.later]
      exact heval
    rcases hwfMain with hwfDirect | ⟨w, p0, p1, _, hpnsDrop, hwMem, hwFid, hwfWrap, hwfSlow⟩
    · obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfDirect hbodyClean evFn
      exact hRunBody d' hd' evBody
    · obtain ⟨_, evWrap⟩ :=
        evalFnN_rewritten_clean_inv hwfWrap (isCleanNoU32_ptrEqWrapperBody w pns p0 p1) evFn
      have hPlanOk := discoverPtrEqPlan_checked P cert feat sched
      unfold checkPtrEqPlan at hPlanOk
      simp only [Bool.and_eq_true, List.all_eq_true] at hPlanOk
      obtain ⟨hrefl, hallWraps⟩ := hPlanOk
      have hwrap : checkWrapSpec P cert feat (discoverPtrEqPlan P cert feat sched).cands w = true :=
        hallWraps w hwMem
      have hwrap' := hwrap
      unfold checkWrapSpec at hwrap'
      simp only [Bool.and_eq_true, hwFid, hfun, beq_iff_eq] at hwrap'
      obtain ⟨⟨⟨⟨_, _⟩, hsigCheck⟩, _⟩, _⟩ := hwrap'
      obtain ⟨hfdLen, hdropCheck⟩ := hsigCheck
      have hpsDropEq : (fd.params.map Prod.fst).drop w.prefixLen = ps.drop w.prefixLen := rfl
      rw [hpsDropEq] at hdropCheck
      cases hpsDrop : ps.drop w.prefixLen with
      | nil => simp [hpsDrop] at hdropCheck
      | cons pa r0 =>
        cases r0 with
        | nil => simp [hpsDrop] at hdropCheck
        | cons pb r1 =>
          cases r1 with
          | cons _ _ => simp [hpsDrop] at hdropCheck
          | nil =>
            simp only [hpsDrop, Bool.and_eq_true, beq_iff_eq] at hdropCheck
            obtain ⟨⟨hrepA, hrepB⟩, hrepRet⟩ := hdropCheck
            have hparamRepsDrop : paramReps.drop w.prefixLen = [.data w.dataId, .data w.dataId] := by
              simp only [paramReps, ← List.map_drop, hpsDrop, List.map_cons, List.map_nil, fsh]
              rw [hrepA, hrepB]
            have htvrsDrop := htvrs.drop w.prefixLen
            rw [hparamRepsDrop] at htvrsDrop
            generalize hvsDrop : vs.drop w.prefixLen = vsD at htvrsDrop
            generalize hwsDrop : ws.drop w.prefixLen = wsD at htvrsDrop
            cases htvrsDrop with
            | cons htvr1 rest1 =>
              cases rest1 with
              | cons htvr2 rest2 =>
                cases rest2
                rename_i v1 w1 v2 w2
                have hpnsSplit : pns.take w.prefixLen ++ [p0, p1] = pns := by
                  rw [← hpnsDrop, List.take_append_drop]
                have hvsSplit : vs.take w.prefixLen ++ [v1, v2] = vs := by
                  rw [← hvsDrop, List.take_append_drop]
                have hwsSplit : ws.take w.prefixLen ++ [w1, w2] = ws := by
                  rw [← hwsDrop, List.take_append_drop]
                have hpfxVLen : (vs.take w.prefixLen).length = w.prefixLen := by
                  rw [List.length_take]; omega
                have hwsLen : ws.length = pns.length := by
                  have := htvrs.length_eq
                  simp only [pns, paramReps, ps, List.length_map] at *
                  omega
                have hpfxWLen : (pns.take w.prefixLen).length = (ws.take w.prefixLen).length := by
                  simp [List.length_take, hwsLen]
                have hpnsNd' : (pns.take w.prefixLen ++ [p0, p1]).Nodup :=
                  hpnsSplit.symm ▸ hpnsNodup
                have hvsOk' : ValsOk cert dummyEnc (cert.fn w.fid).params (vs.take w.prefixLen ++ [v1, v2]) := by
                  rw [hwFid, hvsSplit]; exact hvsOk
                have evWrap' : EvalExprN world d' []
                    ((pns.take w.prefixLen ++ [p0, p1]).zip (ws.take w.prefixLen ++ [w1, w2]))
                    (qualifyExprF F (ptrEqWrapperBody w (pns.take w.prefixLen ++ [p0, p1]) p0 p1)) h r h' := by
                  rw [hpnsSplit, hwsSplit]; exact evWrap
                have hres := eval_ptrEqWrapperBody_sound fc.toFieldCompatible hchk
                  blw.toMaskWorld.ctors_names_nodup hrefl hwrap hpnsNd' hpfxVLen hpfxWLen
                  htvr1 htvr2 hvsOk' evWrap'
                rcases hres with ⟨_, k, v, hcall, htvrRet⟩ | ⟨d'', hd'', evSlow⟩
                · exact ⟨k, v, by rw [← hwFid, ← hvsSplit]; exact hcall,
                    by rw [show repOf P cert feat fsh.ret = .enum w.retEnumId from hrepRet]; exact htvrRet⟩
                · rw [hwsSplit] at evSlow
                  obtain ⟨_, evBody⟩ :=
                    evalFnN_rewritten_clean_inv hwfSlow hbodyClean (hwFid ▸ evSlow)
                  exact hRunBody d'' (Nat.lt_trans hd'' hd') evBody

/-- **Master Bound Backward Simulation for `TypedLower.tCodeE`** across all call depths `d`. -/
theorem eval_tCodeE_bound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BoundSound P cert world g chip)
    (hnc : natCoreProgram P cert = true) :
    ∀ d : Nat, BoundTCodeSoundAt P cert sched lp world d := by
  have hchk := natCoreProgram_checked hnc
  have hwf := hchk.wf
  have hkeys := blw.toMaskWorld.ctors_keys_nodup
  have hnd := blw.toMaskWorld.ctors_names_nodup
  have hdatas := natCoreProgram_datasNatCoreReps hnc
  set feat := scanFeatures P
  set cx : TCx := { P, cert, feat, sched }
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihD =>
    have hFunSound : BoundTFunSoundN P cert feat world d :=
      tFunSoundN_bound_of_tCodeSound fc blw hBound hnc ihD
    have bySize : ∀ (n : Nat) (c : Code), c.size = n →
        ∀ fid fsh retR vm jenv nz offs loaded st st' e ρ J locals h r h',
          retR = repOf P cert feat fsh.ret →
          isNatCoreRep retR = true →
          CodeOk P cert fsh c →
          codeParamsNodup c = true →
          codeNoWordPrims c = true →
          codeNatCoreReps P cert feat fsh c = true →
          codeNarrowFree P cert fsh c = true →
          (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
          (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true) →
          tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
          DemandLe st'.demand lp.demand →
          AllLocalLt st.nextLocal (vm.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
          AllLocalLt st.nextLocal (offs.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (loaded.map fun p => p.2.1) →
          (∀ g ∈ st'.lifted,
            isCleanNoU32 g.body = true ∧
            WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
              (qualifyExprF F (Peephole.rewriteExpr g.body))) →
          EnvOk cert dummyEnc fsh ρ →
          TEnvRel P cert feat h fsh vm ρ locals →
          BoundTJEnvRel P cert feat world d h fsh jenv J locals →
          NzRel ρ nz →
          OffsRel ρ locals offs →
          LoadedRel P cert feat h ρ vm locals loaded →
          EvalExprN world d [] locals (qualifyExprF F e) h r h' →
          ∃ k v, Fir.eval P k ρ J c = .ok v ∧ TVR P cert feat h' retR v r := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihS =>
        intro c hcsz fid fsh retR vm jenv nz offs loaded st st' e ρ J locals h r h'
          hretEq hretCore hCodeOk hcpNd hnoW hcore hnf hvmCore hjCore hcode hdemLp
          hlocVm hlocJ hlocOffs hlocLoaded hLifted hEnvOk henv hjenv hnz hoffs hloaded ev
        cases c with
        | bind x rhs k =>
          cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
          | intro hrhsOk hkOk =>
            unfold tCodeE at hcode
            obtain ⟨s1, hle1, _, _, hcode⟩ := markRep_step_inv hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcore
            have hrxCore : isNatCoreRep (repOf P cert feat (fsh.var x)) = true := hcore.1
            have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
            have hBindCore :
                ∀ (sPre : TState) (loc0 : Environment F Nat) (ld0 : LoadedMap)
                  (re : Lower.Expr) (xOff? : Option (String × Nat)) (s2 s4 : TState) (ke : Lower.Expr),
                  tRhsE cx vm nz offs ld0 rhs (cx.rep (fsh.var x)) sPre = .ok ((re, xOff?), s2) →
                  tCodeE cx fid fsh retR ((x, localName s2.nextLocal, cx.rep (fsh.var x)) :: vm) jenv
                    (nz.filter (· != x))
                    (match xOff? with
                      | some off => (x, off) :: offs.filter (·.1 != x)
                      | none => offs.filter (·.1 != x))
                    (ld0.filter (·.1 != x)) k { s2 with nextLocal := s2.nextLocal + 1 } = .ok (ke, s4) →
                  s4 = st' →
                  AllLocalLt sPre.nextLocal (vm.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                  AllLocalLt sPre.nextLocal (offs.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (ld0.map fun p => p.2.1) →
                  TEnvRel P cert feat h fsh vm ρ loc0 →
                  BoundTJEnvRel P cert feat world d h fsh jenv J loc0 →
                  OffsRel ρ loc0 offs →
                  LoadedRel P cert feat h ρ vm loc0 ld0 →
                  EvalExprN world d [] loc0 (qualifyExprF F (letE (localName s2.nextLocal) re ke)) h r h' →
                  ∃ k' v', Fir.eval P k' ρ J (.bind x rhs k) = .ok v' ∧ TVR P cert feat h' retR v' r := by
              intro sPre loc0 ld0 re xOff? s2 s4 ke hrhs hk hs4Eq
                hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evLet
              subst hs4Eq
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at evLet
              obtain ⟨w1, hm, evRhs, evK⟩ := evalExprN_let_bind_inv evLet
              have hle2 := (tRhsE_spec hrhs).1
              have hle4 := (tCodeE_spec hk).1
              have hle3 : TStateLe s2 { s2 with nextLocal := s2.nextLocal + 1 } :=
                ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
              have hdemS2 : DemandLe s2.demand lp.demand :=
                ((hle3.demand.trans hle4.demand).trans hdemLp)
              have hPreLeS2 : sPre.nextLocal ≤ s2.nextLocal := hle2.nextLocal
              have hfreshVm : localName s2.nextLocal ∉ vm.map (fun p => p.2.1) :=
                (hlocVm0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshJ : localName s2.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                (hlocJ0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshOffs : localName s2.nextLocal ∉ offs.map (fun p => p.2.1) :=
                (hlocOffs0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshLoaded : localName s2.nextLocal ∉ ld0.map (fun p => p.2.1) :=
                (hlocLoaded0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hvmCore' : ∀ p ∈ ((x, localName s2.nextLocal, repOf P cert feat (fsh.var x)) :: vm),
                  isNatCoreRep p.2.2 = true := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hrxCore
                · exact hvmCore p htl
              have hlocVm' : AllLocalLt (s2.nextLocal + 1)
                  (((x, localName s2.nextLocal, repOf P cert feat (fsh.var x)) :: vm).map fun p => p.2.1) := by
                intro s hs
                simp only [List.map_cons, List.mem_cons] at hs
                rcases hs with rfl | htl
                · exact ⟨s2.nextLocal, by omega, rfl⟩
                · exact hlocVm0.mono (by omega) s htl
              have hlocJ' : AllLocalLt (s2.nextLocal + 1)
                  (jenv.flatMap fun je => je.capVars.map Prod.fst) :=
                hlocJ0.mono (by omega)
              have hlocLoaded' : AllLocalLt (s2.nextLocal + 1)
                  ((ld0.filter (·.1 != x)).map fun p => p.2.1) :=
                AllLocalLt_loaded_filter hlocLoaded0 (by omega)
              by_cases hcall : ∃ g as, rhs = .call g as
              · obtain ⟨g, as, rfl⟩ := hcall
                unfold tRhsE at hrhs
                dsimp only [cx] at hrhs
                cases hfun : P.fun? g with
                | none => simp only [hfun] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun x s => by cases x <;> rfl))
                | some gd =>
                  simp only [hfun] at hrhs
                  by_cases hsz : g < P.size
                  · simp only [hsz, ↓reduceIte] at hrhs
                    by_cases har : (as.length == gd.params.length) = true
                    · simp only [har, ↓reduceIte] at hrhs
                      obtain ⟨argEs, s2a, hmap, hrhs⟩ := tBind_step_inv hrhs
                      obtain ⟨eCo, s2b, hco, hrhs⟩ := tBind_step_inv hrhs
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
                      obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                      obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                      have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                        paramsOk_eq_map hgParamsOk
                      obtain ⟨_, _, _, hgRetCore, hgParamCore, _⟩ := natCoreProgram_funInfo hnc hfun hsz
                      have hσsCore : ∀ σ ∈ (cert.fn g).params, isNatCoreRep (repOf P cert feat σ) = true := by
                        intro σ hσ
                        rw [hgParamsEq] at hσ
                        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ
                        exact hgParamCore p hp
                      have hmap' : ((as.zip ((cert.fn g).params.map fun σ => repOf P cert feat σ)).mapM
                          (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) sPre = .ok (argEs, s2a) := by
                        have hrepsEq : ((cert.fn g).params.map fun σ => repOf P cert feat σ) =
                            (gd.params.map Prod.fst).map (fun p => cx.rep ((cx.funShapes g).var p)) := by
                          rw [hgParamsEq, List.map_map]; rfl
                        rwa [hrepsEq]
                      have hdemS2a : DemandLe s2a.demand lp.demand :=
                        (coerceE_spec hco).1.demand.trans hdemS2
                      obtain ⟨v1, ⟨vs, hvs, k1, hcall1, hv1Ok⟩, htvr1, ext12⟩ :=
                        eval_coerceE_bound fc blw hwf hkeys hnd hdatas hco hgRetCore hrxCore hdemS2 evRhs
                          (Q := fun v => ∃ vs, Fir.evalArgs ρ as = some vs ∧
                            ∃ k1, Fir.evalCall P k1 g vs = .ok v ∧ ValOk cert dummyEnc (fsh.var x) v)
                          (fun w0 hm0 evCall => by
                            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
                              Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                            obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ := evalExprN_call_inv evCall
                            have hargsEv' : EvalArgsN world d [] loc0 (argEs.map (qualifyExprF F)) h ws hm1 :=
                              hargsEv
                            obtain ⟨vs, hvs, hvsOk, htvrs, ext1⟩ :=
                              eval_tArgEs_bound fc blw hwf hkeys hnd hdatas hvmCore hEnvOk
                                hArgsOk hσsCore hmap' hdemS2a henv0 hargsEv'
                            have htvrs' : TVRs P cert feat hm1
                                ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))
                                vs ws := by
                              simpa [feat, hgParamsEq, List.map_map, Function.comp_def] using htvrs
                            obtain ⟨k1, v1, hcall1, htvr1⟩ :=
                              hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 htvrs' hvsOk hcal
                            have hv1Ok := hRetImp v1 (evalCall_valOk hchk hsz hvsOk hcall1)
                            exact ⟨v1, ⟨vs, hvs, k1, hcall1, hv1Ok⟩, htvr1, ext1.trans hcal.heap_extends⟩)
                          (fun _ ⟨_, _, _, _, hvOk⟩ => CoerceTargetOk.of_valOk hvOk)
                      have henv' := (henv0.extend ext12).cons_fresh hfreshVm rfl htvr1
                      have hjenv' := (hjenv0.extend ext12).cons_unused (wx := w1) hfreshJ
                      have hnz' := hnz.filter_ne x v1
                      have hoffs' := hoffs0.update (x := x) (nx := localName s2b.nextLocal) (v := v1)
                        (w1 := w1) (xOff? := none) hfreshOffs (fun _ _ h0 => by cases h0)
                      have hloaded' := (hloaded0.extend ext12).filter_bind (x := x) (nx := localName s2b.nextLocal)
                        (rx := repOf P cert feat (fsh.var x)) (v := v1) (w1 := w1) hfreshLoaded
                      have hlocOffs' := AllLocalLt_offs_update (m := s2b.nextLocal + 1) hlocVm0 hlocOffs0
                        (x := x) (xOff? := none) (fun _ _ h0 => by cases h0) (by omega)
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                      obtain ⟨k2, v2, heval2, htvr2⟩ :=
                        ihS k.size hkSize k rfl fid fsh retR _ jenv _ _ _ _ s4 ke
                          (ρ.insert x v1) J ((localName s2b.nextLocal, w1) :: loc0) hm r h'
                          hretEq hretCore hkOk hcpNd hnoW.2 hcore.2 (codeNarrowFree_bind hnf) hvmCore' hjCore hk hdemLp
                          hlocVm' hlocJ' hlocOffs' hlocLoaded' hLifted hEnvOk' henv' hjenv' hnz' hoffs' hloaded' evK
                      refine ⟨max k1 k2, v2, ?_, htvr2⟩
                      rw [Fir.eval_bindCall, hvs]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                      rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left k1 k2)]
                      simp only [Sem.Result.bind_ok]
                      exact FirFacts.eval_mono P heval2 (Nat.le_max_right k1 k2)
                    · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                      simp only [harf, Bool.false_eq_true, ↓reduceIte] at hrhs
                      obtain ⟨_, _, h1, _⟩ := tBind_step_inv hrhs
                      exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
                  · simp only [hsz, ↓reduceIte] at hrhs
                    obtain ⟨_, _, h1, _⟩ := tBind_step_inv hrhs
                    exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
              · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
                have hnoWR : noWordRhs rhs = true := by cases rhs <;> exact hnoW.1
                obtain ⟨v1, hEvalRhs, hv1Ok, htvr1, ext1, hxOff⟩ :=
                  eval_tRhsE_noncall_bound fc blw hwf hkeys hnd hdatas hnoWR hrhsOk hEnvOk hvmCore
                    hlocVm0 hrxCore hrhs hdemS2 henv0 hnz hoffs0 hloaded0 hnotCall evRhs
                have henv' := (henv0.extend ext1).cons_fresh hfreshVm rfl htvr1
                have hjenv' := (hjenv0.extend ext1).cons_unused (wx := w1) hfreshJ
                have hnz' := hnz.filter_ne x v1
                have hoffs' := hoffs0.update (x := x) (nx := localName s2.nextLocal) (v := v1)
                  (w1 := w1) (xOff? := xOff?) hfreshOffs (fun baseNm d0 ho => by
                    obtain ⟨hmem, n0, hvEq, hn0, hbase⟩ := hxOff baseNm d0 ho
                    have hneNx : localName s2.nextLocal ≠ baseNm := by
                      intro heq; subst heq
                      rcases hmem with hm1 | hm2
                      · exact hfreshVm hm1
                      · exact hfreshOffs hm2
                    exact ⟨hneNx, n0, hvEq, hn0, hbase⟩)
                have hloaded' := (hloaded0.extend ext1).filter_bind (x := x) (nx := localName s2.nextLocal)
                  (rx := repOf P cert feat (fsh.var x)) (v := v1) (w1 := w1) hfreshLoaded
                have hlocOffs' := AllLocalLt_offs_update (m := s2.nextLocal + 1) hlocVm0 hlocOffs0
                  (x := x) (xOff? := xOff?) (fun baseNm d0 ho => (hxOff baseNm d0 ho).1) (by omega)
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                cases xOff? <;>
                  (obtain ⟨k2, v2, heval2, htvr2⟩ :=
                    ihS k.size hkSize k rfl fid fsh retR _ jenv _ _ _ _ s4 ke
                      (ρ.insert x v1) J ((localName s2.nextLocal, w1) :: loc0) hm r h'
                      hretEq hretCore hkOk hcpNd hnoW.2 hcore.2 (codeNarrowFree_bind hnf) hvmCore' hjCore hk hdemLp
                      hlocVm' hlocJ' hlocOffs' hlocLoaded' hLifted hEnvOk' henv' hjenv' hnz' hoffs' hloaded' evK;
                   refine ⟨k2, v2, ?_, htvr2⟩;
                   rw [Fir.eval_bindRhs P k2 ρ J x rhs k hnotCall, hEvalRhs];
                   exact heval2)
            cases hpre : preloadProj? cx vm loaded x rhs k with
            | some znd =>
              rcases znd with ⟨z, nzNm, dZ⟩
              simp only [hpre] at hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := tBind_step_inv hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
              obtain ⟨ke, s4, hk, hcode⟩ := tBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at ev
              obtain ⟨wNode, hm0, evLoad, evInner⟩ := evalExprN_let_bind_inv ev
              obtain ⟨hlookZ, hptrZ⟩ := preloadProj?_some hpre
              obtain ⟨rfl, vz, hρz, hnodeZ⟩ := evalExprN_load_ptr_data hlookZ hptrZ henv
                (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
              have hle1Nl : st.nextLocal ≤ s1.nextLocal := hle1.nextLocal
              have hle1Succ : st.nextLocal ≤ s1.nextLocal + 1 := Nat.le_trans hle1Nl (Nat.le_succ _)
              have hfreshVm0 : localName s1.nextLocal ∉ vm.map (fun p => p.2.1) :=
                (hlocVm.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshJ0 : localName s1.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                (hlocJ.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshOffs0 : localName s1.nextLocal ∉ offs.map (fun p => p.2.1) :=
                (hlocOffs.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshLoaded0 : localName s1.nextLocal ∉ loaded.map (fun p => p.2.1) :=
                (hlocLoaded.mono hle1Nl).not_mem (Nat.le_refl _)
              exact hBindCore { s1 with nextLocal := s1.nextLocal + 1 }
                ((localName s1.nextLocal, wNode) :: locals)
                ((z, (localName s1.nextLocal, dZ)) :: loaded.filter (·.1 != z))
                re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1Succ) (hlocJ.mono hle1Succ) (hlocOffs.mono hle1Succ)
                (AllLocalLt_loaded_insert hlocLoaded (Nat.lt_succ_self _) hle1Succ)
                (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                (hoffs.cons_unused hfreshOffs0)
                (hloaded.insert hlookZ hptrZ hρz hnodeZ hfreshLoaded0)
                (by simpa only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map] using evInner)
            | none =>
              simp only [hpre] at hcode
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := tBind_step_inv hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
              obtain ⟨ke, s4, hk, hcode⟩ := tBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              exact hBindCore s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1.nextLocal) (hlocJ.mono hle1.nextLocal)
                (hlocOffs.mono hle1.nextLocal) (hlocLoaded.mono hle1.nextLocal)
                henv hjenv hoffs hloaded ev
        | jp j ps isRec body k =>
          cases hCodeOk with
          | jp hpsOk hbodyOk hkOk =>
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcore
            have hpsNodup : ps.Nodup := (Lower.allDistinct_iff_nodup ps).mp hcpNd.1.1
            have hpsCore : ∀ p ∈ ps, isNatCoreRep (repOf P cert feat (fsh.var p)) = true :=
              List.all_eq_true.mp hcore.1.1
            unfold tCodeE at hcode
            obtain ⟨hle1, hcode⟩ := tFreshJp_step_inv hcode (fun _ => rfl)
            obtain ⟨s2, hle2, _, _, hcode⟩ := forIn_markRep_step_inv (g := Prod.snd) hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨s3, hle3, _, _, hcode⟩ := forIn_markRep_step_inv (g := id) hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨s4, hle4, _, _, hcode⟩ := markRep_step_inv hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨hle5, hcode⟩ := tFreshLocals_step_inv hcode (fun _ => rfl) (fun _ _ => rfl)
            obtain ⟨bodyExpr, s6, hbody, hcode⟩ := tBind_step_inv hcode
            obtain ⟨hle7, hk⟩ := tEmitLifted_step_inv hcode (fun _ _ => rfl)
            have hCapSpec : ∀ (fCap : TVarMap → List TJEntry → List Var → JoinId → Bool → Code → Bool → List (String × Rep)),
                (∀ vm jenv ps j isRec body fc,
                  ((fCap vm jenv ps j isRec body fc).map Prod.fst).Nodup ∧
                  ∀ p ∈ fCap vm jenv ps j isRec body fc,
                    p ∈ (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars) →
                ∀ (fBV : TVarMap → List Var → List (String × Rep) → TVarMap),
                (∀ vm ps nrs, fBV vm ps nrs = bindTVm vm ps nrs) →
                let capVars := fCap vm jenv ps j isRec body cx.sched.filterJpCaptures
                let jpName := jpFunName fid st.nextJp
                let paramReps := ps.map fun p => cx.rep (fsh.var p)
                let pns := (List.range ps.length).map fun i => localName (s4.nextLocal + i)
                let ji : TJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
                let bodyVm := fBV vm ps (pns.zip paramReps)
                let bodyJenv := if isRec then ji :: jenv else jenv
                let bodyNz := nz.filter fun v => !ps.contains v
                let bodyOffs : OffMap :=
                  (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
                    match r with | .nat _ => some (p, (nm, 0)) | _ => none
                let liftedFn : Lower.Fn := {
                  name := jpName
                  params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
                    (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
                  result := cx.aiurTy retR
                  body := bodyExpr
                  isInline := shouldInlineJp cx.sched j isRec body k (cx.sched.forFun fid).splitFastpath
                }
                tCodeE cx fid fsh retR bodyVm bodyJenv bodyNz bodyOffs [] body
                  { s4 with nextLocal := s4.nextLocal + ps.length } = .ok (bodyExpr, s6) →
                tCodeE cx fid fsh retR vm (ji :: jenv) nz offs loaded k
                  { s6 with lifted := s6.lifted ++ [liftedFn] } = .ok (e, st') →
                ∃ kOut vOut, Fir.eval P kOut ρ J (.jp j ps isRec body k) = .ok vOut ∧
                  TVR P cert feat h' retR vOut r := by
              intro fCap hCap fBV hBV capVars jpName paramReps pns ji bodyVm bodyJenv bodyNz bodyOffs
                liftedFn hbody' hk'
              have hbodyVmEq : bodyVm = bindTVm vm ps (pns.zip paramReps) := hBV _ _ _
              obtain ⟨hcapNodup, hcapMem⟩ := hCap vm jenv ps j isRec body cx.sched.filterJpCaptures
              have hlePre : TStateLe st s4 := ((hle1.trans hle2).trans hle3).trans hle4
              have hle6 := (tCodeE_spec hbody').1
              have hle8 := (tCodeE_spec hk').1
              have hdem6 : DemandLe s6.demand lp.demand := (hle7.demand.trans hle8.demand).trans hdemLp
              have hlocCap : AllLocalLt st.nextLocal (capVars.map Prod.fst) := by
                intro s hs
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                rcases List.mem_append.mp (hcapMem p hp) with h1 | h2
                · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1
                  exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
                · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2
                  exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
              have hpnsLen : ps.length = pns.length := by simp [pns]
              have hpnsNodup : pns.Nodup :=
                List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
              have hpnsLt : AllLocalLt (s4.nextLocal + ps.length) pns := by
                intro s hs
                simp only [pns, List.mem_map, List.mem_range] at hs
                obtain ⟨idx, hidx, rfl⟩ := hs
                exact ⟨s4.nextLocal + idx, by omega, rfl⟩
              have hpnsNotInCap : ∀ p ∈ pns, p ∉ capVars.map Prod.fst := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocCap.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hpnsNotInVm : ∀ p ∈ pns, p ∉ vm.map (fun q => q.2.1) := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocVm.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hpnsNotInJ : ∀ p ∈ pns, p ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocJ.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hwfLiftedBody : ∀ g ∈ s6.lifted,
                  isCleanNoU32 g.body = true ∧
                  WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr g.body)) := by
                intro g hg
                exact hLifted g (hle8.lifted g (List.mem_append_left _ hg))
              have hwfJpRaw : isCleanNoU32 liftedFn.body = true ∧
                  WorldHasFn world (qualified liftedFn.name) (liftedFn.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr liftedFn.body)) :=
                hLifted liftedFn (hle8.lifted liftedFn (List.mem_append_right _ List.mem_cons_self))
              have hliftedParams : liftedFn.params.map Prod.fst = capVars.map Prod.fst ++ pns := by
                simp only [liftedFn, List.map_append, List.map_map]
                congr 1
                have hlenZip : pns.length = paramReps.length := by simp [pns, paramReps]
                change (pns.zip paramReps).map Prod.fst = pns
                exact List.map_fst_zip (Nat.le_of_eq hlenZip)
              have hbodyClean : isCleanNoU32 bodyExpr = true := hwfJpRaw.1
              have hwfJp : WorldHasFn world (qualified jpName) (capVars.map Prod.fst ++ pns)
                  (qualifyExprF F (Peephole.rewriteExpr bodyExpr)) := by
                simpa [liftedFn, hliftedParams] using hwfJpRaw.2
              have hparamRepsCore : ∀ pr ∈ paramReps, isNatCoreRep pr = true := by
                intro pr hpr
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
                exact hpsCore p hp
              have hbodyVmCore : ∀ p ∈ bodyVm, isNatCoreRep p.2.2 = true := by
                rw [hbodyVmEq]
                intro p hp
                rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
                · exact hvmCore p h1
                · exact hparamRepsCore nr.2 (List.of_mem_zip hnr).2
              have hjCoreCons : ∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, isNatCoreRep pr = true := by
                intro ji' hji'
                rcases List.mem_cons.mp hji' with rfl | htl
                · exact hparamRepsCore
                · exact hjCore ji' htl
              have hjCoreBody : ∀ ji' ∈ bodyJenv, ∀ pr ∈ ji'.paramReps, isNatCoreRep pr = true := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hjCore
                · exact hjCoreCons
              have hlePreNl : st.nextLocal ≤ s4.nextLocal := hlePre.nextLocal
              have hlocVmBody : AllLocalLt (s4.nextLocal + ps.length) (bodyVm.map fun p => p.2.1) := by
                rw [hbodyVmEq]
                apply AllLocalLt_bindTVm hlocVm _ (by omega)
                intro s hs
                obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
                exact hpnsLt _ (List.of_mem_zip hnr).1
              have hlocJBody : AllLocalLt (s4.nextLocal + ps.length)
                  (bodyJenv.flatMap fun je => je.capVars.map Prod.fst) := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hlocJ.mono (by omega)
                · intro s hs
                  rcases List.mem_append.mp hs with h1 | h2
                  · exact hlocCap.mono (by omega) s h1
                  · exact hlocJ.mono (by omega) s h2
              have hlocOffsBody : AllLocalLt (s4.nextLocal + ps.length) (bodyOffs.map fun p => p.2.1) :=
                AllLocalLt_initOffs hpnsLt
              set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := body, isRec := isRec }
              have jiSound : ∀ m < d, ∀ h1, Heap.Extends h h1 →
                  ∀ capWs vs ws r1 h2,
                    EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
                    TVRs P cert feat h1 ji.paramReps vs ws →
                    ValsOk cert dummyEnc (fsh.join j) vs →
                    EvalFnN world m (qualified ji.fnName) (capWs ++ ws) h1 r1 h2 →
                    ∃ k' v', Fir.eval P k' (Fir.bindAll ρ ps vs) (je.after J) body = .ok v' ∧
                      TVR P cert feat h2 (repOf P cert feat fsh.ret) v' r1 := by
                intro m
                induction m using Nat.strongRecOn with
                | _ m ihM =>
                  intro hmLt h1 ext1 capWs vs ws r1 h2 hcapDef htvrs hvsOk evJp
                  obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfJp hbodyClean evJp
                  have hcapLen : capWs.length = (capVars.map Prod.fst).length := hcapDef.length_eq
                  have hzipEq : (capVars.map Prod.fst ++ pns).zip (capWs ++ ws) =
                      (capVars.map Prod.fst).zip capWs ++ pns.zip ws :=
                    List.zip_append (by omega)
                  rw [hzipEq] at evBody
                  have henvCap : TEnvRel P cert feat h1 fsh vm ρ ((capVars.map Prod.fst).zip capWs) :=
                    (henv.extend ext1).of_capZip hcapNodup hcapDef
                  have hpnsDisjBase : ∀ p ∈ pns, p ∉ ((capVars.map Prod.fst).zip capWs).map Prod.fst := by
                    intro p hp hmem
                    rw [List.map_fst_zip (by omega)] at hmem
                    exact hpnsNotInCap p hp hmem
                  have henvBody : TEnvRel P cert feat h1 fsh bodyVm (Fir.bindAll ρ ps vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    rw [hbodyVmEq]
                    exact TEnvRel.bindTVm_append hpnsLen hpnsNodup hpnsDisjBase hpnsNotInVm henvCap htvrs
                  have hdisjJExtra : ∀ p ∈ pns.zip ws,
                      p.1 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                    fun p hp => hpnsNotInJ p.1 (List.of_mem_zip hp).1
                  have hjenvBase : BoundTJEnvRel P cert feat world m h1 fsh jenv J
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
                    (((hjenv.extend ext1).mono_depth (Nat.le_of_lt hmLt)).of_capZip hcapNodup hcapDef).append_right
                      hdisjJExtra
                  have hjenvBody : BoundTJEnvRel P cert feat world m h1 fsh bodyJenv (je.after J)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    dsimp only [bodyJenv]
                    cases hrec : isRec with
                    | false =>
                      simpa [je, Fir.JEntry.after, hrec] using hjenvBase
                    | true =>
                      simp only [je, Fir.JEntry.after, hrec, ↓reduceIte]
                      have hcaRec : CapAgree (ji.capVars.map Prod.fst) locals
                          ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
                        ((CapAgree.refl (capVars.map Prod.fst) locals).of_capZip hcapNodup hcapDef).append_right
                          (fun p hp => hpnsNotInCap p.1 (List.of_mem_zip hp).1)
                      refine .cons rfl (qualifyName_jpFunName fid st.nextJp) hpsOk rfl hretEq hcaRec ?_ hjenvBase
                      intro m' hm' h1' ext1' capWs' vs' ws' r1' h2' hcapDef' htvrs' hvsOk' evRec
                      have hres := ihM m' hm' (Nat.lt_trans hm' hmLt) h1' (ext1.trans ext1')
                        capWs' vs' ws' r1' h2' hcapDef' htvrs' hvsOk' evRec
                      simpa [je, Fir.JEntry.after, hrec] using hres
                  have hEnvOkBody : EnvOk cert dummyEnc fsh (Fir.bindAll ρ ps vs) :=
                    Fir.Proof.Shape.envOk_bindAll ps (fsh.join j) vs ρ hEnvOk hpsOk hvsOk
                  have hnzBody : NzRel (Fir.bindAll ρ ps vs) bodyNz := hnz.filter_bindAll ps vs
                  have hoffsBody : OffsRel (Fir.bindAll ρ ps vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) bodyOffs :=
                    OffsRel.of_initOffs hpsNodup hpnsLen hpnsNodup hpnsDisjBase htvrs
                  have hlocLoadedBody : AllLocalLt (s4.nextLocal + ps.length) (([] : LoadedMap).map fun p => p.2.1) := by
                    intro s hs; simp at hs
                  obtain ⟨k', v', hevB, htvrB⟩ := ihD m hmLt fid fsh retR bodyVm bodyJenv bodyNz bodyOffs []
                    body _ s6 bodyExpr (Fir.bindAll ρ ps vs) (je.after J)
                    ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) h1 r1 h2
                    hretEq hretCore hbodyOk hcpNd.1.2 hnoW.1 hcore.1.2 (codeNarrowFree_jp hnf).1 hbodyVmCore hjCoreBody
                    hbody' hdem6 hlocVmBody hlocJBody hlocOffsBody hlocLoadedBody hwfLiftedBody
                    hEnvOkBody henvBody hjenvBody hnzBody hoffsBody .nil evBody
                  exact ⟨k', v', hevB, hretEq ▸ htvrB⟩
              have hst6Ge : st.nextLocal ≤ s6.nextLocal :=
                Nat.le_trans (Nat.le_trans hlePre.nextLocal (Nat.le_add_right _ _)) hle6.nextLocal
              have hlocVmK : AllLocalLt s6.nextLocal (vm.map fun p => p.2.1) := hlocVm.mono hst6Ge
              have hlocJK : AllLocalLt s6.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
                intro s hs
                simp only [List.flatMap_cons, List.mem_append] at hs
                rcases hs with h1 | h2
                · exact hlocCap.mono hst6Ge s h1
                · exact hlocJ.mono hst6Ge s h2
              have hlocOffsK : AllLocalLt s6.nextLocal (offs.map fun p => p.2.1) := hlocOffs.mono hst6Ge
              have hlocLoadedK : AllLocalLt s6.nextLocal (loaded.map fun p => p.2.1) := hlocLoaded.mono hst6Ge
              have hjenvK : BoundTJEnvRel P cert feat world d h fsh (ji :: jenv) (je :: J) locals :=
                .cons rfl (qualifyName_jpFunName fid st.nextJp) hpsOk rfl hretEq
                  (CapAgree.refl _ locals) jiSound hjenv
              have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
              obtain ⟨kOut, vOut, hevalK, htvrOut⟩ := ihS k.size hkSize k rfl fid fsh retR vm
                (ji :: jenv) nz offs loaded _ st' e ρ (je :: J) locals h r h'
                hretEq hretCore hkOk hcpNd.2 hnoW.2 hcore.2 (codeNarrowFree_jp hnf).2 hvmCore hjCoreCons
                hk' hdemLp hlocVmK hlocJK hlocOffsK hlocLoadedK hLifted hEnvOk henv hjenvK hnz hoffs hloaded ev
              exact ⟨kOut, vOut, by rw [Fir.eval_jp]; exact hevalK, htvrOut⟩
            exact hCapSpec _ (collectJpCaptures_poly _ _ fun _ _ _ _ _ _ _ => rfl)
              _ (bindTVm_poly _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
              hbody hk
        | jmp j as =>
          cases hCodeOk with
          | jmp hArgsOk =>
            unfold tCodeE at hcode
            cases hf : jenv.find? (·.id == j) with
            | none => simp only [hf] at hcode; exact False.elim (tLift_throw_elim hcode (fun x s => by cases x <;> rfl))
            | some ji =>
              simp only [hf] at hcode
              by_cases har : (as.length == ji.paramReps.length) = true
              · simp only [har, ↓reduceIte] at hcode
                obtain ⟨argEs, s1, hmap, hcode⟩ := tBind_step_inv hcode
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                obtain ⟨rfl, rfl⟩ := hcode
                obtain ⟨je, Jrest, localsDef, hlookJ, hqual, hParamsOk, hRepsEq, hCapAgree, hJSound⟩ :=
                  hjenv.find_lookup hf
                have hJoinEq : fsh.join j = je.params.map fsh.var := paramsOk_eq_map hParamsOk
                have hRepsMap : ji.paramReps = (fsh.join j).map fun σ => repOf P cert feat σ := by
                  rw [hRepsEq, hJoinEq, List.map_map]; rfl
                have hσsCore : ∀ σ ∈ fsh.join j, isNatCoreRep (repOf P cert feat σ) = true := by
                  intro σ hσ
                  have hjiMem : ji ∈ jenv := List.mem_of_find?_eq_some hf
                  apply hjCore ji hjiMem
                  rw [hRepsMap]
                  exact List.mem_map.mpr ⟨σ, hσ, rfl⟩
                simp only [callE, qualifyExprF, qualifyExpr, hqual, Option.map_some,
                  Aiur.Generic.Expr.map, List.map_append, List.map_map] at ev
                obtain ⟨d', allWs, hm, hd', hargsEv, hcal⟩ := evalExprN_call_inv ev
                obtain ⟨capWs, argWs, hm1, rfl, hcapEv, hargEv⟩ := evalArgsN_append_inv hargsEv
                have hcapEv' : EvalArgsN world d [] locals
                    ((ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm)) h capWs hm1 := by
                  simpa [qualifyExprF, List.map_map, Function.comp_def] using hcapEv
                obtain ⟨hcapLoc, hm1Eq⟩ := eval_capNames_any hcapEv'
                rw [hm1Eq] at hargEv
                have hcapDef := evalCapArgs_of_capAgree hCapAgree hcapLoc
                have hmap' : ((as.zip ((fsh.join j).map fun σ => repOf P cert feat σ)).mapM
                    (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) st = .ok (argEs, s1) := by
                  rwa [← hRepsMap]
                have hargEv' : EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h argWs hm := hargEv
                obtain ⟨vs, hvs, hvsOk, htvrs, ext1⟩ :=
                  eval_tArgEs_bound fc blw hwf hkeys hnd hdatas hvmCore hEnvOk
                    hArgsOk hσsCore hmap' hdemLp henv hargEv'
                have htvrs' : TVRs P cert feat hm ji.paramReps vs argWs := by rwa [hRepsMap]
                have hvslen : vs.length = je.params.length := by
                  have h1 := htvrs.length_eq
                  rw [hJoinEq] at h1
                  simp only [List.length_map] at h1
                  omega
                obtain ⟨k1, v1, heval1, htvr1⟩ :=
                  hJSound d' hd' hm ext1 capWs vs argWs r h' hcapDef htvrs' hvsOk hcal
                refine ⟨k1 + 1, v1, ?_, hretEq ▸ htvr1⟩
                rw [Fir.eval_jmp, hlookJ, hvs]
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, hvslen, ↓reduceIte]
                cases je.charged
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact FirFacts.eval_mono P heval1 (Nat.le_succ k1)
                · simp [Sem.later, heval1]
              · have harf : (as.length == ji.paramReps.length) = false := Bool.eq_false_iff.mpr har
                simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := tBind_step_inv hcode
                exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
        | case x alts dOpt =>
          cases hCodeOk with
          | case hAltsOk hOptOk =>
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcore
            unfold tCodeE at hcode
            cases hlook : vm.lookup x with
            | none => simp only [hlook] at hcode; exact False.elim (tLift_throw_elim hcode (fun x s => by cases x <;> rfl))
            | some nr =>
              rcases nr with ⟨nx, rx⟩
              simp only [hlook] at hcode
              have hrxCore : isNatCoreRep rx = true := hvmCore (x, (nx, rx)) (mem_of_lookup_eq_some hlook)
              have hCaseCore :
                  ∀ (scrutNm : String) (ld0 : LoadedMap) (s0 s1 s2 : TState)
                    (altEs : List (CtorKey × Lower.Expr)) (dE : Option Lower.Expr) (ce : Lower.Expr)
                    (loc0 : Environment F Nat) (wx : SourceValue F) (vx : Fir.Val),
                    tAltsE cx fid fsh retR vm jenv nz offs ld0 x rx alts s0 = .ok (altEs, s1) →
                    tOptE cx fid fsh retR vm jenv nz offs ld0 dOpt s1 = .ok (dE, s2) →
                    tCaseE cx scrutNm rx retR altEs dE s2 = .ok (ce, st') →
                    ρ.get? x = some vx →
                    loc0.find? (·.1 == scrutNm) = some (scrutNm, wx) →
                    TVRScrut P cert feat h rx vx wx →
                    AllLocalLt s0.nextLocal (vm.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                    AllLocalLt s0.nextLocal (offs.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (ld0.map fun p => p.2.1) →
                    TEnvRel P cert feat h fsh vm ρ loc0 →
                    BoundTJEnvRel P cert feat world d h fsh jenv J loc0 →
                    OffsRel ρ loc0 offs →
                    LoadedRel P cert feat h ρ vm loc0 ld0 →
                    EvalExprN world d [] loc0 (qualifyExprF F ce) h r h' →
                    ∃ k' v', Fir.eval P k' ρ J (.case x alts dOpt) = .ok v' ∧ TVR P cert feat h' retR v' r := by
                intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
                  halts hdOpt hcase hρx hlocx htvrX
                  hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evCase
                have hleAlts := (tAltsE_spec halts).1
                have hleOpt := (tOptE_spec hdOpt).1
                have hleCase := (tCaseE_spec hcase).1
                obtain ⟨ck, fs, be, loc', hasCtor, hbranch, evBe, hlocRel⟩ :=
                  eval_tCaseE fc hkeys hnd hrxCore hcase hlocx htvrX evCase
                have hdemS2 : DemandLe s2.demand lp.demand := hleCase.demand.trans hdemLp
                have hdemS1 : DemandLe s1.demand lp.demand := hleOpt.demand.trans hdemS2
                have hlifS2 : ∀ g ∈ s2.lifted,
                    isCleanNoU32 g.body = true ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hLifted g (hleCase.lifted ▸ hg)
                have hlifS1 : ∀ g ∈ s1.lifted,
                    isCleanNoU32 g.body = true ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hlifS2 g (hleOpt.lifted g hg)
                have hLocPres :
                    TEnvRel P cert feat h fsh vm ρ loc' ∧
                    BoundTJEnvRel P cert feat world d h fsh jenv J loc' ∧
                    OffsRel ρ loc' offs ∧
                    LoadedRel P cert feat h ρ vm loc' ld0 := by
                  rcases hlocRel with rfl | ⟨_, kq, nq, hkqGe, rfl⟩
                  · exact ⟨henv0, hjenv0, hoffs0, hloaded0⟩
                  · have hs0LeKq : s0.nextLocal ≤ kq :=
                      Nat.le_trans (hleAlts.trans hleOpt).nextLocal hkqGe
                    exact ⟨henv0.cons_unused (hlocVm0.not_mem hs0LeKq),
                           hjenv0.cons_unused (hlocJ0.not_mem hs0LeKq),
                           hoffs0.cons_unused (hlocOffs0.not_mem hs0LeKq),
                           hloaded0.cons_unused (hlocLoaded0.not_mem hs0LeKq)⟩
                obtain ⟨henv', hjenv', hoffs', hloaded'⟩ := hLocPres
                obtain ⟨hSome, hNone⟩ := tAltsE_find_sound (k := ck) halts
                rcases hbranch with hfindSome | ⟨hfindNone, hdEq⟩
                · obtain ⟨b, stA, stB, hbSz, hbCode, hleA, hlifB, hdemB, hbOk, hbNf, hbNd, hbNoW, hbCore, hevAlts⟩ :=
                    hSome (ck, be) hfindSome
                  have hnzB : NzRel ρ (if rx.isFieldNat && P.known.natSucc == some ck then
                      if nz.contains x then nz else x :: nz else nz) := by
                    by_cases hcond : (rx.isFieldNat && P.known.natSucc == some ck) = true
                    · simp only [hcond, ↓reduceIte]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      obtain ⟨hfnat, hks⟩ := hcond
                      have hpos : ∃ n, vx = .lit (.nat n) ∧ 0 < n := by
                        cases rx with
                        | nat _ | w8 | w16 =>
                          cases htvrX
                          rename_i n0 _
                          cases n0 with
                          | zero =>
                            simp only [Fir.Val.asCtor] at hasCtor
                            cases hkz : P.known.natZero with
                            | none => simp [hkz] at hasCtor
                            | some kz =>
                              simp only [hkz] at hasCtor
                              cases hasCtor
                              have hnp := natCoreProgram_natPinsDistinct hnc
                              simp [natPinsDistinct, hkz, hks] at hnp
                          | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                        | irr | w32 | w64 | «enum» _ | data _ | obj =>
                          simp [Rep.isFieldNat] at hfnat
                      obtain ⟨n0, rfl, hn0Pos⟩ := hpos
                      split
                      · exact hnz
                      · exact hnz.cons hρx hn0Pos
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                      exact hnz
                  have hbLt : b.size < n := by rw [← hcsz]; simp only [Code.size]; omega
                  obtain ⟨k1, v1, hevalB, htvr1⟩ := ihS b.size hbLt b rfl fid fsh retR vm jenv _ offs ld0
                    stA stB be ρ J loc' h r h'
                    hretEq hretCore (hbOk hAltsOk) (hbNd hcpNd.1) (hbNoW hnoW.1) (hbCore hcore.1)
                    (hbNf (codeNarrowFree_case hnf).1)
                    hvmCore hjCore hbCode (hdemB.trans hdemS1) (hlocVm0.mono hleA) (hlocJ0.mono hleA)
                    (hlocOffs0.mono hleA) (hlocLoaded0.mono hleA) (fun g hg => hlifS1 g (hlifB g hg))
                    hEnvOk henv' hjenv' hnzB hoffs' hloaded' evBe
                  refine ⟨k1, v1, ?_, htvr1⟩
                  rw [Fir.eval_case, hρx]
                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                  rw [hevAlts k1 ρ J dOpt]
                  exact hevalB
                · cases dOpt with
                  | none =>
                    obtain ⟨hdNone, _⟩ := tOptE_none_inv hdOpt
                    rw [hdNone] at hdEq; cases hdEq
                  | some dc =>
                    obtain ⟨de, hcodeD, hdSome⟩ := tOptE_some_inv hdOpt
                    rw [hdSome, Option.some.injEq] at hdEq
                    subst hdEq
                    cases hOptOk with
                    | present hdcOk =>
                      have hdcLt : dc.size < n := by rw [← hcsz]; simp only [Code.size, Code.optSize]; omega
                      obtain ⟨k1, v1, hevalD, htvr1⟩ := ihS dc.size hdcLt dc rfl fid fsh retR vm jenv
                        nz offs ld0 s1 s2 de ρ J loc' h r h'
                        hretEq hretCore hdcOk hcpNd.2 hnoW.2 hcore.2 (codeNarrowFree_case hnf).2 hvmCore hjCore hcodeD hdemS2
                        (hlocVm0.mono hleAlts.nextLocal) (hlocJ0.mono hleAlts.nextLocal)
                        (hlocOffs0.mono hleAlts.nextLocal) (hlocLoaded0.mono hleAlts.nextLocal) hlifS2
                        hEnvOk henv' hjenv' hnz hoffs' hloaded' evBe
                      refine ⟨k1, v1, ?_, htvr1⟩
                      rw [Fir.eval_case, hρx]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                      rw [hNone hfindNone k1 ρ J (some dc)]
                      exact hevalD
              cases rx with
              | data did =>
                by_cases hptr : dataIsPtr P cert feat did = true
                · dsimp only [cx] at hcode
                  simp only [hptr, ↓reduceIte] at hcode
                  cases hll : lookupLoaded loaded x did with
                  | some vx =>
                    simp only [hll] at hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_step_inv hcode
                    obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ :=
                      hloaded x vx did (lookupLoaded_eq_some hll)
                    exact hCaseCore vx loaded st s1 s2 altEs dE e locals nd0 vxFir
                      halts hdOpt hcase hρx hlocVx hnd0
                      hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
                  | none =>
                    simp only [hll] at hcode
                    obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
                    obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcode⟩ := tBind_step_inv hcode
                    obtain ⟨ce, s3, hcase, hcode⟩ := tBind_step_inv hcode
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                    obtain ⟨rfl, rfl⟩ := hcode
                    simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                      Aiur.Generic.Pattern.map] at ev
                    obtain ⟨wNode, hm0, evLoad, evCase⟩ := evalExprN_let_bind_inv ev
                    obtain ⟨rfl, vxFir, hρx, hnd0⟩ := evalExprN_load_ptr_data hlook hptr henv
                      (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
                    have hfreshVm0 : localName st.nextLocal ∉ vm.map (fun p => p.2.1) :=
                      hlocVm.not_mem (Nat.le_refl _)
                    have hfreshJ0 : localName st.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                      hlocJ.not_mem (Nat.le_refl _)
                    have hfreshOffs0 : localName st.nextLocal ∉ offs.map (fun p => p.2.1) :=
                      hlocOffs.not_mem (Nat.le_refl _)
                    have hfreshLoaded0 : localName st.nextLocal ∉ loaded.map (fun p => p.2.1) :=
                      hlocLoaded.not_mem (Nat.le_refl _)
                    exact hCaseCore (localName st.nextLocal)
                      ((x, (localName st.nextLocal, did)) :: loaded.filter (·.1 != x))
                      { st with nextLocal := st.nextLocal + 1 } s1 s2 altEs dE ce
                      ((localName st.nextLocal, wNode) :: locals) wNode vxFir
                      halts hdOpt hcase hρx (by simp) hnd0
                      (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                      (hlocOffs.mono (Nat.le_succ _))
                      (AllLocalLt_loaded_insert hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                      (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                      (hoffs.cons_unused hfreshOffs0)
                      (hloaded.insert hlook hptr hρx hnd0 hfreshLoaded0) evCase
                · have hptrf : dataIsPtr P cert feat did = false := Bool.eq_false_iff.mpr hptr
                  dsimp only [cx] at hcode
                  simp only [hptrf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                  obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_step_inv hcode
                  obtain ⟨wx, hlocx⟩ := eval_tCaseE_scrut_loc hrxCore hcase ev
                  obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx (.data did) wx hlook hlocx
                  exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                    halts hdOpt hcase hρx hlocx (TVR_data_noPtr_inv hptrf htvrX)
                    hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
              | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
                obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_step_inv hcode
                obtain ⟨wx, hlocx⟩ := eval_tCaseE_scrut_loc hrxCore hcase ev
                obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx _ wx hlook hlocx
                exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                  halts hdOpt hcase hρx hlocx htvrX
                  hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
        | ret a =>
          cases hCodeOk with
          | ret hArgOk =>
            unfold tCodeE at hcode
            obtain ⟨v1, haEv, htvr1, _⟩ :=
              eval_tArgE_bound fc blw hwf hkeys hnd hdatas hcode hvmCore hretCore hdemLp henv ev
                (fun v hv => hretEq ▸ CoerceTargetOk.of_valOk (Fir.Proof.Shape.argSound hEnvOk hArgOk hv))
            exact ⟨0, v1, by simp [Fir.eval_ret, haEv, Sem.Result.ofOption], htvr1⟩
        | tcall g as =>
          cases hCodeOk with
          | tcall hArgsOk hRetLe =>
            unfold tCodeE at hcode
            dsimp only [cx] at hcode
            cases hfun : P.fun? g with
            | none => simp only [hfun] at hcode; exact False.elim (tLift_throw_elim hcode (fun x s => by cases x <;> rfl))
            | some gd =>
              simp only [hfun] at hcode
              by_cases hsz : g < P.size
              · simp only [hsz, ↓reduceIte] at hcode
                by_cases har : (as.length == gd.params.length) = true
                · simp only [har, ↓reduceIte] at hcode
                  obtain ⟨argEs, s1, hmap, hco⟩ := tBind_step_inv hcode
                  obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                  have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                    paramsOk_eq_map hgParamsOk
                  obtain ⟨_, _, _, hgRetCore, hgParamCore, _⟩ := natCoreProgram_funInfo hnc hfun hsz
                  have hσsCore : ∀ σ ∈ (cert.fn g).params, isNatCoreRep (repOf P cert feat σ) = true := by
                    intro σ hσ
                    rw [hgParamsEq] at hσ
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ
                    exact hgParamCore p hp
                  have hmap' : ((as.zip ((cert.fn g).params.map fun σ => repOf P cert feat σ)).mapM
                      (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) st = .ok (argEs, s1) := by
                    have hrepsEq : ((cert.fn g).params.map fun σ => repOf P cert feat σ) =
                        (gd.params.map Prod.fst).map (fun p => cx.rep ((cx.funShapes g).var p)) := by
                      rw [hgParamsEq, List.map_map]; rfl
                    rwa [hrepsEq]
                  have hdemS1 : DemandLe s1.demand lp.demand := (coerceE_spec hco).1.demand.trans hdemLp
                  obtain ⟨v1, ⟨vs, hvs, k1, hcall1, hv1Ok⟩, htvr1, _⟩ :=
                    eval_coerceE_bound fc blw hwf hkeys hnd hdatas hco hgRetCore hretCore hdemLp ev
                      (Q := fun v => ∃ vs, Fir.evalArgs ρ as = some vs ∧
                        ∃ k1, Fir.evalCall P k1 g vs = .ok v ∧ ValOk cert dummyEnc fsh.ret v)
                      (fun w0 hm0 evCall => by
                        simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
                          Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                        obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ := evalExprN_call_inv evCall
                        have hargsEv' : EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws hm1 :=
                          hargsEv
                        obtain ⟨vs, hvs, hvsOk, htvrs, ext1⟩ :=
                          eval_tArgEs_bound fc blw hwf hkeys hnd hdatas hvmCore hEnvOk
                            hArgsOk hσsCore hmap' hdemS1 henv hargsEv'
                        have htvrs' : TVRs P cert feat hm1
                            ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))
                            vs ws := by
                          simpa [feat, hgParamsEq, List.map_map, Function.comp_def] using htvrs
                        obtain ⟨k1, v1, hcall1, htvr1⟩ :=
                          hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 htvrs' hvsOk hcal
                        have hv1Ok := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hRetLe
                          (evalCall_valOk hchk hsz hvsOk hcall1)
                        exact ⟨v1, ⟨vs, hvs, k1, hcall1, hv1Ok⟩, htvr1, ext1.trans hcal.heap_extends⟩)
                      (fun _ ⟨_, _, _, _, hvOk⟩ => hretEq ▸ CoerceTargetOk.of_valOk hvOk)
                  refine ⟨k1, v1, ?_, htvr1⟩
                  rw [Fir.eval_tcall, hvs]
                  simpa [Sem.Result.ofOption, Fir.run_eq] using hcall1
                · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                  simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨_, _, h1, _⟩ := tBind_step_inv hcode
                  exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
              · simp only [hsz, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := tBind_step_inv hcode
                exact False.elim (tLift_throw_elim h1 (fun x s => by cases x <;> rfl))
        | trap =>
          unfold tCodeE at hcode
          have htrp := (noUserCalls_tTrapE hcode (fun _ _ _ => rfl)
            (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
            (fun x s => by cases x <;> rfl) (fun _ _ => rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
    intro fid fsh retR vm jenv nz offs loaded c st st' e ρ J locals h r h'
    exact bySize c.size c rfl fid fsh retR vm jenv nz offs loaded st st' e ρ J locals h r h'

/-- **Headline Bound Typed Backward Simulation Theorem (`typed_backward_sound_bound`):**
Every `EvalFn` derivation of a compiled Fir function `Prog::f<f>` in a `BoundLoweredWorld`
where every bound function `(g, chip) ∈ bindings` satisfies `BoundSound P cert world g chip`
yields a terminating `Fir.run P k f vs = .ok v` whose result `v` is `TVR`-related to `r`.
Calls to bound functions discharge via `BoundSound` without requiring the bound function's
body to execute the naive lowered Fir code. -/
theorem typed_backward_sound_bound {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {bindings : List (FunId × String)}
    {world : World F}
    (fc : FieldCompatible64 F)
    (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BoundSound P cert world g chip)
    (hnc : natCoreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (htvrs : TVRs P cert (scanFeatures P) h (funParamReps P cert f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (funRetRep P cert f) v r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨k, v, hcall, htvr⟩ :=
    tFunSoundN_bound_of_tCodeSound fc blw hBound hnc
      (fun d' _ => eval_tCodeE_bound_N fc blw hBound hnc d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' htvrs hvsOk evN
  exact ⟨k, v, by rw [Fir.run_eq]; exact hcall, htvr⟩

end BoundBackwardSimulation


/-! ## Section 5: `Blake3` `ChipSpec` / `BoundSound` Instantiations and Axiom Fences -/

section Blake3Instantiation

variable {F : Type} [Field F] [DecidableEq F]

/-- Direct `ChipSpec` instantiation for `Blake3::pack_word` (`.w32 → .nat b` with `2^32 ≤ b`)
discharged cleanly from `Blake3Spec.Blake3Contracts`. -/
theorem blake3_pack_word_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {b : Nat}
    (hb3 : Blake3Contracts world)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.w32])
    (hRet : funRetRep P cert g = .nat b)
    (hb : U32.base ≤ b) :
    ChipSpec P cert world g "Blake3::pack_word"
      (fun vs v => ∃ n, n < U32.base ∧ vs = [.lit (.nat n)] ∧ v = .lit (.nat n)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with
    | @cons _ _ v0 _ w0 _ htvr0 rest =>
      cases rest
      obtain ⟨n, hw0, rfl⟩ := TVR_w32_inv htvr0
      have hn : n < U32.base := isU32Val_lt hw0
      have hwEq : w0 = wv (UInt32.ofNat n) := wv_of_isU32Val hw0
      rw [hwEq] at ev
      obtain ⟨rfl, rfl⟩ := hb3.pack_word ev
      have htoNat : (UInt32.ofNat n).toNat = n := by
        rw [UInt32.toNat_ofNat']
        exact Nat.mod_eq_of_lt hn
      have hmin : n < min b natLimit := by
        have h32 : U32.base < natLimit := by decide
        omega
      rw [htoNat, hRet]
      exact ⟨.lit (.nat n), ⟨n, hn, rfl, rfl⟩, .nat hmin⟩

/-- Assemble `BoundSound` for `Blake3::pack_word` directly from `checkBlake3World s = true`
and `FieldCompatible64 F`. -/
theorem blake3_pack_word_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {b : Nat}
    (fc : FieldCompatible64 F)
    (hchk : checkBlake3World s = true)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.w32])
    (hRet : funRetRep P cert g = .nat b)
    (hb : U32.base ≤ b)
    (hBody : ∀ n, n < U32.base → ∃ k, IxCC.Fir.run P k g [.lit (.nat n)] = .ok (.lit (.nat n)))
    (hRed : ∀ ws h r h',
      EvalFn s.world (qualified (funName g)) ws h r h' →
      EvalFn s.world "Blake3::pack_word" ws h r h') :
    BoundSound P cert s.world g "Blake3::pack_word" :=
  BoundSound.ofChipAndBody
    (blake3_pack_word_chipSpec (Blake3Contracts.ofCheck64 fc hchk) hParam hRet hb)
    (fun _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody n hn)
    hRed

/-- Shape layout metadata for an 8-word `Fir` digest constructor `cOut` belonging to
dedicated data type `dOut`, with each field represented as `.nat b` (`2^32 ≤ b`). -/
structure DigestWordsLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : Lam.CtorInfo) (b : Nat) where
  D : DataDecl CtorKey
  fl : List Shape
  hdata : cert.data? dOut = some D
  hctor : (cOut.key, fl) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 8
  flLen : fl.length = 8
  hFieldReps : ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .nat b
  hb : U32.base ≤ b

/-- The 8-word `Fir.Val` representation of a Blake3 chaining value `cv : Blake3.Pure.CV`. -/
def firDigestWords (cOut : CtorInfo) (cv : Blake3.Pure.CV) : IxCC.Fir.Val :=
  .ctor cOut (cv.toList.map fun w => .lit (.nat w.toNat))

omit [DecidableEq F] in
private theorem TVRDataFields_u32Words {P : Program} {cert : ShapeCert} {h : Heap F}
    {dOut b : Nat} (hb : U32.base ≤ b) :
    ∀ {fl : List Shape} {ws : List UInt32},
      fl.length = ws.length →
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .nat b) →
      TVRDataFields P cert (scanFeatures P) h dOut fl
        (ws.map fun w => .lit (.nat w.toNat))
        (ws.map fun w => .field (w.toNat : F))
  | [], [], _, _ => .nil
  | sh :: fl, w :: ws, hlen, hreps => by
    have hsh : repOf P cert (scanFeatures P) sh = .nat b := hreps sh List.mem_cons_self
    have htl := TVRDataFields_u32Words (h := h) (dOut := dOut) hb
      (Nat.succ.inj hlen) (fun s hs => hreps s (List.mem_cons_of_mem _ hs))
    have hwLt : w.toNat < U32.base := by
      have := w.toNat_lt
      unfold U32.base
      omega
    have hmin : w.toNat < min b natLimit := by
      have h32 : U32.base < natLimit := by decide
      omega
    refine .consInline (by rw [hsh]; rfl) (by rw [hsh]; exact .nat hmin) htl
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen

omit [DecidableEq F] in
private theorem packDigest_toList_map (cv : Blake3.Pure.CV) :
    (Aiur.Library.Blake3.packDigest F cv).toList.map Value.field =
      cv.toList.map fun w => (.field (w.toNat : F) : SourceValue F) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Aiur.Library.Blake3.packDigest]

omit [DecidableEq F] in
/-- Unboxed `TVR` bridge for `firDigestWords` (`dataIsPtr = false`). -/
theorem TVR_firDigestWords_unboxed {P : Program} {cert : ShapeCert}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false)
    (h : Heap F) (cv : Blake3.Pure.CV) :
    TVR P cert (scanFeatures P) h (.data dOut) (firDigestWords cOut cv)
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
        ((Aiur.Library.Blake3.packDigest F cv).toList.map .field)) := by
  rw [packDigest_toList_map]
  have hlenCv : cv.toList.length = 8 := by simp
  exact .dataVal hnoPtr hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
    (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
    (TVRDataFields_u32Words hlay.hb (by rw [hlay.flLen, hlenCv]) hlay.hFieldReps)

omit [DecidableEq F] in
/-- Heap-boxed `TVR` bridge for `firDigestWords` (`dataIsPtr = true`). -/
theorem TVR_firDigestWords_boxed {P : Program} {cert : ShapeCert}
    {dOut idx b addr : Nat} {cOut : CtorInfo} {entry : Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hptr : dataIsPtr P cert (scanFeatures P) dOut = true)
    (h : Heap F) (cv : Blake3.Pure.CV)
    (hat : h[addr]? = some (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
      ((Aiur.Library.Blake3.packDigest F cv).toList.map .field))) :
    TVR P cert (scanFeatures P) h (.data dOut) (firDigestWords cOut cv)
      (.ptr (.enum (dataQName dOut)) addr) := by
  rw [packDigest_toList_map] at hat
  have hlenCv : cv.toList.length = 8 := by simp
  exact .dataPtrVal hptr hat hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
    (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
    (TVRDataFields_u32Words hlay.hb (by rw [hlay.flLen, hlenCv]) hlay.hFieldReps)

/-- Operational composition of `Blake3::hash` and `Blake3::pack_digest` under `Blake3Contracts`. -/
theorem blake3_hash_pack_digest_eval {world : World F} (hb3 : Blake3Contracts world)
    {bytes : List UInt8} {inp rHash rPack : SourceValue F} {h h1 h2 : Heap F}
    (hs : Stream h bytes inp) (hnat : Blake3.Pure.NativeInput bytes)
    (evHash : EvalFn world "Blake3::hash" [inp] h rHash h1)
    (evPack : EvalFn world "Blake3::pack_digest" [rHash] h1 rPack h2) :
    Heap.Extends h h2 ∧
      rPack = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes := by
  obtain ⟨ext1, rfl, hdig⟩ := hb3.hash_digest hs hnat evHash
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest evPack
  exact ⟨ext1, rfl, hdig⟩

/-- Canonical plain Formal Aiur adapter body composing `Blake3::hash` + `Blake3::pack_digest`
into a `D<dOut>` 8-word digest constructor (matching `BytesPrimLink.packDigestWordsExpr`). -/
def blake3HashWordsBody (dOut : Nat) (ctorNm : String) (boxed : Bool) (argNm : String) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "_b3_out")
    (.call "Blake3::pack_digest" (some []) [.call "Blake3::hash" (some []) [.var argNm]]) <|
  let node : Aiur.Generic.Expr F :=
    .construct (dataQName dOut) (some []) ctorNm
      ((List.range 8).map fun i => .index (.var "_b3_out") i)
  if boxed then .store node else node

omit [Field F] [DecidableEq F] in
private theorem isPlainList_index_range (nm : String) :
    ∀ (is : List Nat),
      isPlainList (is.map fun i => (Aiur.Generic.Expr.index (.var nm) i : Aiur.Generic.Expr F)) = true
  | [] => rfl
  | _ :: tl => by simp [isPlainList, isPlainExpr, isPlainList_index_range nm tl]

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_blake3HashWordsBody (dOut : Nat) (ctorNm : String) (boxed : Bool)
    (argNm : String) :
    isPlainExpr (blake3HashWordsBody (F := F) dOut ctorNm boxed argNm) = true := by
  unfold blake3HashWordsBody
  cases boxed <;> simp [isPlainExpr, isPlainList, isPlainList_index_range]

private theorem evalArgs_index_list {world : World F} {locals : Environment F Nat}
    {nm : String} {xs : List (SourceValue F)}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple xs)) :
    ∀ {is : List Nat} {vs : List (SourceValue F)} {h h' : Heap F},
      (∀ i ∈ is, i < xs.length) →
      EvalArgs world [] locals (is.map fun i => Aiur.Generic.Expr.index (.var nm) i) h vs h' →
      h' = h ∧ vs = is.map fun i => xs.getD i (.tuple [])
  | [], _, _, _, _, .nil => ⟨rfl, rfl⟩
  | i :: rest, _, _, _, hlt, .cons hd tl => by
    obtain ⟨_, evV, hproj⟩ := evalExpr_index_inv hd
    obtain ⟨hl, rfl⟩ := evalExpr_var_inv evV
    rw [hlook, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, rfl⟩ := hl
    have hi : i < xs.length := hlt i List.mem_cons_self
    simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list hlook (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) tl
    simp [List.getD_eq_getElem?_getD, hi]

omit [Field F] [DecidableEq F] in
private theorem map_getD_range {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

/-- Operational soundness of the `blake3HashWordsBody` adapter under `Blake3Contracts`:
evaluating `chip` on a valid `Blake3Spec.Stream` with `NativeInput` produces the exact
`TVR`-related `firDigestWords` value (for both unboxed and heap-boxed `D<dOut>`). -/
theorem blake3_hash_words_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip argNm : String} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : Lam.CtorInfo}
    {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (hb3 : Blake3Contracts world)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hwf : WorldHasFn world chip [argNm]
      (blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) argNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bytes, vs = [v0] ∧ firBytes v0 bytes ∧
        Blake3.Pure.NativeInput bytes ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with
    | @cons _ _ v0 _ w0 _ htvr0 rest =>
      cases rest
      obtain ⟨bytes, hfb, hstr, hnat⟩ := hInput v0 w0 h htvr0
      obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf
        (isPlainExpr_blake3HashWordsBody dOut (ctorNameOf idx cOut.key) _ argNm) ev
      unfold blake3HashWordsBody at evBody
      obtain ⟨_, h1, evCall, evNode⟩ := evalExpr_let_bind_inv evBody
      obtain ⟨_, _, evHashExpr, evPack⟩ := evalExpr_call1_inv evCall
      obtain ⟨_, _, evVar, evHash⟩ := evalExpr_call1_inv evHashExpr
      obtain ⟨hlArg, rfl⟩ := evalExpr_var_inv evVar
      simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true, Option.some.injEq,
        Prod.mk.injEq] at hlArg
      obtain ⟨_, rfl⟩ := hlArg
      obtain ⟨_, rfl, hdig⟩ := blake3_hash_pack_digest_eval hb3 hstr hnat evHash evPack
      set xs : List (SourceValue F) :=
        (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
      have hxsLen : xs.length = 8 := by simp [xs]
      have hNodeEval : ∀ {hA hB : Heap F} {rN : SourceValue F},
          EvalExpr world [] [("_b3_out", .tuple xs), (argNm, w0)]
            (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
              ((List.range 8).map fun i => .index (.var "_b3_out") i)) hA rN hB →
          hB = hA ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) xs := by
        intro hA hB rN evC
        cases evC with
        | construct hargs =>
          obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := "_b3_out") (xs := xs) (by simp)
            (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
          refine ⟨rfl, ?_⟩
          simp only [instanceName, Option.getD_some, List.map_nil, Instance.symbol,
            List.isEmpty_nil, ↓reduceIte]
          congr 1
          rw [← hxsLen]
          exact map_getD_range (.tuple []) xs
      rw [hRet]
      cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
      | false =>
        simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
        obtain ⟨rfl, rfl⟩ := hNodeEval evNode
        exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
          ⟨v0, bytes, rfl, hfb, hnat, rfl, hdig⟩,
          TVR_firDigestWords_unboxed hlay hptr _ (Aiur.Library.Blake3.hashModel bytes)⟩
      | true =>
        simp only [hptr, ↓reduceIte] at evNode
        obtain ⟨_, hm, evC, rfl, rfl⟩ := evalExpr_store_inv evNode
        obtain ⟨heqH, rfl⟩ := hNodeEval evC
        subst hm
        have hat : (h1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs])[h1.length]? =
            some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by simp
        exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
          ⟨v0, bytes, rfl, hfb, hnat, rfl, hdig⟩,
          by simpa [Value.type] using TVR_firDigestWords_boxed hlay hptr _ (Aiur.Library.Blake3.hashModel bytes) hat⟩

/-- Assemble end-to-end `BoundSound` for a Blake3-hash 8-word digest adapter directly from
`checkBlake3World s = true` and `FieldCompatible64 F`. -/
theorem blake3_hash_words_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : Lam.CtorInfo}
    {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (fc : FieldCompatible64 F)
    (hchk : checkBlake3World s = true)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hwf : WorldHasFn s.world chip [argNm]
      (blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) argNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes)
    (hBody : ∀ v0 bytes, firBytes v0 bytes → Blake3.Pure.NativeInput bytes →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes)))
    (hRed : ∀ ws h r h',
      EvalFn s.world (qualified (funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (blake3_hash_words_chipSpec (Blake3Contracts.ofCheck64 fc hchk) hlay hwf hParam hRet hInput)
    (fun _ _ ⟨v0, bytes, hvs, hfb, hnat, hv, _⟩ => by
      subst hvs; subst hv; exact hBody v0 bytes hfb hnat)
    hRed

end Blake3Instantiation

/-! ## Section 5.5: Clock-Bounded Redirect & `FrontFir` Dischargers (`S7-3`) -/

section ClockedRedirectHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Reflexive depth-preserving redirect when `chip = qualified (funName g)` directly
(e.g. adapted `KernelPrim`, `Blake3`, or `BytesPrim` precompile stubs emitted inline at
`Prog::f<g>`). -/
theorem evalFnN_redirect_refl {world : World F} {g : FunId} :
    ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      EvalFnN world d' (qualified (funName g)) ws h r h' :=
  fun _ _ _ _ _ ev => ev

/-- Reflexive `≤`-depth redirect when `chip = qualified (funName g)` directly. -/
theorem evalFnN_redirect_refl_le {world : World F} {g : FunId} :
    ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' (qualified (funName g)) ws h r h' :=
  fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩

/-- Depth-decreasing redirect for a 1-argument canonical forwarding stub
`Prog::f<g>(p0) = chip(p0)`. -/
theorem evalFnN_redirect_of_direct_call1 {world : World F} {g : FunId}
    {chip p0 : String}
    (hwf : WorldHasFn world (qualified (funName g)) [p0]
      (.call chip (some []) [.var p0])) :
    ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h' := by
  intro d' ws h r h' evN
  have hplain : isPlainExpr (.call chip (some []) [.var p0] : Aiur.Generic.Expr F) = true := rfl
  obtain ⟨hlen, body⟩ := evalFnN_plain_inv hwf hplain evN
  rcases ws with _ | ⟨w0, _ | _⟩
  · simp at hlen
  · cases body with
    | call hlt hargs hfn =>
      cases hargs with
      | cons ev0 hnil =>
        cases hnil
        cases ev0 with
        | var hlk =>
          simp only [List.zip, List.zipWith, List.find?, beq_self_eq_true, Option.some.injEq,
            Prod.mk.injEq, true_and] at hlk
          subst hlk
          have hsym : Aiur.Generic.SourceSemantics.instanceName [] chip (some []) = chip := by
            simp [Aiur.Generic.SourceSemantics.instanceName, Aiur.Generic.Instance.symbol]
          rw [hsym] at hfn
          exact ⟨_, Nat.le_of_lt hlt, hfn⟩
  · simp at hlen

/-- Depth-decreasing redirect for a 2-argument canonical forwarding stub
`Prog::f<g>(p0, p1) = chip(p0, p1)`. -/
theorem evalFnN_redirect_of_direct_call2 {world : World F} {g : FunId}
    {chip p0 p1 : String} (hne : p0 ≠ p1)
    (hwf : WorldHasFn world (qualified (funName g)) [p0, p1]
      (.call chip (some []) [.var p0, .var p1])) :
    ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h' := by
  intro d' ws h r h' evN
  have hplain : isPlainExpr (.call chip (some []) [.var p0, .var p1] : Aiur.Generic.Expr F) = true := rfl
  obtain ⟨hlen, body⟩ := evalFnN_plain_inv hwf hplain evN
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · cases body with
    | call hlt hargs hfn =>
      cases hargs with
      | cons ev0 hrest1 =>
        cases hrest1 with
        | cons ev1 hnil =>
          cases hnil
          cases ev0 with
          | var hlk0 =>
            cases ev1 with
            | var hlk1 =>
              simp only [List.zip, List.zipWith, List.find?, beq_self_eq_true, Option.some.injEq,
                Prod.mk.injEq, true_and] at hlk0
              subst hlk0
              have hneB : (p0 == p1) = false := beq_false_of_ne hne
              simp only [List.zip, List.zipWith, List.find?, hneB, beq_self_eq_true,
                Option.some.injEq, Prod.mk.injEq, true_and] at hlk1
              subst hlk1
              have hsym : Aiur.Generic.SourceSemantics.instanceName [] chip (some []) = chip := by
                simp [Aiur.Generic.SourceSemantics.instanceName, Aiur.Generic.Instance.symbol]
              rw [hsym] at hfn
              exact ⟨_, Nat.le_of_lt hlt, hfn⟩
  · simp at hlen

/-- Depth-decreasing redirect for a 3-argument canonical forwarding stub
`Prog::f<g>(p0, p1, p2) = chip(p0, p1, p2)`. -/
theorem evalFnN_redirect_of_direct_call3 {world : World F} {g : FunId}
    {chip p0 p1 p2 : String} (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hwf : WorldHasFn world (qualified (funName g)) [p0, p1, p2]
      (.call chip (some []) [.var p0, .var p1, .var p2])) :
    ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h' := by
  intro d' ws h r h' evN
  have hplain : isPlainExpr
      (.call chip (some []) [.var p0, .var p1, .var p2] : Aiur.Generic.Expr F) = true := rfl
  obtain ⟨hlen, body⟩ := evalFnN_plain_inv hwf hplain evN
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases body with
    | call hlt hargs hfn =>
      cases hargs with
      | cons ev0 hrest1 =>
        cases hrest1 with
        | cons ev1 hrest2 =>
          cases hrest2 with
          | cons ev2 hnil =>
            cases hnil
            cases ev0 with
            | var hlk0 =>
              cases ev1 with
              | var hlk1 =>
                cases ev2 with
                | var hlk2 =>
                  simp only [List.zip, List.zipWith, List.find?, beq_self_eq_true,
                    Option.some.injEq, Prod.mk.injEq, true_and] at hlk0
                  subst hlk0
                  have h01b : (p0 == p1) = false := beq_false_of_ne h01
                  simp only [List.zip, List.zipWith, List.find?, h01b, beq_self_eq_true,
                    Option.some.injEq, Prod.mk.injEq, true_and] at hlk1
                  subst hlk1
                  have h02b : (p0 == p2) = false := beq_false_of_ne h02
                  have h12b : (p1 == p2) = false := beq_false_of_ne h12
                  simp only [List.zip, List.zipWith, List.find?, h02b, h12b, beq_self_eq_true,
                    Option.some.injEq, Prod.mk.injEq, true_and] at hlk2
                  subst hlk2
                  have hsym : Aiur.Generic.SourceSemantics.instanceName [] chip (some []) = chip := by
                    simp [Aiur.Generic.SourceSemantics.instanceName, Aiur.Generic.Instance.symbol]
                  rw [hsym] at hfn
                  exact ⟨_, Nat.le_of_lt hlt, hfn⟩
  · simp at hlen

/-- Discharge a depth-relative `hBody` obligation from a concrete clock witness `clockFn`
whose `Fir.run` evaluates to `v` within `budget d'`. -/
theorem body_spec_of_clock_fn {P : Program} {g : FunId}
    {budget : Nat → Nat} {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (clockFn : Nat → List IxCC.Fir.Val → Nat)
    (hRun : ∀ d' vs v, firSpec d' vs v → IxCC.Fir.run P (clockFn d' vs) g vs = .ok v)
    (hLe : ∀ d' vs v, firSpec d' vs v → clockFn d' vs ≤ budget d') :
    ∀ d' vs v, firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.run P k g vs = .ok v :=
  fun d' vs v hs => ⟨clockFn d' vs, hLe d' vs v hs, hRun d' vs v hs⟩

/-- Upgrade an unbounded `FrontFir` forward simulation witness (`body_spec_of_front_fir_obs`,
whose `IxCC.Recheck.front_fir_structured_forward_vr_of_arity` retains `VR` without exposing a
Fir clock bound) to a depth-relative `hBody` witness once an explicit per-call clock bound
`hClock` is given (discharging `Fir.run` agreement from `FrontFir` + monotonicity
`IxCC.Fir.run_mono`). -/
theorem body_spec_of_front_fir_clocked
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {budget : Nat → Nat} {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (htrans : ∀ d' vs v, firSpec d' vs v →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        f.CoveredFO cfg c idx vs.length ∧
        (∀ gd, f.anf.global? g = some gd → vs.length = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w → w = v))
    (hClock : ∀ d' vs v, firSpec d' vs v →
      ∃ k w, k ≤ budget d' ∧ IxCC.Fir.run f.fir k g vs = .ok w) :
    ∀ d' vs v, firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.run f.fir k g vs = .ok v := by
  intro d' vs v hs
  obtain ⟨kUnb, hRunUnb⟩ := body_spec_of_front_fir_obs hf hsrc hexp
    (firSpec := firSpec d') (fun vs' v' hs' => htrans d' vs' v' hs') vs v hs
  obtain ⟨kB, wB, hkB, hRunB⟩ := hClock d' vs v hs
  have hwEq : wB = v := by
    have hmono := IxCC.Fir.run_mono f.fir g vs
    have h1 : IxCC.Fir.run f.fir (Nat.max kB kUnb) g vs = .ok wB :=
      (hmono (Nat.le_max_left kB kUnb) (by dsimp only; rw [hRunB]; intro h; cases h)).trans hRunB
    have h2 : IxCC.Fir.run f.fir (Nat.max kB kUnb) g vs = .ok v :=
      (hmono (Nat.le_max_right kB kUnb) (by dsimp only; rw [hRunUnb]; intro h; cases h)).trans hRunUnb
    rw [h1] at h2
    cases h2
    rfl
  subst hwEq
  exact ⟨kB, hkB, hRunB⟩

/-- Direct `VR`-injective clocked `body_spec` discharger with automatic arity discharge from
`ExactDeclaredFO` (no external `har` hypothesis needed): combines
`IxCC.Recheck.front_fir_structured_forward_vr_eq_clocked` (`IxCC.Fir.Proof.vr_obsV_injective`)
with a per-call clock witness `hClock`. -/
theorem body_spec_of_front_fir_clocked_of_vr
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {budget : Nat → Nat} {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (htrans : ∀ d' vs v, firSpec d' vs v →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value)
        (o : IxCC.Sem.Obs),
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        IxCC.Recheck.ExactDeclaredFO f.src idx vs.length ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 v) ∧
        f.srcObs vSrc = some o ∧
        IxCC.Fir.obsV v = some o)
    (hClock : ∀ d' vs v, firSpec d' vs v →
      ∃ k w, k ≤ budget d' ∧ IxCC.Fir.run f.fir k g vs = .ok w) :
    ∀ d' vs v, firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.run f.fir k g vs = .ok v := by
  intro d' vs v hs
  obtain ⟨srcArgs, kSrc, vSrc, o, hargs, hexact, hSrcRun, hvrV, hoSrc, hoV⟩ := htrans d' vs v hs
  exact IxCC.Recheck.front_fir_structured_forward_vr_eq_clocked hf hsrc hexp hargs hexact
    hSrcRun hvrV hoSrc hoV (hClock d' vs v hs)

end ClockedRedirectHelpers

/-! ## Section 6: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.BoundLink.typed_backward_sound_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_bound

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_nat

/-- info: 'IxCC.AiurBackend.BoundLink.blake3_pack_word_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_pack_word_boundSound_of_check

/-- info: 'IxCC.AiurBackend.BoundLink.blake3_hash_words_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_boundSound_of_check

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_bool_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_bool_nat

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_prim_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_prim_nat

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_rel

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_obs

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_obs_of_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_obs_of_vr

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_rel_of_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_rel_of_vr

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_clocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_clocked

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_of_front_fir_clocked_of_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_of_front_fir_clocked_of_vr

/-- info: 'IxCC.AiurBackend.BoundLink.body_spec_ctor_nullary_obs_inj_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_spec_ctor_nullary_obs_inj_nonvacuous

/-- info: 'IxCC.AiurBackend.BoundLink.BoundSoundCallRel.evalFnN_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BoundSoundCallRel.evalFnN_sound

/-- info: 'IxCC.AiurBackend.BoundLink.BoundSoundCallRel.ofChipSpecN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BoundSoundCallRel.ofChipSpecN

end IxCC.AiurBackend.BoundLink
