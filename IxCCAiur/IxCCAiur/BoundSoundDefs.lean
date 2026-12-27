import IxCCAiur.TypedBackwardCore
import IxCCAiur.Blake3Spec
import IxCCAiur.WitnessIO
import IxCC.Recheck.Proof.StructuredFront

set_option linter.unusedTactic false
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


end IxCC.AiurBackend.BoundLink
