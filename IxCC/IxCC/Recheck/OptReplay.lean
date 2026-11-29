import IxCC.Recheck.Run
import IxCC.Recheck.Produce
import IxCC.Recheck.Proof.Object
import IxCC.Recheck.Proof.Soundness
import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Rc.Produce
import IxCC.Recheck.Rc.Proof.ObjectSound
import IxCC.Recheck.Rc.Proof.FrontParts
import IxCC.Lir.Opt.Driver
import IxCC.Lir.Proof.Opt.Backend
import IxCC.Backend.Proof.Exports
import IxCC.Backend.Proof.Driver
import IxCC.Backend.Proof.Funcs

/-!
# Certified `--opt` Replay (`Recheck.OptReplay`)

Brings validated `Lir` SSA optimization (`Lir.Opt.validateCert` /
`Lir.Opt.checkProgramWithPlan`) onto the certified replay path for both the
immortal (zero-RC) route (`Recheck.runLir`) and the plain-RC route
(`RcReplay.runFront`).

- **`OptReplayCert`** carries a front-half + post-opt backend certificate
  (`Recheck.Cert`), the externally supplied optimized `Lir.Program` (`optLir`),
  and an optional explicit relational verification plan (`optPlan`).
- **`RcOptReplayCert`** carries the plain-RC certificate (`RcReplay.Cert`)
  together with `optLir` and `optPlan`.
- **`runOpt`** / **`runOptRc`** replay the front half, verify `optLir` against
  the lowered Lir program (checking both semantic equivalence via
  `Lir.Opt.validateCert` or `Lir.Opt.checkProgramWithPlan` and well-formedness
  via `Lir.Program.check`), select Xv, validate and apply the post-opt register
  allocation certificate (supporting both 13-GPR default and 14-GPR `rbp`-reclaimed
  environments via `cfg.env.allowRbp`), and emit the checked ELF64 object.
- **`produceOpt`** / **`produceOptRc`** (untrusted producers) synthesize checked
  certificates using `Lir.Opt.runLocal`, `Xv.Alloc.runProducer`,
  `Xv.Stacking.produce`, and `X86.Layout.Order.produce`.
- **End-to-end soundness**:
  - `runOpt_refines`, `runOpt_behaviour_refines`, `runOpt_sound`: stage-S
    refinement and soundness of optimized zero-RC ELF64 objects against `SrcEval`.
  - `runOpt_rc_refines`, `runOpt_rc_behaviour_refines`, `runOpt_rc_sound`:
    plain-RC companion theorems against `SrcEval`.
  - `runOptWithBackend_refines_main`: direct composition with
    `Backend.compileWithOptCert_refines_main`.
-/

set_option autoImplicit false

namespace IxCC.Recheck.OptReplay

open IxCC.Sem (Result Obs Lang Sim)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.X86 (Driver)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv mainReps)

/-! ## Certificates and Lir SSA optimization certificate validation -/

/-- Certified `--opt` replay certificate for the zero-RC / immortal route:
front-half and post-opt backend decisions (`base`), the externally supplied
optimized `Lir.Program` (`optLir`), and an optional explicit verification plan
(`optPlan`). When `optPlan = none`, replay runs `Lir.Opt.validateCert`; when
`optPlan = some plan`, replay checks `Lir.Opt.checkProgramWithPlan` directly. -/
structure OptReplayCert where
  base : Recheck.Cert
  optLir : Lir.Program
  optPlan : Option Lir.Opt.ProgPlan := none
  deriving Inhabited

/-- Certified `--opt` replay certificate for the plain-RC route. -/
structure RcOptReplayCert where
  rc : RcReplay.Cert
  optLir : Lir.Program
  optPlan : Option Lir.Opt.ProgPlan := none

/-- Validate an externally supplied optimized `Lir.Program` (and optional
explicit proof plan) against lowered program `p`. -/
def checkOptCert (p optLir : Lir.Program) (optPlan : Option Lir.Opt.ProgPlan) :
    Except Err Lir.Program :=
  match optPlan with
  | none =>
      (Lir.Opt.validateCert p optLir).mapError fun msg =>
        { stage := .select, code := "lir.opt", message := msg }
  | some plan =>
      if !Lir.Opt.checkProgramWithPlan p optLir plan then
        .error { stage := .select, code := "lir.opt",
                 message := "lir.opt: translation validator rejected optimized program plan" }
      else
        match optLir.check with
        | .error msg =>
            .error { stage := .select, code := "lir.opt",
                     message := s!"lir.opt: optimized program not well-formed: {msg}" }
        | .ok () => .ok optLir

/-- `checkProgramWithPlan` validates every function independently of `main`, so
retargeting both programs to any entry function `g` preserves acceptance. -/
theorem checkProgramWithPlan_withMain {p q : Lir.Program} {plan : Lir.Opt.ProgPlan}
    (h : Lir.Opt.checkProgramWithPlan p q plan = true) (g : Lir.FunId) :
    Lir.Opt.checkProgramWithPlan { p with main := g } { q with main := g } plan = true := by
  unfold Lir.Opt.checkProgramWithPlan at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨⟨trivial, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- `checkProgramWithPlan` preserves every function's calling convention,
parameters, and result count. -/
theorem checkProgramWithPlan_func_iface {p q : Lir.Program} {plan : Lir.Opt.ProgPlan}
    (h : Lir.Opt.checkProgramWithPlan p q plan = true) {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results := by
  unfold Lir.Opt.checkProgramWithPlan at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hszq⟩, hszp⟩, hall⟩ := h
  have hlt : g < p.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  have hltq : g < q.funcs.size := by rw [hszq]; exact hlt
  have hltp : g < plan.funcs.size := by rw [hszp]; exact hlt
  have hg := hall g (List.mem_range.2 hlt)
  rw [hF, Array.getElem?_eq_getElem hltq, Array.getElem?_eq_getElem hltp] at hg
  cases hpf : plan.funcs[g] with
  | none =>
      rw [hpf] at hg
      simp only [beq_iff_eq] at hg
      refine ⟨q.funcs[g], Array.getElem?_eq_getElem hltq, ?_, ?_, ?_⟩ <;> rw [← hg]
  | some fplan =>
      rw [hpf] at hg
      unfold Lir.Opt.checkFuncWithPlan at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨q.funcs[g], Array.getElem?_eq_getElem hltq, hg.1.1.1.2, hg.1.1.1.1.1, hg.1.1.1.1.2⟩

/-- Specification of `checkOptCert`: acceptance yields well-formedness and an
accepted relational verification plan. -/
theorem checkOptCert_spec {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptCert p optLir optPlan = .ok q) :
    q = optLir ∧ q.wellFormed = true ∧ ∃ plan, Lir.Opt.checkProgramWithPlan p q plan = true := by
  unfold checkOptCert at h
  cases optPlan with
  | none =>
      simp only [Except.mapError] at h
      cases hv : Lir.Opt.validateCert p optLir with
      | error e => simp [hv] at h
      | ok q' =>
          simp only [hv, Except.ok.injEq] at h
          subst h
          have ⟨hwf, hck⟩ := Lir.Opt.validateCert_wellFormed hv
          have hq : q' = optLir := by
            unfold Lir.Opt.validateCert at hv
            cases hck0 : Lir.Opt.check p optLir with
            | false => simp [hck0] at hv
            | true =>
                simp only [hck0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
                cases hc : optLir.check with
                | error _ => simp [hc] at hv
                | ok u => simp only [hc, Except.ok.injEq] at hv; exact hv.symm
          exact ⟨hq, hwf, Lir.Opt.inferProgPlan p q', hck⟩
  | some plan =>
      cases hck : Lir.Opt.checkProgramWithPlan p optLir plan with
      | false => simp [hck] at h
      | true =>
          simp only [hck, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : optLir.check with
          | error _ => simp [hc] at h
          | ok u =>
              simp only [hc, Except.ok.injEq] at h
              subst h
              exact ⟨rfl, by simp [Lir.Program.wellFormed, hc, Except.toBool], plan, hck⟩

/-- Clocked simulation of `checkOptCert` at any entry function `g` (`cx_init` or
any exported root), with exact value/memory equality and identity clock map. -/
theorem checkOptCert_sim_at {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptCert p optLir optPlan = .ok q) (g : Lir.FunId)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) :
    Sim Eq id
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (fun k => Lir.eval { q with main := g } k args mem ctx) := by
  obtain ⟨_, _, plan, hplan⟩ := checkOptCert_spec h
  exact Lir.Opt.checkProgramWithPlan_sim (checkProgramWithPlan_withMain hplan g) args mem ctx

/-- `checkOptCert` preserves every function's convention, parameters, and result count. -/
theorem checkOptCert_func {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptCert p optLir optPlan = .ok q) {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results := by
  obtain ⟨_, _, plan, hplan⟩ := checkOptCert_spec h
  exact checkProgramWithPlan_func_iface hplan hF

/-- Composing `checkOptCert` with selection, allocation validation, and
`Backend.emit` simulates the *unoptimized* Lir program at any export `g`. -/
theorem call_sim_export_opt {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    {xv : Xv.VProgram} {outs : List Xv.Alloc.Output} {xl : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {g : Lir.FunId} {f : Xv.Func Xv.Loc}
    {sym : String}
    (ho : checkOptCert p optLir optPlan = .ok q)
    (hs : Xv.Select.select q = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : xl.funcs[g]? = some f)
    (hconv : f.conv = .sysvExport sym)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
    (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags)
    (inv : EntryInv { xl with main := g } bcfg.reps core₀ retAddr args mem ctx)
    (hout : art.encoded.text.size ≤ (retAddr - base).toNat) :
    Sim (Lifted Backend.StackFinal) (fun k => (art.stacked.program.blocks.size + 1) * (k + 1))
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (call art.object sym base core₀ flags) := by
  have h1 := checkOptCert_sim_at ho g args mem ctx
  have h2 := Backend.call_sim_export hs hv he hapart hf hconv args mem ctx core₀ base retAddr flags inv hout
  exact (h1.comp (call_mono art.object sym base core₀ flags) h2).mono fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr

/-! ## Zero-RC / Immortal Certified `--opt` Replay -/

/-- Artifact produced by certified `--opt` replay (`runOpt`). -/
structure OptArtifact where
  front : Recheck.Front
  optLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def OptArtifact.object (a : OptArtifact) : ByteArray := a.backend.object
def OptArtifact.bytes (a : OptArtifact) : List UInt8 := a.object.data.toList
abbrev OptArtifact.blocks (a : OptArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- The roots the optimized object exports, as the driver calls them. -/
def OptArtifact.linkedRoots (a : OptArtifact) : List X86.Linked.Root :=
  a.front.lowered.roots.zipIdx.map fun (p, r) =>
    { symbol := p.2, params := Recheck.cfgParams a.front.cfg p.1, ty := a.front.tys r }

/-- The optimized object run by driver `D`. -/
def OptArtifact.linked (a : OptArtifact) (D : Driver) : X86.Linked :=
  { object := a.object, init := Rt.Procs.initSymbol, roots := a.linkedRoots, driver := D }

/-- The optimized object run with `cx_init` under `D` and roots from site `s`. -/
def OptArtifact.linkedAt (a : OptArtifact) (D : Driver) (s : Driver.Site) : X86.LinkedAt :=
  ⟨a.linked D, s⟩

/-- Certified `--opt` provenance for zero-RC (lowering 1, pass policy 2, covered). -/
def optProvenance (cfg : Config) (f : Recheck.Front) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 1 Recheck.optPassPolicy)

/-- Backend configuration for certified `--opt` replay. -/
def optBackendConfig (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (optProvenance cfg f) with
    layouts := some c.frames, order := some c.order, env := cfg.env }

/-- **Certified `--opt` replay (zero-RC / immortal)**: replays `Recheck.runLir`,
validates the Lir SSA optimization certificate via `checkOptCert`
(`Lir.Opt.validateCert` / `checkProgramWithPlan`), selects Xv, validates and
applies the post-opt allocation certificate, and emits the checked ELF64 object. -/
def runOpt (cfg : Config) (P : Src.Program) (cert : OptReplayCert) : Except Err OptArtifact := do
  let f ← Recheck.runLir cfg P cert.base
  let optLir ← checkOptCert f.lowered.program cert.optLir cert.optPlan
  let xv ← (Xv.Select.select optLir).mapError Err.ofSelect
  (Xv.Validate.program cfg.env xv cert.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := optBackendConfig cfg f cert.base
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (optProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

theorem runOpt_parts {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) :
    Recheck.runLir cfg P cert.base = .ok a.front ∧
    checkOptCert a.front.lowered.program cert.optLir cert.optPlan = .ok a.optLir ∧
    Xv.Select.select a.optLir = .ok a.xv ∧
    Xv.Validate.run cfg.env a.xv cert.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (optBackendConfig cfg a.front cert.base) = .ok a.backend ∧
    Backend.SymbolsApart a.backend := by
  unfold runOpt at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : Recheck.runLir cfg P cert.base with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert f.lowered.program cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.select optLir with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program cfg.env xv cert.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (optBackendConfig cfg f cert.base) with
            | error e => simp [hl] at h
            | ok r =>
              obtain ⟨stacked, program, exports⟩ := r
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports (optProvenance cfg f) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨rfl, ho, hs, ?_, ?_, ?_⟩
                  · unfold Xv.Validate.run; rw [hv]; exact ha
                  · have hsym' : Backend.checkSymbols stacked.exports = .ok () := by
                      unfold Recheck.checkSymbols at hsym
                      unfold Backend.checkSymbols
                      split at hsym
                      · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
                      · cases hsym
                    unfold Backend.emit
                    simp only [bind, Except.bind]
                    rw [hl]
                    simp only [hsym']
                    exact hfin
                  · have hnd := Recheck.checkSymbols_ok hsym
                    have hst := Recheck.finish_stacked hfin
                    show (backend.stacked.exports.map (·.symbol)).Nodup
                    rw [hst]
                    exact hnd

/-- Every object accepted by `runOpt` has a valid driver satisfying `Driver.Ok`. -/
theorem runOpt_driver_exists {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) : ∃ D : Driver, D.Ok a.backend.encoded.text.size := by
  obtain ⟨-, -, -, -, he, -⟩ := runOpt_parts h
  obtain ⟨input, em⟩ := Backend.emit_parts he
  apply X86.Driver.exists_ok
  rw [← em.encoded, em.stream.textLength]
  exact em.stream.textBound

/-- Every lowered root remains a SysV export of its symbol and arity after
validated Lir optimization, selection, and allocation validation. -/
theorem runOpt_root {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) {r fn : Nat} {sym : String}
    (hr : a.front.lowered.roots[r]? = some (fn, sym)) :
    ∃ xf, a.xl.funcs[fn]? = some xf ∧ xf.conv = .sysvExport sym ∧
      xf.params.length = Recheck.cfgParams a.front.cfg fn ∧ fn ≠ a.front.lowered.init := by
  obtain ⟨hf, ho, hs, hv, -, -⟩ := runOpt_parts h
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := Recheck.runLir_spec hf
  have hshape := Rt.lower_shape hlow
  have hex : fn ∈ a.front.cfg.exports := by
    rw [← hshape.2]
    exact List.mem_map.2 ⟨_, List.mem_of_getElem? hr, rfl⟩
  have hlt := Recheck.runLir_exports_lt hf fn hex
  obtain ⟨fd, F, hfd, hF, hconv, hpar⟩ := Rt.Proof.lower_root_func hlow hr hlt
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_func ho hF
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_func hs hv hG
  refine ⟨xf, hxf, hxc.trans (hGconv.trans hconv), ?_, ?_⟩
  · rw [hxp, hGpar, hpar]
    show fd.params.length = ((a.front.cfg.fun? fn).map (·.params.length)).getD 0
    rw [hfd]; rfl
  · rw [hshape.1]; exact Nat.ne_of_lt hlt

/-- `cx_init` remains the 2-argument SysV export `cx_init` after validated Lir
optimization, selection, and allocation validation. -/
theorem runOpt_init {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) :
    ∃ xf, a.xl.funcs[a.front.lowered.init]? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 := by
  obtain ⟨hf, ho, hs, hv, -, -⟩ := runOpt_parts h
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := Recheck.runLir_spec hf
  have hinit := Rt.lower_cxInit hlow
  rw [← (Rt.lower_shape hlow).1] at hinit
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_func ho hinit
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_func hs hv hG
  exact ⟨xf, hxf, hxc.trans hGconv, by rw [hxp, hGpar]; rfl⟩

private def optEntryOf (a : OptArtifact) (r fn : Nat) : Rt.Entry :=
  { fn, params := Recheck.cfgParams a.front.cfg fn, ty := a.front.tys r }

private def optRootOf (a : OptArtifact) (r fn : Nat) (sym : String) : X86.Linked.Root :=
  { symbol := sym, params := Recheck.cfgParams a.front.cfg fn, ty := a.front.tys r }

/-- Exact call simulation for an optimized zero-RC object at call site `s`. -/
theorem runOpt_call_sim_linked_at {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) {s : Driver.Site}
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {r fn : Nat} {sym : String} (hr : a.front.lowered.roots[r]? = some (fn, sym))
    (ns : List Nat) (hns : ns.length = Recheck.cfgParams a.front.cfg fn) :
    Sim Eq (fun k => (a.blocks + 1) * (k + 1))
      (fun k => (a.front.loaded (Recheck.model D)).call (optEntryOf a r fn) ns k)
      (fun k => (a.linkedAt D s).call (optRootOf a r fn sym) ns k) := by
  obtain ⟨hf, ho, hs, hv, he, hapart⟩ := runOpt_parts h
  obtain ⟨-, -, -, -, -, -, hsw, hlow⟩ := Recheck.runLir_spec hf
  have hshape := Rt.lower_shape hlow
  obtain ⟨left, mem', hinit, hpost, -⟩ :=
    Rt.init_correct_checked_lir hlow hsw (budget := D.budget) (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  obtain ⟨xi, hxi, hxic, hxip⟩ := runOpt_init h
  obtain ⟨xf, hxf, hxfc, hxfp, hfn⟩ := runOpt_root h hr
  have hlen5 : ns.length ≤ 5 := by
    rw [hns]
    have hex : a.front.cfg.exports[r]? = some fn := by
      rw [← hshape.2, List.getElem?_map]
      show Option.map _ a.front.lowered.roots[r]? = _
      rw [hr]; rfl
    exact Recheck.runLir_params hf hex
  let bcfg := optBackendConfig cfg a.front cert.base
  have hv' : Xv.Validate.run bcfg.env a.xv cert.base.alloc = .ok a.xl := hv
  have hinitEq : a.front.lowered.init = a.front.cfg.size := hshape.1
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := a.front.lowered.init } bcfg.reps core₀ D.ret [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { a.xl with main := a.front.lowered.init } a.front.lowered.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, Rt.Lowered.reps, beq_self_eq_true, ite_true, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := a.front.lowered.init } a.front.lowered.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, Rt.Lowered.reps, beq_self_eq_true, ite_true, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := call_sim_export_opt ho hs hv' he hapart hxi hxic [D.size, D.budget] D.lirMem D.ctx
    core₀ D.base D.ret D.flags hinv₀ hD.retOut
  have hinit' : ∀ k, Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget] D.lirMem D.ctx =
      .ok ([left], mem') := by rw [hinitEq]; exact hinit
  have hreps : mainReps { a.xl with main := fn } bcfg.reps = List.replicate ns.length .nat := by
    show mainReps { a.xl with main := fn } a.front.lowered.reps = _
    simp only [mainReps, hxf, Xv.Stacking.exportReps, Rt.Lowered.reps, Option.getD]
    rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hfn), hxfp, hns]
  have hbase : ∀ (wv : X86.Word) (m : X86.Memory), Lifted Backend.StackFinal ([left], mem') (wv, m) →
      Xv.Stacking.Proof.EntryBase ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes) (D.withSite s).ret mem'
        (D.withSite s).ctx := by
    intro wv m hl
    obtain ⟨-, hbytes⟩ := Recheck.lifted_final hl
    have hr' : mem'.readable = (D.withSite s).inLir := hpost.readable
    have hw' : mem'.writable = (D.withSite s).inLir := hpost.writable
    refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
      (fun x hx => (hbytes x (.inl (by rw [hr']; exact hx))).symm)
    show m.bytes (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
    rw [hbytes _ (.inl (hpost.budget.readable i hi))]
    exact hpost.budget.bytes i hi
  have hmono : ∀ v : X86.Word × X86.Memory, Sem.ClockMono (fun k => ((a.linkedAt D s).rootCall (optRootOf a r fn sym) ns
      v.2.bytes k).map fun v' => (a.linked D).observe (optRootOf a r fn sym) v'.1 v'.2) :=
    fun _ => Sem.ClockMono.bind (call_mono _ _ _ _ _) fun _ => Sem.ClockMono.const _
  cases hws : Rt.natWords ns with
  | some ws =>
    obtain ⟨hwsEq, hlt⟩ := Recheck.natWords_eq hws
    have h64 : ns.all (· < 2 ^ 64) = true := List.all_eq_true.2 fun n hn => by
      have := hlt n hn; simp only [decide_eq_true_eq]; omega
    refine Sim.ofEq (c₁ := fun k => (Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget]
        D.lirMem D.ctx).bind fun v => (Lir.eval { a.front.lowered.program with main := fn } k ws v.2 D.ctx).map fun v' =>
          (optEntryOf a r fn).observe (Recheck.model D).fuel v'.1 v'.2)
      (c₂ := fun k => ((a.linked D).initCall k).bind fun v =>
        ((a.linkedAt D s).rootCall (optRootOf a r fn sym) ns v.2.bytes k).map
          fun v' => (a.linked D).observe (optRootOf a r fn sym) v'.1 v'.2)
      ?_ (fun k => by simp [Rt.Loaded.call, hws, Recheck.Front.loaded, Rt.Loaded.ofLowered, Recheck.model]; rfl)
      (fun k => by simp only [X86.LinkedAt.call, h64, ↓reduceIte]; rfl)
    refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmono fun ⟨wv, m⟩ hl => ?_
    have hinv : EntryInv { a.xl with main := fn } bcfg.reps ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
        (D.withSite s).ret ws mem' D.ctx :=
      { toEntryBase := hbase wv m hl
        args := by rw [hreps, X86.Driver.wrapperArgs_nat hlen5, hwsEq]
        fit := by rw [hreps]; exact (X86.Driver.argsFit_nat hlen5 (fun n hn => by have := hlt n hn; omega) _).2 hlt }
    have hsim₁ := (call_sim_export_opt ho hs hv' he hapart hxf hxfc ws mem' D.ctx _ (D.withSite s).base
      (D.withSite s).ret (D.withSite s).flags hinv hsite.retOut).and_source
        (P := fun v => Lir.SamePerms mem' v.2) fun k v hk => Lir.eval_perms hk
    refine hsim₁.map_eq fun v w hvw => ?_
    obtain ⟨hlift, hperm⟩ := hvw
    have hperm' : Lir.SamePerms D.lirMem v.2 := ⟨hperm.1.trans hpost.readable, hperm.2.trans hpost.writable⟩
    exact Recheck.observe_eq rfl (a.linked D) rfl hlift hperm'
  | none =>
    obtain ⟨n, hn, hbig⟩ := Recheck.natWords_none hws
    have hsrc : ∀ k, (a.front.loaded (Recheck.model D)).call (optEntryOf a r fn) ns k =
        .resource .natOverflow := fun k => by simp [Rt.Loaded.call, hws]
    refine Sim.ofEq (c₁ := fun _ => .resource .natOverflow) ?_ hsrc (fun _ => rfl)
    by_cases h64 : ns.all (· < 2 ^ 64) = true
    · have h64' : ∀ n ∈ ns, n < 2 ^ 64 := fun n hn => by simpa using List.all_eq_true.1 h64 n hn
      have hcall : ∀ k, (a.linkedAt D s).call (optRootOf a r fn sym) ns k =
          ((a.linked D).initCall k).bind fun v =>
            ((a.linkedAt D s).rootCall (optRootOf a r fn sym) ns v.2.bytes k).map
              fun v' => (a.linked D).observe (optRootOf a r fn sym) v'.1 v'.2 :=
        fun k => by simp only [X86.LinkedAt.call, h64, ↓reduceIte]; rfl
      obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
      rw [hinit'] at hr₀
      change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
      generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
      cases hr₀ with
      | resource fl => exact Sim.of_eventually_resource (k₀ := k₀) (fl := fl) (by rw [hcall, hb₀]; rfl)
      | ok hl =>
        rename_i w
        obtain ⟨wv, m⟩ := w
        have hbig' : ¬Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := fn } bcfg.reps)
            ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes) := by
          rw [hreps, X86.Driver.argsFit_nat hlen5 h64' _]
          exact fun hall => hbig (hall n hn)
        obtain ⟨k₁, hk₁⟩ := Backend.call_overflow_export he hapart hxf hxfc (D.withSite s).flags (hbase wv m hl) hbig'
          hsite.retOut
        refine Sim.of_eventually_resource (k₀ := max k₀ k₁) (fl := .natOverflow) ?_
        have hb₀' : call a.backend.object Rt.Procs.initSymbol D.base core₀ D.flags k₀ = .ok (wv, m) := hb₀
        have hi : (a.linked D).initCall (max k₀ k₁) = .ok (wv, m) := by
          show call a.backend.object Rt.Procs.initSymbol D.base core₀ D.flags (max k₀ k₁) = _
          rw [call_mono _ _ _ _ _ (Nat.le_max_left _ _) (by rw [hb₀']; simp)]
          exact hb₀'
        have hroot : (a.linkedAt D s).rootCall (optRootOf a r fn sym) ns m.bytes
            (max k₀ k₁) = .resource .natOverflow := by
          show call a.backend.object sym (D.withSite s).base ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
            (D.withSite s).flags (max k₀ k₁) = _
          rw [call_mono _ _ _ _ _ (Nat.le_max_right _ _) (by rw [hk₁]; simp)]
          exact hk₁
        rw [hcall, hi, Result.bind_ok, hroot]
        rfl
    · exact Sim.of_eventually_resource (k₀ := 0) (fl := .natOverflow) (by simp [X86.LinkedAt.call, h64])

/-- Backend half for certified `--opt` replay from two call sites. -/
theorem runOpt_back_refines_at {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) {s : Driver.Site}
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size) :
    Sem.Refines (a.front.loaded (Recheck.model D)) (a.linkedAt D s) := by
  refine Sem.Refines.of_sim (R := Eq) (fun _ _ h => h) fun ⟨r, ns⟩ => ⟨fun k => (a.blocks + 1) * (k + 1), ?_⟩
  show Sim Eq _ ((a.front.loaded (Recheck.model D)).run (r, ns)) ((a.linkedAt D s).run (r, ns))
  unfold Rt.Loaded.run X86.LinkedAt.run
  have hl : (a.front.loaded (Recheck.model D)).entries[r]? = (a.front.lowered.roots[r]?).map fun p => optEntryOf a r p.1 := by
    simp only [Recheck.Front.loaded, Rt.Loaded.ofLowered, Rt.entriesOf_get]; rfl
  have hlr : (a.linkedAt D s).linked.roots[r]? = (a.front.lowered.roots[r]?).map fun p => optRootOf a r p.1 p.2 := by
    simp only [OptArtifact.linkedAt, OptArtifact.linked, OptArtifact.linkedRoots, List.getElem?_map, List.getElem?_zipIdx]
    cases a.front.lowered.roots[r]? <;> simp [optRootOf] <;> rfl
  simp only [hl, hlr]
  cases hr : a.front.lowered.roots[r]? with
  | none => exact Sim.of_stuck
  | some p =>
    obtain ⟨fn, sym⟩ := p
    simp only [Option.map_some]
    have hcs : ∀ ns' : List Nat, ns'.length = Recheck.cfgParams a.front.cfg fn → _ :=
      fun ns' hns' => runOpt_call_sim_linked_at h hD hsite hr ns' hns'
    show Sim Eq _ (fun k => Sem.entryRun (Recheck.cfgParams a.front.cfg fn) none ((a.front.loaded (Recheck.model D)).call (optEntryOf a r fn)) ns k)
      (fun k => Sem.entryRun (Recheck.cfgParams a.front.cfg fn) none ((a.linkedAt D s).call (optRootOf a r fn sym)) ns k)
    unfold Sem.entryRun
    by_cases he : ns.length = Recheck.cfgParams a.front.cfg fn
    · simp only [he, ↓reduceIte]; exact hcs ns he
    · by_cases hlt : ns.length < Recheck.cfgParams a.front.cfg fn
      · simp only [he, hlt, ↓reduceIte]
        by_cases hn : ns = []
        · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
        · simp only [hn, ↓reduceIte]
          exact Sim.laterConst rfl fun k hk => absurd hk (Nat.mul_ne_zero (by omega) (by omega))
      · simp only [he, hlt, ↓reduceIte]
        exact Sim.bindStuck (hcs (ns.take (Recheck.cfgParams a.front.cfg fn)) (by simp only [List.length_take]; omega))
          fun _ _ _ => rfl

/-- Backend half for certified `--opt` replay at the driver's own call site. -/
theorem runOpt_back_refines {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) :
    Sem.Refines (a.front.loaded (Recheck.model D)) (a.linked D) :=
  runOpt_back_refines_at h hD (s := D.site) hD

/-- **End-to-end refinement for certified `--opt` replay (`runOpt_refines`)**:
the emitted optimized x86-64 ELF64 object refines the checked `SrcEval` source
on every covered input, composing `Recheck.front_refines_lir` with validated
Lir optimization and the verified backend. -/
theorem runOpt_refines {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) (D : Driver) (hD : D.Ok a.backend.encoded.text.size) :
    Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) :=
  (Recheck.front_refines_lir (runOpt_parts h).1 (M := Recheck.model D)
    (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)).trans_refines
    (runOpt_back_refines h hD)

/-- Explicit per-input `Sem.Behaviour.Refines` form of `runOpt_refines`. -/
theorem runOpt_behaviour_refines {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat)
    (hi : a.front.Covered cert.base i) :
    Sem.Behaviour.Refines Lang.ObsEq
      (Lang.behaviour a.front.source i) (Lang.behaviour (a.linked D) i) :=
  runOpt_refines h D hD i hi

/-- Traced refinement form of `runOpt_refines`. -/
theorem runOpt_refines_traced {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) :
    Sem.TRefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) :=
  Sem.RefinesOn.ofPure (runOpt_refines h D hD)

/-- Two-call-site refinement for certified `--opt` replay (`X86.LinkedAt`). -/
theorem runOpt_refines_at {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) (s : Driver.Site)
    (hs : (D.withSite s).Ok a.backend.encoded.text.size) :
    Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linkedAt D s) :=
  (Recheck.front_refines_lir (runOpt_parts h).1 (M := Recheck.model D)
    (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)).trans_refines
    (runOpt_back_refines_at h hD hs)

/-- **End-to-end stage-S soundness for certified `--opt` replay (`runOpt_sound`)**,
matching `Recheck.sound`: value soundness, safety against going wrong, and
divergence preservation on every covered input. -/
theorem runOpt_sound {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) (D : Driver) (hD : D.Ok a.backend.encoded.text.size)
    (i : Nat × List Nat) (hi : a.front.Covered cert.base i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  have href := runOpt_refines h D hD
  ⟨fun _ _ hw => Recheck.Front.sound_of href hi hw,
   fun hs k => Recheck.Front.safe_of href hi hs k,
   fun hs => Recheck.Front.diverges_of href hi hs⟩

/-- Two-call-site stage-S soundness for certified `--opt` replay (matching `Recheck.sound_at`). -/
theorem runOpt_sound_at {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) (D : Driver) (hD : D.Ok a.backend.encoded.text.size)
    (s : Driver.Site) (hs : (D.withSite s).Ok a.backend.encoded.text.size)
    (i : Nat × List Nat) (hi : a.front.Covered cert.base i) :
    (∀ k w, Lang.run (a.linkedAt D s) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linkedAt D s) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linkedAt D s) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linkedAt D s) i k = .resource failure) :=
  have href := runOpt_refines_at h D hD s hs
  ⟨fun _ _ hw => Recheck.Front.sound_of href hi hw,
   fun hg k => Recheck.Front.safe_of href hi hg k,
   fun hg => Recheck.Front.diverges_of href hi hg⟩

theorem runOpt_sound_bytes {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {bytes : List UInt8} (h : (runOpt cfg P cert).map OptArtifact.bytes = .ok bytes) :
    ∃ a, runOpt cfg P cert = .ok a ∧ a.bytes = bytes ∧
      ∀ D : Driver, (a.linked D).object.data.toList = bytes := by
  cases hr : runOpt cfg P cert with
  | error e => rw [hr] at h; cases h
  | ok a =>
    rw [hr] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨a, rfl, h, fun _ => h⟩

/-- Non-vacuous `runOpt_sound` on a concrete evaluated source value. -/
theorem runOpt_sound_of_eval {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOpt cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) {i : Nat × List Nat} (hi : a.front.Covered cert.base i)
    {k_src : Nat} {v : Lang.Val CheckedProgram} {o : Option Obs}
    (heval : Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k_src = .ok v)
    (hview : a.front.view i.1 (Lang.obs v) = some o) :
    ¬ a.front.GoesWrong i ∧
    (∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    (∀ k w, Lang.run (a.linked D) i k = .ok w → w = o) := by
  have hngw : ¬ a.front.GoesWrong i := Recheck.Front.not_goesWrong_of_eval (f := a.front) heval hview
  have hs := runOpt_sound h D hD i hi
  refine ⟨hngw, hs.2.1 hngw, fun k w hw => ?_⟩
  rcases hs.1 k w hw with ⟨k', v', heval', hview'⟩ | hgw
  · have hv : v = v' := Recheck.Front.eval_unique (f := a.front) heval heval'
    subst hv
    rw [hview] at hview'
    exact (Option.some.inj hview').symm
  · exact absurd hgw hngw

/-! ## Direct `Backend.compileWithOptCert` Entrypoint & Composition -/

/-- Direct replay calling `Recheck.runLir` followed by `Backend.compileWithOptCert`
(using `Backend.compile`'s validated allocator and `cert.base` frame/order hints). -/
def runOptWithBackend (cfg : Config) (P : Src.Program) (cert : OptReplayCert) :
    Except Err (Recheck.Front × Backend.Artifact) := do
  let f ← Recheck.runLir cfg P cert.base
  let bcfg := optBackendConfig cfg f cert.base
  let art ← (Backend.compileWithOptCert cert.optLir f.lowered.program bcfg).mapError Err.ofBackend
  pure (f, art)

/-- Direct composition of `Recheck.front_refines` with
`Backend.compileWithOptCert_refines_main` for `runOptWithBackend`. -/
theorem runOptWithBackend_refines_main {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {f : Recheck.Front} {art : Backend.Artifact}
    (h : runOptWithBackend cfg P cert = .ok (f, art)) :
    Recheck.runLir cfg P cert.base = .ok f ∧
    ∃ pOpt q fired r,
      Lir.Opt.validateCert f.lowered.program cert.optLir = .ok pOpt ∧
      Xv.Select.run pOpt = .ok (q, fired) ∧
      Xv.Alloc.run cfg.env q = .ok r ∧
      Backend.emit r.program (optBackendConfig cfg f cert.base) = .ok art ∧
      (∀ (M : Rt.Model), Rt.Proof.RegionOk M.ctx M.size → Rt.Proof.Region M.mem M.ctx M.size →
        Sem.RefinesOn (f.Covered cert.base) f.source (f.loaded M)) ∧
      (∀ (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) (core₀ : X86.Core)
        (base retAddr : X86.Word) (flags : X86.ByteEval.Flags),
        EntryInv r.program (optBackendConfig cfg f cert.base).reps core₀ retAddr args mem ctx →
        art.encoded.text.size ≤ (retAddr - base).toNat →
        Sem.Behaviour.Refines (Lifted Backend.StackFinal)
          (Sem.behaviour fun k => Lir.eval f.lowered.program k args mem ctx)
          (Sem.behaviour (X86.ObjectEval.exec art.object art.exportName base core₀ flags))) := by
  unfold runOptWithBackend at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : Recheck.runLir cfg P cert.base with
  | error e => simp [hf] at h
  | ok f' =>
    simp only [hf] at h
    cases hc : Backend.compileWithOptCert cert.optLir f'.lowered.program (optBackendConfig cfg f' cert.base) with
    | error e => simp [hc] at h
    | ok art' =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨pOpt, q, fired, r, hv, hs, ha, he, href⟩ := Backend.compileWithOptCert_refines_main hc
      exact ⟨rfl, pOpt, q, fired, r, hv, hs, ha, he,
        fun M hok hreg => Recheck.front_refines hf hok hreg, href⟩

/-! ## Plain-RC Certified `--opt` Replay -/

/-- Artifact produced by plain-RC certified `--opt` replay (`runOptRc`). -/
structure RcOptArtifact where
  front : RcReplay.Front
  optLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def RcOptArtifact.object (a : RcOptArtifact) : ByteArray := a.backend.object
def RcOptArtifact.bytes (a : RcOptArtifact) : List UInt8 := a.object.data.toList
abbrev RcOptArtifact.blocks (a : RcOptArtifact) : Nat := a.backend.stacked.program.blocks.size

def RcOptArtifact.linkedRoots (a : RcOptArtifact) : List X86.Linked.Root :=
  a.front.lowered.roots.zipIdx.map fun (p, r) =>
    { symbol := p.2, params := Recheck.cfgParams a.front.cfg.base p.1, ty := a.front.tys r }

def RcOptArtifact.linked (a : RcOptArtifact) (D : Driver) : X86.Linked :=
  { object := a.object, init := Rt.Procs.initSymbol, roots := a.linkedRoots, driver := D }

def RcOptArtifact.linkedAt (a : RcOptArtifact) (D : Driver) (s : Driver.Site) : X86.LinkedAt :=
  ⟨a.linked D, s⟩

/-- Plain-RC clobber environment preserving `cfg.env.allowRbp`. -/
def rcOptEnv (cfg : Config) (f : RcReplay.Front) : Xv.Xl.Env :=
  { f.env cfg.env with allowRbp := cfg.env.allowRbp }

/-- Certified `--opt` provenance for plain-RC (lowering 3, pass policy 2, covered). -/
def rcOptProvenance (cfg : Config) (f : RcReplay.Front) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)

/-- Backend configuration for plain-RC certified `--opt` replay. -/
def rcOptBackendConfig (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (rcOptProvenance cfg f) with
    layouts := some c.frames, order := some c.order, reps := f.reps, env := rcOptEnv cfg f }

/-- **Certified `--opt` replay (plain-RC)**: replays `RcReplay.runFront`,
validates the Lir SSA optimization certificate via `checkOptCert`, selects Xv,
validates and applies the post-opt allocation certificate under `rcOptEnv`,
and emits the checked ELF64 object. -/
def runOptRc (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err RcOptArtifact := do
  let f ← RcReplay.runFront cfg P cert.rc
  let optLir ← checkOptCert f.lowered.program cert.optLir cert.optPlan
  let rcEnv := rcOptEnv cfg f
  let xv ← (Xv.Select.select optLir).mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv cert.rc.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.rc.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := rcOptBackendConfig cfg f cert.rc.base
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (rcOptProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

theorem runOptRc_parts {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert} {a : RcOptArtifact}
    (h : runOptRc cfg P cert = .ok a) :
    RcReplay.runFront cfg P cert.rc = .ok a.front ∧
    checkOptCert a.front.lowered.program cert.optLir cert.optPlan = .ok a.optLir ∧
    Xv.Select.select a.optLir = .ok a.xv ∧
    Xv.Validate.run (rcOptEnv cfg a.front) a.xv cert.rc.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (rcOptBackendConfig cfg a.front cert.rc.base) = .ok a.backend ∧
    Backend.SymbolsApart a.backend := by
  unfold runOptRc at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : RcReplay.runFront cfg P cert.rc with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert f.lowered.program cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.select optLir with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program (rcOptEnv cfg f) xv cert.rc.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.rc.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (rcOptBackendConfig cfg f cert.rc.base) with
            | error e => simp [hl] at h
            | ok r =>
              obtain ⟨stacked, program, exports⟩ := r
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports (rcOptProvenance cfg f) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨rfl, ho, hs, ?_, ?_, ?_⟩
                  · unfold Xv.Validate.run; rw [hv]; exact ha
                  · have hsym' : Backend.checkSymbols stacked.exports = .ok () := by
                      unfold Recheck.checkSymbols at hsym
                      unfold Backend.checkSymbols
                      split at hsym
                      · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
                      · cases hsym
                    unfold Backend.emit
                    simp only [bind, Except.bind]
                    rw [hl]
                    simp only [hsym']
                    exact hfin
                  · have hnd := Recheck.checkSymbols_ok hsym
                    have hst := Recheck.finish_stacked hfin
                    show (backend.stacked.exports.map (·.symbol)).Nodup
                    rw [hst]
                    exact hnd

/-- Every plain-RC optimized object accepted by `runOptRc` has a valid driver. -/
theorem runOptRc_driver_exists {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) :
    ∃ D : Driver, D.Ok a.backend.encoded.text.size := by
  obtain ⟨-, -, -, -, he, -⟩ := runOptRc_parts h
  obtain ⟨input, em⟩ := Backend.emit_parts he
  apply X86.Driver.exists_ok
  rw [← em.encoded, em.stream.textLength]
  exact em.stream.textBound

theorem runOptRc_root {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert} {a : RcOptArtifact}
    (h : runOptRc cfg P cert = .ok a) {r fn : Nat} {symbol : String}
    (root : a.front.lowered.roots[r]? = some (fn, symbol)) :
    ∃ xf, a.xl.funcs[fn]? = some xf ∧ xf.conv = .sysvExport symbol ∧
      xf.params.length = Recheck.cfgParams a.front.cfg.base fn ∧
      fn ≠ a.front.lowered.init ∧ fn ≠ a.front.drop ∧
      (rcOptBackendConfig cfg a.front cert.rc.base).reps fn = none := by
  obtain ⟨front, ho, hs, hv, -, -⟩ := runOptRc_parts h
  have native := (RcReplay.runFront_native front).2
  have member : fn ∈ a.front.cfg.base.exports := by
    rw [← RcReplay.public_roots native]
    exact List.mem_map.mpr ⟨(fn, symbol), List.mem_of_getElem? root, rfl⟩
  obtain ⟨fd, function, fdLookup, functionLookup, convention, params, notInit, notDrop⟩ :=
    RcReplay.public_root native root (RcReplay.runFront_exports_lt front fn member)
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_func ho functionLookup
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ := Backend.xl_func hs hv hG
  refine ⟨xf, xfLookup, xfConv.trans (hGconv.trans convention), ?_, notInit, notDrop, ?_⟩
  · rw [xfParams, hGpar, params]
    simp [Recheck.cfgParams, fdLookup]
  · simp [rcOptBackendConfig, RcReplay.Front.reps, Cfg.Rc.Public.Lowered.reps,
      Rt.Lowered.reps, notDrop, notInit]

theorem runOptRc_init {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert} {a : RcOptArtifact}
    (h : runOptRc cfg P cert = .ok a) :
    ∃ xf, a.xl.funcs[a.front.lowered.init]? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 ∧
      (rcOptBackendConfig cfg a.front cert.rc.base).reps a.front.lowered.init = some [.word, .word] := by
  obtain ⟨front, ho, hs, hv, -, -⟩ := runOptRc_parts h
  have native := (RcReplay.runFront_native front).2
  obtain ⟨function, lookup, convention, params, notDrop⟩ := RcReplay.public_init native
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_func ho lookup
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ := Backend.xl_func hs hv hG
  refine ⟨xf, xfLookup, xfConv.trans (hGconv.trans convention), by rw [xfParams, hGpar, params], ?_⟩
  simp [rcOptBackendConfig, RcReplay.Front.reps, Cfg.Rc.Public.Lowered.reps, Rt.Lowered.reps, notDrop]

private def rcOptEntryOf (a : RcOptArtifact) (r fn : Nat) : Rt.Entry :=
  { fn, params := Recheck.cfgParams a.front.cfg.base fn, ty := a.front.tys r }

private def rcOptRootOf (a : RcOptArtifact) (r fn : Nat) (sym : String) : X86.Linked.Root :=
  { symbol := sym, params := Recheck.cfgParams a.front.cfg.base fn, ty := a.front.tys r }

theorem runOptRc_call_sim_linked_at {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) {s : Driver.Site}
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {r fn : Nat} {sym : String} (hr : a.front.lowered.roots[r]? = some (fn, sym))
    (ns : List Nat) (hns : ns.length = Recheck.cfgParams a.front.cfg.base fn) :
    Sim Eq (fun k => (a.blocks + 1) * (k + 1))
      (fun k => (a.front.loaded (Recheck.model D)).call (rcOptEntryOf a r fn) ns k)
      (fun k => (a.linkedAt D s).call (rcOptRootOf a r fn sym) ns k) := by
  obtain ⟨hf, ho, hs, hv, he, hapart⟩ := runOptRc_parts h
  have hlow := (RcReplay.runFront_native hf).2
  have hshape := RcReplay.public_roots hlow
  obtain ⟨left, mem', base, limit, hinit, hpost, _⟩ :=
    Cfg.Rc.Public.Spec.initialize_heap hlow [] (budget := D.budget)
      (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  obtain ⟨xi, hxi, hxic, hxip, initReps⟩ := runOptRc_init h
  obtain ⟨xf, hxf, hxfc, hxfp, hfn, notDrop, rootReps⟩ := runOptRc_root h hr
  have hlen5 : ns.length ≤ 5 := by
    rw [hns]
    have hex : a.front.cfg.base.exports[r]? = some fn := by
      rw [← hshape, List.getElem?_map]
      show Option.map _ a.front.lowered.roots[r]? = _
      rw [hr]; rfl
    exact RcReplay.runFront_params hf hex
  let bcfg := rcOptBackendConfig cfg a.front cert.rc.base
  have hv' : Xv.Validate.run bcfg.env a.xv cert.rc.base.alloc = .ok a.xl := hv
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := a.front.lowered.init } bcfg.reps core₀ D.ret [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { a.xl with main := a.front.lowered.init } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, show bcfg.reps a.front.lowered.init = some [.word, .word] from initReps, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := a.front.lowered.init } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, show bcfg.reps a.front.lowered.init = some [.word, .word] from initReps, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := call_sim_export_opt ho hs hv' he hapart hxi hxic [D.size, D.budget] D.lirMem D.ctx
    core₀ D.base D.ret D.flags hinv₀ hD.retOut
  have hinit' : ∀ k, Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget] D.lirMem D.ctx =
      .ok ([left], mem') := hinit
  have hreps : mainReps { a.xl with main := fn } bcfg.reps = List.replicate ns.length .nat := by
    show mainReps { a.xl with main := fn } bcfg.reps = _
    simp only [mainReps, hxf, Xv.Stacking.exportReps,
      show bcfg.reps fn = none from rootReps, Option.getD_none]
    rw [hxfp, hns]
  have hbase : ∀ (wv : X86.Word) (m : X86.Memory), Lifted Backend.StackFinal ([left], mem') (wv, m) →
      Xv.Stacking.Proof.EntryBase ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes) (D.withSite s).ret mem'
        (D.withSite s).ctx := by
    intro wv m hl
    obtain ⟨-, hbytes⟩ := Recheck.lifted_final hl
    have hr' : mem'.readable = (D.withSite s).inLir := hpost.readable
    have hw' : mem'.writable = (D.withSite s).inLir := hpost.writable
    refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
      (fun x hx => (hbytes x (.inl (by rw [hr']; exact hx))).symm)
    show m.bytes (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
    rw [hbytes _ (.inl (hpost.budget.readable i hi))]
    exact hpost.budget.bytes i hi
  have hmono : ∀ v : X86.Word × X86.Memory, Sem.ClockMono (fun k => ((a.linkedAt D s).rootCall (rcOptRootOf a r fn sym) ns
      v.2.bytes k).map fun v' => (a.linked D).observe (rcOptRootOf a r fn sym) v'.1 v'.2) :=
    fun _ => Sem.ClockMono.bind (call_mono _ _ _ _ _) fun _ => Sem.ClockMono.const _
  cases hws : Rt.natWords ns with
  | some ws =>
    obtain ⟨hwsEq, hlt⟩ := Recheck.natWords_eq hws
    have h64 : ns.all (· < 2 ^ 64) = true := List.all_eq_true.2 fun n hn => by
      have := hlt n hn; simp only [decide_eq_true_eq]; omega
    refine Sim.ofEq (c₁ := fun k => (Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget]
        D.lirMem D.ctx).bind fun v => (Lir.eval { a.front.lowered.program with main := fn } k ws v.2 D.ctx).map fun v' =>
          (rcOptEntryOf a r fn).observe (Recheck.model D).fuel v'.1 v'.2)
      (c₂ := fun k => ((a.linked D).initCall k).bind fun v =>
        ((a.linkedAt D s).rootCall (rcOptRootOf a r fn sym) ns v.2.bytes k).map
          fun v' => (a.linked D).observe (rcOptRootOf a r fn sym) v'.1 v'.2)
      ?_ (fun k => by simp [Rt.Loaded.call, hws, RcReplay.Front.loaded, Rt.Loaded.ofLowered, Recheck.model]; rfl)
      (fun k => by simp only [X86.LinkedAt.call, h64, ↓reduceIte]; rfl)
    refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmono fun ⟨wv, m⟩ hl => ?_
    have hinv : EntryInv { a.xl with main := fn } bcfg.reps ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
        (D.withSite s).ret ws mem' D.ctx :=
      { toEntryBase := hbase wv m hl
        args := by rw [hreps, X86.Driver.wrapperArgs_nat hlen5, hwsEq]
        fit := by rw [hreps]; exact (X86.Driver.argsFit_nat hlen5 (fun n hn => by have := hlt n hn; omega) _).2 hlt }
    have hsim₁ := (call_sim_export_opt ho hs hv' he hapart hxf hxfc ws mem' D.ctx _ (D.withSite s).base
      (D.withSite s).ret (D.withSite s).flags hinv hsite.retOut).and_source
        (P := fun v => Lir.SamePerms mem' v.2) fun k v hk => Lir.eval_perms hk
    refine hsim₁.map_eq fun v w hvw => ?_
    obtain ⟨hlift, hperm⟩ := hvw
    have hperm' : Lir.SamePerms D.lirMem v.2 := ⟨hperm.1.trans hpost.readable, hperm.2.trans hpost.writable⟩
    exact Recheck.observe_eq rfl (a.linked D) rfl hlift hperm'
  | none =>
    obtain ⟨n, hn, hbig⟩ := Recheck.natWords_none hws
    have hsrc : ∀ k, (a.front.loaded (Recheck.model D)).call (rcOptEntryOf a r fn) ns k =
        .resource .natOverflow := fun k => by simp [Rt.Loaded.call, hws]
    refine Sim.ofEq (c₁ := fun _ => .resource .natOverflow) ?_ hsrc (fun _ => rfl)
    by_cases h64 : ns.all (· < 2 ^ 64) = true
    · have h64' : ∀ n ∈ ns, n < 2 ^ 64 := fun n hn => by simpa using List.all_eq_true.1 h64 n hn
      have hcall : ∀ k, (a.linkedAt D s).call (rcOptRootOf a r fn sym) ns k =
          ((a.linked D).initCall k).bind fun v =>
            ((a.linkedAt D s).rootCall (rcOptRootOf a r fn sym) ns v.2.bytes k).map
              fun v' => (a.linked D).observe (rcOptRootOf a r fn sym) v'.1 v'.2 :=
        fun k => by simp only [X86.LinkedAt.call, h64, ↓reduceIte]; rfl
      obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
      rw [hinit'] at hr₀
      change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
      generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
      cases hr₀ with
      | resource fl => exact Sim.of_eventually_resource (k₀ := k₀) (fl := fl) (by rw [hcall, hb₀]; rfl)
      | ok hl =>
        rename_i w
        obtain ⟨wv, m⟩ := w
        have hbig' : ¬Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := fn } bcfg.reps)
            ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes) := by
          rw [hreps, X86.Driver.argsFit_nat hlen5 h64' _]
          exact fun hall => hbig (hall n hn)
        obtain ⟨k₁, hk₁⟩ := Backend.call_overflow_export he hapart hxf hxfc (D.withSite s).flags (hbase wv m hl) hbig'
          hsite.retOut
        refine Sim.of_eventually_resource (k₀ := max k₀ k₁) (fl := .natOverflow) ?_
        have hb₀' : call a.backend.object Rt.Procs.initSymbol D.base core₀ D.flags k₀ = .ok (wv, m) := hb₀
        have hi : (a.linked D).initCall (max k₀ k₁) = .ok (wv, m) := by
          show call a.backend.object Rt.Procs.initSymbol D.base core₀ D.flags (max k₀ k₁) = _
          rw [call_mono _ _ _ _ _ (Nat.le_max_left _ _) (by rw [hb₀']; simp)]
          exact hb₀'
        have hroot : (a.linkedAt D s).rootCall (rcOptRootOf a r fn sym) ns m.bytes
            (max k₀ k₁) = .resource .natOverflow := by
          show call a.backend.object sym (D.withSite s).base ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
            (D.withSite s).flags (max k₀ k₁) = _
          rw [call_mono _ _ _ _ _ (Nat.le_max_right _ _) (by rw [hk₁]; simp)]
          exact hk₁
        rw [hcall, hi, Result.bind_ok, hroot]
        rfl
    · exact Sim.of_eventually_resource (k₀ := 0) (fl := .natOverflow) (by simp [X86.LinkedAt.call, h64])

theorem runOptRc_back_refines_at {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) {s : Driver.Site}
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size) :
    Sem.Refines (a.front.loaded (Recheck.model D)) (a.linkedAt D s) := by
  refine Sem.Refines.of_sim (R := Eq) (fun _ _ h => h) fun ⟨r, ns⟩ => ⟨fun k => (a.blocks + 1) * (k + 1), ?_⟩
  show Sim Eq _ ((a.front.loaded (Recheck.model D)).run (r, ns)) ((a.linkedAt D s).run (r, ns))
  unfold Rt.Loaded.run X86.LinkedAt.run
  have hl : (a.front.loaded (Recheck.model D)).entries[r]? = (a.front.lowered.roots[r]?).map fun p => rcOptEntryOf a r p.1 := by
    simp only [RcReplay.Front.loaded, Rt.Loaded.ofLowered, Rt.entriesOf_get]; rfl
  have hlr : (a.linkedAt D s).linked.roots[r]? = (a.front.lowered.roots[r]?).map fun p => rcOptRootOf a r p.1 p.2 := by
    simp only [RcOptArtifact.linkedAt, RcOptArtifact.linked, RcOptArtifact.linkedRoots, List.getElem?_map, List.getElem?_zipIdx]
    cases a.front.lowered.roots[r]? <;> simp [rcOptRootOf] <;> rfl
  simp only [hl, hlr]
  cases hr : a.front.lowered.roots[r]? with
  | none => exact Sim.of_stuck
  | some p =>
    obtain ⟨fn, sym⟩ := p
    simp only [Option.map_some]
    have hcs : ∀ ns' : List Nat, ns'.length = Recheck.cfgParams a.front.cfg.base fn → _ :=
      fun ns' hns' => runOptRc_call_sim_linked_at h hD hsite hr ns' hns'
    show Sim Eq _ (fun k => Sem.entryRun (Recheck.cfgParams a.front.cfg.base fn) none ((a.front.loaded (Recheck.model D)).call (rcOptEntryOf a r fn)) ns k)
      (fun k => Sem.entryRun (Recheck.cfgParams a.front.cfg.base fn) none ((a.linkedAt D s).call (rcOptRootOf a r fn sym)) ns k)
    unfold Sem.entryRun
    by_cases he : ns.length = Recheck.cfgParams a.front.cfg.base fn
    · simp only [he, ↓reduceIte]; exact hcs ns he
    · by_cases hlt : ns.length < Recheck.cfgParams a.front.cfg.base fn
      · simp only [he, hlt, ↓reduceIte]
        by_cases hn : ns = []
        · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
        · simp only [hn, ↓reduceIte]
          exact Sim.laterConst rfl fun k hk => absurd hk (Nat.mul_ne_zero (by omega) (by omega))
      · simp only [he, hlt, ↓reduceIte]
        exact Sim.bindStuck (hcs (ns.take (Recheck.cfgParams a.front.cfg.base fn)) (by simp only [List.length_take]; omega))
          fun _ _ _ => rfl

theorem runOptRc_back_refines {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) :
    Sem.Refines (a.front.loaded (Recheck.model D)) (a.linked D) :=
  runOptRc_back_refines_at h hD (s := D.site) hD

/-- **End-to-end refinement for plain-RC certified `--opt` replay**:
composes `RcReplay.front_refines_lir` with validated Lir optimization and the
verified backend. -/
theorem runOpt_rc_refines {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) :
    Sem.RefinesOn (a.front.Covered cert.rc) a.front.source (a.linked D) :=
  (RcReplay.front_refines_lir (runOptRc_parts h).1 (model := Recheck.model D)
    (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)).trans_refines
    (runOptRc_back_refines h hD)

/-- Explicit per-input `Sem.Behaviour.Refines` form of `runOpt_rc_refines`. -/
theorem runOpt_rc_behaviour_refines {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat)
    (hi : a.front.Covered cert.rc i) :
    Sem.Behaviour.Refines Lang.ObsEq
      (Lang.behaviour a.front.source i) (Lang.behaviour (a.linked D) i) :=
  runOpt_rc_refines h D hD i hi

theorem runOpt_rc_refines_traced {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) :
    Sem.TRefinesOn (a.front.Covered cert.rc) a.front.source (a.linked D) :=
  Sem.RefinesOn.ofPure (runOpt_rc_refines h D hD)

theorem runOpt_rc_refines_at {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) (s : Driver.Site)
    (hs : (D.withSite s).Ok a.backend.encoded.text.size) :
    Sem.RefinesOn (a.front.Covered cert.rc) a.front.source (a.linkedAt D s) :=
  (RcReplay.front_refines_lir (runOptRc_parts h).1 (model := Recheck.model D)
    (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)).trans_refines
    (runOptRc_back_refines_at h hD hs)

/-- **Plain-RC companion end-to-end stage-S soundness (`runOpt_rc_sound`)**,
matching `RcReplay.sound` for optimized plain-RC executables. -/
theorem runOpt_rc_sound {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat)
    (hi : a.front.Covered cert.rc i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  have href := runOpt_rc_refines h D hD
  ⟨fun _ _ hw => RcReplay.Front.sound_of href hi hw,
   fun hs k => RcReplay.Front.safe_of href hi hs k,
   fun hs => RcReplay.Front.diverges_of href hi hs⟩

theorem runOpt_rc_sound_at {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size) (s : Driver.Site)
    (hs : (D.withSite s).Ok a.backend.encoded.text.size)
    (i : Nat × List Nat) (hi : a.front.Covered cert.rc i) :
    (∀ k w, Lang.run (a.linkedAt D s) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linkedAt D s) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linkedAt D s) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linkedAt D s) i k = .resource failure) :=
  have href := runOpt_rc_refines_at h D hD s hs
  ⟨fun _ _ hw => RcReplay.Front.sound_of href hi hw,
   fun hg k => RcReplay.Front.safe_of href hi hg k,
   fun hg => RcReplay.Front.diverges_of href hi hg⟩

theorem runOpt_rc_sound_bytes {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {bytes : List UInt8} (h : (runOptRc cfg P cert).map RcOptArtifact.bytes = .ok bytes) :
    ∃ a, runOptRc cfg P cert = .ok a ∧ a.bytes = bytes ∧
      ∀ D : Driver, (a.linked D).object.data.toList = bytes := by
  cases hr : runOptRc cfg P cert with
  | error e => rw [hr] at h; cases h
  | ok a =>
    rw [hr] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨a, rfl, h, fun _ => h⟩

/-- Direct plain-RC replay calling `RcReplay.runFront` followed by
`Backend.compileWithOptCert`. -/
def runOptRcWithBackend (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err (RcReplay.Front × Backend.Artifact) := do
  let f ← RcReplay.runFront cfg P cert.rc
  let bcfg := rcOptBackendConfig cfg f cert.rc.base
  let art ← (Backend.compileWithOptCert cert.optLir f.lowered.program bcfg).mapError Err.ofBackend
  pure (f, art)

/-- Direct composition of `RcReplay.front_refines_lir` with
`Backend.compileWithOptCert_refines_main` for `runOptRcWithBackend`. -/
theorem runOptRcWithBackend_refines_main {cfg : Config} {P : Src.Program}
    {cert : RcOptReplayCert} {f : RcReplay.Front} {art : Backend.Artifact}
    (h : runOptRcWithBackend cfg P cert = .ok (f, art)) :
    RcReplay.runFront cfg P cert.rc = .ok f ∧
    ∃ pOpt q fired r,
      Lir.Opt.validateCert f.lowered.program cert.optLir = .ok pOpt ∧
      Xv.Select.run pOpt = .ok (q, fired) ∧
      Xv.Alloc.run (rcOptEnv cfg f) q = .ok r ∧
      Backend.emit r.program (rcOptBackendConfig cfg f cert.rc.base) = .ok art ∧
      (∀ (M : Rt.Model), Rt.Proof.RegionOk M.ctx M.size → Rt.Proof.LirRegion M.mem M.ctx M.size →
        Sem.RefinesOn (f.Covered cert.rc) f.source (f.loaded M)) ∧
      (∀ (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) (core₀ : X86.Core)
        (base retAddr : X86.Word) (flags : X86.ByteEval.Flags),
        EntryInv r.program (rcOptBackendConfig cfg f cert.rc.base).reps core₀ retAddr args mem ctx →
        art.encoded.text.size ≤ (retAddr - base).toNat →
        Sem.Behaviour.Refines (Lifted Backend.StackFinal)
          (Sem.behaviour fun k => Lir.eval f.lowered.program k args mem ctx)
          (Sem.behaviour (X86.ObjectEval.exec art.object art.exportName base core₀ flags))) := by
  unfold runOptRcWithBackend at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : RcReplay.runFront cfg P cert.rc with
  | error e => simp [hf] at h
  | ok f' =>
    simp only [hf] at h
    cases hc : Backend.compileWithOptCert cert.optLir f'.lowered.program (rcOptBackendConfig cfg f' cert.rc.base) with
    | error e => simp [hc] at h
    | ok art' =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨pOpt, q, fired, r, hv, hs, ha, he, href⟩ := Backend.compileWithOptCert_refines_main hc
      exact ⟨rfl, pOpt, q, fired, r, hv, hs, ha, he,
        fun M hok hreg => RcReplay.front_refines_lir hf hok hreg, href⟩

/-! ## Untrusted Producers (`produceOpt`, `produceOptRc`, `compileOpt`, `compileOptRc`) -/

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay.
Runs the front end, lowers to `Lir`, runs validated `Lir.Opt.runLocal`,
allocates registers under `cfg.env` (using 14 GPRs when `cfg.env.allowRbp`),
computes frame layouts and block order, and returns the `OptReplayCert`. -/
def produceOpt (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err OptReplayCert := do
  let cfg := cfg.forInput inp
  let ⟨table, _, _, ann, src, checked, _⟩ ← Recheck.produceSource cfg inp
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let trace ← Recheck.produceAnf (Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets) lam
  let (anf, _) ← Recheck.produceClosures src trace
  let fir ← (Fir.lower anf).mapError Err.ofFir
  let C := Cfg.lower (Own.immortal fir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let optLir := Lir.Opt.runLocal lowered.program
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan lowered.program optLir) else none
  let _ ← checkOptCert lowered.program optLir optPlan
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert,
      alloc := r.outs, frames := layouts, order }
  let ⟨_, base, _⟩ ← Recheck.Cert.readBack built
  pure { base, optLir, optPlan }

/-- Produce and replay a zero-RC certified `--opt` artifact. -/
def compileOpt (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err (OptReplayCert × OptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOpt cfg inp withPlan
  let art ← runOpt cfg inp.program cert
  pure (cert, art)

private def finishPlainRcOptWith (cfg : Config) (front : RcReplay.ProducedFir)
    (own : Own.Plain.Program) (encoded? : Option Lean.Json) (withPlan : Bool) :
    Except Err RcOptReplayCert := do
  let ownJson := encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows)
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := Cfg.Rc.Raw.withLayout front.fir candidate₀
  unless Cfg.Rc.checkScopedProgram front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let lowered ← (Cfg.Rc.Public.lower { names := cfg.names } front.fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  let optLir := Lir.Opt.runLocal lowered.runtime.program
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan lowered.runtime.program optLir) else none
  let _ ← checkOptCert lowered.runtime.program optLir optPlan
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv : Xv.Xl.Env := { layout.env cfg.env with allowRbp := cfg.env.allowRbp }
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order }
  let ⟨_, rc, _⟩ ← RcReplay.Cert.readBack { base, own := ownJson }
  pure { rc, optLir, optPlan }

/-- Untrusted producer for plain-RC certified `--opt` replay. -/
def produceOptRc (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err RcOptReplayCert := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapFull front.fir
  let fbipOwn : Own.Plain.Program :=
    { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
  let fbipAttempt : Except Err RcOptReplayCert := do
    (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork fbipOwn.bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let ownJson := Own.Plain.Certificate.encodeFull front.fir fbipOwn.bodies fbipOwn.borrows fbipOwn.uniqs
    unless RcReplay.ownJsonFitsLimits ownJson do
      throw { stage := .cert, code := "cert.parse",
              message := "FBIP ownership exceeds certificate text/depth limits" }
    finishPlainRcOptWith cfg front fbipOwn (some ownJson) withPlan
  match fbipAttempt with
  | .ok cert => pure cert
  | .error _ =>
    let (borrowBodies, borrows) := Own.Plain.Live.liveMapWith front.fir
    let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
    let borrowAttempt : Except Err RcOptReplayCert := do
      (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork borrowOwn.bodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      let ownJson := Own.Plain.Certificate.encodeWith borrowOwn.bodies borrowOwn.borrows
      unless RcReplay.ownJsonFitsLimits ownJson do
        throw { stage := .cert, code := "cert.parse",
                message := "borrowed liveness ownership exceeds certificate text/depth limits" }
      finishPlainRcOptWith cfg front borrowOwn (some ownJson) withPlan
    match borrowAttempt with
    | .ok cert => pure cert
    | .error _ =>
      let liveOwn : Own.Plain.Program :=
        { source := enriched, bodies := Own.Plain.Live.liveMap front.fir }
      let liveAttempt : Except Err RcOptReplayCert := do
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork liveOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encode liveOwn.bodies
        unless RcReplay.ownJsonFitsLimits ownJson do
          throw { stage := .cert, code := "cert.parse",
                  message := "liveness ownership exceeds certificate text/depth limits" }
        finishPlainRcOptWith cfg front liveOwn (some ownJson) withPlan
      match liveAttempt with
      | .ok cert => pure cert
      | .error _ =>
        let canonicalOwn : Own.Plain.Program :=
          { source := enriched
            bodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body }
        finishPlainRcOptWith cfg front canonicalOwn none withPlan

/-- Produce and replay a plain-RC certified `--opt` artifact. -/
def compileOptRc (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err (RcOptReplayCert × RcOptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOptRc cfg inp withPlan
  let art ← runOptRc cfg inp.program cert
  pure (cert, art)

end IxCC.Recheck.OptReplay
