import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.Proof.Object
import IxCC.Recheck.Proof.Soundness
import IxCC.Recheck.Rc.Proof.ObjectSound
import IxCC.Recheck.Rc.Proof.FrontParts
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Lir.Proof.Opt.Backend
import IxCC.Lir.Proof.Gc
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
- **`runOpt`** / **`runOptRc`** replay the front half, apply the formally verified
  `Lir.Opt.run` pipeline (local SSA opt + all 6 structural passes:
  `inlineTailLoop`, `inlineHelpersLoop`, `versionOddLoop`, `ifConvLoop`,
  `inlineSelfLoop`, `unrollLoop`), verify `optLir` against that optimized program
  (checking both semantic equivalence via `Lir.Opt.validateCert` or
  `Lir.Opt.checkProgramWithPlan` and well-formedness via `Lir.Program.check`),
  select Xv, validate and apply the post-opt register allocation certificate
  (supporting both 13-GPR default and 14-GPR `rbp`-reclaimed environments via
  `cfg.env.allowRbp`), and emit the checked ELF64 object.
- **`produceOpt`** / **`produceOptRc`** (untrusted producers) synthesize checked
  certificates using `Lir.Opt.run`, `Xv.Alloc.runProducer`,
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

/-! ## Lir SSA optimization certificate validation lemmas -/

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
      exact ⟨q.funcs[g], Array.getElem?_eq_getElem hltq, hg.1.1.1.1.2, hg.1.1.1.1.1.1, hg.1.1.1.1.1.2⟩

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
    {isa : Option Xv.Select.IsaTarget} (hs : Xv.Select.selectFor isa q = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : xl.funcs[g]? = some f)
    (hconv : f.conv = .sysvExport sym)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
    (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags)
    (inv : EntryInv { xl with main := g } bcfg.reps core₀ retAddr args mem ctx)
    (hout : art.encoded.text.size ≤ (retAddr - base).toNat) :
    Sim (Lifted Backend.StackFinal) (fun k => (art.stacked.program.blocks.size + 1) * (2 * k + 1))
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (call art.object sym base core₀ flags) := by
  have h1 := checkOptCert_sim_at ho g args mem ctx
  have h2 := Backend.call_sim_exportFor hs hv he hapart hf hconv args mem ctx core₀ base retAddr flags inv hout
  exact (h1.comp (call_mono art.object sym base core₀ flags) h2).mono fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr

private theorem program_main_lt_of_wellFormed {p : Lir.Program}
    (h : p.wellFormed = true) : p.main < p.funcs.size := by
  unfold Lir.Program.wellFormed Lir.Program.check at h
  by_cases hm : p.main < p.funcs.size
  · exact hm
  · simp [hm, Except.toBool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Clocked simulation of `Lir.Opt.run` followed by `checkOptCert` at any valid
entry function `g` (`cx_init` or any exported root), with exact value/memory
equality and clock map `Lir.Opt.runClock`. -/
theorem checkOptCert_run_sim_at {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptCert (Lir.Opt.run p) optLir optPlan = .ok q)
    {g : Lir.FunId} (hg : g < p.funcs.size)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) :
    Sim Eq Lir.Opt.runClock
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (fun k => Lir.eval { q with main := g } k args mem ctx) := by
  obtain ⟨_, hwf, plan, hplan⟩ := checkOptCert_spec h
  have hqm : q.main < q.funcs.size := program_main_lt_of_wellFormed hwf
  have hsi := Lir.Opt.run_sameIface p
  unfold Lir.Opt.checkProgramWithPlan at hplan
  simp only [Bool.and_eq_true, beq_iff_eq] at hplan
  have hm : p.main < p.funcs.size := by
    rw [← hsi.1, ← hsi.2.1, ← hplan.1.1.1, ← hplan.1.1.2]
    exact hqm
  have h1 := Lir.Opt.run_sim_at hm hg args mem ctx
  have h2 := checkOptCert_sim_at h g args mem ctx
  exact (h1.comp (Lir.eval_mono { q with main := g } args mem ctx) h2).mono
    fun _ _ ⟨_, heq1, heq2⟩ => heq1.trans heq2

/-- `Lir.Opt.run` followed by `checkOptCert` preserves every function's calling
convention, parameters, and result count. -/
theorem checkOptCert_run_func {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptCert (Lir.Opt.run p) optLir optPlan = .ok q) {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results := by
  obtain ⟨M, hM, hc1, hp1, hr1⟩ := Lir.Opt.run_func_iface p hF
  obtain ⟨G, hG, hc2, hp2, hr2⟩ := checkOptCert_func h hM
  exact ⟨G, hG, hc2.trans hc1, hp2.trans hp1, hr2.trans hr1⟩

/-- Composing `Lir.Opt.run` + `checkOptCert` with selection, allocation validation,
and `Backend.emit` simulates the *unoptimized* Lir program at any export `g`. -/
theorem call_sim_export_opt_run {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    {xv : Xv.VProgram} {outs : List Xv.Alloc.Output} {xl : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {g : Lir.FunId} {f : Xv.Func Xv.Loc}
    {sym : String}
    (ho : checkOptCert (Lir.Opt.run p) optLir optPlan = .ok q)
    (hg : g < p.funcs.size)
    {isa : Option Xv.Select.IsaTarget} (hs : Xv.Select.selectFor isa q = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : xl.funcs[g]? = some f)
    (hconv : f.conv = .sysvExport sym)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
    (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags)
    (inv : EntryInv { xl with main := g } bcfg.reps core₀ retAddr args mem ctx)
    (hout : art.encoded.text.size ≤ (retAddr - base).toNat) :
    Sim (Lifted Backend.StackFinal)
      (fun k => Lir.Opt.runClock ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (call art.object sym base core₀ flags) := by
  have h1 := checkOptCert_run_sim_at ho hg args mem ctx
  have h2 := Backend.call_sim_exportFor hs hv he hapart hf hconv args mem ctx core₀ base retAddr flags inv hout
  exact (h1.comp (call_mono art.object sym base core₀ flags) h2).mono fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr

/-- Composing `Lir.Opt.run` + `checkOptCert` + `Lir.Gc.compactExports` with selection,
allocation validation, and `Backend.emit` simulates the *unoptimized* Lir program at
any `.sysvExport` function `g` remapped to `g'`. -/
theorem call_sim_export_opt_run_gc {p optLir q : Lir.Program} {optPlan : Option Lir.Opt.ProgPlan}
    {xv : Xv.VProgram} {outs : List Xv.Alloc.Output} {xl : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {g g' : Lir.FunId} {G : Lir.Func}
    {f : Xv.Func Xv.Loc} {sym : String}
    (ho : checkOptCert (Lir.Opt.run p) optLir optPlan = .ok q)
    (hg : g < p.funcs.size)
    (hG : q.funcs[g]? = some G)
    (hGconv : G.conv = .sysvExport sym)
    (hmap : (Lir.Gc.compactExports q).2[g]? = some (some g'))
    {isa : Option Xv.Select.IsaTarget} (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports q).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : xl.funcs[g']? = some f)
    (hconv : f.conv = .sysvExport sym)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
    (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags)
    (inv : EntryInv { xl with main := g' } bcfg.reps core₀ retAddr args mem ctx)
    (hout : art.encoded.text.size ≤ (retAddr - base).toNat) :
    Sim (Lifted Backend.StackFinal)
      (fun k => Lir.Opt.runClock ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (call art.object sym base core₀ flags) := by
  have h1 := checkOptCert_run_sim_at ho hg args mem ctx
  have hgc := Lir.Gc.compactExports_sim_sysvExport hG hGconv hmap args mem ctx
  have h12 := (h1.comp (Lir.eval_mono { (Lir.Gc.compactExports q).1 with main := g' } args mem ctx) hgc).mono
    fun _ _ ⟨_, heq1, heq2⟩ => heq1.trans heq2
  have h2 := Backend.call_sim_exportFor hs hv he hapart hf hconv args mem ctx core₀ base retAddr flags inv hout
  exact (h12.comp (call_mono art.object sym base core₀ flags) h2).mono fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr

/-! ## Zero-RC / Immortal Certified `--opt` Replay Proofs -/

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

theorem runOpt_parts {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) :
    Recheck.runLir cfg P cert.base = .ok a.front ∧
    checkOptCert (Lir.Opt.run a.front.lowered.program) cert.optLir cert.optPlan = .ok a.optLir ∧
    Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv ∧
    Xv.Validate.run (optCompactBackendConfig cfg a.front cert.base (Lir.Gc.compactExports a.optLir).2).env
      a.xv cert.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (optCompactBackendConfig cfg a.front cert.base (Lir.Gc.compactExports a.optLir).2) = .ok a.backend ∧
    Backend.SymbolsApart a.backend := by
  unfold runOpt at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : Recheck.runLir cfg P cert.base with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert (Lir.Opt.run f.lowered.program) cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports optLir).1 with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program
            (optCompactBackendConfig cfg f cert.base (Lir.Gc.compactExports optLir).2).env
            xv cert.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (optCompactBackendConfig cfg f cert.base (Lir.Gc.compactExports optLir).2) with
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
                    exact Backend.emit_of_lay_finish rfl hl hsym' hfin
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
validated Lir optimization, `Lir.Gc.compactExports`, selection, and allocation validation. -/
theorem runOpt_root {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) {r fn : Nat} {sym : String}
    (hr : a.front.lowered.roots[r]? = some (fn, sym)) :
    ∃ fn' G xf,
      a.optLir.funcs[fn]? = some G ∧
      G.conv = .sysvExport sym ∧
      (Lir.Gc.compactExports a.optLir).2[fn]? = some (some fn') ∧
      a.xl.funcs[fn']? = some xf ∧ xf.conv = .sysvExport sym ∧
      xf.params.length = Recheck.cfgParams a.front.cfg fn ∧ fn ≠ a.front.lowered.init := by
  obtain ⟨hf, ho, hs, hv, -, -⟩ := runOpt_parts h
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := Recheck.runLir_spec hf
  have hshape := Rt.lower_shape hlow
  have hex : fn ∈ a.front.cfg.exports := by
    rw [← hshape.2]
    exact List.mem_map.2 ⟨_, List.mem_of_getElem? hr, rfl⟩
  have hlt := Recheck.runLir_exports_lt hf fn hex
  obtain ⟨fd, F, hfd, hF, hconv, hpar⟩ := Rt.Proof.lower_root_func hlow hr hlt
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_run_func ho hF
  have hGconv' : G.conv = .sysvExport sym := hGconv.trans hconv
  obtain ⟨fn', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv'
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hs hv hG'
  refine ⟨fn', G, xf, hG, hGconv', hmap, hxf, hxc.trans hG'conv, ?_, ?_⟩
  · rw [hxp, hG'par, hGpar, hpar]
    show fd.params.length = ((a.front.cfg.fun? fn).map (·.params.length)).getD 0
    rw [hfd]; rfl
  · rw [hshape.1]; exact Nat.ne_of_lt hlt

/-- `cx_init` remains the 2-argument SysV export `cx_init` after validated Lir
optimization, `Lir.Gc.compactExports`, selection, and allocation validation. -/
theorem runOpt_init {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) :
    ∃ init' G xf,
      a.optLir.funcs[a.front.lowered.init]? = some G ∧
      G.conv = .sysvExport Rt.Procs.initSymbol ∧
      (Lir.Gc.compactExports a.optLir).2[a.front.lowered.init]? = some (some init') ∧
      a.xl.funcs[init']? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 := by
  obtain ⟨hf, ho, hs, hv, -, -⟩ := runOpt_parts h
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := Recheck.runLir_spec hf
  have hinit := Rt.lower_cxInit hlow
  rw [← (Rt.lower_shape hlow).1] at hinit
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_run_func ho hinit
  obtain ⟨init', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hs hv hG'
  exact ⟨init', G, xf, hG, hGconv, hmap, hxf, hxc.trans hG'conv, by rw [hxp, hG'par, hGpar]; rfl⟩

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
    Sim Eq (fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)))
      (fun k => (a.front.loaded (Recheck.model D)).call (optEntryOf a r fn) ns k)
      (fun k => (a.linkedAt D s).call (optRootOf a r fn sym) ns k) := by
  obtain ⟨hf, ho, hs, hv, he, hapart⟩ := runOpt_parts h
  obtain ⟨-, -, -, -, -, -, hsw, hlow⟩ := Recheck.runLir_spec hf
  have hshape := Rt.lower_shape hlow
  have hinitLt : a.front.lowered.init < a.front.lowered.program.funcs.size := by
    have hinitF := Rt.lower_cxInit hlow
    rw [← hshape.1] at hinitF
    exact (Array.getElem?_eq_some_iff.1 hinitF).1
  have hfnLt : fn < a.front.lowered.program.funcs.size := by
    have hexMem : fn ∈ a.front.cfg.exports := by
      rw [← hshape.2]
      exact List.mem_map.2 ⟨_, List.mem_of_getElem? hr, rfl⟩
    obtain ⟨_, _, _, hF, _, _⟩ := Rt.Proof.lower_root_func hlow hr (Recheck.runLir_exports_lt hf fn hexMem)
    exact (Array.getElem?_eq_some_iff.1 hF).1
  obtain ⟨left, mem', hinit, hpost, -⟩ :=
    Rt.init_correct_checked_lir hlow hsw (budget := D.budget) (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  obtain ⟨init', Gi, xi, hGi, hGiconv, hmapInit, hxi, hxic, hxip⟩ := runOpt_init h
  obtain ⟨fn', Gf, xf, hGf, hGfconv, hmapFn, hxf, hxfc, hxfp, hfn⟩ := runOpt_root h hr
  have hlen5 : ns.length ≤ 5 := by
    rw [hns]
    have hex : a.front.cfg.exports[r]? = some fn := by
      rw [← hshape.2, List.getElem?_map]
      show Option.map _ a.front.lowered.roots[r]? = _
      rw [hr]; rfl
    exact Recheck.runLir_params hf hex
  let gcMap := (Lir.Gc.compactExports a.optLir).2
  let bcfg := optCompactBackendConfig cfg a.front cert.base gcMap
  have hv' : Xv.Validate.run bcfg.env a.xv cert.base.alloc = .ok a.xl := hv
  have hinitEq : a.front.lowered.init = a.front.cfg.size := hshape.1
  have hinitReps : bcfg.reps init' = some [.word, .word] := by
    change Lir.Gc.remapReps (Lir.Gc.compactExports a.optLir).2 a.front.lowered.reps init' = _
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmapInit]
    simp [Rt.Lowered.reps]
  have hfnReps : bcfg.reps fn' = none := by
    change Lir.Gc.remapReps (Lir.Gc.compactExports a.optLir).2 a.front.lowered.reps fn' = _
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmapFn]
    simp [Rt.Lowered.reps, hfn]
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := init' } bcfg.reps core₀ D.ret [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { a.xl with main := init' } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := init' } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := call_sim_export_opt_run_gc ho hinitLt hGi hGiconv hmapInit hs hv' he hapart hxi hxic
    [D.size, D.budget] D.lirMem D.ctx core₀ D.base D.ret D.flags hinv₀ hD.retOut
  have hinit' : ∀ k, Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget] D.lirMem D.ctx =
      .ok ([left], mem') := by rw [hinitEq]; exact hinit
  have hreps : mainReps { a.xl with main := fn' } bcfg.reps = List.replicate ns.length .nat := by
    simp only [mainReps, hxf, Xv.Stacking.exportReps, hfnReps, Option.getD_none]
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
    have hinv : EntryInv { a.xl with main := fn' } bcfg.reps ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
        (D.withSite s).ret ws mem' D.ctx :=
      { toEntryBase := hbase wv m hl
        args := by rw [hreps, X86.Driver.wrapperArgs_nat hlen5, hwsEq]
        fit := by rw [hreps]; exact (X86.Driver.argsFit_nat hlen5 (fun n hn => by have := hlt n hn; omega) _).2 hlt }
    have hsim₁ := (call_sim_export_opt_run_gc ho hfnLt hGf hGfconv hmapFn hs hv' he hapart hxf hxfc ws mem' D.ctx _ (D.withSite s).base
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
        have hbig' : ¬Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := fn' } bcfg.reps)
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
  refine Sem.Refines.of_sim (R := Eq) (fun _ _ h => h) fun ⟨r, ns⟩ => ⟨fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)), ?_⟩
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
          exact Sim.laterConst rfl fun k hk => by
            have hge := Lir.Opt.runClock_ge ((a.blocks + 1) * (2 * k + 1))
            have hpos : 0 < (a.blocks + 1) * (2 * k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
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

/-! ## Direct `Backend.compileWithOptCert` Composition -/

/-- Direct composition of `Recheck.front_refines` with
`Backend.compileWithOptCert_refines_main` for `runOptWithBackend`. -/
theorem runOptWithBackend_refines_main {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {f : Recheck.Front} {art : Backend.Artifact}
    (h : runOptWithBackend cfg P cert = .ok (f, art)) :
    Recheck.runLir cfg P cert.base = .ok f ∧
    ∃ pOpt q fired r,
      Lir.Opt.validateCert (Lir.Opt.run f.lowered.program) cert.optLir = .ok pOpt ∧
      Xv.Select.run pOpt = .ok (q, fired) ∧
      Xv.Alloc.run (Recheck.replayEnv cfg cert.base) q = .ok r ∧
      Backend.emit r.program { optBackendConfig cfg f cert.base with layouts := none, order := none } = .ok art ∧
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
    cases hc : Backend.compileWithOptCert cert.optLir (Lir.Opt.run f'.lowered.program)
        { optBackendConfig cfg f' cert.base with layouts := none, order := none } with
    | error e => simp [hc] at h
    | ok art' =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨pOpt, q, fired, r, hv, hs, ha, he, hsim⟩ := Backend.compileWithOptCert_sim_main hc
      refine ⟨rfl, pOpt, q, fired, r, hv, hs, ha, he,
        fun M hok hreg => Recheck.front_refines hf hok hreg,
        fun args mem ctx core₀ base retAddr flags inv hout => ?_⟩
      have hcomp := ((Lir.Opt.run_sim f'.lowered.program args mem ctx).comp
        (X86.ObjectEval.exec_mono art'.object art'.exportName base core₀ flags)
        (hsim args mem ctx core₀ base retAddr flags inv hout)).mono
        fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr
      exact hcomp.refines
        (Lir.eval_mono f'.lowered.program args mem ctx)
        (X86.ObjectEval.exec_mono art'.object art'.exportName base core₀ flags)

/-! ## Plain-RC Certified `--opt` Replay Proofs -/

def RcOptArtifact.linkedRoots (a : RcOptArtifact) : List X86.Linked.Root :=
  a.front.lowered.roots.zipIdx.map fun (p, r) =>
    { symbol := p.2, params := Recheck.cfgParams a.front.cfg.base p.1, ty := a.front.tys r }

def RcOptArtifact.linked (a : RcOptArtifact) (D : Driver) : X86.Linked :=
  { object := a.object, init := Rt.Procs.initSymbol, roots := a.linkedRoots, driver := D }

def RcOptArtifact.linkedAt (a : RcOptArtifact) (D : Driver) (s : Driver.Site) : X86.LinkedAt :=
  ⟨a.linked D, s⟩

theorem runOptRc_parts {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert} {a : RcOptArtifact}
    (h : runOptRc cfg P cert = .ok a) :
    RcReplay.runFrontUnified cfg P cert.rc = .ok a.front ∧
    checkOptCert (Lir.Opt.run a.front.lowered.program) cert.optLir cert.optPlan = .ok a.optLir ∧
    Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv ∧
    Xv.Validate.run (rcOptCompactBackendConfig cfg a.front cert.rc.base (Lir.Gc.compactExports a.optLir).2).env
      a.xv cert.rc.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (rcOptCompactBackendConfig cfg a.front cert.rc.base (Lir.Gc.compactExports a.optLir).2) = .ok a.backend ∧
    Backend.SymbolsApart a.backend := by
  unfold runOptRc at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : RcReplay.runFrontUnified cfg P cert.rc with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert (Lir.Opt.run f.lowered.program) cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports optLir).1 with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program
            (rcOptCompactBackendConfig cfg f cert.rc.base (Lir.Gc.compactExports optLir).2).env
            xv cert.rc.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.rc.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (rcOptCompactBackendConfig cfg f cert.rc.base (Lir.Gc.compactExports optLir).2) with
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
                    exact Backend.emit_of_lay_finish rfl hl hsym' hfin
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
    ∃ fn' G xf,
      a.optLir.funcs[fn]? = some G ∧
      G.conv = .sysvExport symbol ∧
      (Lir.Gc.compactExports a.optLir).2[fn]? = some (some fn') ∧
      a.xl.funcs[fn']? = some xf ∧ xf.conv = .sysvExport symbol ∧
      xf.params.length = Recheck.cfgParams a.front.cfg.base fn ∧
      fn ≠ a.front.lowered.init ∧ fn ≠ a.front.drop ∧
      (rcOptCompactBackendConfig cfg a.front cert.rc.base (Lir.Gc.compactExports a.optLir).2).reps fn' = none := by
  obtain ⟨front, ho, hs, hv, -, -⟩ := runOptRc_parts h
  have hlow := (RcReplay.runFrontUnified_spec front).2.2.2.2.2.2.2.2
  have member : fn ∈ a.front.cfg.base.exports := by
    rw [← RcReplay.unified_public_roots hlow]
    exact List.mem_map.mpr ⟨(fn, symbol), List.mem_of_getElem? root, rfl⟩
  obtain ⟨fd, function, fdLookup, functionLookup, convention, params, notInit, notDrop⟩ :=
    RcReplay.unified_public_root hlow root (RcReplay.runFrontUnified_exports_lt front fn member)
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_run_func ho functionLookup
  have hGconv' : G.conv = .sysvExport symbol := hGconv.trans convention
  obtain ⟨fn', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv'
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ := Backend.xl_funcFor hs hv hG'
  refine ⟨fn', G, xf, hG, hGconv', hmap, xfLookup, xfConv.trans hG'conv, ?_, notInit, notDrop, ?_⟩
  · rw [xfParams, hG'par, hGpar, params]
    simp [Recheck.cfgParams, fdLookup]
  · change Lir.Gc.remapReps (Lir.Gc.compactExports a.optLir).2
      (rcOptBackendConfig cfg a.front cert.rc.base).reps fn' = none
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmap]
    simp [rcOptBackendConfig, RcReplay.Front.reps, Cfg.Rc.Public.Lowered.reps,
      Rt.Lowered.reps, notDrop, notInit]

theorem runOptRc_init {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert} {a : RcOptArtifact}
    (h : runOptRc cfg P cert = .ok a) :
    ∃ init' G xf,
      a.optLir.funcs[a.front.lowered.init]? = some G ∧
      G.conv = .sysvExport Rt.Procs.initSymbol ∧
      (Lir.Gc.compactExports a.optLir).2[a.front.lowered.init]? = some (some init') ∧
      a.xl.funcs[init']? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 ∧
      (rcOptCompactBackendConfig cfg a.front cert.rc.base (Lir.Gc.compactExports a.optLir).2).reps init' = some [.word, .word] := by
  obtain ⟨front, ho, hs, hv, -, -⟩ := runOptRc_parts h
  have hlow := (RcReplay.runFrontUnified_spec front).2.2.2.2.2.2.2.2
  obtain ⟨function, lookup, convention, params, notDrop⟩ := RcReplay.unified_public_init hlow
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptCert_run_func ho lookup
  have hGconv' : G.conv = .sysvExport Rt.Procs.initSymbol := hGconv.trans convention
  obtain ⟨init', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv'
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ := Backend.xl_funcFor hs hv hG'
  refine ⟨init', G, xf, hG, hGconv', hmap, xfLookup, xfConv.trans hG'conv, by rw [xfParams, hG'par, hGpar, params], ?_⟩
  change Lir.Gc.remapReps (Lir.Gc.compactExports a.optLir).2
    (rcOptBackendConfig cfg a.front cert.rc.base).reps init' = some [.word, .word]
  dsimp only [Lir.Gc.compactExports]
  rw [Lir.Gc.remapReps_at hmap]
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
    Sim Eq (fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)))
      (fun k => (a.front.loaded (Recheck.model D)).call (rcOptEntryOf a r fn) ns k)
      (fun k => (a.linkedAt D s).call (rcOptRootOf a r fn sym) ns k) := by
  obtain ⟨hf, ho, hs, hv, he, hapart⟩ := runOptRc_parts h
  have hlow := (RcReplay.runFrontUnified_spec hf).2.2.2.2.2.2.2.2
  have hshape := RcReplay.unified_public_roots hlow
  have hinitLt : a.front.lowered.init < a.front.lowered.program.funcs.size := by
    obtain ⟨_, hinitF, _, _, _⟩ := RcReplay.unified_public_init hlow
    exact (Array.getElem?_eq_some_iff.1 hinitF).1
  have hfnLt : fn < a.front.lowered.program.funcs.size := by
    have hmem : fn ∈ a.front.cfg.base.exports := by
      rw [← hshape]
      exact List.mem_map.mpr ⟨(fn, sym), List.mem_of_getElem? hr, rfl⟩
    obtain ⟨_, _, _, hF, _, _, _, _⟩ :=
      RcReplay.unified_public_root hlow hr (RcReplay.runFrontUnified_exports_lt hf fn hmem)
    exact (Array.getElem?_eq_some_iff.1 hF).1
  obtain ⟨left, mem', hinit, hpost⟩ :=
    RcReplay.unified_init_heap hlow (budget := D.budget)
      (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  obtain ⟨init', Gi, xi, hGi, hGiconv, hmapInit, hxi, hxic, hxip, initReps⟩ := runOptRc_init h
  obtain ⟨fn', Gf, xf, hGf, hGfconv, hmapFn, hxf, hxfc, hxfp, hfn, notDrop, rootReps⟩ := runOptRc_root h hr
  have hlen5 : ns.length ≤ 5 := by
    rw [hns]
    have hex : a.front.cfg.base.exports[r]? = some fn := by
      rw [← hshape, List.getElem?_map]
      show Option.map _ a.front.lowered.roots[r]? = _
      rw [hr]; rfl
    exact RcReplay.runFrontUnified_params hf hex
  let gcMap := (Lir.Gc.compactExports a.optLir).2
  let bcfg := rcOptCompactBackendConfig cfg a.front cert.rc.base gcMap
  have hv' : Xv.Validate.run bcfg.env a.xv cert.rc.base.alloc = .ok a.xl := hv
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := init' } bcfg.reps core₀ D.ret [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { a.xl with main := init' } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, show bcfg.reps init' = some [.word, .word] from initReps, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := init' } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, show bcfg.reps init' = some [.word, .word] from initReps, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := call_sim_export_opt_run_gc ho hinitLt hGi hGiconv hmapInit hs hv' he hapart hxi hxic
    [D.size, D.budget] D.lirMem D.ctx core₀ D.base D.ret D.flags hinv₀ hD.retOut
  have hinit' : ∀ k, Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget] D.lirMem D.ctx =
      .ok ([left], mem') := hinit
  have hreps : mainReps { a.xl with main := fn' } bcfg.reps = List.replicate ns.length .nat := by
    show mainReps { a.xl with main := fn' } bcfg.reps = _
    simp only [mainReps, hxf, Xv.Stacking.exportReps,
      show bcfg.reps fn' = none from rootReps, Option.getD_none]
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
    have hinv : EntryInv { a.xl with main := fn' } bcfg.reps ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
        (D.withSite s).ret ws mem' D.ctx :=
      { toEntryBase := hbase wv m hl
        args := by rw [hreps, X86.Driver.wrapperArgs_nat hlen5, hwsEq]
        fit := by rw [hreps]; exact (X86.Driver.argsFit_nat hlen5 (fun n hn => by have := hlt n hn; omega) _).2 hlt }
    have hsim₁ := (call_sim_export_opt_run_gc ho hfnLt hGf hGfconv hmapFn hs hv' he hapart hxf hxfc ws mem' D.ctx _ (D.withSite s).base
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
        have hbig' : ¬Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := fn' } bcfg.reps)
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
  refine Sem.Refines.of_sim (R := Eq) (fun _ _ h => h) fun ⟨r, ns⟩ => ⟨fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)), ?_⟩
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
          exact Sim.laterConst rfl fun k hk => by
            have hge := Lir.Opt.runClock_ge ((a.blocks + 1) * (2 * k + 1))
            have hpos : 0 < (a.blocks + 1) * (2 * k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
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
  (RcReplay.front_refines_lir_unified (runOptRc_parts h).1 (model := Recheck.model D)
    (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)).trans_refines
    (runOptRc_back_refines h hD)

/-- `runOpt_rc_refines` for any source program `s` that the front's erased program refines,
viewed through the front's view. -/
theorem runOpt_rc_refines_of {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRc cfg P cert = .ok a) (D : Driver)
    (hD : D.Ok a.backend.encoded.text.size)
    {S : Type} [Sem.Lang (Nat × List Nat) S] (s : S) (hS : Sem.Refines s a.front.lam) :
    Sem.RefinesOn (a.front.Covered cert.rc) (⟨s, a.front.view⟩ : Sem.Viewed S) (a.linked D) :=
  (RcReplay.front_refines_lir_unified_of (runOptRc_parts h).1 (model := Recheck.model D)
    (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD) s hS).trans_refines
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
  (RcReplay.front_refines_lir_unified (runOptRc_parts h).1 (model := Recheck.model D)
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

/-- Direct composition of `RcReplay.front_refines_lir_unified` with
`Backend.compileWithOptCert_refines_main` for `runOptRcWithBackend`. -/
theorem runOptRcWithBackend_refines_main {cfg : Config} {P : Src.Program}
    {cert : RcOptReplayCert} {f : RcReplay.Front} {art : Backend.Artifact}
    (h : runOptRcWithBackend cfg P cert = .ok (f, art)) :
    RcReplay.runFrontUnified cfg P cert.rc = .ok f ∧
    ∃ pOpt q fired r,
      Lir.Opt.validateCert (Lir.Opt.run f.lowered.program) cert.optLir = .ok pOpt ∧
      Xv.Select.run pOpt = .ok (q, fired) ∧
      Xv.Alloc.run (rcOptEnv cfg f cert.rc.base) q = .ok r ∧
      Backend.emit r.program { rcOptBackendConfig cfg f cert.rc.base with layouts := none, order := none } = .ok art ∧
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
  cases hf : RcReplay.runFrontUnified cfg P cert.rc with
  | error e => simp [hf] at h
  | ok f' =>
    simp only [hf] at h
    cases hc : Backend.compileWithOptCert cert.optLir (Lir.Opt.run f'.lowered.program)
        { rcOptBackendConfig cfg f' cert.rc.base with layouts := none, order := none } with
    | error e => simp [hc] at h
    | ok art' =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨pOpt, q, fired, r, hv, hs, ha, he, hsim⟩ := Backend.compileWithOptCert_sim_main hc
      refine ⟨rfl, pOpt, q, fired, r, hv, hs, ha, he,
        fun M hok hreg => RcReplay.front_refines_lir_unified hf hok hreg,
        fun args mem ctx core₀ base retAddr flags inv hout => ?_⟩
      have hcomp := ((Lir.Opt.run_sim f'.lowered.program args mem ctx).comp
        (X86.ObjectEval.exec_mono art'.object art'.exportName base core₀ flags)
        (hsim args mem ctx core₀ base retAddr flags inv hout)).mono
        fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr
      exact hcomp.refines
        (Lir.eval_mono f'.lowered.program args mem ctx)
        (X86.ObjectEval.exec_mono art'.object art'.exportName base core₀ flags)

/-! ## Helper lemmas for `runOptWithContracts`, `roots`, and `Covered` -/

theorem runOptWithContracts_parts {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOptWithContracts cfg P cert = .ok a) :
    runOpt cfg P cert = .ok a ∧
    Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal a.front.fir = .ok () ∧
    a.toRecheckArtifact.checkContractOwn = true := by
  unfold runOptWithContracts at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hr : runOpt cfg P cert with
  | error e => simp [hr] at h
  | ok a' =>
    simp only [hr] at h
    cases hp : Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal a'.front.fir with
    | error e => simp [hp] at h
    | ok u =>
      simp only [hp] at h
      split at h
      · rename_i hc
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, hp, hc⟩
      · cases h

theorem runOpt_roots {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOpt cfg P cert = .ok a) :
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.exports.zip a.front.lowered.roots))) := by
  unfold runOpt at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : Recheck.runLir cfg P cert.base with
  | error _ => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert (Lir.Opt.run f.lowered.program) cert.optLir cert.optPlan with
    | error _ => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports optLir).1 with
      | error _ => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program
            (optCompactBackendConfig cfg f cert.base (Lir.Gc.compactExports optLir).2).env
            xv cert.base.alloc with
        | error _ => simp [hv] at h
        | ok _ =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.base.alloc with
          | error _ => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (optCompactBackendConfig cfg f cert.base (Lir.Gc.compactExports optLir).2) with
            | error _ => simp [hl] at h
            | ok r =>
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols r.1.exports with
              | error _ => simp [hsym] at h
              | ok _ =>
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main r.1 r.2.1 r.2.2 (optProvenance cfg f) with
                | error _ => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  rfl

theorem runOptRc_roots {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert} {a : RcOptArtifact}
    (h : runOptRc cfg P cert = .ok a) :
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg.base a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.base.exports.zip a.front.lowered.roots))) := by
  unfold runOptRc at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : RcReplay.runFrontUnified cfg P cert.rc with
  | error _ => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert (Lir.Opt.run f.lowered.program) cert.optLir cert.optPlan with
    | error _ => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports optLir).1 with
      | error _ => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program
            (rcOptCompactBackendConfig cfg f cert.rc.base (Lir.Gc.compactExports optLir).2).env
            xv cert.rc.base.alloc with
        | error _ => simp [hv] at h
        | ok _ =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.rc.base.alloc with
          | error _ => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (rcOptCompactBackendConfig cfg f cert.rc.base (Lir.Gc.compactExports optLir).2) with
            | error _ => simp [hl] at h
            | ok r =>
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols r.1.exports with
              | error _ => simp [hsym] at h
              | ok _ =>
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main r.1 r.2.1 r.2.2 (rcOptProvenance cfg f) with
                | error _ => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  rfl

end IxCC.Recheck.OptReplay
