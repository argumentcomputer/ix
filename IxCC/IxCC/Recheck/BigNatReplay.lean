import IxCC.Recheck.BigNatReplayCore
import IxCC.Recheck.OptReplay
import IxCC.Recheck.Proof.RunFir
import IxCC.Recheck.Proof.Back
import IxCC.Fir.Proof.ArrayLower
import IxCC.Fir.Proof.Rep
import IxCC.Rt.BigNat.LowerBigProof
import IxCC.Backend.Proof.Exports
import IxCC.Backend.Proof.Driver
import IxCC.Backend.Proof.Funcs

/-!
# `--bignat` Partial-Replay Proofs (`Recheck.BigNatReplay`)

Compositional soundness proofs for Phase 4 arbitrary-precision `Nat` replay
(`IxCC.Recheck.BigNatReplayCore`, `"ixcc/bignat-cert/1"`), strictly within
`[propext, Classical.choice, Quot.sound]`:

1. **Library digest binding**: `bigNatLibDigest lib = cert.bigNatLibDigest` (authentication
   of `lib` against a verifier-supplied digest or library is enforced at the verifier
   boundary via `Exe.Cert.resolveBigNatLib` / `--bignat-lib` / `--expect-bignat-digest`).
2. **Honest partial-replay provenance (`bigNatProvenance_uncertified`)**:
   `Recheck.provenanceCovered (bigNatProvenance cfg a.front cert.optLir.isSome) = false`
   (lowering `bigNatLowering = 4`, pass policy `1` or `optPassPolicy = 2` with
   `uncertifiedPolicyBit` set until end-to-end `Fir/Cfg → Lir` refinement through
   `Rt.BigNat.lowerRepBig` is formally proved).
3. **Driver existence (`run_driver_exists`)**: `∃ D : X86.Driver, D.Ok a.backend.encoded.text.size`.
4. **Source-to-Fir refinement & representation soundness (`front_fir_refines`,
   `front_fir_eq_recheck_runFir`, `front_rep_sound`)**: whenever `cert.rep.hasArrays = false`,
   `Sem.RefinesOn (a.front.Covered cert.base) ⟨a.front.src, a.front.checked⟩ a.front.fir`
   and `Fir.Rep.check a.front.fir cert.rep = true`.
5. **Unconditional zero-`natOverflow` (`checkBigNatLibNoOvf_sound`, `runFront_noNatOverflow`,
   `run_noNatOverflow`)**:
   `Rt.BigNat.LirProgramNoOvf a.front.lowered.program` and
   `∀ g k args mem ctx, Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow`.
6. **Certified LIR-to-ELF64 call simulation (`call_sim_export`, `run_sound`)**:
   `Backend.call_sim_export` composed with optional `OptReplay.checkOptCert_sim_at`
   at every exported symbol `g` (`cx_init` and every root).
-/

set_option autoImplicit false

namespace IxCC.Recheck.BigNatReplay

open IxCC.Sem (Result Obs Lang Sim)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.X86 (Driver)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv)

/-- Every default `bigNatProvenance` sets `uncertifiedPolicyBit` (`provenanceCovered = false`)
to mark that end-to-end `Fir/Cfg → Lir` semantic refinement through `Rt.BigNat.lowerRepBig`
is not yet proved (front+back are replayed and the BigNat library digest is verifier-pinned). -/
theorem bigNatProvenance_uncertified (cfg : Config) (f : BigNatFront) (hasOpt : Bool)
    (hnone : cfg.provenance = none) :
    Recheck.provenanceCovered (bigNatProvenance cfg f hasOpt) = false := by
  simp only [bigNatProvenance, hnone, Option.getD_none, Recheck.uncertifiedProvenance,
    Recheck.provenanceCovered, Recheck.optPassPolicy, Recheck.uncertifiedPolicyBit]
  cases hasOpt <;> decide

/-- Soundness of the executable terminator zero-`natOverflow` checker. -/
theorem checkLirTermNoOvf_sound {t : Lir.Term} (h : checkLirTermNoOvf t = true) :
    Rt.BigNat.LirTermNoOvf t := by
  cases t with
  | fail r =>
    cases r with
    | natOverflow => cases h
    | _ => trivial
  | _ => trivial

/-- Soundness of the executable function zero-`natOverflow` checker (`checkLirFuncNoOvf`). -/
theorem checkLirFuncNoOvf_sound {fn : Lir.Func} (h : checkLirFuncNoOvf fn = true) :
    Rt.BigNat.LirFuncNoOvf fn := by
  intro b hb
  exact checkLirTermNoOvf_sound (List.all_eq_true.mp h b hb)

/-- Soundness of the executable `CompiledBigNatLib` zero-`natOverflow` checker (`checkBigNatLibNoOvf`). -/
theorem checkBigNatLibNoOvf_sound {lib : Rt.BigNat.CompiledBigNatLib}
    (h : checkBigNatLibNoOvf lib = true) :
    ∀ fn ∈ lib.funcs, Rt.BigNat.LirFuncNoOvf fn := by
  intro fn hfn
  exact checkLirFuncNoOvf_sound (List.all_eq_true.mp h fn hfn)

/-- Soundness of the executable program zero-`natOverflow` checker (`checkLirProgramNoOvf`). -/
theorem checkLirProgramNoOvf_sound {p : Lir.Program} (h : checkLirProgramNoOvf p = true) :
    Rt.BigNat.LirProgramNoOvf p := by
  intro fn hfn
  exact checkLirFuncNoOvf_sound (List.all_eq_true.mp h fn hfn)

/-! ## Structural & Zero-`natOverflow` Lemmas -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Program-level `splitCriticalEdges` preserves `LirProgramNoOvf`. -/
theorem program_splitCriticalEdges_noNatOverflow {p : Lir.Program}
    (hp : Rt.BigNat.LirProgramNoOvf p) :
    Rt.BigNat.LirProgramNoOvf p.splitCriticalEdges := by
  intro f hf
  unfold Lir.Program.splitCriticalEdges at hf
  simp only [List.mem_map] at hf
  obtain ⟨f0, hf0, rfl⟩ := hf
  exact Rt.BigNat.splitCriticalEdges_noNatOverflow (hp f0 hf0)

private theorem splitCriticalEdges_conv (F : Lir.Func) : F.splitCriticalEdges.conv = F.conv := by
  unfold Lir.Func.splitCriticalEdges
  dsimp only
  split <;> rfl

private theorem splitCriticalEdges_params (F : Lir.Func) : F.splitCriticalEdges.params = F.params := by
  unfold Lir.Func.splitCriticalEdges
  dsimp only
  split <;> rfl

private theorem splitCriticalEdges_results (F : Lir.Func) : F.splitCriticalEdges.results = F.results := by
  unfold Lir.Func.splitCriticalEdges
  dsimp only
  split <;> rfl

/-- `Lir.Program.splitCriticalEdges` preserves every function's calling convention,
parameters, and result count at its exact `FunId`. -/
theorem splitCriticalEdges_func {p : Lir.Program} {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    p.splitCriticalEdges.funcs[g]? = some F.splitCriticalEdges ∧
    F.splitCriticalEdges.conv = F.conv ∧
    F.splitCriticalEdges.params = F.params ∧
    F.splitCriticalEdges.results = F.results := by
  refine ⟨?_, splitCriticalEdges_conv F, splitCriticalEdges_params F, splitCriticalEdges_results F⟩
  rw [Lir.Program.splitCriticalEdges_eq]
  simp [hF]

private theorem arrayPrimFuncBig_iface {arrBase : Fir.FunId} {f : Fir.FunId} {fd : Cfg.Fun}
    {fc : Fir.Rep.FunCert} {spec : Fir.Rep.ArrayPrimSpec} {conv : Lir.Conv} {F : Lir.Func}
    (h : Rt.BigNat.arrayPrimFuncBig arrBase f fd fc spec conv = .ok F) :
    F.conv = conv ∧ F.params.length = fd.params.length ∧ F.results = 1 := by
  unfold Rt.BigNat.arrayPrimFuncBig at h
  cases hb0 : fd.blocks.head? with
  | none => simp [hb0, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    simp only [hb0] at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    simp only [bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨splitCriticalEdges_conv _, ?_, splitCriticalEdges_results _⟩
      rw [splitCriticalEdges_params, List.length_map]
      simp [Cfg.Fun.params, hb0]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem functionRawRepBig_params_len {T : Rt.Lower.Tables} {procs : Rt.BigNat.BigNatProcs}
    {cert : Fir.Rep.Cert} {f : Fir.FunId} {fd : Cfg.Fun}
    {sc : Rt.LowerRep.StrCtx} {bc : Rt.BigNat.BigNatLitCtx} {rc : Rt.LowerRep.RcCtx}
    {params : List Lir.VReg} {raw : List Lir.Block}
    (h : Rt.BigNat.functionRawRepBig T procs cert f fd sc bc rc = .ok (params, raw)) :
    params.length = fd.params.length := by
  unfold Rt.BigNat.functionRawRepBig at h
  cases hb0 : fd.blocks.head? with
  | none => simp [hb0, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    simp only [hb0] at h
    cases hmis : Rt.Lower.misordered fd with
    | some _ => simp [hmis, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | none =>
      simp only [hmis] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hpar, -⟩ := h
      rw [← hpar]
      simp only [Cfg.Fun.params, hb0]
      split <;> simp

private theorem functionRepBig_iface {T : Rt.Lower.Tables} {procs : Rt.BigNat.BigNatProcs}
    {cert : Fir.Rep.Cert} {f : Fir.FunId} {fd : Cfg.Fun} {conv : Lir.Conv}
    {sc : Rt.LowerRep.StrCtx} {bc : Rt.BigNat.BigNatLitCtx} {rc : Rt.LowerRep.RcCtx} {F : Lir.Func}
    (h : Rt.BigNat.functionRepBig T procs cert f fd conv sc bc rc = .ok F) :
    F.conv = conv ∧ F.params.length = fd.params.length ∧ F.results = 1 := by
  unfold Rt.BigNat.functionRepBig at h
  have hnonArr :
      (do
        let (params, raw) ← Rt.BigNat.functionRawRepBig T procs cert f fd sc bc rc
        let seen := Rt.Lower.reachable raw
        unless Rt.Lower.reachClosed raw seen do
          throw (Rt.Error.internal f "a reached block has an unreached successor")
        pure (Lir.Func.splitCriticalEdges
          { name := s!"f{f}", params, results := 1,
            blocks := (Rt.Lower.pruneWith seen raw).toArray, conv })) = .ok F →
      F.conv = conv ∧ F.params.length = fd.params.length ∧ F.results = 1 := by
    intro h0
    obtain ⟨⟨params, raw⟩, hraw, h0⟩ := except_bind_ok h0
    simp only [bind, Except.bind] at h0
    split at h0
    · simp only [pure, Except.pure, Except.ok.injEq] at h0
      subst h0
      exact ⟨splitCriticalEdges_conv _,
        by rw [splitCriticalEdges_params]; exact functionRawRepBig_params_len hraw,
        splitCriticalEdges_results _⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h0
  cases hrc : rc.enabled with
  | false =>
    simp only [hrc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    exact hnonArr h
  | true =>
    simp only [hrc, ↓reduceIte] at h
    cases hsp : cert.arrayPrims.get? f with
    | some spec =>
      simp only [hsp] at h
      exact arrayPrimFuncBig_iface h
    | none =>
      simp only [hsp, bind, Except.bind, pure, Except.pure] at h
      exact hnonArr h

private theorem functionsRepBig_spec {T : Rt.Lower.Tables} {procs : Rt.BigNat.BigNatProcs}
    {cert : Fir.Rep.Cert} {P : Cfg.Program} {roots : List (Fir.FunId × String)}
    {fs : List Nat} {sc : Rt.LowerRep.StrCtx} {bc : Rt.BigNat.BigNatLitCtx} {rc : Rt.LowerRep.RcCtx}
    {funcs : List Lir.Func}
    (h : Rt.BigNat.functionsRepBig T procs cert P roots fs sc bc rc = .ok funcs) :
    funcs.length = fs.length ∧
    ∀ (i : Nat) (f : Fir.FunId), fs[i]? = some f →
      ∃ (fd : Cfg.Fun) (F : Lir.Func), P.fun? f = some fd ∧ funcs[i]? = some F ∧
        F.conv = (match roots.lookup f with | some s => .sysvExport s | none => .internal) ∧
        F.params.length = fd.params.length ∧ F.results = 1 := by
  induction fs generalizing funcs with
  | nil =>
    unfold Rt.BigNat.functionsRepBig at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ hi => by cases hi⟩
  | cons f fs ih =>
    unfold Rt.BigNat.functionsRepBig at h
    cases hfd : P.fun? f with
    | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hfd] at h
      obtain ⟨F, hF, h⟩ := except_bind_ok h
      obtain ⟨rest, hrest, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := ih hrest
      obtain ⟨hconv, hpar, hres⟩ := functionRepBig_iface hF
      refine ⟨by simp [hlen], fun i fn hi => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨fd, F, hfd, rfl, hconv, hpar, hres⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact hall i' fn hi

private theorem lookup_dedup_roots (named : List (Fir.FunId × String)) {r : Nat} {fn : Fir.FunId}
    {sym : String}
    (hr : (named.map fun (f, s) => (f, (named.lookup f).getD s))[r]? = some (fn, sym)) :
    (named.map fun (f, s) => (f, (named.lookup f).getD s)).lookup fn = some sym := by
  have hmem : (fn, sym) ∈ named.map fun (f, s) => (f, (named.lookup f).getD s) :=
    List.mem_of_getElem? hr
  rw [List.mem_map] at hmem
  obtain ⟨⟨f0, s0⟩, hmem0, heq⟩ := hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hlk : ∃ s1, named.lookup f0 = some s1 := by
    clear hr
    induction named with
    | nil => cases hmem0
    | cons hd tl ih =>
      simp only [List.lookup]
      cases hbeq : (f0 == hd.1) with
      | true => exact ⟨hd.2, rfl⟩
      | false =>
        rcases List.mem_cons.mp hmem0 with rfl | htl
        · simp at hbeq
        · exact ih htl
  obtain ⟨s1, hs1⟩ := hlk
  have hmapLk : ∀ (xs : List (Fir.FunId × String)) (v : String),
      xs.lookup f0 = some v →
      (xs.map fun (f, s) => (f, (named.lookup f).getD s)).lookup f0 = some ((named.lookup f0).getD v) := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons hd tl ih =>
      intro v hx
      simp only [List.map_cons, List.lookup] at hx ⊢
      cases hbeq : (f0 == hd.1) with
      | true =>
        simp only [hbeq] at hx
        cases hx
        have hfeq : f0 = hd.1 := beq_iff_eq.mp hbeq
        rw [hfeq]
      | false =>
        simp only [hbeq] at hx
        exact ih v hx
  simp [hmapLk named s1 hs1, hs1]

/-- `Rt.BigNat.lowerRepBig` preserves the `cx_init` slot (`lo.init = P.size`) and every
root's export symbol and parameter count. -/
theorem lowerRepBig_shape {cfg : Rt.Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {cert : Fir.Rep.Cert} {P : Cfg.Program} {lo : Rt.Lowered}
    (h : Rt.BigNat.lowerRepBig cfg lib cert P = .ok lo) :
    lo.init = P.size ∧
    lo.roots.map Prod.fst = P.exports ∧
    lo.program.funcs[lo.init]? = some Rt.Procs.cxInit ∧
    (∀ {r : Nat} {fn : Fir.FunId} {sym : String}, lo.roots[r]? = some (fn, sym) → fn < P.size →
      ∃ fd F, P.fun? fn = some fd ∧ lo.program.funcs[fn]? = some F ∧
        F.conv = .sysvExport sym ∧ F.params.length = fd.params.length ∧ F.results = 1) := by
  unfold Rt.BigNat.lowerRepBig at h
  cases hmain : P.exports.head? with
  | none => simp [hmain, throw, throwThe, MonadExceptOf.throw] at h
  | some main =>
    simp only [hmain] at h
    cases hrange : P.funs.toList.find? (P.size ≤ ·.1) with
    | some _ => simp [hrange, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | none =>
      simp only [hrange] at h
      obtain ⟨wp, hwrap, h⟩ := except_bind_ok h
      obtain ⟨funcs, hfuncs, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := functionsRepBig_spec hfuncs
      simp only [List.length_range] at hlen
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [List.map_map, Function.comp_def]
      · show (funcs ++ [Rt.Procs.cxInit, _, _] ++ _ ++ _ ++ _ ++ _).toArray[P.size]? = _
        rw [List.getElem?_toArray, List.append_assoc, List.append_assoc, List.append_assoc,
          List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      · intro r fn sym hr hlt
        have hrg : (List.range P.size)[fn]? = some fn := by
          rw [List.getElem?_range hlt]
        obtain ⟨fd, F, hfd, hF, hconv, hpar, hres⟩ := hall fn fn hrg
        have hlk := lookup_dedup_roots _ hr
        rw [hlk] at hconv
        refine ⟨fd, F, hfd, ?_, hconv, hpar, hres⟩
        show (funcs ++ [Rt.Procs.cxInit, _, _] ++ _ ++ _ ++ _ ++ _).toArray[fn]? = some F
        rw [List.getElem?_toArray, List.append_assoc, List.append_assoc, List.append_assoc,
          List.append_assoc, List.getElem?_append_left (by rw [hlen]; exact hlt)]
        exact hF

/-! ## Soundness Theorems for `BigNatReplay.runFront` and `BigNatReplay.run` -/

private theorem runFrontAfterErase_spec {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {cert : BigNatReplayCert} {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {info : Lam.Erase.Array.ArrayEraseInfo} {f : BigNatFront}
    (h : runFrontAfterErase cfg lib cert src checked lam info = .ok f) :
    f.src = src ∧
    f.checked = checked ∧
    f.lam = lam ∧
    f.info = info ∧
    Recheck.anfOf cert.base f.src f.lam cfg.maxBackWork = .ok f.anf ∧
    Fir.lowerArr f.anf = .ok f.fir ∧
    (if cert.rep.hasArrays then Fir.Rep.checkWithArrays f.fir cert.rep
     else Fir.Rep.check f.fir cert.rep) = true ∧
    f.own = Own.immortal f.fir ∧
    f.cfg = Cfg.lower f.own ∧
    Recheck.checkParams cfg f.cfg (f.cfg.exports.zipIdx.map fun (fn, i) => (i, fn)) = .ok () ∧
    Rt.LowerRep.checkArrayAnalyses cert.rep f.cfg = .ok () ∧
    Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep f.cfg = .ok f.lowered0 ∧
    f.lowered = { f.lowered0 with program := f.lowered0.program.splitCriticalEdges } ∧
    f.lowered.program.wellFormed = true := by
  unfold runFrontAfterErase at h
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
  cases hanf : Recheck.anfOf cert.base src lam cfg.maxBackWork with
  | error e => simp [hanf] at h
  | ok anf =>
    simp only [hanf] at h
    cases hfir : Fir.lowerArr anf with
    | error e => simp [hfir] at h
    | ok fir =>
      simp only [hfir] at h
      cases hrep : (if cert.rep.hasArrays then Fir.Rep.checkWithArrays fir cert.rep
                    else Fir.Rep.check fir cert.rep) with
      | false => simp [hrep, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hrep, ↓reduceIte] at h
        cases hpar : Recheck.checkParams cfg (Cfg.lower (Own.immortal fir))
            ((Cfg.lower (Own.immortal fir)).exports.zipIdx.map fun (fn, i) => (i, fn)) with
        | error e => simp [hpar] at h
        | ok u =>
          simp only [hpar] at h
          cases harr : Rt.LowerRep.checkArrayAnalyses cert.rep (Cfg.lower (Own.immortal fir)) with
          | error e => simp [harr] at h
          | ok u' =>
            simp only [harr] at h
            cases hlow : Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep
                (Cfg.lower (Own.immortal fir)) with
            | error e => simp [hlow] at h
            | ok lowered0 =>
              simp only [hlow] at h
              cases hchk : lowered0.program.splitCriticalEdges.check with
              | error e => simp [hchk, throw, throwThe, MonadExceptOf.throw] at h
              | ok u'' =>
                simp only [hchk, Except.ok.injEq] at h
                subst h
                exact ⟨rfl, rfl, rfl, rfl, hanf, hfir, hrep, rfl, rfl,
                  hpar, harr, hlow, rfl,
                  by simp [Lir.Program.wellFormed, hchk, Except.toBool]⟩

/-- Exact specification of `runFront`: extracts every accepted front-half stage
(including `checkBigNatLibNoOvf lib = true`). -/
theorem runFront_spec {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f) :
    bigNatLibDigest lib = cert.bigNatLibDigest ∧
    checkBigNatLibNoOvf lib = true ∧
    Recheck.front cfg P cert.base = .ok (f.src, f.checked) ∧
    (if cert.rep.hasArrays then
       ∃ st, Lam.Erase.Array.eraseWithArrays f.src f.checked .fixed [] none = .ok (f.lam, st, f.info)
     else
       (∃ st, Lam.erase f.src f.checked = .ok (f.lam, st)) ∧ f.info = {}) ∧
    Recheck.anfOf cert.base f.src f.lam cfg.maxBackWork = .ok f.anf ∧
    Fir.lowerArr f.anf = .ok f.fir ∧
    (if cert.rep.hasArrays then Fir.Rep.checkWithArrays f.fir cert.rep
     else Fir.Rep.check f.fir cert.rep) = true ∧
    f.own = Own.immortal f.fir ∧
    f.cfg = Cfg.lower f.own ∧
    Recheck.checkParams cfg f.cfg (f.cfg.exports.zipIdx.map fun (fn, i) => (i, fn)) = .ok () ∧
    Rt.LowerRep.checkArrayAnalyses cert.rep f.cfg = .ok () ∧
    Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep f.cfg = .ok f.lowered0 ∧
    f.lowered = { f.lowered0 with program := f.lowered0.program.splitCriticalEdges } ∧
    f.lowered.program.wellFormed = true := by
  unfold runFront at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hdig : (bigNatLibDigest lib == cert.bigNatLibDigest) with
  | false => simp [hdig, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    simp only [hdig, ↓reduceIte, pure, Except.pure] at h
    have hdigEq : bigNatLibDigest lib = cert.bigNatLibDigest := beq_iff_eq.mp hdig
    cases hnoovf : checkBigNatLibNoOvf lib with
    | false => simp [hnoovf, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [hnoovf, ↓reduceIte] at h
      cases hfr : Recheck.front cfg P cert.base with
      | error e => simp [hfr] at h
      | ok sc =>
        obtain ⟨src, checked⟩ := sc
        simp only [hfr] at h
        cases ha : cert.rep.hasArrays with
        | true =>
          simp only [ha, ↓reduceIte] at h
          cases her : Lam.Erase.Array.eraseWithArrays src checked .fixed [] none with
          | error e => simp [her] at h
          | ok lsi =>
            obtain ⟨lam, st, info⟩ := lsi
            simp only [her] at h
            obtain ⟨rfl, rfl, rfl, rfl, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩ :=
              runFrontAfterErase_spec h
            rw [ha] at hrep
            exact ⟨hdigEq, rfl, rfl, ⟨st, her⟩, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩
        | false =>
          simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
          cases her : Lam.erase src checked with
          | error e => simp [her] at h
          | ok ls =>
            obtain ⟨lam, st⟩ := ls
            simp only [her] at h
            obtain ⟨rfl, rfl, rfl, hinfo, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩ :=
              runFrontAfterErase_spec h
            rw [ha] at hrep
            exact ⟨hdigEq, rfl, rfl, ⟨⟨st, her⟩, hinfo⟩, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩

/-- When `noUnboxCIds src .fixed = []`, `Lam.Erase.Array.eraseWithArrays` reduces
definitionally to `Lam.erase`. -/
theorem eraseWithArrays_eq_erase {p : Src.Program} {ch : Src.Relevance.Checked}
    {L : Lam.Program} {st : Lam.Erase.Stats} {info : Lam.Erase.Array.ArrayEraseInfo}
    (hno : Lam.Erase.Array.noUnboxCIds p .fixed = [])
    (h : Lam.Erase.Array.eraseWithArrays p ch .fixed [] none = .ok (L, st, info)) :
    Lam.erase p ch = .ok (L, st) := by
  unfold Lam.Erase.Array.eraseWithArrays at h
  rw [hno] at h
  change (Lam.erase p ch >>= fun (L0, stats) => pure (L0, stats, _)) = .ok (L, st, info) at h
  obtain ⟨⟨L0, stats⟩, her, heq⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, -⟩ := heq
  exact her

/-- **Source-to-Fir refinement for `BigNatReplay.runFront`**: whenever
`cert.rep.hasArrays = false` (every non-array `--bignat` program, even when its
frozen `.ixe` closure contains unused `Array`/`ByteArray` declarations), the Fir
program refines the checked source on every covered input
(`Sem.RefinesOn (f.Covered cert.base) ⟨f.src, f.checked⟩ f.fir`), composing
`Lam.Erase.Proof.erase_refines`, `Recheck.anfOf_refines`, and
`Fir.Proof.lowerArr_refines`. -/
theorem front_fir_refines {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hnoArr : cert.rep.hasArrays = false) :
    Sem.RefinesOn (f.Covered cert.base) (⟨f.src, f.checked⟩ : CheckedProgram) f.fir := by
  obtain ⟨-, -, -, her, hanf, hfir, -⟩ := runFront_spec h
  rw [hnoArr] at her
  obtain ⟨⟨st, her0⟩, -⟩ := her
  exact Sem.RefinesOn.refines_trans (Lam.Erase.Proof.erase_refines her0)
    ((Recheck.anfOf_refines hanf).trans_refines (Fir.Proof.lowerArr_refines hfir))

/-- Direct connection to `Recheck.runFir` and `Recheck.front_fir`: whenever
`cert.rep.hasArrays = false` and `Fir.lower f.anf = .ok f.fir`, `Recheck.runFir`
accepts the exact same front half. -/
theorem front_fir_eq_recheck_runFir {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hnoArr : cert.rep.hasArrays = false)
    (hlow : Fir.lower f.anf = .ok f.fir) :
    Recheck.runFir cfg P cert.base =
      .ok { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir } := by
  obtain ⟨-, -, hfr, her, hanf, -⟩ := runFront_spec h
  rw [hnoArr] at her
  obtain ⟨⟨st, her0⟩, -⟩ := her
  unfold Recheck.runFir
  rw [hfr]
  simp only [bind, Except.bind, her0, Except.mapError, hanf, hlow, pure, Except.pure]

/-- **Representation soundness for `BigNatReplay.runFront`**: whenever
`cert.rep.hasArrays = false`, `Fir.Rep.check f.fir cert.rep = true` and every
Fir function call preserves `Fir.Proof.Rep.ValOk` (`Fir.Proof.Rep.run_sound`). -/
theorem front_rep_sound {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hnoArr : cert.rep.hasArrays = false)
    {fn : Fir.FunId} {k : Nat} {args : List Fir.Val} {v : Fir.Val}
    (hfn : fn < f.fir.size)
    (hargs : Sem.Forall2 (Fir.Proof.Rep.ValOk cert.rep) (cert.rep.funCert fn).params args)
    (hrun : Fir.run f.fir k fn args = .ok v) :
    Fir.Proof.Rep.ValOk cert.rep (cert.rep.funCert fn).ret v := by
  obtain ⟨-, -, -, -, -, -, hrep, -⟩ := runFront_spec h
  rw [hnoArr] at hrep
  exact Fir.Proof.Rep.run_sound hrep hfn hargs hrun

/-- **Unconditional structural and semantic zero-`natOverflow` for `runFront`**:
`checkBigNatLibNoOvf` inside `runFront` discharges `∀ fn ∈ lib.funcs, LirFuncNoOvf fn`,
composing `Rt.BigNat.lowerRepBig_noNatOverflow`, `program_splitCriticalEdges_noNatOverflow`,
`lirProgramNoOvf_iff_checkEmpty`, and `lirEval_ne_natOverflow`. -/
theorem runFront_noNatOverflow {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f) :
    Rt.BigNat.LirProgramNoOvf f.lowered0.program ∧
    Rt.BigNat.LirProgramNoOvf f.lowered.program ∧
    BigNat.Bootstrap.checkLirHasNoNatOverflow f.lowered.program = [] ∧
    (∀ g k args mem ctx,
      Lir.eval { f.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) := by
  obtain ⟨-, hnoovf, -, -, -, -, -, -, -, -, -, hlow, hsplit, -⟩ := runFront_spec h
  have hlib := checkBigNatLibNoOvf_sound hnoovf
  have h0 : Rt.BigNat.LirProgramNoOvf f.lowered0.program :=
    Rt.BigNat.lowerRepBig_noNatOverflow hlow hlib
  have h1 : Rt.BigNat.LirProgramNoOvf f.lowered.program := by
    rw [hsplit]
    exact program_splitCriticalEdges_noNatOverflow h0
  refine ⟨h0, h1, (Rt.BigNat.lirProgramNoOvf_iff_checkEmpty _).mp h1, ?_⟩
  intro g k args mem ctx
  have hg : Rt.BigNat.LirProgramNoOvf { f.lowered.program with main := g } := h1
  exact Rt.BigNat.lirEval_ne_natOverflow hg k args mem ctx

/-- Specification of `checkOptPart`. -/
theorem checkOptPart_spec {p q : Lir.Program} {optLir : Option Lir.Program}
    {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptPart p optLir optPlan = .ok q) :
    (optLir = none ∧ optPlan = none ∧ q = p) ∨
    (∃ q0, optLir = some q0 ∧ q = q0 ∧ q.wellFormed = true ∧
      ∃ plan, Lir.Opt.checkProgramWithPlan p q plan = true) := by
  unfold checkOptPart at h
  cases optLir with
  | none =>
    cases optPlan with
    | none =>
      simp only [Except.ok.injEq] at h
      exact .inl ⟨rfl, rfl, h.symm⟩
    | some _ => cases h
  | some q0 =>
    obtain ⟨hq, hwf, plan, hplan⟩ := OptReplay.checkOptCert_spec h
    exact .inr ⟨q0, rfl, hq, hwf, plan, hplan⟩

/-- `checkOptPart` preserves every function's calling convention, parameters, and result count. -/
theorem checkOptPart_func {p q : Lir.Program} {optLir : Option Lir.Program}
    {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptPart p optLir optPlan = .ok q) {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results := by
  unfold checkOptPart at h
  cases optLir with
  | none =>
    cases optPlan with
    | none =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨F, hF, rfl, rfl, rfl⟩
    | some _ => cases h
  | some q0 =>
    exact OptReplay.checkOptCert_func h hF

/-- Clocked simulation of `checkOptPart` at any entry function `g` (`cx_init` or any root). -/
theorem checkOptPart_sim_at {p q : Lir.Program} {optLir : Option Lir.Program}
    {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptPart p optLir optPlan = .ok q) (g : Lir.FunId)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) :
    Sim Eq id
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (fun k => Lir.eval { q with main := g } k args mem ctx) := by
  unfold checkOptPart at h
  cases optLir with
  | none =>
    cases optPlan with
    | none =>
      simp only [Except.ok.injEq] at h
      subst h
      exact { forward := fun k hk => ⟨k, by
                cases hres : Lir.eval { p with main := g } k args mem ctx with
                | ok v => exact .ok rfl
                | timeout => exact absurd hres hk
                | resource r => exact .resource r
                | trap => exact .trap
                | stuck => exact .stuck⟩
              timeout := fun _ hk => .inl hk }
    | some _ => cases h
  | some q0 =>
    exact OptReplay.checkOptCert_sim_at h g args mem ctx

/-- **Soundness of `validateBigNatLibOpt`**: any optimized BigNat library
accepted by `validateBigNatLibOpt rawLib optLib plan = .ok q` satisfies:
1. `q = optLib` and `q.wellFormed = true`;
2. `∃ p, Lir.Opt.checkProgramWithPlan rawLib q p = true`;
3. unconditional zero-`natOverflow` (`LirProgramNoOvf q` and `Lir.eval ≠ .resource .natOverflow`);
4. exact clocked simulation `Sim Eq id` against `rawLib` at every entry function `g`. -/
theorem validateBigNatLibOpt_sound {rawLib optLib q : Lir.Program}
    {plan : Option Lir.Opt.ProgPlan}
    (h : validateBigNatLibOpt rawLib optLib plan = .ok q) :
    q = optLib ∧
    q.wellFormed = true ∧
    (∃ p, Lir.Opt.checkProgramWithPlan rawLib q p = true) ∧
    Rt.BigNat.LirProgramNoOvf q ∧
    (∀ g k args mem ctx,
      Lir.eval { q with main := g } k args mem ctx ≠ .resource .natOverflow) ∧
    (∀ g args mem ctx,
      Sim Eq id
        (fun k => Lir.eval { rawLib with main := g } k args mem ctx)
        (fun k => Lir.eval { q with main := g } k args mem ctx)) := by
  unfold validateBigNatLibOpt at h
  simp only [bind, Except.bind] at h
  cases hopt : OptReplay.checkOptCert rawLib optLib plan with
  | error e => simp [hopt] at h
  | ok q0 =>
    simp only [hopt] at h
    cases hno : checkLirProgramNoOvf q0 with
    | false => simp [hno, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [hno, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hqEq, hwf, p, hplan⟩ := OptReplay.checkOptCert_spec hopt
      have hnoOvf : Rt.BigNat.LirProgramNoOvf q0 := checkLirProgramNoOvf_sound hno
      refine ⟨hqEq, hwf, ⟨p, hplan⟩, hnoOvf, ?_, ?_⟩
      · intro g k args mem ctx
        have hg : Rt.BigNat.LirProgramNoOvf { q0 with main := g } := hnoOvf
        exact Rt.BigNat.lirEval_ne_natOverflow hg k args mem ctx
      · intro g args mem ctx
        exact OptReplay.checkOptCert_sim_at hopt g args mem ctx

/-- Exact decomposition of `BigNatReplay.run`. -/
theorem run_parts {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    runFront cfg lib P cert = .ok a.front ∧
    checkOptPart a.front.lowered.program cert.optLir cert.optPlan = .ok a.finalLir ∧
    checkLirProgramNoOvf a.finalLir = true ∧
    Xv.Select.select a.finalLir = .ok a.xv ∧
    Xv.Validate.run (Recheck.replayEnv cfg cert.base) a.xv cert.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (bigNatBackendConfig cfg a.front cert) = .ok a.backend ∧
    Backend.SymbolsApart a.backend := by
  unfold run at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runFront cfg lib P cert with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptPart f.lowered.program cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok finalLir =>
      simp only [ho] at h
      cases hfinOvf : checkLirProgramNoOvf finalLir with
      | false => simp [hfinOvf, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hfinOvf, ↓reduceIte, pure, Except.pure] at h
        cases hs : Xv.Select.select finalLir with
        | error e => simp [hs] at h
        | ok xv =>
          simp only [hs] at h
          cases hv : Xv.Validate.program (Recheck.replayEnv cfg cert.base) xv cert.base.alloc with
          | error e => simp [hv] at h
          | ok u =>
            simp only [hv] at h
            cases ha : Xv.Alloc.applyProgram xv cert.base.alloc with
            | error e => simp [ha] at h
            | ok xl =>
              simp only [ha] at h
              cases hl : Backend.lay xl (bigNatBackendConfig cfg f cert) with
              | error e => simp [hl] at h
              | ok r =>
                obtain ⟨stacked, program, exports⟩ := r
                simp only [hl] at h
                cases hsym : Recheck.checkSymbols stacked.exports with
                | error e => simp [hsym] at h
                | ok u' =>
                  simp only [hsym] at h
                  cases hfin : Backend.finish xl.main stacked program exports
                      (bigNatProvenance cfg f cert.optLir.isSome) with
                  | error e => simp [hfin] at h
                  | ok backend =>
                    simp only [hfin, Except.ok.injEq] at h
                    subst h
                    refine ⟨rfl, ho, hfinOvf, hs, ?_, ?_, ?_⟩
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

/-- Every ELF64 object accepted by `BigNatReplay.run` has a valid driver satisfying
`X86.Driver.Ok`. -/
theorem run_driver_exists {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    ∃ D : Driver, D.Ok a.backend.encoded.text.size := by
  obtain ⟨-, -, -, -, -, he, -⟩ := run_parts h
  obtain ⟨_, em⟩ := Backend.emit_parts he
  apply X86.Driver.exists_ok
  rw [← em.encoded, em.stream.textLength]
  exact em.stream.textBound

/-- `cx_init` remains a 2-argument SysV export `cx_init` after `BigNatReplay.run`. -/
theorem run_init {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    ∃ xf, a.xl.funcs[a.front.lowered.init]? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 := by
  obtain ⟨hf, ho, -, hs, hv, -, -⟩ := run_parts h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlow, hsplit, -⟩ := runFront_spec hf
  obtain ⟨-, -, hinit0, -⟩ := lowerRepBig_shape hlow
  obtain ⟨hsp, hspConv, hspPar, -⟩ := splitCriticalEdges_func hinit0
  have hinit : a.front.lowered.program.funcs[a.front.lowered.init]? =
      some Rt.Procs.cxInit.splitCriticalEdges := by
    rw [hsplit]; exact hsp
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptPart_func ho hinit
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_func hs hv hG
  exact ⟨xf, hxf, hxc.trans (hGconv.trans hspConv), by rw [hxp, hGpar, hspPar]; rfl⟩

/-- Every lowered root `fn < a.front.cfg.size` remains a SysV export of its exact
symbol and arity after `BigNatReplay.run`. -/
theorem run_root {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) {r fn : Nat} {sym : String}
    (hr : a.front.lowered.roots[r]? = some (fn, sym))
    (hlt : fn < a.front.cfg.size) :
    ∃ xf, a.xl.funcs[fn]? = some xf ∧ xf.conv = .sysvExport sym ∧
      xf.params.length = Recheck.cfgParams a.front.cfg fn ∧ fn ≠ a.front.lowered.init := by
  obtain ⟨hf, ho, -, hs, hv, -, -⟩ := run_parts h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlow, hsplit, -⟩ := runFront_spec hf
  obtain ⟨hinitEq, -, -, hroot0⟩ := lowerRepBig_shape hlow
  have hr0 : a.front.lowered0.roots[r]? = some (fn, sym) := by
    rw [hsplit] at hr; exact hr
  obtain ⟨fd, F, hfd, hF0, hFconv, hFpar, -⟩ := hroot0 hr0 hlt
  obtain ⟨hsp, hspConv, hspPar, -⟩ := splitCriticalEdges_func hF0
  have hF : a.front.lowered.program.funcs[fn]? = some F.splitCriticalEdges := by
    rw [hsplit]; exact hsp
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptPart_func ho hF
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_func hs hv hG
  refine ⟨xf, hxf, hxc.trans (hGconv.trans (hspConv.trans hFconv)), ?_, ?_⟩
  · rw [hxp, hGpar, hspPar, hFpar]
    show fd.params.length = ((a.front.cfg.fun? fn).map (·.params.length)).getD 0
    rw [hfd]; rfl
  · rw [hsplit]; dsimp only; rw [hinitEq]; exact Nat.ne_of_lt hlt

/-- **Unconditional zero-`natOverflow` guarantee for `BigNatReplay.run`**: lifts
`runFront_noNatOverflow` and `checkLirProgramNoOvf_sound` to `BigNatArtifact`,
proving both `LirProgramNoOvf` and `Lir.eval ≠ .resource .natOverflow` at every
entry `g` of **both** `a.front.lowered.program` **and** `a.finalLir`
unconditionally (even when `cert.optLir.isSome`), with zero unchecked hypotheses. -/
theorem run_noNatOverflow {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    Rt.BigNat.LirProgramNoOvf a.front.lowered.program ∧
    BigNat.Bootstrap.checkLirHasNoNatOverflow a.front.lowered.program = [] ∧
    (∀ g k args mem ctx,
      Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) ∧
    Rt.BigNat.LirProgramNoOvf a.finalLir ∧
    BigNat.Bootstrap.checkLirHasNoNatOverflow a.finalLir = [] ∧
    (∀ g k args mem ctx,
      Lir.eval { a.finalLir with main := g } k args mem ctx ≠ .resource .natOverflow) := by
  obtain ⟨hf, -, hfinOvf, -, -, -, -⟩ := run_parts h
  obtain ⟨-, h1, hchk, hev⟩ := runFront_noNatOverflow hf
  have hfin : Rt.BigNat.LirProgramNoOvf a.finalLir := checkLirProgramNoOvf_sound hfinOvf
  refine ⟨h1, hchk, hev, hfin, (Rt.BigNat.lirProgramNoOvf_iff_checkEmpty _).mp hfin, ?_⟩
  intro g k args mem ctx
  have hg : Rt.BigNat.LirProgramNoOvf { a.finalLir with main := g } := hfin
  exact Rt.BigNat.lirEval_ne_natOverflow hg k args mem ctx

/-- **Backend call simulation for `BigNatReplay.run`**: for ANY exported function `g`
(`cx_init` or any root), calling `sym` in the emitted x86-64 ELF64 object simulates
the lowered arbitrary-precision BigNat LIR program `a.front.lowered.program` at `g`
(composing optional `OptReplay.checkOptCert_sim_at` with `Backend.call_sim_export`). -/
theorem call_sim_export {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) {g : Lir.FunId} {f : Xv.Func Xv.Loc} {sym : String}
    (hf : a.xl.funcs[g]? = some f)
    (hconv : f.conv = .sysvExport sym)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
    (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags)
    (inv : EntryInv { a.xl with main := g } (bigNatBackendConfig cfg a.front cert).reps
      core₀ retAddr args mem ctx)
    (hout : a.backend.encoded.text.size ≤ (retAddr - base).toNat) :
    Sim (Lifted Backend.StackFinal) (fun k => (a.blocks + 1) * (2 * k + 1))
      (fun k => Lir.eval { a.front.lowered.program with main := g } k args mem ctx)
      (call a.object sym base core₀ flags) := by
  obtain ⟨-, ho, -, hs, hv, he, hapart⟩ := run_parts h
  have hv' : Xv.Validate.run (bigNatBackendConfig cfg a.front cert).env a.xv cert.base.alloc =
      .ok a.xl := hv
  have h1 := checkOptPart_sim_at ho g args mem ctx
  have h2 := Backend.call_sim_export hs hv' he hapart hf hconv args mem ctx core₀ base retAddr flags inv hout
  exact (h1.comp (call_mono a.object sym base core₀ flags) h2).mono fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr

/-- **`BigNatReplay.run_sound`**: top-level compositional soundness theorem for
`--bignat` replay. For any accepted `BigNatReplay.run cfg lib P cert = .ok a`:
1. **Library digest binding**: `bigNatLibDigest lib = cert.bigNatLibDigest` (authentication
   of `lib` is enforced by the verifier via `Exe.Cert.resolveBigNatLib` / `--bignat-lib` /
   `--expect-bignat-digest`).
2. **Honest partial-replay provenance**: whenever `cfg.provenance = none`,
   `Recheck.provenanceCovered (bigNatProvenance cfg a.front cert.optLir.isSome) = false`
   (`uncertifiedPolicyBit` set until end-to-end `Fir/Cfg → Lir` refinement through
   `Rt.BigNat.lowerRepBig` is formally proved).
3. **Driver existence**: `∃ D : X86.Driver, D.Ok a.backend.encoded.text.size`.
4. **Source-to-Fir refinement (`Recheck.front_fir` / `Fir.Proof.lowerArr_refines`)**:
   whenever `cert.rep.hasArrays = false`,
   `Sem.RefinesOn (a.front.Covered cert.base) ⟨a.front.src, a.front.checked⟩ a.front.fir`
   AND `Fir.Rep.check a.front.fir cert.rep = true`.
5. **Unconditional zero-`natOverflow` arbitrary-precision LIR (`Rt.BigNat.LowerBigProof`)**:
   `a.front.lowered.program.wellFormed = true`, `Rt.BigNat.LirProgramNoOvf a.front.lowered.program`,
   `Rt.BigNat.LirProgramNoOvf a.finalLir`, and for EVERY entry `g`, clock `k`,
   `Lir.eval ≠ .resource .natOverflow` on **both** `a.front.lowered.program` **and**
   `a.finalLir` unconditionally (even when `cert.optLir.isSome`), with ZERO unchecked
   hypotheses (discharged by `checkBigNatLibNoOvf` + `checkLirProgramNoOvf`).
6. **Certified LIR-to-ELF64 call simulation (`Backend.call_sim_export` + optional `OptReplay`)**:
   for every exported function `g` (`cx_init` or any root `fn`), calling `sym` in
   `a.object` simulates `Lir.eval { a.front.lowered.program with main := g }`. -/
theorem run_sound {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    bigNatLibDigest lib = cert.bigNatLibDigest ∧
    (cfg.provenance = none →
      Recheck.provenanceCovered (bigNatProvenance cfg a.front cert.optLir.isSome) = false) ∧
    (∃ D : Driver, D.Ok a.backend.encoded.text.size) ∧
    (cert.rep.hasArrays = false →
      Sem.RefinesOn (a.front.Covered cert.base) (⟨a.front.src, a.front.checked⟩ : CheckedProgram) a.front.fir ∧
      Fir.Rep.check a.front.fir cert.rep = true) ∧
    a.front.lowered.program.wellFormed = true ∧
    (Rt.BigNat.LirProgramNoOvf a.front.lowered.program ∧
      (∀ g k args mem ctx,
        Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) ∧
      Rt.BigNat.LirProgramNoOvf a.finalLir ∧
      (∀ g k args mem ctx,
        Lir.eval { a.finalLir with main := g } k args mem ctx ≠ .resource .natOverflow)) ∧
    (∀ (g : Lir.FunId) (f : Xv.Func Xv.Loc) (sym : String)
        (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
        (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags),
      a.xl.funcs[g]? = some f →
      f.conv = .sysvExport sym →
      EntryInv { a.xl with main := g } (bigNatBackendConfig cfg a.front cert).reps
        core₀ retAddr args mem ctx →
      a.backend.encoded.text.size ≤ (retAddr - base).toNat →
      Sim (Lifted Backend.StackFinal) (fun k => (a.blocks + 1) * (2 * k + 1))
        (fun k => Lir.eval { a.front.lowered.program with main := g } k args mem ctx)
        (call a.object sym base core₀ flags)) := by
  obtain ⟨hf, -, -, -, -, -, -⟩ := run_parts h
  obtain ⟨hdig, -, -, -, -, -, hrep, -, -, -, -, -, -, hwf⟩ := runFront_spec hf
  obtain ⟨h1, -, hev, hfin, -, hevFin⟩ := run_noNatOverflow h
  refine ⟨hdig, fun hnone => bigNatProvenance_uncertified cfg a.front cert.optLir.isSome hnone,
    run_driver_exists h, fun hnoArr => ⟨front_fir_refines hf hnoArr, by rw [hnoArr] at hrep; exact hrep⟩,
    hwf, ⟨h1, hev, hfin, hevFin⟩,
    fun g f sym args mem ctx core₀ base retAddr flags hg hconv inv hout =>
      call_sim_export h hg hconv args mem ctx core₀ base retAddr flags inv hout⟩

end IxCC.Recheck.BigNatReplay
