import IxCC.Recheck.Rc.Proof.Back
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Fir.Proof.ArrayLower
import IxCC.Fir.Proof.Retained
import IxCC.Rt.Rc.Proof.Readback.View

/-! # End-to-End Soundness of Unified Certified Plain-RC Replay (`RcReplay.soundUnified`)

Certifies `RcReplay.runUnified` and `RcReplay.runFrontUnified` over
`Cfg.Rc.Public.lowerUnifiedAuto`, the array lowering (`Cfg.Rc.ArrayPublic.lower` +
`layout.arrEnv`, verified static `ElemKind` and width-parametric raw scalar registers, all
12/12 `Src.ArrOp`s including `ofList` and `toList`) followed by `Public.Lowered.stub`. The array
proofs are about the unstubbed program; `runFrontUnified_eval_export` and
`runFrontUnified_eval_init` carry them to the stubbed one, which evaluates identically from
every entry.

Exports `RcReplay.object_refinesUnified`, `RcReplay.object_refinesUnified_at`,
`RcReplay.soundUnified`, `RcReplay.soundUnified_at`, `RcReplay.driver_exists_unified`,
and the linked soundness/safety/divergence corollaries. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Lang Obs Result Sim ClockMono)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.X86 (Driver)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv mainReps)

/-! ## Section 1: Array-Aware `Fir.lowerArr` Retained Witness -/

section ArrWitness

mutual
/-- Constructor and array provenance of an accepted tree view, from the retained
`Fir.lowerArr` value relation: arrays are `Fir.arrInfo` cells, every other constructor uses
its table row. -/
theorem treeView_of_arrVR {A : Anf.Program} {sig : Rt.Sig} :
    ∀ {v : Anf.Val} {value : Fir.Val}, Fir.Proof.ArrVR A v value →
      ∀ {ty : Rt.FoTy} {source target : Obs}, Fir.obsV value = some source →
        Readback.treeView A.ctors sig ty source = some target →
        Readback.SourceTree A.ctors sig ty value source target
  | _, _, .lit (.nat n), ty, source, target, hs, ht => by
    simp only [Fir.obsV, Option.some.injEq] at hs
    subst source
    cases ty with
    | nat => simp only [Readback.treeView, Option.some.injEq] at ht; subst target; exact .nat n
    | ind _ | arr _ => simp [Readback.treeView] at ht
  | _, _, .lit (.str _), ty, source, target, hs, ht => by
    simp only [Fir.obsV, Option.some.injEq] at hs
    subst source
    cases ty <;> simp [Readback.treeView] at ht
  | _, _, .box, _, _, _, hs, _ => by simp [Fir.obsV] at hs
  | _, _, .arr related, ty, source, target, hs, ht => by
    simp only [Fir.obsV, Fir.arrInfo] at hs
    obtain ⟨sourceFields, sourceRead, sourceEq⟩ := Option.map_eq_some_iff.mp hs
    subst source
    cases ty with
    | nat | ind _ => simp [Readback.treeView] at ht
    | arr t =>
      simp only [Readback.treeView, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
      obtain ⟨targetFields, fields, rfl⟩ := ht
      have forest := fieldsView_of_arrVRs related sourceRead fields
      have len := forest.length
      simp only [List.length_replicate] at len
      rw [len] at forest
      exact .arr rfl forest
  | .con key _, .ctor c _, .con hne row related arity, ty, source, target, hs, ht => by
    have keyEq := Fir.Proof.ofKey_key row
    cases key with
    | clo _ _ => simp [Fir.obsV, keyEq] at hs
    | arr => exact absurd rfl hne
    | src cid =>
      simp only [Fir.obsV, keyEq] at hs
      obtain ⟨sourceFields, sourceRead, sourceEq⟩ := Option.map_eq_some_iff.mp hs
      subst source
      cases ty with
      | nat | arr _ => simp [Readback.treeView] at ht
      | ind i =>
        simp only [Readback.treeView, row, bind, Option.bind_some] at ht
        cases signature : sig.ctor? i c.tag with
        | none => simp [signature] at ht
        | some types =>
          simp only [signature, Option.bind_some] at ht
          cases fields : Readback.fieldsView A.ctors sig types sourceFields with
          | none => simp [fields] at ht
          | some targetFields =>
            simp only [fields, Option.bind_some, pure, Option.some.injEq] at ht
            subst target
            exact .ctor keyEq (by rw [keyEq]; exact row) signature arity.symm
              (fieldsView_of_arrVRs related sourceRead fields)

theorem fieldsView_of_arrVRs {A : Anf.Program} {sig : Rt.Sig} :
    ∀ {vs : List Anf.Val} {values : List Fir.Val}, Fir.Proof.ArrVRs A vs values →
      ∀ {types : List Rt.FoTy} {source target : List Obs}, Fir.obsList values = some source →
        Readback.fieldsView A.ctors sig types source = some target →
        Readback.SourceForest A.ctors sig types values source target
  | _, _, .nil, types, source, target, hs, ht => by
    simp only [Fir.obsList, Option.some.injEq] at hs
    subst source
    cases types with
    | nil => simp only [Readback.fieldsView, Option.some.injEq] at ht; subst target; exact .nil
    | cons _ _ => simp [Readback.fieldsView] at ht
  | _ :: _, value :: values, .cons related rest, types, source, target, hs, ht => by
    cases headObs : Fir.obsV value with
    | none => simp [Fir.obsList, headObs] at hs
    | some head =>
      cases tailObs : Fir.obsList values with
      | none => simp [Fir.obsList, headObs, tailObs] at hs
      | some tail =>
        simp only [Fir.obsList, headObs, tailObs, Option.some.injEq] at hs
        subst source
        cases types with
        | nil => simp [Readback.fieldsView] at ht
        | cons ty types =>
          cases headView : Readback.treeView A.ctors sig ty head with
          | none => simp [Readback.fieldsView, headView] at ht
          | some first =>
            cases tailView : Readback.fieldsView A.ctors sig types tail with
            | none => simp [Readback.fieldsView, headView, tailView] at ht
            | some remaining =>
              simp only [Readback.fieldsView, headView, tailView, bind, Option.bind_some, pure,
                Option.some.injEq] at ht
              subst target
              exact .cons (treeView_of_arrVR related headObs headView)
                (fieldsView_of_arrVRs rest tailObs tailView)
end

/-- Retained value relation for `Fir.lowerArr` (including arrays and partial-application `.erased`). -/
def ArrFirWitness (A : Anf.Program) (v : Anf.Val) (w : Fir.Val) : Prop :=
  Fir.Proof.ArrVR A v w ∨ (Anf.obsV v = none ∧ w = .erased)

theorem ArrFirWitness.observations {A : Anf.Program} {v : Anf.Val} {w : Fir.Val}
    (related : ArrFirWitness A v w) : Anf.obsV v = Fir.obsV w := by
  rcases related with related | ⟨unobserved, rfl⟩
  · exact Fir.Proof.arrVR_obs related
  · exact unobserved

/-- Retained simulation for `Fir.lowerArr`, exact mirror of `Fir.Proof.lower_retained`. -/
theorem lowerArr_retained {A : Anf.Program} {F : Fir.Program} (h : Fir.lowerArr A = .ok F) :
    ∀ i, Sim (ArrFirWitness A) (fun k => Fir.tickBound A * (k + 1))
      (Anf.anfRun A i) (Fir.firRun F i) := by
  intro i
  obtain ⟨r, ns⟩ := i
  show Sim _ _ (Anf.anfRun A (r, ns)) (Fir.firRun F (r, ns))
  have hex := (Fir.Proof.lowerArr_fields h).2.1
  unfold Anf.anfRun Fir.firRun
  simp only [hex]
  cases hr : A.roots[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some g =>
    simp only
    have hs := (Fir.Proof.lowerArr_ok h).2.2.2.1 g (List.mem_of_getElem? hr)
    obtain ⟨gd, hg⟩ := Fir.Proof.lowerArr_global h hs
    obtain ⟨fd, hfd, hfun⟩ := (Fir.Proof.arrSetting_of h).funs hg hs
    obtain ⟨st, -, hps⟩ := Fir.Proof.functionArr_ok hfun
    have hn : fd.params.length = gd.ps.length := by rw [hps]; simp
    simp only [hfd, hn]
    have hobs : ∀ v w, Fir.Proof.ArrVR A v w → ArrFirWitness A v w :=
      fun _ _ h => .inl h
    by_cases he : ns.length = gd.ps.length
    · simp only [Sem.entryRun, he, ↓reduceIte]
      exact (Fir.Proof.arrRun_sim h hs hg (Fir.Proof.arrVRs_lits ns) (by simpa using he)).mono hobs
    · by_cases hlt : ns.length < gd.ps.length
      · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
        obtain ⟨p, ps, hps'⟩ : ∃ p ps, gd.ps = p :: ps := by
          cases hq : gd.ps with
          | nil => rw [hq] at hlt; simp at hlt
          | cons p ps => exact ⟨p, ps, rfl⟩
        have hclos : ∀ k, Anf.run A k g (ns.map fun n => .lit (.nat n)) =
            Anf.applyN A k (.clos [] gd.ps.length gd.body []) (ns.map fun n => .lit (.nat n)) := by
          intro k
          rw [Anf.run_eq, Anf.evalBind_glob, hg]
          simp only [Result.ofOption, Result.bind_ok, Anf.globVal, hps']
        by_cases hnil : ns = []
        · subst hnil
          simp only [↓reduceIte]
          refine (Sim.okConst (a := Anf.Val.clos [] gd.ps.length gd.body []) (b := Fir.Val.erased)
            (R := ArrFirWitness A) (.inr ⟨rfl, rfl⟩)).ofEq ?_ (fun _ => rfl)
          intro k
          rw [hclos k]
          simp [Anf.applyN_nil']
        · simp only [hnil, ↓reduceIte]
          obtain ⟨n₀, ns', rfl⟩ : ∃ n₀ ns', ns = n₀ :: ns' := by
            cases ns with
            | nil => exact absurd rfl hnil
            | cons n₀ ns' => exact ⟨n₀, ns', rfl⟩
          refine (Sim.laterConst
            (a := Anf.Val.clos [] gd.ps.length gd.body ((n₀ :: ns').map fun n => .lit (.nat n)))
            (b := Fir.Val.erased) (R := ArrFirWitness A) (.inr ⟨rfl, rfl⟩)
            (fun k hk => absurd hk (Nat.pos_iff_ne_zero.1
              (Nat.mul_pos (Fir.Proof.arrSetting_of h).pos (Nat.succ_pos k))))).ofEq ?_ (fun _ => rfl)
          intro k
          rw [hclos k, List.map_cons, Anf.applyN_clos]
          cases k with
          | zero => rfl
          | succ k =>
            simp only [IxCC.Sem.later_succ, List.length_nil, List.length_cons, Nat.zero_add,
              List.nil_append]
            have : 0 < gd.ps.length := by rw [hps']; simp
            simp only [List.length_cons] at hlt
            simp [this, hlt]
      · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
        have hgt : gd.ps.length < ns.length := by omega
        have hxs : gd.ps.length < (ns.map fun n => Anf.Val.lit (.nat n)).length := by simpa using hgt
        refine Sim.bindStuck (Fir.Proof.arrRun_sim h hs hg ((Fir.Proof.arrVRs_lits ns).take gd.ps.length) (by simp; omega))
          (fun k v hv => ?_) |>.ofEq (fun k => Fir.Proof.anf_run_over hg hxs) (fun k => ?_)
        · obtain ⟨w, -, hvw⟩ := Fir.Proof.arrRun_ok h hs hg ((Fir.Proof.arrVRs_lits ns).take gd.ps.length) (by simp; omega) hv
          exact Fir.Proof.applyN_arrVR hvw (by simp; omega)
        · simp only [Fir.litArgs, List.map_take]

/-- Retained source witness for `Fir.lowerArr`. -/
def SourceArrFirWitness (A : Anf.Program) (observation : Option Obs) (logical : Fir.Val) : Prop :=
  ∃ value, Anf.obsV value = observation ∧ ArrFirWitness A value logical

theorem SourceArrFirWitness.observations {A : Anf.Program} {observation : Option Obs}
    {logical : Fir.Val} (witness : SourceArrFirWitness A observation logical) :
    Fir.obsV logical = observation := by
  obtain ⟨_, observed, related⟩ := witness
  exact related.observations.symm.trans observed

theorem SourceArrFirWitness.value {A : Anf.Program} {observation : Obs}
    {logical : Fir.Val} (witness : SourceArrFirWitness A (some observation) logical) :
    ∃ value, Fir.Proof.ArrVR A value logical ∧ Fir.obsV logical = some observation := by
  obtain ⟨value, observed, related⟩ := witness
  rcases related with hvr | ⟨unobserved, _⟩
  · exact ⟨value, hvr, (Fir.Proof.arrVR_obs hvr).symm.trans observed⟩
  · rw [observed] at unobserved; cases unobserved

end ArrWitness

/-! ## Section 2: `runFrontUnified` Decomposition & Source-to-FIR Refinement -/

section FrontUnified

theorem runFrontUnified_spec {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f) :
    Recheck.front cfg P c.base = .ok (f.src, f.checked) ∧
    (∃ st, Lam.erase f.src f.checked = .ok (f.lam, st)) ∧
    Recheck.anfOf c.base f.src f.lam = .ok f.anf ∧
    (∃ rawFir, Fir.lowerArr f.anf = .ok rawFir ∧ Own.Plain.FirOpt.run cfg.copyGate rawFir = f.fir) ∧
    Own.Plain.Certificate.admit f.fir c.own = .ok f.own ∧
    Cfg.Rc.generate f.fir f.own.bodies f.cfg.raw = some f.cfg ∧
    Cfg.Rc.checkScopedProgramAuto f.fir f.own.bodies f.cfg f.own.borrows f.own.uniqs = true ∧
    Recheck.checkParams cfg f.cfg.base (f.cfg.base.exports.zipIdx.map fun (g, i) => (i, g)) = .ok () ∧
    Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } f.fir f.own.bodies f.cfg f.own.borrows f.own.uniqs ll =
      .ok ⟨f.lowered, f.drop⟩ := by
  unfold runFrontUnified at accepted
  cases hfront : Recheck.front cfg P c.base with
  | error e => rw [hfront] at accepted; cases accepted
  | ok sc =>
    obtain ⟨src, checked⟩ := sc
    rw [hfront] at accepted
    simp only [bind, Except.bind] at accepted
    cases herase : Lam.erase src checked with
    | error e => rw [herase] at accepted; cases accepted
    | ok ls =>
      obtain ⟨lam, st⟩ := ls
      simp only [herase, Except.mapError] at accepted
      cases hanf : Recheck.anfOf c.base src lam with
      | error e => rw [hanf] at accepted; cases accepted
      | ok anf =>
        simp only [hanf] at accepted
        cases hfir : Fir.lowerArr anf with
        | error e => rw [hfir] at accepted; cases accepted
        | ok rawFir =>
          simp only [hfir] at accepted
          cases hown : Own.Plain.Certificate.admit (Own.Plain.FirOpt.run cfg.copyGate rawFir) c.own with
          | error e => rw [hown] at accepted; cases accepted
          | ok own =>
            simp only [hown] at accepted
            cases hgen : Cfg.Rc.generate (Own.Plain.FirOpt.run cfg.copyGate rawFir) own.bodies with
            | none => rw [hgen] at accepted; cases accepted
            | some candidate =>
              simp only [hgen] at accepted
              cases hscope : Cfg.Rc.checkScopedProgramAuto (Own.Plain.FirOpt.run cfg.copyGate rawFir) own.bodies candidate own.borrows own.uniqs with
              | false => simp [hscope] at accepted
              | true =>
                simp only [hscope, ↓reduceIte, pure, Except.pure] at accepted
                cases hparams : Recheck.checkParams cfg candidate.base
                    (candidate.base.exports.zipIdx.map fun (f, i) => (i, f)) with
                | error e => rw [hparams] at accepted; cases accepted
                | ok u =>
                  cases u
                  simp only [hparams] at accepted
                  cases hnative : Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names }
                      (Own.Plain.FirOpt.run cfg.copyGate rawFir) own.bodies candidate own.borrows own.uniqs ll with
                  | error e => rw [hnative] at accepted; cases accepted
                  | ok lowered =>
                    simp only [hnative, Except.ok.injEq] at accepted
                    subst accepted
                    refine ⟨rfl, ⟨st, herase⟩, hanf, ⟨rawFir, hfir, rfl⟩, hown, ?_, hscope, hparams, hnative⟩
                    rw [Cfg.Rc.generate_raw hgen]; exact hgen

theorem runFrontUnified_params {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f) {index fn : Nat}
    (root : f.cfg.base.exports[index]? = some fn) :
    Recheck.cfgParams f.cfg.base fn ≤ Recheck.maxParams := by
  refine Recheck.checkParams_ok (runFrontUnified_spec accepted).2.2.2.2.2.2.2.1 (index, fn)
    (List.mem_map.mpr ⟨(fn, index), ?_, rfl⟩)
  have lookup : f.cfg.base.exports.zipIdx[index]? = some (fn, index) := by
    simp [List.getElem?_zipIdx, root]
  exact List.mem_of_getElem? lookup

theorem runFrontUnified_exports_lt {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f) :
    ∀ fn ∈ f.cfg.base.exports, fn < f.cfg.base.size := by
  obtain ⟨_, _, _, ⟨rawFir, hfir, hsink⟩, _, generated, _⟩ := runFrontUnified_spec accepted
  rw [Cfg.Rc.generate_exports generated, Cfg.Rc.generate_size generated,
    ← hsink, Own.Plain.FirOpt.run_exports]
  have hle := Own.Plain.FirOpt.run_size_le (A := cfg.copyGate) rawFir
  obtain ⟨_, _, _, hroots, _, _, rfl⟩ := Fir.Proof.lowerArr_ok hfir
  intro fn hfn
  exact Nat.lt_of_lt_of_le (hroots fn hfn) hle

theorem runFrontUnified_budget {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f) :
    Own.Plain.Certificate.capturedWork f.own.bodies ≤ Own.Plain.Certificate.capturedBudget f.fir :=
  Own.Plain.Certificate.admit_budget (runFrontUnified_spec accepted).2.2.2.2.1

theorem runFrontUnified_paramTotal {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f) :
    Own.Plain.Certificate.paramTotal f.fir ≤ Anf.maxParamTotal :=
  Own.Plain.Certificate.admit_paramTotal (runFrontUnified_spec accepted).2.2.2.2.1

/-- `source_fir_retained_unified` for any source program `s` that the front's erased program
refines: the front from Lam on does not depend on how the source reads its inputs. -/
theorem source_fir_retained_unified_of {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f)
    {S : Type} [Lang (Nat × List Nat) S] (s : S) (hS : Sem.Refines s f.lam)
    (i : Nat × List Nat) (hi : f.Covered c i) :
    Sem.Behaviour.Refines
      (fun value logical => SourceArrFirWitness f.anf (Lang.obs (S := S) value) logical)
      (Lang.behaviour s i) (Lang.behaviour f.fir i) := by
  obtain ⟨_, _, anf, ⟨rawFir, fir, hsink⟩, _⟩ := runFrontUnified_spec accepted
  have front := Sem.RefinesOn.refines_trans hS (Recheck.anfOf_refines anf)
  have hraw := (lowerArr_retained fir i).refines (Lang.mono f.anf i) (Lang.mono rawFir i)
  have tail : Sem.Behaviour.Refines (ArrFirWitness f.anf)
      (Lang.behaviour f.anf i) (Lang.behaviour f.fir i) :=
    hsink ▸ (hraw.trans (Own.Plain.FirOpt.run_retained (A := cfg.copyGate) rawFir i)).mono
      fun _ _ ⟨_, hw, heq⟩ => heq ▸ hw
  exact ((front i hi).trans tail).mono fun _ _ ⟨value, observed, retained⟩ =>
    ⟨value, observed.symm, retained⟩

theorem source_fir_retained_unified {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P c ll = .ok f) (i : Nat × List Nat)
    (hi : f.Covered c i) :
    Sem.Behaviour.Refines
      (fun value logical => SourceArrFirWitness f.anf
        (Lang.obs (S := CheckedProgram) value) logical)
      (Lang.behaviour (⟨f.src, f.checked⟩ : CheckedProgram) i)
      (Lang.behaviour f.fir i) := by
  obtain ⟨_, ⟨st, erased⟩, _⟩ := runFrontUnified_spec accepted
  exact source_fir_retained_unified_of accepted _ (Lam.Erase.Proof.erase_refines erased) i hi

/-- Conditional viewed relation over `SourceArrFirWitness`. -/
def ViewedArrFirRel (f : Front) (root : Nat) (logical : Fir.Val) (observed : Option Obs) : Prop :=
  ∀ source, SourceArrFirWitness f.anf source logical →
    Result.Refines Eq (Sem.viewResult f.view root source) (.ok observed)

theorem erased_view_arr (f : Front) (root : Nat) : ViewedArrFirRel f root .erased none := by
  intro source witness
  have empty : source = none := witness.observations.symm
  subst source
  unfold Front.view treeViewOf Sem.viewResult
  dsimp only
  cases f.tys root with
  | none => exact .ok rfl
  | some _ => exact .stuck

/-- `source_view_refines_of_fir_unified` for any source program `s` that the front's erased
program refines, viewed through the front's view. -/
theorem source_view_refines_of_fir_unified_of {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    (model : Rt.Model) {S : Type} [Lang (Nat × List Nat) S] (s : S)
    (hS : Sem.Refines s f.lam)
    (physical : ∀ input : Nat × List Nat,
      Sem.Behaviour.Refines (ViewedArrFirRel f input.1)
        (Lang.behaviour f.fir input) (Lang.behaviour (f.loaded model) input)) :
    Sem.RefinesOn (f.Covered cert) (⟨s, f.view⟩ : Sem.Viewed S) (f.loaded model) := by
  intro input hi
  rw [Sem.Viewed.behaviour_eq]
  have composed :=
    (source_fir_retained_unified_of accepted s hS input hi).trans (physical input)
  change Sem.Behaviour.Refines Eq
    ((Lang.behaviour s input).then
      fun value => Sem.viewResult f.view input.1 (Lang.obs value))
    (Lang.behaviour (f.loaded model) input)
  generalize Lang.behaviour s input = sourceBehavior at composed ⊢
  generalize Lang.behaviour (f.loaded model) input = targetBehavior at composed ⊢
  cases composed with
  | terminates related =>
    obtain ⟨logical, witness, observed⟩ := related
    exact (observed _ witness).toBehaviour
  | diverges => exact .diverges
  | trap => exact .trap
  | stuck => exact .stuck
  | resource failure => exact .resource failure

theorem source_view_refines_of_fir_unified {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    (model : Rt.Model)
    (physical : ∀ input : Nat × List Nat,
      Sem.Behaviour.Refines (ViewedArrFirRel f input.1)
        (Lang.behaviour f.fir input) (Lang.behaviour (f.loaded model) input)) :
    Sem.RefinesOn (f.Covered cert) f.source (f.loaded model) := by
  obtain ⟨_, ⟨st, erased⟩, _⟩ := runFrontUnified_spec accepted
  exact source_view_refines_of_fir_unified_of accepted model _
    (Lam.Erase.Proof.erase_refines erased) physical

end FrontUnified

/-! ## Section 3: Unified Heap Readback (`ArrReturned.observe`) -/

section UnifiedReadback

private theorem unified_live_bounds {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {location refs : Nat} {mode : Own.OMode} {body : Own.Body}
    (cell : H.cell? location = some (.live refs mode body)) :
    ∃ slot ∈ slots, slot.kind = .live location ∧ addresses location = some slot.address ∧
      base.toNat ≤ slot.address.toNat ∧ slot.address.toNat + 8 ≤ limit.toNat := by
  obtain ⟨rfl, slot, hsm, hsk⟩ := ready.idle.placed location refs mode body cell
  obtain ⟨_, _, _, ha, _⟩ := ready.idle.slot_live slot hsm location hsk
  have hval := ready.idle.slot_valid slot hsm
  have hpos := ready.idle.slot_bytes_pos hsm
  have hbnd := ready.idle.bounds
  exact ⟨slot, hsm, hsk, ha, hval.2.2.2.2.1, by omega⟩

private theorem liveBefore_capacity_unified {H : Own.Heap} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {regionBytes : Nat}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (region : limit.toNat - base.toNat ≤ regionBytes) :
    Readback.liveBefore H H.size ≤ regionBytes / 8 := by
  have hbound : ∀ location ∈ Readback.liveLocations H H.size,
      Readback.addressIndex addresses base location < regionBytes / 8 := by
    intro location member
    obtain ⟨refs, mode, body, cell⟩ := Readback.liveAt_iff.mp (List.mem_filter.mp member).2
    obtain ⟨slot, _, _, ha, hlo, hhi⟩ := unified_live_bounds ready cell
    simp only [Readback.addressIndex, ha, Option.getD_some]
    omega
  have hinj : ∀ {left right : Nat},
      left ∈ Readback.liveLocations H H.size → right ∈ Readback.liveLocations H H.size →
      left ≠ right →
      Readback.addressIndex addresses base left ≠ Readback.addressIndex addresses base right := by
    intro left right hl hr hne
    obtain ⟨rl, ml, bl, cl⟩ := Readback.liveAt_iff.mp (List.mem_filter.mp hl).2
    obtain ⟨rr, mr, br, cr⟩ := Readback.liveAt_iff.mp (List.mem_filter.mp hr).2
    obtain ⟨sl, hsml, hskl, hal, hlol, _⟩ := unified_live_bounds ready cl
    obtain ⟨sr, hsmr, hskr, har, hlor, _⟩ := unified_live_bounds ready cr
    obtain ⟨il, hil, rfl⟩ := List.getElem_of_mem hsml
    obtain ⟨ir, hir, rfl⟩ := List.getElem_of_mem hsmr
    have hij : il ≠ ir := by
      intro heq; subst heq
      rw [hskl] at hskr; cases hskr; exact hne rfl
    have hdisj := ready.idle.slot_disjoint il ir slots[il] slots[ir]
      (List.getElem?_eq_getElem hil) (List.getElem?_eq_getElem hir) hij
    have hpl := ready.idle.slot_bytes_pos hsml
    have hpr := ready.idle.slot_bytes_pos hsmr
    simp only [Readback.addressIndex, hal, har, Option.getD_some]
    omega
  have distinct : ((Readback.liveLocations H H.size).map (Readback.addressIndex addresses base)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hl hr hn => hinj hl hr hn)
      (Readback.liveLocations_nodup H H.size)
  have subset : (Readback.liveLocations H H.size).map (Readback.addressIndex addresses base) ⊆
      List.range (regionBytes / 8) := by
    intro index member
    obtain ⟨location, live, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (hbound location live)
  simpa [Readback.liveBefore] using distinct.length_le_of_subset subset

/-- The logical values of a packed array cell's fields read back as the cell's raw values. -/
private theorem packed_readbackList {addresses : AddressMap} {H : Own.Heap} {fuel : Nat}
    {width : X86.Width} {fields : List Own.RVal} {xs : List Lir.Word}
    (related : Rt.Proof.ListRel (arrElemRel addresses (.packed width)) fields xs) :
    ∀ {logical : List Fir.Val}, Own.toFirList H fuel fields = some logical →
      Fir.readbackList logical = some (xs.map fun x => .nat x.toNat) := by
  induction related with
  | nil =>
    intro logical h
    simp only [Own.toFirList, Option.some.injEq] at h
    subst h
    rfl
  | @cons field x fields xs hfield _ ih =>
    intro logical h
    obtain ⟨n, rfl, hlt, rfl⟩ := hfield
    cases tail : Own.toFirList H fuel fields with
    | none => simp [Own.toFirList, Own.toFir, tail] at h
    | some rest =>
      simp only [Own.toFirList, Own.toFir, tail, Option.some.injEq] at h
      subst h
      have hle : 2 ^ width.bits ≤ 2 ^ 64 := by cases width <;> decide
      have hn : (UInt64.ofNat n).toNat = n := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hle)]
      simp [Fir.readbackList, Fir.readback, ih tail, hn]

private theorem readback_toFir_unified {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {table : List Lam.CtorInfo} {sig : Rt.Sig}
    {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatible : ArrHeapCtorOk (arrTablesOf P pairs) H) :
    ∀ fuel {ty : Rt.FoTy} {v : Own.RVal} {logical : Fir.Val} {source target : Obs} {w : Lir.Word},
      Own.toFir H fuel v = some logical →
      Readback.SourceTree table sig ty logical source target →
      valueWord addresses v = some w →
      Rt.readback sig fuel mem ty w = (Own.toFir H fuel v).bind Fir.readback := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v logical source target w hto tree hrep
    cases v with
    | loc _ => simp [Own.toFir] at hto
    | lit l =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree
      simpa [Own.toFir, Fir.readback] using Rt.readback_nat hrep
    | erased =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree
    | ctor0 c =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree with
      | ctor hkey _ hsig _ hforest =>
        cases hforest
        obtain ⟨harity, htag, rfl⟩ := Readback.ctor0_rep hrep
        have ht : c.tag < Rt.natLimit := Nat.lt_of_le_of_lt htag (by decide)
        simp [Rt.readback_ctor0 ht hsig, Own.toFir, Fir.readback, hkey, harity, Fir.readbackList]
      | arr hkey hforest =>
        cases hforest
        obtain ⟨_, htag, rfl⟩ := Readback.ctor0_rep hrep
        have ht : c.tag < Rt.natLimit := Nat.lt_of_le_of_lt htag (by decide)
        rw [Rt.readback_arr_odd (Rt.odd_word (Rt.ctor0Word_toNat ht)).1]
        simp [Own.toFir, Fir.readback, hkey, Fir.readbackList]
  | succ fuel ih =>
    intro ty v logical source target w hto tree hrep
    cases v with
    | lit l =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree
      simpa [Own.toFir, Fir.readback] using Rt.readback_nat hrep
    | erased =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree
    | ctor0 c =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree with
      | ctor hkey _ hsig _ hforest =>
        cases hforest
        obtain ⟨harity, htag, rfl⟩ := Readback.ctor0_rep hrep
        have ht : c.tag < Rt.natLimit := Nat.lt_of_le_of_lt htag (by decide)
        simp [Rt.readback_ctor0 ht hsig, Own.toFir, Fir.readback, hkey, harity, Fir.readbackList]
      | arr hkey hforest =>
        cases hforest
        obtain ⟨_, htag, rfl⟩ := Readback.ctor0_rep hrep
        have ht : c.tag < Rt.natLimit := Nat.lt_of_le_of_lt htag (by decide)
        rw [Rt.readback_arr_odd (Rt.odd_word (Rt.ctor0Word_toNat ht)).1]
        simp [Own.toFir, Fir.readback, hkey, Fir.readbackList]
    | loc location =>
      simp only [Own.toFir] at hto
      cases hcell : H.cell? location with
      | none => simp [hcell] at hto
      | some cell =>
        cases cell with
        | dead => simp [hcell] at hto
        | live refs mode body =>
          simp only [hcell, Option.map_eq_some_iff] at hto
          obtain ⟨fs, hfs, rfl⟩ := hto
          cases tree with
          | ctor hkey _ hsig _ forest =>
            have hneArr : body.ctor.key ≠ .arr := by rw [hkey]; intro h; cases h
            obtain ⟨_, slot, _, _, ha, _, physical⟩ := ready.idle.live_ctor hcell hneArr
            have hweq : slot.address = w := Option.some.inj (ha.symm.trans hrep)
            subst hweq
            have hsc : body.ctor.nscalar = 0 :=
              ((compatible location refs mode body hcell).nonArr_ctorOk hneArr).1.scanned
            obtain ⟨hcls, hn, ht⟩ := Rt.Rc.Gen.classOf_lt physical.layout
            have hr := physical.bounded
            unfold Rt.Rc.maxCount at hr
            have hlen : body.fields.length = body.ctor.nobj := by have := physical.arity; omega
            have hpos : 0 < body.ctor.nobj := by
              have := (Rt.Rc.Gen.layoutOf_bounds physical.layout).1; omega
            have hrel := Readback.toFirList_rel hfs
            have htyLen : _ = body.fields.length := forest.length.trans hrel.length.symm
            rw [Rt.Rc.readback_cell_header (Rt.Proof.cell_even physical.aligned)
              (Readback.live_header physical) (by omega) (by omega) (by omega) (by omega)
              hsig (htyLen.trans hlen) hpos]
            rw [Rt.Proof.fields_readback (H := H) (k := fuel) _ body.fields 0 htyLen fun j t u ht hu => ?_]
            · have len := Rt.Proof.toFirList_length hfs
              have arity : body.ctor.arity = body.fields.length := by
                simp only [Fir.CtorInfo.arity]; omega
              simp [Own.toFir, hcell, hfs, Fir.readback, hkey, len, arity]
            · obtain ⟨word, hvalW, hmemW⟩ := physical.scanned hu
                (by have := (List.getElem?_eq_some_iff.mp hu).1; omega)
              simp only [Nat.zero_add]
              have loaded : mem.read64? (slot.address + UInt64.ofNat (8 + 8 * j)) = .ok word :=
                hmemW.read64
              rw [loaded]
              obtain ⟨lf, hlf, htoF⟩ := hrel.get hu
              obtain ⟨sf, tf, subtree⟩ := forest.get j t lf ht hlf
              exact ih htoF subtree hvalW
          | @arr t _ _ _ _ hkey forest =>
            obtain ⟨_, slot, _, _, ha, _, hne, k, cap, xs, _, hac, hwords⟩ :=
              ready.idle.live_arrKey hcell hkey
            have hweq : slot.address = w := Option.some.inj (ha.symm.trans hrep)
            subst hweq
            have hrel := Readback.toFirList_rel hfs
            have hfsLen : fs.length = body.fields.length := Rt.Proof.toFirList_length hfs
            have hxlen : xs.length = body.fields.length := hwords.length_eq.symm
            have hsize : (UInt64.ofNat xs.length).toNat = xs.length := by
              have := hac.shell.payload_le
              have := hac.shell.fit
              have := hac.shell.size_le
              have : cap ≤ k.bytes * cap := Nat.le_mul_of_pos_left cap k.bytes_pos
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have htag := (k.header_fields hac.shell.cls_hi hac.shell.refs_pos hac.shell.refs_le).2.2.1
            have hk : Rt.arrayKindOfTag ((k.header slot.cls refs >>> 16) &&& 0xFFFF).toNat = some k := by
              rw [htag]; exact Rt.arrayKindOfTag_tag k
            have hs : mem.read64? (slot.address + 8) = .ok (UInt64.ofNat xs.length) :=
              hac.shell.size_word.read64
            rw [Rt.readback_arr_even (Rt.Proof.cell_even hac.shell.aligned) hac.shell.header_word.read64]
            cases k with
            | boxed =>
              rw [Rt.arrCell_boxed hk hs, hsize, hxlen]
              unfold Rt.wordElems
              rw [Rt.Proof.fields_readback (H := H) (k := fuel) _ body.fields 0 (by simp)
                fun j t' u ht hu => ?_]
              · simp [Own.toFir, hcell, hfs, Fir.readback, hkey]
              · have htt : t' = t := (List.mem_replicate.mp (List.mem_of_getElem? ht)).2
                subst htt
                obtain ⟨x, hx, hux⟩ := hwords.get hu
                obtain ⟨hjx, hxj⟩ := List.getElem?_eq_some_iff.mp hx
                have loaded : mem.read64? (slot.address +
                    UInt64.ofNat (Rt.Rc.Array.arrayPayloadOffset + 8 * j)) = .ok x := by
                  have hread := (hac.elems j hjx).toWordAt.read64
                  rw [hxj] at hread
                  change mem.read? .w64 _ = _
                  simpa [elemAddr, ElemKind.bytes, ElemKind.width, X86.Width.bytes] using hread
                simp only [Nat.zero_add]
                rw [loaded]
                obtain ⟨lf, hlf, htoF⟩ := hrel.get hu
                have hj : j < fs.length := (List.getElem?_eq_some_iff.mp hlf).1
                obtain ⟨_, _, subtree⟩ := forest.get j t' lf (by simp [hj]) hlf
                exact ih htoF subtree hux
            | packed width =>
              obtain ⟨x0, hx0, hr0⟩ := hwords.get (List.getElem?_eq_getElem hne)
              obtain ⟨n0, hn0, _, _⟩ := hr0
              obtain ⟨lf, hlf, htoF⟩ := hrel.get (List.getElem?_eq_getElem hne)
              rw [hn0] at htoF
              simp only [Own.toFir, Option.some.injEq] at htoF
              subst htoF
              have h0 : 0 < fs.length := (List.getElem?_eq_some_iff.mp hlf).1
              obtain ⟨_, _, subtree⟩ := forest.get 0 t _ (by simp [h0]) hlf
              cases subtree
              rw [Rt.arrCell_packed hk hs, hsize,
                Rt.packedElems_of_reads xs 0 fun i hi => ?_]
              · simp [Own.toFir, hcell, hfs, Fir.readback, hkey, packed_readbackList hwords hfs]
              · have hread := (hac.elems i hi).read
                rw [truncate_of_lt (hac.fits _ (List.getElem_mem hi))] at hread
                simpa [elemAddr, ElemKind.bytes, ElemKind.width] using hread

/-- Readback of a `Returned` value whose retained relation is the array-aware `ArrVR`. -/
theorem returned_observe_arr {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap} {originAddresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    (returned : Returned P pairs lp origin originAddresses external context base limit
      regionBytes logical)
    {A : Anf.Program} {sig : Rt.Sig} {ty : Rt.FoTy} {anfValue : Anf.Val}
    {source target : Obs} (related : Fir.Proof.ArrVR A anfValue logical)
    (observed : Fir.obsV logical = some source)
    (viewed : Readback.treeView A.ctors sig ty source = some target) :
    Rt.readback sig (regionBytes / 8) returned.memory ty returned.word = some target :=
  (Readback.source_readback_region (treeView_of_arrVR related observed viewed)
    returned.state.ready.idle.live (fun l r m b h => (returned.state.compatible l r m b h).1.scanned)
    returned.state.ready.idle.partition returned.state.ordered returned.state.extent
    returned.den returned.represented).2

/-- Unified-heap readback of an `ArrReturned` value matching `Returned.observe`. -/
theorem arrReturned_observe {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap} {originAddresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    (returned : ArrReturned P pairs lp origin originAddresses external context base limit
      regionBytes logical)
    {A : Anf.Program} {sig : Rt.Sig} {ty : Rt.FoTy} {anfValue : Anf.Val}
    {source target : Obs} (related : Fir.Proof.ArrVR A anfValue logical)
    (observed : Fir.obsV logical = some source)
    (viewed : Readback.treeView A.ctors sig ty source = some target) :
    Rt.readback sig (regionBytes / 8) returned.memory ty returned.word = some target := by
  have tree := treeView_of_arrVR related observed viewed
  have small := liveBefore_capacity_unified returned.state.ready returned.state.extent
  have exactValue : Own.toFir returned.heap (regionBytes / 8) returned.value = some logical :=
    Own.Proof.toFir_ext (Own.Proof.Ext.refl returned.heap) small
      (Readback.toFir_totalLive returned.state.ordered returned.den)
  rw [readback_toFir_unified returned.state.ready returned.state.compatible (regionBytes / 8)
    exactValue tree returned.represented, exactValue]
  exact tree.observations.2

theorem returned_view_arr {f : Front} {root : Nat} {logical : Fir.Val}
    {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)} {program : Lir.Program}
    {origin : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat}
    (returned : Returned P pairs program origin addresses external context base limit regionBytes logical)
    (entry : Rt.Entry) (typeEq : entry.ty = f.tys root) :
    ViewedArrFirRel f root logical
      (entry.observe (regionBytes / 8) [returned.word] returned.memory) := by
  intro source witness
  unfold Front.view treeViewOf Sem.viewResult Rt.Entry.observe
  rw [typeEq]
  dsimp only
  cases type : f.tys root with
  | none => exact .ok rfl
  | some pair =>
    obtain ⟨signature, ty⟩ := pair
    cases source with
    | none => exact .stuck
    | some source =>
      cases viewed : Readback.treeView f.anf.ctors signature ty source with
      | none => simp only [Option.bind_some, viewed, Option.map_none]; exact .stuck
      | some observed =>
        simp only [Option.bind_some, viewed, Option.map_some]
        obtain ⟨_, related, obsEq⟩ := witness.value
        exact .ok (returned_observe_arr returned related obsEq viewed).symm

theorem arrReturned_view {f : Front} {root : Nat} {logical : Fir.Val}
    {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)} {program : Lir.Program}
    {origin : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat}
    (returned : ArrReturned P pairs program origin addresses external context base limit regionBytes logical)
    (entry : Rt.Entry) (typeEq : entry.ty = f.tys root) :
    ViewedArrFirRel f root logical
      (entry.observe (regionBytes / 8) [returned.word] returned.memory) := by
  intro source witness
  unfold Front.view treeViewOf Sem.viewResult Rt.Entry.observe
  rw [typeEq]
  dsimp only
  cases type : f.tys root with
  | none => exact .ok rfl
  | some pair =>
    obtain ⟨signature, ty⟩ := pair
    cases source with
    | none => exact .stuck
    | some source =>
      cases viewed : Readback.treeView f.anf.ctors signature ty source with
      | none => simp only [Option.bind_some, viewed, Option.map_none]; exact .stuck
      | some observed =>
        simp only [Option.bind_some, viewed, Option.map_some]
        obtain ⟨_, related, obsEq⟩ := witness.value
        exact .ok (arrReturned_observe returned related obsEq viewed).symm

end UnifiedReadback

/-! ## Section 4: `ArrayPublic` & `lowerUnifiedAuto` Export Shape Lemmas -/

section UnifiedExports

private theorem arrConsumed_params {P : Cfg.Rc.Program} {layout : Layout} {L : Cfg.Rc.Raw.ArrLayout}
    {fn : Nat} {fd actual : Cfg.Fun} {uniqSets : Cfg.Rc.ArrayUniq.ProgramUniqSets}
    (accepted : Cfg.Rc.ArrayNative.consumeFunction P layout L fn fd uniqSets = .ok actual) :
    actual.params = fd.params := by
  have parts := arrConsume_function_parts accepted
  cases blocks : fd.blocks with
  | nil =>
    have empty : actual.blocks = [] := List.length_eq_zero_iff.mp (by simpa [blocks] using parts.2.2.2.2.1)
    simp [Cfg.Fun.params, blocks, empty]
  | cons block rest =>
    obtain ⟨body, _, first⟩ := parts.2.2.2.2.2 (show fd.blocks[0]? = some block by simp [blocks])
    have head : actual.blocks.head? = some { block with body } := by
      simpa only [List.head?_eq_getElem?] using first
    simp [Cfg.Fun.params, blocks, head]

private theorem arrAssembled_function {original : Rt.Lowered} {layout : Layout}
    {functions : List Lir.Func} {main f : Nat} {ll : ListLayout} {function : Lir.Func}
    (hlt : f < layout.sourceCount)
    (program : original.program =
      (Cfg.Rc.ArrayInline.finishProgram layout
        (Cfg.Rc.ArrayNative.rawProgram layout functions main ll)).splitCriticalEdges)
    (lookup : (Cfg.Rc.ArrayNative.rawProgram layout functions main ll).funcs[f]? = some function) :
    (Cfg.Rc.Public.Spec.assemble original layout).runtime.program.funcs[f]? =
      some (Cfg.Rc.ArrayInline.inlineFunc layout function).splitCriticalEdges := by
  have actual : original.program.funcs[f]? =
      some (Cfg.Rc.ArrayInline.inlineFunc layout function).splitCriticalEdges := by
    have hne : f ≠ layout.decProc := by
      simp only [Layout.decProc, Layout.incProc]; omega
    rw [program]
    simp [Lir.Program.splitCriticalEdges_eq, Cfg.Rc.ArrayInline.finishProgram_get_ne layout _ hne,
      Cfg.Rc.ArrayInline.inlineProgram_get_lt layout _ hlt, lookup]
  exact (Cfg.Rc.Public.Spec.assemble_existing original layout
    (Array.getElem?_eq_some_iff.mp actual).1).trans actual

theorem arr_public_root {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {r fn : Nat} {symbol : String} (root : lowered.runtime.roots[r]? = some (fn, symbol))
    (range : fn < P.base.size) :
    ∃ fd function, P.base.fun? fn = some fd ∧
      lowered.runtime.program.funcs[fn]? = some function ∧
      function.conv = .sysvExport symbol ∧ function.params.length = fd.params.length ∧
      fn ≠ lowered.runtime.init ∧ fn ≠ lowered.drop := by
  obtain ⟨original, native, rfl, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, functions, _, _, _, _, _, _, _, _, _, _, consuming, lowering, length, program,
    init, _, _, roots, _⟩ := arrayInline_lowerNative_parts native
  obtain ⟨fd, actual, fdLookup, consumed, actualLookup⟩ := arrConsumeAll_entry consuming range
  obtain ⟨actual', function, actualLookup', loweredFunction, functionLookup⟩ :=
    (functionsRaw_spec lowering).2 (i := fn) (f := fn) (by simp [range])
  have equal : actual' = actual := Option.some.inj (actualLookup'.symm.trans actualLookup)
  subst actual'
  have convention : Rt.Proof.convOf (Cfg.Rc.Native.Spec.rootsOf config P) fn = .sysvExport symbol := by
    have member : (fn, symbol) ∈ Cfg.Rc.Native.Spec.rootsOf config P := by
      rw [← roots]
      exact List.mem_of_getElem? root
    have found := Rt.Proof.lookup_dedup
      (P.base.exports.zipIdx.map fun (f, i) =>
        (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))) member
    change (Cfg.Rc.Native.Spec.rootsOf config P).lookup fn = some symbol at found
    simp only [Rt.Proof.convOf, found]
  obtain ⟨params, conv⟩ := functionRaw_params loweredFunction
  have hltFn : fn < functions.length := by omega
  let instFuncs := Cfg.Rc.PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) functions
  let instFn := Cfg.Rc.PtrEq.instrumentAt (layoutOf P) (arrPtrEqPlan F borrows) fn function
  have hinstLen : instFuncs.length = P.base.size := by
    rw [Cfg.Rc.PtrEq.instrumentFuncs_length]; exact length
  have hinstLkp : instFuncs[fn]? = some instFn := by
    simp only [instFuncs, Cfg.Rc.PtrEq.instrumentFuncs_getElem?, functionLookup, Option.map_some, instFn]
  have hinstParams : instFn.params = function.params := by
    simp only [instFn, Cfg.Rc.PtrEq.instrumentAt]
    cases Cfg.Rc.PtrEq.lookupEntry (arrPtrEqPlan F borrows) fn <;> simp [Cfg.Rc.PtrEq.instrumentFunc]
  have hinstConv : instFn.conv = function.conv := by
    simp only [instFn, Cfg.Rc.PtrEq.instrumentAt]
    cases Cfg.Rc.PtrEq.lookupEntry (arrPtrEqPlan F borrows) fn <;> simp [Cfg.Rc.PtrEq.instrumentFunc]
  have raw : (Cfg.Rc.ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs[fn]? = some instFn := by
    simp only [Cfg.Rc.ArrayNative.rawProgram, List.getElem?_toArray, List.append_assoc,
      List.getElem?_append_left (show fn < instFuncs.length by omega)]
    exact hinstLkp
  have final := arrAssembled_function range program raw
  have hpc := Cfg.Rc.ArrayInline.inlineFunc_params_conv (layoutOf P) instFn
  refine ⟨fd, (Cfg.Rc.ArrayInline.inlineFunc (layoutOf P) instFn).splitCriticalEdges, fdLookup, final, ?_, ?_, ?_, ?_⟩
  · exact (Rt.Proof.split_params_conv _).2.trans (hpc.2.trans (hinstConv.trans (conv.trans convention)))
  · have hcp : actual.params = fd.params := arrConsumed_params consumed
    rw [(Rt.Proof.split_params_conv _).1, hpc.1, hinstParams]
    exact params.trans (congrArg List.length hcp)
  · change fn ≠ original.init
    rw [init]
    simp only [layoutOf, Layout.init, Layout.incProc]
    omega
  · change fn ≠ original.program.funcs.size
    have splitLookup : original.program.funcs[fn]? =
        some (Cfg.Rc.ArrayInline.inlineFunc (layoutOf P) instFn).splitCriticalEdges := by
      have hne : fn ≠ (layoutOf P).decProc := by
        simp only [layoutOf, Layout.decProc, Layout.incProc]; omega
      rw [program]
      simp only [Lir.Program.splitCriticalEdges_eq, Array.getElem?_map,
        Cfg.Rc.ArrayInline.finishProgram_get_ne (layoutOf P) _ hne,
        Cfg.Rc.ArrayInline.inlineProgram_get_lt (layoutOf P) _ range]
      change ((Cfg.Rc.ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs[fn]?.map _).map _ = _
      rw [raw]; rfl
    exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp splitLookup).1

theorem arr_public_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ function, lowered.runtime.program.funcs[lowered.runtime.init]? = some function ∧
      function.conv = .sysvExport Rt.Procs.initSymbol ∧ function.params.length = 2 ∧
      lowered.runtime.init ≠ lowered.drop := by
  obtain ⟨original, native, rfl, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, functions, _, _, _, _, _, _, _, _, _, _, _, _, length, program,
    init, _⟩ := arrayInline_lowerNative_parts native
  have hinit := arr_accepted_init accepted
  have hinstLen : (Cfg.Rc.PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) functions).length =
      (layoutOf P).sourceCount := by
    rw [Cfg.Rc.PtrEq.instrumentFuncs_length]; exact length
  generalize Cfg.Rc.PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) functions = instFuncs at program hinstLen
  have hltRaw : (layoutOf P).init <
      (Cfg.Rc.ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs.size := by
    simp only [Cfg.Rc.ArrayNative.rawProgram, Cfg.Rc.ArrayNative.wrappers,
      Cfg.Rc.ArrayNative.procedures, Cfg.Rc.ArrayNative.arrayProcs,
      Layout.init, Layout.incProc, List.size_toArray,
      List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_zipIdx]
    omega
  have hltInit : original.init < original.program.funcs.size := by
    rw [program, init, Lir.Program.splitCriticalEdges_eq]
    simpa using hltRaw
  exact ⟨Rt.Procs.cxInit, hinit, rfl, rfl, Nat.ne_of_lt hltInit⟩

theorem arr_public_roots {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    lowered.runtime.roots.map Prod.fst = P.base.exports := by
  obtain ⟨original, native, rfl, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, functions, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, roots, _⟩ :=
    arrayInline_lowerNative_parts native
  change original.roots.map Prod.fst = _
  rw [roots]
  simp [Cfg.Rc.Native.Spec.rootsOf, List.map_map, Function.comp_def]

theorem unified_public_root {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered)
    {r fn : Nat} {symbol : String} (root : lowered.runtime.roots[r]? = some (fn, symbol))
    (range : fn < P.base.size) :
    ∃ fd function, P.base.fun? fn = some fd ∧
      lowered.runtime.program.funcs[fn]? = some function ∧
      function.conv = .sysvExport symbol ∧ function.params.length = fd.params.length ∧
      fn ≠ lowered.runtime.init ∧ fn ≠ lowered.drop := by
  obtain ⟨original, horig, rfl⟩ := Cfg.Rc.Public.lowerUnifiedAuto_ok accepted
  obtain ⟨fd, function, hfd, hfun, hconv, hparams, hinit, hdrop⟩ := arr_public_root horig root range
  exact ⟨fd, function, hfd, Cfg.Rc.Public.Lowered.stub_get_sysvExport hfun hconv, hconv, hparams,
    hinit, hdrop⟩

theorem unified_public_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ function, lowered.runtime.program.funcs[lowered.runtime.init]? = some function ∧
      function.conv = .sysvExport Rt.Procs.initSymbol ∧ function.params.length = 2 ∧
      lowered.runtime.init ≠ lowered.drop := by
  obtain ⟨original, horig, rfl⟩ := Cfg.Rc.Public.lowerUnifiedAuto_ok accepted
  obtain ⟨function, hfun, hconv, hparams, hne⟩ := arr_public_init horig
  exact ⟨function, Cfg.Rc.Public.Lowered.stub_get_sysvExport hfun hconv, hconv, hparams, hne⟩

theorem unified_public_roots {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered) :
    lowered.runtime.roots.map Prod.fst = P.base.exports := by
  obtain ⟨original, horig, rfl⟩ := Cfg.Rc.Public.lowerUnifiedAuto_ok accepted
  have roots := arr_public_roots horig
  exact roots

theorem loaded_root_shape_unified {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f) :
    f.lowered.roots.map Prod.fst = f.fir.exports := by
  obtain ⟨_, _, _, _, _, generated, _, _, hlow⟩ := runFrontUnified_spec accepted
  exact (unified_public_roots hlow).trans (Cfg.Rc.generate_exports generated)

/-- The plain-RC lowering of an accepted front is `Public.Lowered.stub` of an accepted
`ArrayPublic.lower`. -/
theorem runFrontUnified_original {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f) :
    ∃ original, Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
        f.own.borrows f.own.uniqs ll = .ok original ∧
      (⟨f.lowered, f.drop⟩ : Cfg.Rc.Public.Lowered) =
        original.stub f.fir ⟨f.cfg.base.size, f.cfg.base.ctors.filter (fun c => c.arity > 0)⟩ :=
  Cfg.Rc.Public.lowerUnifiedAuto_ok (runFrontUnified_spec accepted).2.2.2.2.2.2.2.2

theorem runFrontUnified_stub {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original) :
    f.lowered = (original.stub f.fir
      ⟨f.cfg.base.size, f.cfg.base.ctors.filter (fun c => c.arity > 0)⟩).runtime := by
  obtain ⟨other, hother, heq⟩ := runFrontUnified_original accepted
  have same : original = other := Except.ok.inj (horig.symm.trans hother)
  subst same
  exact congrArg Cfg.Rc.Public.Lowered.runtime heq

/-- Every exported source function is a `.sysvExport` function of the unstubbed program. -/
theorem runFrontUnified_export_sysv {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original)
    {fn : Nat} (exported : fn ∈ f.fir.exports) :
    ∃ G sym, original.runtime.program.funcs[fn]? = some G ∧ G.conv = .sysvExport sym := by
  obtain ⟨_, _, _, _, _, generated, _, _, _⟩ := runFrontUnified_spec accepted
  have hexp : fn ∈ original.runtime.roots.map Prod.fst := by
    rw [arr_public_roots horig, Cfg.Rc.generate_exports generated]
    exact exported
  obtain ⟨⟨fn', sym⟩, hmem, rfl⟩ := List.mem_map.1 hexp
  obtain ⟨r, hr⟩ := List.getElem?_of_mem hmem
  have range : fn' < f.cfg.base.size :=
    runFrontUnified_exports_lt accepted fn'
      (by rw [Cfg.Rc.generate_exports generated]; exact exported)
  obtain ⟨_, G, _, hG, hc, _⟩ := arr_public_root horig hr range
  exact ⟨G, sym, hG, hc⟩

/-- From an exported source function, the stubbed program evaluates exactly like the unstubbed
one. -/
theorem runFrontUnified_eval_export {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original)
    {fn : Nat} (exported : fn ∈ f.fir.exports)
    (k : Nat) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval { f.lowered.program with main := fn } k args mem ctx =
      Lir.eval { original.runtime.program with main := fn } k args mem ctx := by
  obtain ⟨G, sym, hG, hc⟩ := runFrontUnified_export_sysv accepted horig exported
  rw [runFrontUnified_stub accepted horig]
  exact Cfg.Rc.Public.Lowered.stub_eval_sysvExport hG hc k args mem ctx

/-- From `cx_init`, the stubbed program evaluates exactly like the unstubbed one. -/
theorem runFrontUnified_eval_init {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original)
    (k : Nat) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval { f.lowered.program with main := f.lowered.init } k args mem ctx =
      Lir.eval { original.runtime.program with main := original.runtime.init } k args mem ctx := by
  obtain ⟨G, hG, hc, _, _⟩ := arr_public_init horig
  rw [runFrontUnified_stub accepted horig]
  exact Cfg.Rc.Public.Lowered.stub_eval_sysvExport hG hc k args mem ctx

/-- A simulation into the unstubbed program from an exported source function is one into the
stubbed program. -/
theorem runFrontUnified_sim_export {α : Type}
    {R : α → (List Lir.Word × X86.Memory) → Prop} {clockMap : Nat → Nat} {source : Nat → Result α}
    {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original)
    {fn : Nat} (exported : fn ∈ f.fir.exports)
    {args : List Lir.Word} {mem : X86.Memory} {ctx : Lir.Word}
    (h : Sim R clockMap source
      (fun clock => Lir.eval { original.runtime.program with main := fn } clock args mem ctx)) :
    Sim R clockMap source
      (fun clock => Lir.eval { f.lowered.program with main := fn } clock args mem ctx) := by
  have heq : (fun clock => Lir.eval { f.lowered.program with main := fn } clock args mem ctx) =
      fun clock => Lir.eval { original.runtime.program with main := fn } clock args mem ctx :=
    funext fun k => runFrontUnified_eval_export accepted horig exported k args mem ctx
  rw [heq]
  exact h

end UnifiedExports

/-! ## Section 5: Unified Front-to-LIR Loaded Simulation -/

section UnifiedLoaded

private theorem arrHeapState_numeric_roots {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses mem external [] context base bump limit
      regionBytes slots lists) (vs : List Own.RVal) (hnonloc : ∀ v ∈ vs, ∀ l, v ≠ .loc l) :
    ArrHeapState P pairs H addresses mem external vs context base bump limit
      regionBytes slots lists := by
  have hext : Own.Rc.holdRoots external [] = Own.Rc.holdRoots external vs := by
    funext k
    have h0 : Own.Rc.refsIn k vs = 0 := Own.Plain.refsIn_zero_of_avoid (fun v hv => hnonloc v hv k)
    simp [Own.Rc.holdRoots, Own.Rc.refsIn, h0]
  exact ⟨heap.ready.congr_external hext, heap.ordered, heap.compatible, heap.extent⟩

/-- Clock scaling function for unified loaded calls: `Cfg.Rc.ArrayInline.arrInlineEntryClock` of
the program `ArrayPublic.lower` built (`original`), before `Public.Lowered.stub`. The stub pass
evaluates exactly like it from every entry, so the bound carries over unchanged. -/
def unifiedEntryClock (F : Fir.Program) (regionBytes : Nat) (original : Cfg.Rc.Public.Lowered) : Nat → Nat :=
  arrPtrEqEntryClock F regionBytes original.runtime.program

theorem unifiedEntryClock_pos (F : Fir.Program) (regionBytes : Nat)
    (original : Cfg.Rc.Public.Lowered) (k : Nat) :
    0 < unifiedEntryClock F regionBytes original k :=
  arrPtrEqEntryClock_pos F regionBytes original.runtime.program k

theorem loaded_call_sim_unified {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f) {model : Rt.Model}
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original)
    (region : Rt.Proof.RegionOk model.ctx model.size)
    (readable : Rt.Proof.LirRegion model.mem model.ctx model.size)
    (root fn : Nat) {sourceFunction : Fir.Fun}
    (sourceLookup : f.fir.fun? fn = some sourceFunction)
    (exported : fn ∈ f.fir.exports)
    (numbers : List Nat) (arity : numbers.length = sourceFunction.params.length) :
    Sim (ViewedArrFirRel f root) (unifiedEntryClock f.fir model.size.toNat original)
      (fun clock => Fir.run f.fir clock fn (Fir.litArgs numbers))
      (fun clock => (f.loaded model).call
        { fn, params := sourceFunction.params.length, ty := f.tys root } numbers clock) := by
  let entry : Rt.Entry := { fn, params := sourceFunction.params.length, ty := f.tys root }
  cases encoded : Rt.natWords numbers with
  | none =>
    refine Sim.ofEq (Sim.to_resource .natOverflow) (fun _ => rfl) ?_
    intro clock; simp only [Rt.Loaded.call, encoded]
  | some words =>
    unfold unifiedEntryClock
    have harrPub := horig
    obtain ⟨_, pairs, functions, admission, _⟩ := ArrCodeAdmission.of_public harrPub
    obtain ⟨left, initialized, base, limit, init, _, emptyHeap⟩ :=
      arr_public_init_heap harrPub pairs (budget := model.budget) region readable
    obtain ⟨den, balance, represented, compatible⟩ :=
      numeric_inputs (P := f.cfg) pairs encoded
    have arrCompat : ∀ v ∈ Own.litArgs numbers, ArrValueCtorOk (arrTablesOf f.cfg pairs) v := by
      intro v hv
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv
      trivial
    have hselMem : ∀ (bs : List Bool) (vs : List Own.RVal) (v : Own.RVal),
        v ∈ Own.Plain.selectOwnedVals bs vs → v ∈ vs := by
      intro bs
      induction bs with
      | nil => intro vs v hv; simpa [Own.Plain.selectOwnedVals] using hv
      | cons b bs ih =>
        intro vs v hv
        cases vs with
        | nil => cases hv
        | cons u us =>
          cases b with
          | true => exact List.mem_cons_of_mem _ (ih us v hv)
          | false =>
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih us v hv')
    have hselNonLoc : ∀ v ∈ Own.Plain.selectOwnedVals (f.own.borrows.getD fn []) (Own.litArgs numbers),
        ∀ l, v ≠ .loc l := by
      intro v hv l
      have hm : v ∈ Own.litArgs numbers := hselMem _ _ v hv
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hm
      intro h; cases h
    have heap := arrHeapState_numeric_roots emptyHeap _ hselNonLoc
    have simulation := arr_public_entry_eval_sim admission harrPub exported sourceLookup den
      (numeric_selectOwned_balance _ numbers balance)
      (fun v hv => numeric_selectBorrowed_reachable {} _ _ numbers v hv)
      (fun v hv => numeric_selectUnique_uniq f.fir.ctors {} _ _ _ _ numbers v hv)
      represented arrCompat
      (fun v hv => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv; exact .atom rfl rfl)
      (by simpa only [Own.litArgs, List.length_map] using arity)
      heap
    have observed := simulation.map_right fun output =>
      entry.observe model.fuel output.1 output.2
    refine Sim.ofEq (observed.mono ?_) (fun _ => rfl) ?_
    · rintro logical observation ⟨output, retained, rfl⟩
      obtain ⟨returned, rfl⟩ := retained
      exact arrReturned_view returned entry rfl
    · intro clock
      simp only [Front.loaded, Rt.Loaded.ofLowered, Rt.Loaded.call, encoded,
        runFrontUnified_eval_init accepted horig, runFrontUnified_eval_export accepted horig exported]
      rw [init clock, Result.bind_ok]

theorem loaded_run_sim_unified {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f) {model : Rt.Model}
    {original : Cfg.Rc.Public.Lowered}
    (horig : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok original)
    (region : Rt.Proof.RegionOk model.ctx model.size)
    (readable : Rt.Proof.LirRegion model.mem model.ctx model.size)
    (input : Nat × List Nat) :
    Sim (ViewedArrFirRel f input.1) (unifiedEntryClock f.fir model.size.toNat original)
      (Fir.firRun f.fir input) ((f.loaded model).run input) := by
  obtain ⟨root, numbers⟩ := input
  change Sim (ViewedArrFirRel f root) (unifiedEntryClock f.fir model.size.toNat original) (Fir.firRun f.fir (root, numbers))
    (fun clock => Rt.Loaded.run (f.loaded model) (root, numbers) clock)
  obtain ⟨_, _, _, _, _, hgen, checked, _, _⟩ := runFrontUnified_spec accepted
  unfold Fir.firRun
  cases rootLookup : f.fir.exports[root]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some fn =>
    simp only
    cases sourceLookup : f.fir.fun? fn with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some source =>
      have range := Cfg.Rc.checkScopedProgramAuto_dense checked sourceLookup
      obtain ⟨target, table, targetLookup, _, actual, body, actualLookup, _, lowering, _, _⟩ :=
        Cfg.Rc.generate_entry hgen range
      have same : actual = source := Option.some.inj (actualLookup.symm.trans sourceLookup)
      subst actual
      have mapped : (f.lowered.roots[root]?).map Prod.fst = some fn := by
        rw [← List.getElem?_map, loaded_root_shape_unified accepted]
        exact rootLookup
      obtain ⟨⟨fn', name⟩, loweredRoot, sameFn⟩ := Option.map_eq_some_iff.mp mapped
      simp only at sameFn
      subst fn'
      have entry : (f.loaded model).entries[root]? =
          some { fn := fn, params := source.params.length, ty := f.tys root } := by
        change (Rt.entriesOf f.cfg.base f.lowered.roots f.tys)[root]? = _
        rw [Rt.entriesOf_get, loweredRoot]
        simp [targetLookup, lowering, Cfg.Rc.lowerFunction_params]
      simp only [Rt.Loaded.run, entry]
      by_cases exactArity : numbers.length = source.params.length
      · simp only [Sem.entryRun, exactArity, ↓reduceIte]
        exact loaded_call_sim_unified accepted horig region readable root fn sourceLookup
          (List.mem_of_getElem? rootLookup) numbers exactArity
      · by_cases underapplied : numbers.length < source.params.length
        · simp only [Sem.entryRun, exactArity, underapplied, ↓reduceIte]
          by_cases empty : numbers = []
          · simp only [empty, ↓reduceIte]
            exact Sim.okConst (erased_view_arr f root)
          · simp only [empty, ↓reduceIte]
            exact Sim.laterConst (f := unifiedEntryClock f.fir model.size.toNat original) (erased_view_arr f root)
              (fun k h => absurd h (Nat.ne_of_gt (unifiedEntryClock_pos f.fir model.size.toNat original k)))
        · simp only [Sem.entryRun, exactArity, underapplied, ↓reduceIte]
          exact Sim.bindStuck (g := fun _ _ => .stuck)
            (loaded_call_sim_unified accepted horig region readable root fn sourceLookup
              (List.mem_of_getElem? rootLookup)
              (numbers.take source.params.length) (by simp only [List.length_take]; omega))
            (fun _ _ _ => rfl)

theorem loaded_run_refines_unified {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f) {model : Rt.Model}
    (region : Rt.Proof.RegionOk model.ctx model.size)
    (readable : Rt.Proof.LirRegion model.mem model.ctx model.size)
    (input : Nat × List Nat) :
    Sem.Behaviour.Refines (ViewedArrFirRel f input.1)
      (Lang.behaviour f.fir input) (Lang.behaviour (f.loaded model) input) := by
  obtain ⟨original, horig, _⟩ := runFrontUnified_original accepted
  exact Sem.Sim.refines (Lang.mono f.fir input) (Lang.mono (f.loaded model) input)
    (loaded_run_sim_unified accepted horig region readable input)

theorem front_refines_lir_unified {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f) {model : Rt.Model}
    (region : Rt.Proof.RegionOk model.ctx model.size)
    (readable : Rt.Proof.LirRegion model.mem model.ctx model.size) :
    Sem.RefinesOn (f.Covered cert) f.source (f.loaded model) :=
  source_view_refines_of_fir_unified accepted model
    (loaded_run_refines_unified accepted region readable)

/-- `front_refines_lir_unified` for any source program `s` that the front's erased program
refines, viewed through the front's view. -/
theorem front_refines_lir_unified_of {cfg : Config} {P : Src.Program} {cert : Cert}
    {ll : ListLayout} {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    {model : Rt.Model} (region : Rt.Proof.RegionOk model.ctx model.size)
    (readable : Rt.Proof.LirRegion model.mem model.ctx model.size)
    {S : Type} [Lang (Nat × List Nat) S] (s : S) (hS : Sem.Refines s f.lam) :
    Sem.RefinesOn (f.Covered cert) (⟨s, f.view⟩ : Sem.Viewed S) (f.loaded model) :=
  source_view_refines_of_fir_unified_of accepted model s hS
    (loaded_run_refines_unified accepted region readable)

end UnifiedLoaded

/-! ## Section 6: Unified Backend Simulation (`back_refinesUnified_at`) -/

section UnifiedBack

def emittedConfigUnified (cfg : Config) (f : Front) (c : Recheck.Cert) : Backend.Config :=
  { Recheck.backendConfig (finalConfig cfg f) f.lowered
      ((f.src.roots.head?.map (·.1)).getD default) c with
    reps := f.reps, env := f.envUnified (Recheck.replayEnv (finalConfig cfg f) c) }

theorem runUnified_parts {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a) :
    runFrontUnified cfg P c ll = .ok a.front ∧ ∃ xv : Xv.VProgram, ∃ xl : Xv.LProgram,
      Xv.Select.selectFor cfg.isa a.front.lowered.program = .ok xv ∧
      Xv.Validate.run (a.front.envUnified (Recheck.replayEnv cfg c.base)) xv c.base.alloc = .ok xl ∧
      Backend.emit xl (emittedConfigUnified cfg a.front c.base) = .ok a.backend ∧
      Backend.SymbolsApart a.backend := by
  unfold runUnified at accepted
  cases hf : runFrontUnified cfg P c ll with
  | error e => rw [hf] at accepted; cases accepted
  | ok f =>
    rw [hf] at accepted
    simp only [bind, Except.bind, Except.mapError] at accepted
    cases hs : Xv.Select.selectFor cfg.isa f.lowered.program with
    | error e => simp [hs] at accepted
    | ok xv =>
      simp only [hs] at accepted
      have hrenv : Recheck.replayEnv
          { cfg with provenance := some (cfg.provenance.getD
              (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) } c.base =
          Recheck.replayEnv cfg c.base := rfl
      rw [hrenv] at accepted
      cases hv : Xv.Validate.program (f.envUnified (Recheck.replayEnv cfg c.base)) xv c.base.alloc with
      | error e => simp [hv] at accepted
      | ok u =>
        simp only [hv] at accepted
        cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
        | error e => simp [ha] at accepted
        | ok xl =>
          simp only [ha] at accepted
          cases hl : Backend.lay xl (emittedConfigUnified cfg f c.base) with
          | error e =>
            have hl' : Backend.lay xl
                { Recheck.backendConfig (finalConfig cfg f) f.lowered
                    ((f.src.roots.head?.map (·.1)).getD default) c.base with
                  reps := f.reps, env := f.envUnified (Recheck.replayEnv cfg c.base) } = .error e := hl
            simp only [finalConfig] at hl'
            rw [hl'] at accepted; cases accepted
          | ok tuple =>
            obtain ⟨stacked, program, exports⟩ := tuple
            have hl' : Backend.lay xl
                { Recheck.backendConfig (finalConfig cfg f) f.lowered
                    ((f.src.roots.head?.map (·.1)).getD default) c.base with
                  reps := f.reps, env := f.envUnified (Recheck.replayEnv cfg c.base) } = .ok (stacked, program, exports) := hl
            simp only [finalConfig] at hl'
            rw [hl'] at accepted
            simp only at accepted
            cases hsym : Recheck.checkSymbols stacked.exports with
            | error e => simp [hsym] at accepted
            | ok _ =>
              simp only [hsym] at accepted
              cases hfin : Backend.finish xl.main stacked program exports
                  (cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) with
              | error e => simp [hfin] at accepted
              | ok backend =>
                simp only [hfin, pure, Except.pure, Except.ok.injEq] at accepted
                subst a
                refine ⟨rfl, xv, xl, hs, ?_, ?_, ?_⟩
                · unfold Xv.Validate.run; rw [hv]; exact ha
                · have checked : Backend.checkSymbols stacked.exports = .ok () := by
                    unfold Recheck.checkSymbols at hsym
                    unfold Backend.checkSymbols
                    split at hsym
                    · rename_i absent
                      simp only [Recheck.sharedSymbol?] at absent
                      rw [absent]; rfl
                    · cases hsym
                  exact Backend.emit_of_lay_finish rfl hl checked hfin
                · have apart := Recheck.checkSymbols_ok hsym
                  have equality := Recheck.finish_stacked hfin
                  show (backend.stacked.exports.map (·.symbol)).Nodup
                  rw [equality]
                  exact apart

theorem runUnified_root {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a)
    {xv : Xv.VProgram} {xl : Xv.LProgram}
    (selected : Xv.Select.selectFor cfg.isa a.front.lowered.program = .ok xv)
    (validated : Xv.Validate.run (a.front.envUnified (Recheck.replayEnv cfg c.base)) xv c.base.alloc = .ok xl)
    {r fn : Nat} {symbol : String} (root : a.front.lowered.roots[r]? = some (fn, symbol)) :
    ∃ xf, xl.funcs[fn]? = some xf ∧ xf.conv = .sysvExport symbol ∧
      xf.params.length = Recheck.cfgParams a.front.cfg.base fn ∧
      fn ≠ a.front.lowered.init ∧ fn ≠ a.front.drop ∧
      (emittedConfigUnified cfg a.front c.base).reps fn = none := by
  have front := (runUnified_parts accepted).1
  have hlow := (runFrontUnified_spec front).2.2.2.2.2.2.2.2
  have member : fn ∈ a.front.cfg.base.exports := by
    rw [← unified_public_roots hlow]
    exact List.mem_map.mpr ⟨(fn, symbol), List.mem_of_getElem? root, rfl⟩
  obtain ⟨fd, function, fdLookup, functionLookup, convention, params, notInit, notDrop⟩ :=
    unified_public_root hlow root (runFrontUnified_exports_lt front fn member)
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ := Backend.xl_funcFor selected validated functionLookup
  refine ⟨xf, xfLookup, xfConv.trans convention, ?_, notInit, notDrop, ?_⟩
  · rw [xfParams, params]; simp [Recheck.cfgParams, fdLookup]
  · simp [emittedConfigUnified, Front.reps, Cfg.Rc.Public.Lowered.reps,
      Rt.Lowered.reps, notDrop, notInit]

theorem runUnified_init {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a)
    {xv : Xv.VProgram} {xl : Xv.LProgram}
    (selected : Xv.Select.selectFor cfg.isa a.front.lowered.program = .ok xv)
    (validated : Xv.Validate.run (a.front.envUnified (Recheck.replayEnv cfg c.base)) xv c.base.alloc = .ok xl) :
    ∃ xf, xl.funcs[a.front.lowered.init]? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 ∧
      (emittedConfigUnified cfg a.front c.base).reps a.front.lowered.init = some [.word, .word] := by
  have hlow := (runFrontUnified_spec (runUnified_parts accepted).1).2.2.2.2.2.2.2.2
  obtain ⟨function, lookup, convention, params, notDrop⟩ := unified_public_init hlow
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ := Backend.xl_funcFor selected validated lookup
  refine ⟨xf, xfLookup, xfConv.trans convention, xfParams.trans params, ?_⟩
  simp [emittedConfigUnified, Front.reps, Cfg.Rc.Public.Lowered.reps, Rt.Lowered.reps, notDrop]

theorem unified_init_heap {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered)
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized := by
  obtain ⟨original, horig, rfl⟩ := Cfg.Rc.Public.lowerUnifiedAuto_ok accepted
  obtain ⟨left, initialized, _, _, hinit, hpost, _⟩ :=
    arr_public_init_heap horig [] (budget := budget) region readable
  obtain ⟨function, hfun, hconv, _, _⟩ := arr_public_init horig
  exact ⟨left, initialized, fun clock =>
    (Cfg.Rc.Public.Lowered.stub_eval_sysvExport hfun hconv clock _ _ _).trans (hinit clock), hpost⟩

private theorem rootsOf_finalConfig_unified (cfg : Config) (f : Front)
    (rows : List (Nat × (Ixon.Address × Src.CId) × Fir.FunId × (Lir.FunId × String))) :
    Recheck.rootsOf (finalConfig cfg f) f.src f.cfg.base f.lowered rows =
      Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨i, ⟨address, constant⟩, fn, ⟨loweredFn, symbol⟩⟩ := row
    simp only [Recheck.rootsOf]
    rw [ih]
    rfl

/-- The artifact's actual declared root rows for `runUnified`. -/
theorem runUnified_roots {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a) :
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg.base a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.base.exports.zip a.front.lowered.roots))) := by
  unfold runUnified at accepted
  cases hf : runFrontUnified cfg P c ll with
  | error e => rw [hf] at accepted; cases accepted
  | ok f =>
    rw [hf] at accepted
    simp only [bind, Except.bind, Except.mapError] at accepted
    cases hs : Xv.Select.selectFor cfg.isa f.lowered.program with
    | error e => simp [hs] at accepted
    | ok xv =>
      simp only [hs] at accepted
      have hrenv : Recheck.replayEnv
          { cfg with provenance := some (cfg.provenance.getD
              (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) } c.base =
          Recheck.replayEnv cfg c.base := rfl
      rw [hrenv] at accepted
      cases hv : Xv.Validate.program (f.envUnified (Recheck.replayEnv cfg c.base)) xv c.base.alloc with
      | error e => simp [hv] at accepted
      | ok u =>
        simp only [hv] at accepted
        cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
        | error e => simp [ha] at accepted
        | ok xl =>
          simp only [ha] at accepted
          cases hl : Backend.lay xl (emittedConfigUnified cfg f c.base) with
          | error e =>
            have hl' : Backend.lay xl
                { Recheck.backendConfig (finalConfig cfg f) f.lowered
                    ((f.src.roots.head?.map (·.1)).getD default) c.base with
                  reps := f.reps, env := f.envUnified (Recheck.replayEnv cfg c.base) } = .error e := hl
            simp only [finalConfig] at hl'
            rw [hl'] at accepted; cases accepted
          | ok tuple =>
            obtain ⟨stacked, program, exports⟩ := tuple
            have hl' : Backend.lay xl
                { Recheck.backendConfig (finalConfig cfg f) f.lowered
                    ((f.src.roots.head?.map (·.1)).getD default) c.base with
                  reps := f.reps, env := f.envUnified (Recheck.replayEnv cfg c.base) } = .ok (stacked, program, exports) := hl
            simp only [finalConfig] at hl'
            rw [hl'] at accepted
            simp only at accepted
            cases hsym : Recheck.checkSymbols stacked.exports with
            | error e => simp [hsym] at accepted
            | ok _ =>
              simp only [hsym] at accepted
              cases hfin : Backend.finish xl.main stacked program exports
                  (cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) with
              | error e => simp [hfin] at accepted
              | ok backend =>
                simp only [hfin, pure, Except.pure, Except.ok.injEq] at accepted
                subst a
                exact rootsOf_finalConfig_unified cfg f _

/-- The artifact's root list and the loaded language name the same physical
entry, parameter count and source-discovered readback type (`runUnified`). -/
theorem roots_entry_unified {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a) (model : Rt.Model)
    {index : Nat} {root : Root} (entry : a.roots[index]? = some root) :
    (a.front.loaded model).entries[index]? =
      some { fn := root.fn, params := root.params, ty := root.ty } := by
  rw [runUnified_roots accepted] at entry
  obtain ⟨j, address, constant, fx, fn, symbol, row, rootFn, rootParams, rootType⟩ :=
    Recheck.rootsOf_get entry
  simp only [List.getElem?_zip_eq_some] at row
  obtain ⟨_, source, exported, lowered⟩ := row
  have shape := unified_public_roots (runFrontUnified_spec (runUnified_parts accepted).1).2.2.2.2.2.2.2.2
  have equal : fn = fx := by
    have same := congrArg (·[index]?) shape
    simp only [List.getElem?_map, lowered, exported, Option.map_some, Option.some.injEq] at same
    exact same
  subst fx
  simp only [Front.loaded, Rt.Loaded.ofLowered, Rt.entriesOf_get, lowered,
    Option.map_some, Option.some.injEq, Rt.Entry.mk.injEq]
  refine ⟨rootFn.symm, by rw [rootParams]; rfl, ?_⟩
  simp only [Front.tys, source, Option.bind_some, rootType]

theorem call_sim_linked_unified_at {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnified cfg P c ll = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size)
    {s : Driver.Site} (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {r fn : Nat} {sym : String} (hr : a.front.lowered.roots[r]? = some (fn, sym))
    (ns : List Nat) (hns : ns.length = cfgParams a.front.cfg.base fn) :
    Sim Eq (fun k => (a.blocks + 1) * (2 * k + 1))
      (fun k => (a.front.loaded (model D)).call (entryOf a r fn) ns k)
      (fun k => (a.linkedAt D s).call (rootOf a r fn sym) ns k) := by
  obtain ⟨hf, xv, xl, hs, hv, he, hapart⟩ := runUnified_parts h
  have hlow := (runFrontUnified_spec hf).2.2.2.2.2.2.2.2
  have hshape := unified_public_roots hlow
  obtain ⟨left, mem', hinit, hpost⟩ :=
    unified_init_heap hlow (budget := D.budget) (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  obtain ⟨xi, hxi, hxic, hxip, initReps⟩ := runUnified_init h hs hv
  obtain ⟨xf, hxf, hxfc, hxfp, hfn, notDrop, rootReps⟩ := runUnified_root h hs hv hr
  have hlen5 : ns.length ≤ 5 := by
    rw [hns]
    have hex : a.front.cfg.base.exports[r]? = some fn := by
      rw [← hshape, List.getElem?_map]
      show Option.map _ a.front.lowered.roots[r]? = _
      rw [hr]; rfl
    exact runFrontUnified_params hf hex
  let bcfg := emittedConfigUnified cfg a.front c.base
  have hv' : Xv.Validate.run bcfg.env xv c.base.alloc = .ok xl := hv
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { xl with main := a.front.lowered.init } bcfg.reps core₀ D.ret [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { xl with main := a.front.lowered.init } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, show bcfg.reps a.front.lowered.init = some [.word, .word] from initReps, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { xl with main := a.front.lowered.init } bcfg.reps) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, show bcfg.reps a.front.lowered.init = some [.word, .word] from initReps, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := Backend.call_sim_exportFor hs hv' he hapart hxi hxic [D.size, D.budget] D.lirMem D.ctx core₀ D.base D.ret
    D.flags hinv₀ hD.retOut
  have hinit' : ∀ k, Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget] D.lirMem D.ctx =
      .ok ([left], mem') := hinit
  have hreps : mainReps { xl with main := fn } bcfg.reps = List.replicate ns.length .nat := by
    show mainReps { xl with main := fn } bcfg.reps = _
    simp only [mainReps, hxf, Xv.Stacking.exportReps,
      show bcfg.reps fn = none from rootReps, Option.getD_none]
    rw [hxfp, hns]
  have hbase : ∀ (wv : X86.Word) (m : X86.Memory), Lifted Backend.StackFinal ([left], mem') (wv, m) →
      Xv.Stacking.Proof.EntryBase ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes) (D.withSite s).ret mem'
        (D.withSite s).ctx := by
    intro wv m hl
    obtain ⟨-, hbytes⟩ := lifted_final hl
    have hr' : mem'.readable = (D.withSite s).inLir := hpost.readable
    have hw' : mem'.writable = (D.withSite s).inLir := hpost.writable
    refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
      (fun x hx => (hbytes x (.inl (by rw [hr']; exact hx))).symm)
    show m.bytes (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
    rw [hbytes _ (.inl (hpost.budget.readable i hi))]
    exact hpost.budget.bytes i hi
  have hmono : ∀ v : X86.Word × X86.Memory, Sem.ClockMono (fun k => ((a.linkedAt D s).rootCall (rootOf a r fn sym) ns
      v.2.bytes k).map fun v' => (a.linked D).observe (rootOf a r fn sym) v'.1 v'.2) :=
    fun _ => Sem.ClockMono.bind (call_mono _ _ _ _ _) fun _ => Sem.ClockMono.const _
  cases hws : Rt.natWords ns with
  | some ws =>
    obtain ⟨hwsEq, hlt⟩ := natWords_eq hws
    have h64 : ns.all (· < 2 ^ 64) = true := List.all_eq_true.2 fun n hn => by
      have := hlt n hn; simp only [decide_eq_true_eq]; omega
    refine Sim.ofEq (c₁ := fun k => (Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k [D.size, D.budget]
        D.lirMem D.ctx).bind fun v => (Lir.eval { a.front.lowered.program with main := fn } k ws v.2 D.ctx).map fun v' =>
          (entryOf a r fn).observe (model D).fuel v'.1 v'.2)
      (c₂ := fun k => ((a.linked D).initCall k).bind fun v =>
        ((a.linkedAt D s).rootCall (rootOf a r fn sym) ns v.2.bytes k).map
          fun v' => (a.linked D).observe (rootOf a r fn sym) v'.1 v'.2)
      ?_ (fun k => by simp [Rt.Loaded.call, hws, Front.loaded, Rt.Loaded.ofLowered, model]; rfl)
      (fun k => by rw [X86.LinkedAt.call, ite_eq_left h64] <;> rfl)
    refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmono fun ⟨wv, m⟩ hl => ?_
    have hinv : EntryInv { xl with main := fn } bcfg.reps ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
        (D.withSite s).ret ws mem' D.ctx :=
      { toEntryBase := hbase wv m hl
        args := by rw [hreps, X86.Driver.wrapperArgs_nat hlen5, hwsEq]
        fit := by rw [hreps]; exact (X86.Driver.argsFit_nat hlen5 (fun n hn => by have := hlt n hn; omega) _).2 hlt }
    have hsim₁ := (Backend.call_sim_exportFor hs hv' he hapart hxf hxfc ws mem' D.ctx _ (D.withSite s).base
      (D.withSite s).ret (D.withSite s).flags hinv hsite.retOut).and_source
        (P := fun v => Lir.SamePerms mem' v.2) fun k v hk => Lir.eval_perms hk
    refine hsim₁.map_eq fun v w hvw => ?_
    obtain ⟨hlift, hperm⟩ := hvw
    have hperm' : Lir.SamePerms D.lirMem v.2 := ⟨hperm.1.trans hpost.readable, hperm.2.trans hpost.writable⟩
    exact observe_eq rfl (a.linked D) rfl hlift hperm'
  | none =>
    obtain ⟨n, hn, hbig⟩ := natWords_none hws
    have hsrc : ∀ k, (a.front.loaded (model D)).call (entryOf a r fn) ns k =
        .resource .natOverflow := fun k => by simp [Rt.Loaded.call, hws]
    refine Sim.ofEq (c₁ := fun _ => .resource .natOverflow) ?_ hsrc (fun _ => rfl)
    by_cases h64 : ns.all (· < 2 ^ 64) = true
    · have h64' : ∀ n ∈ ns, n < 2 ^ 64 := fun n hn => by simpa using List.all_eq_true.1 h64 n hn
      have hcall : ∀ k, (a.linkedAt D s).call (rootOf a r fn sym) ns k =
          ((a.linked D).initCall k).bind fun v =>
            ((a.linkedAt D s).rootCall (rootOf a r fn sym) ns v.2.bytes k).map
              fun v' => (a.linked D).observe (rootOf a r fn sym) v'.1 v'.2 :=
        fun k => by rw [X86.LinkedAt.call, ite_eq_left h64] <;> rfl
      obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
      rw [hinit'] at hr₀
      change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
      generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
      cases hr₀ with
      | resource fl => exact Sim.of_eventually_resource (k₀ := k₀) (fl := fl) (by rw [hcall, hb₀]; rfl)
      | ok hl =>
        rename_i w
        obtain ⟨wv, m⟩ := w
        have hbig' : ¬Xv.Stacking.Proof.ArgsFit (mainReps { xl with main := fn } bcfg.reps)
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
        have hroot : (a.linkedAt D s).rootCall (rootOf a r fn sym) ns m.bytes
            (max k₀ k₁) = .resource .natOverflow := by
          show call a.backend.object sym (D.withSite s).base ((D.withSite s).core (ns.map UInt64.ofNat) m.bytes)
            (D.withSite s).flags (max k₀ k₁) = _
          rw [call_mono _ _ _ _ _ (Nat.le_max_right _ _) (by rw [hk₁]; simp)]
          exact hk₁
        rw [hcall, hi, Result.bind_ok, hroot]
        rfl
    · exact Sim.of_eventually_resource (k₀ := 0) (fl := .natOverflow) (by simp [X86.LinkedAt.call, h64])

theorem back_refinesUnified_at {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnified cfg P c ll = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size)
    {s : Driver.Site} (hsite : (D.withSite s).Ok a.backend.encoded.text.size) :
    Sem.Refines (a.front.loaded (model D)) (a.linkedAt D s) := by
  refine Sem.Refines.of_sim (R := Eq) (fun _ _ h => h) fun ⟨r, ns⟩ => ⟨fun k => (a.blocks + 1) * (2 * k + 1), ?_⟩
  show Sim Eq _ ((a.front.loaded (model D)).run (r, ns)) ((a.linkedAt D s).run (r, ns))
  unfold Rt.Loaded.run X86.LinkedAt.run
  have hl : (a.front.loaded (model D)).entries[r]? = (a.front.lowered.roots[r]?).map fun p => entryOf a r p.1 := by
    simp only [Front.loaded, Rt.Loaded.ofLowered, Rt.entriesOf_get]; rfl
  have hlr : (a.linkedAt D s).linked.roots[r]? = (a.front.lowered.roots[r]?).map fun p => rootOf a r p.1 p.2 := by
    simp only [Artifact.linkedAt, Artifact.linked, Artifact.linkedRoots, List.getElem?_map, List.getElem?_zipIdx]
    cases a.front.lowered.roots[r]? <;> simp [rootOf, Front.tys] <;> rfl
  simp only [hl, hlr]
  cases hr : a.front.lowered.roots[r]? with
  | none => exact Sim.of_stuck
  | some p =>
    obtain ⟨fn, sym⟩ := p
    simp only [Option.map_some]
    have hcs : ∀ ns' : List Nat, ns'.length = cfgParams a.front.cfg.base fn → _ :=
      fun ns' hns' => call_sim_linked_unified_at h hD hsite hr ns' hns'
    show Sim Eq _ (fun k => Sem.entryRun (cfgParams a.front.cfg.base fn) none ((a.front.loaded (model D)).call (entryOf a r fn)) ns k)
      (fun k => Sem.entryRun (cfgParams a.front.cfg.base fn) none ((a.linkedAt D s).call (rootOf a r fn sym)) ns k)
    unfold Sem.entryRun
    by_cases he : ns.length = cfgParams a.front.cfg.base fn
    · simp only [he, ↓reduceIte]; exact hcs ns he
    · by_cases hlt : ns.length < cfgParams a.front.cfg.base fn
      · simp only [he, hlt, ↓reduceIte]
        by_cases hn : ns = []
        · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
        · simp only [hn, ↓reduceIte]
          exact Sim.laterConst rfl fun k hk => absurd hk (Nat.mul_ne_zero (by omega) (by omega))
      · simp only [he, hlt, ↓reduceIte]
        exact Sim.bindStuck (hcs (ns.take (cfgParams a.front.cfg.base fn)) (by simp only [List.length_take]; omega))
          fun _ _ _ => rfl

theorem back_refinesUnified {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnified cfg P c ll = .ok a) {D : Driver}
    (hD : D.Ok a.backend.encoded.text.size) :
    Sem.Refines (a.front.loaded (model D)) (a.linked D) :=
  back_refinesUnified_at h hD (s := D.site) hD

end UnifiedBack

/-! ## Section 7: Top-Level `RcReplay.soundUnified` Theorems -/

section TopUnified

variable {cfg : Config} {P : Src.Program} {cert : Cert} {ll : ListLayout} {artifact : Artifact}

theorem object_refinesUnified (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size) :
    Sem.RefinesOn (artifact.front.Covered cert) artifact.front.source (artifact.linked driver) :=
  (front_refines_lir_unified (runUnified_parts accepted).1 (model := Recheck.model driver)
    (X86.Driver.regionOk valid) (X86.Driver.lirRegion valid)).trans_refines
    (back_refinesUnified accepted valid)

/-- `object_refinesUnified` for any source program `s` that the front's erased program refines,
viewed through the front's view. -/
theorem object_refinesUnified_of (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    {S : Type} [Lang (Nat × List Nat) S] (s : S) (hS : Sem.Refines s artifact.front.lam) :
    Sem.RefinesOn (artifact.front.Covered cert) (⟨s, artifact.front.view⟩ : Sem.Viewed S)
      (artifact.linked driver) :=
  (front_refines_lir_unified_of (runUnified_parts accepted).1 (model := Recheck.model driver)
    (X86.Driver.regionOk valid) (X86.Driver.lirRegion valid) s hS).trans_refines
    (back_refinesUnified accepted valid)

theorem object_refinesUnified_traced (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size) :
    Sem.TRefinesOn (artifact.front.Covered cert) artifact.front.source (artifact.linked driver) :=
  Sem.RefinesOn.ofPure (object_refinesUnified accepted driver valid)

theorem driver_exists_unified (accepted : runUnified cfg P cert ll = .ok artifact) :
    ∃ driver : X86.Driver, driver.Ok artifact.backend.encoded.text.size := by
  obtain ⟨_, _, _, _, _, emitted, _⟩ := runUnified_parts accepted
  obtain ⟨_, emitted⟩ := Backend.emit_parts emitted
  apply X86.Driver.exists_ok
  rw [← emitted.encoded, emitted.stream.textLength]
  exact emitted.stream.textBound

/-- **Complete end-to-end soundness, safety, and divergence for unified certified RC replay**
(`runUnified`, covering both array-free programs and all 12/12 `Src.ArrOp`s including boxed
`ofList` and `toList`). -/
theorem soundUnified (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    (input : Nat × List Nat) (covered : artifact.front.Covered cert input) :
    (∀ clock output, Lang.run (artifact.linked driver) input clock = .ok output →
      (∃ sourceClock value,
        Lang.run (⟨artifact.front.src, artifact.front.checked⟩ : CheckedProgram)
          input sourceClock = .ok value ∧
        artifact.front.view input.1 (Lang.obs value) = some output) ∨ artifact.front.GoesWrong input) ∧
    (¬ artifact.front.GoesWrong input →
      ∀ clock, ¬ (Lang.run (artifact.linked driver) input clock).GoesWrong) ∧
    ((∀ clock, Lang.run (⟨artifact.front.src, artifact.front.checked⟩ : CheckedProgram)
        input clock = .timeout) →
      (∀ clock, Lang.run (artifact.linked driver) input clock = .timeout) ∨
        ∃ clock resource, Lang.run (artifact.linked driver) input clock = .resource resource) :=
  have refinement := object_refinesUnified accepted driver valid
  ⟨fun _ _ success => Front.sound_of refinement covered success,
    fun safe clock => Front.safe_of refinement covered safe clock,
    fun diverging => Front.diverges_of refinement covered diverging⟩

theorem object_refinesUnified_at (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    (s : X86.Driver.Site) (validAt : (driver.withSite s).Ok artifact.backend.encoded.text.size) :
    Sem.RefinesOn (artifact.front.Covered cert) artifact.front.source (artifact.linkedAt driver s) :=
  (front_refines_lir_unified (runUnified_parts accepted).1 (model := Recheck.model driver)
    (X86.Driver.regionOk valid) (X86.Driver.lirRegion valid)).trans_refines
    (back_refinesUnified_at accepted valid validAt)

theorem soundUnified_at (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    (s : X86.Driver.Site) (validAt : (driver.withSite s).Ok artifact.backend.encoded.text.size)
    (input : Nat × List Nat) (covered : artifact.front.Covered cert input) :
    (∀ clock output, Lang.run (artifact.linkedAt driver s) input clock = .ok output →
      (∃ sourceClock value,
        Lang.run (⟨artifact.front.src, artifact.front.checked⟩ : CheckedProgram)
          input sourceClock = .ok value ∧
        artifact.front.view input.1 (Lang.obs value) = some output) ∨ artifact.front.GoesWrong input) ∧
    (¬ artifact.front.GoesWrong input →
      ∀ clock, ¬ (Lang.run (artifact.linkedAt driver s) input clock).GoesWrong) ∧
    ((∀ clock, Lang.run (⟨artifact.front.src, artifact.front.checked⟩ : CheckedProgram)
        input clock = .timeout) →
      (∀ clock, Lang.run (artifact.linkedAt driver s) input clock = .timeout) ∨
        ∃ clock resource, Lang.run (artifact.linkedAt driver s) input clock = .resource resource) :=
  have refinement := object_refinesUnified_at accepted driver valid s validAt
  ⟨fun _ _ success => Front.sound_of refinement covered success,
    fun safe clock => Front.safe_of refinement covered safe clock,
    fun diverging => Front.diverges_of refinement covered diverging⟩

theorem compile_sound_linkedUnified (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    {input : Nat × List Nat} (covered : artifact.front.Covered cert input) {clock : Nat}
    {output : Option Obs} (success : Lang.run (artifact.linked driver) input clock = .ok output) :
    (∃ sourceClock value,
      Lang.run (⟨artifact.front.src, artifact.front.checked⟩ : CheckedProgram)
        input sourceClock = .ok value ∧ artifact.front.view input.1 (Lang.obs value) = some output) ∨
      artifact.front.GoesWrong input :=
  (soundUnified accepted driver valid input covered).1 clock output success

theorem compile_safe_linkedUnified (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    {input : Nat × List Nat} (covered : artifact.front.Covered cert input)
    (safe : ¬ artifact.front.GoesWrong input) (clock : Nat) :
    ¬ (Lang.run (artifact.linked driver) input clock).GoesWrong :=
  (soundUnified accepted driver valid input covered).2.1 safe clock

theorem compile_diverges_linkedUnified (accepted : runUnified cfg P cert ll = .ok artifact)
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size)
    {input : Nat × List Nat} (covered : artifact.front.Covered cert input)
    (diverging : ∀ clock, Lang.run (⟨artifact.front.src, artifact.front.checked⟩ : CheckedProgram)
      input clock = .timeout) :
    (∀ clock, Lang.run (artifact.linked driver) input clock = .timeout) ∨
      ∃ clock resource, Lang.run (artifact.linked driver) input clock = .resource resource :=
  (soundUnified accepted driver valid input covered).2.2 diverging

theorem runUnified_front {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a) :
    Recheck.front cfg P c.base = .ok (a.front.src, a.front.checked) :=
  (runFrontUnified_spec (runUnified_parts accepted).1).1

end TopUnified

end IxCC.Recheck.RcReplay
