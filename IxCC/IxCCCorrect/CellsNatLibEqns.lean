import IxCCCorrect.NatEntryRoot
import IxCCCorrect.GroundShape
import IxCC.Recheck.NatLib
import IxCC.Recheck.Proof.RootShape
import IxCC.Recheck.Proof.StructuredFront
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Cfg.Rc.Proof.NatCells.BoxRun
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryEntry

/-!
# Grounding and front-end bridge to `Cells.NatLibEqns` (`IxCCCorrect.CellsNatLibEqns`)

Derives `IxCC.Cfg.Rc.Proof.Array.Cells.NatLibEqns F slow` for the counted-cells front pipeline
(`Lam.erase` → `Recheck.anfOf` → `Fir.lowerArr` → `Own.Plain.FirOpt.runRaw` / `run` →
`Cfg.Rc.NatCells.Box.run` → `Own.Plain.plainLowerFir`), given:
* `Recheck.NatLib.slowChecked` (slow entry indexing and arity agreement);
* `groundNatEntries` (`IxCC.Ground.Pipeline`) and a kernel model `M : Model V k.acc.env`;
* per-entry arity, safety, and canonical result shape (`NatLibEntriesOk`), discharged either from
  `SrcShape.certOkT` + per-entry `noTrap` (`natLibEntriesOk_of_shapeT`) or from scalar
  `SrcShape.certOk` (`natLibEntriesOk_of_shape`).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Grounding
open IxCC.Sem (Obs Result Lang Sim Behaviour)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Recheck.RcReplay (ArrFirWitness SourceArrFirWitness lowerArr_retained)
open IxCC.Cfg.Rc.Proof.Array.Cells (NatLibEqns)

universe u

/-! ## Section 1: `Box.run` table preservation -/

private theorem boxRun_go_tables : ∀ (fuel : Nat) (P : Fir.Program),
    (Cfg.Rc.NatCells.Box.run.go fuel P).exports = P.exports ∧
    (Cfg.Rc.NatCells.Box.run.go fuel P).ctors = P.ctors ∧
    (Cfg.Rc.NatCells.Box.run.go fuel P).known = P.known
  | 0, _ => ⟨rfl, rfl, rfl⟩
  | fuel + 1, P => by
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · obtain ⟨he, hc, hk⟩ := boxRun_go_tables fuel
        (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1)
      refine ⟨he.trans (Own.Plain.AlphaRename.run_exports _),
        hc.trans (Own.Plain.AlphaRename.run_ctors _),
        hk.trans (Own.Plain.AlphaRename.run_known _)⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem boxRun_exports (P : Fir.Program) :
    (Cfg.Rc.NatCells.Box.run P).exports = P.exports :=
  (boxRun_go_tables 4 P).1

theorem boxRun_ctors (P : Fir.Program) :
    (Cfg.Rc.NatCells.Box.run P).ctors = P.ctors :=
  (boxRun_go_tables 4 P).2.1

theorem boxRun_known (P : Fir.Program) :
    (Cfg.Rc.NatCells.Box.run P).known = P.known :=
  (boxRun_go_tables 4 P).2.2

/-! ## Section 2: `NatLib.slow` and `NatLib.slowChecked` indexing & arity -/

private theorem list_find?_eq_some_idx {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, xs.find? p = some a →
      ∃ j : Nat, xs[j]? = some a ∧ p a = true
  | [], _, h => by simp at h
  | x :: rest, a, h => by
    simp only [List.find?] at h
    cases hp : p x with
    | true =>
      simp only [hp] at h
      cases h
      exact ⟨0, rfl, hp⟩
    | false =>
      simp only [hp] at h
      obtain ⟨j, hj, hpa⟩ := list_find?_eq_some_idx h
      exact ⟨j + 1, hj, hpa⟩

private theorem list_getElem?_zip_eq_some {α β : Type} :
    ∀ {xs : List α} {ys : List β} {j : Nat} {a : α} {b : β},
      (xs.zip ys)[j]? = some (a, b) → xs[j]? = some a ∧ ys[j]? = some b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, 0, a, b, h => by
    simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ :: xs, _ :: ys, j + 1, a, b, h => by
    simp only [List.zip_cons_cons, List.getElem?_cons_succ] at h ⊢
    exact list_getElem?_zip_eq_some (xs := xs) (ys := ys) (j := j) h

/-- Unpack `(Recheck.NatLib.slow E exports nUser).entry op = some g` into the entry index `j`. -/
theorem natLib_slow_entry_inv {E : List Recheck.NatLib.Entry} {exports : List Fir.FunId}
    {nUser : Nat} {op : Lam.Prim} {g : Fir.FunId}
    (h : (Recheck.NatLib.slow E exports nUser).entry op = some g) :
    ∃ j ent, E[j]? = some ent ∧ ent.op = op ∧ exports[nUser + j]? = some g := by
  unfold Recheck.NatLib.slow at h
  dsimp only at h
  obtain ⟨⟨ent, g'⟩, hfind, hmap⟩ := Option.map_eq_some_iff.mp h
  subst hmap
  obtain ⟨j, hj, hpred⟩ := list_find?_eq_some_idx hfind
  obtain ⟨hE, hdrop⟩ := list_getElem?_zip_eq_some hj
  rw [List.getElem?_drop] at hdrop
  exact ⟨j, ent, hE, beq_iff_eq.mp hpred, hdrop⟩

/-- Every slow entry returned by `Recheck.NatLib.slow E exports nUser` is in `exports`. -/
theorem natLib_slow_exported {E : List Recheck.NatLib.Entry} {exports : List Fir.FunId}
    {nUser : Nat} {op : Lam.Prim} {g : Fir.FunId}
    (h : (Recheck.NatLib.slow E exports nUser).entry op = some g) : g ∈ exports := by
  obtain ⟨_, -, -, -, hg⟩ := natLib_slow_entry_inv h
  exact List.mem_of_getElem? hg

/-- `Recheck.NatLib.abiRefusal F slow = none` gives exact arity matching for every slow `Nat`
entry. -/
theorem natLib_abiRefusal_none_arity {F : Fir.Program} {slow : Rt.NatCells.NatSlow}
    (habi : Recheck.NatLib.abiRefusal F slow = none) {op : Lam.Prim}
    (hop : op ∈ Rt.NatCells.natPrims) {g : Fir.FunId} (hg : slow.entry op = some g) :
    ∃ fd, F.fun? g = some fd ∧ fd.params.length = op.arity := by
  unfold Recheck.NatLib.abiRefusal at habi
  have hnone := List.findSome?_eq_none_iff.mp habi op hop
  rw [hg] at hnone
  simp only [Option.bind_some] at hnone
  split at hnone
  · rename_i heq
    have hmap := beq_iff_eq.mp heq
    obtain ⟨fd, hfd, hlen⟩ := Option.map_eq_some_iff.mp hmap
    exact ⟨fd, hfd, hlen⟩
  · cases hnone

/-- Unpack `Recheck.NatLib.slowChecked F E nUser diags = .ok slow`. -/
theorem natLib_slowChecked_spec {F : Fir.Program} {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow}
    (h : Recheck.NatLib.slowChecked F E nUser diags = .ok slow) :
    slow = Recheck.NatLib.slow E F.exports nUser ∧
      Recheck.NatLib.abiRefusal F slow = none := by
  unfold Recheck.NatLib.slowChecked at h
  dsimp only at h
  cases habi : Recheck.NatLib.abiRefusal F (Recheck.NatLib.slow E F.exports nUser) with
  | some m => simp [habi, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | none =>
    simp only [habi] at h
    cases hmis : Recheck.NatLib.missing F (F.exports.take nUser)
        (Recheck.NatLib.slow E F.exports nUser) with
    | some op => simp [hmis, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [hmis, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, habi⟩

/-- Attached entries sit at root indices `P0.roots.length + j` in `Recheck.NatLib.attach P0 E`. -/
theorem natLib_attach_root_at {P P0 : Src.Program} {E : List Recheck.NatLib.Entry}
    (hroots : P.roots = (Recheck.NatLib.attach P0 E).roots) {j : Nat}
    {ent : Recheck.NatLib.Entry} (hE : E[j]? = some ent) :
    ∃ addr, P.roots[P0.roots.length + j]? = some (addr, ent.entry) := by
  rw [hroots]
  simp only [Recheck.NatLib.attach]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, List.getElem?_map, hE, Option.map_some]
  exact ⟨P0.addr ent.entry, rfl⟩

/-! ## Section 3: `Fir` value inversion from `obsV` and `ArrVR` -/

theorem natPrim_not_arr {op : Lam.Prim} (h : op ∈ Rt.NatCells.natPrims) : op.isArr = false := by
  simp only [Rt.NatCells.natPrims, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fir_natArgs_lits (ns : List Nat) : Fir.natArgs (Fir.Descent.lits ns) = some ns := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    simp only [Fir.Descent.lits, List.map_cons, Fir.natArgs] at ih ⊢
    rw [ih]
    rfl

/-- Unpack `Fir.primResult F op (lits ns) = .ok v` for a `Nat` primitive `op`. -/
theorem primResult_natPrim_ok_inv {F : Fir.Program} {op : Lam.Prim}
    (hop : op ∈ Rt.NatCells.natPrims) {ns : List Nat} {v : Fir.Val}
    (h : Fir.primResult F op (Fir.Descent.lits ns) = .ok v) :
    (∃ n, op.sem ns = some (.nat n) ∧ v = .lit (.nat n)) ∨
    (∃ b, op.sem ns = some (.bool b) ∧ Fir.boolVal F b = some v) := by
  unfold Fir.primResult at h
  rw [fir_natArgs_lits] at h
  dsimp only at h
  cases hs : op.sem ns with
  | none =>
    rw [hs] at h
    dsimp only at h
    rw [Fir.arrResult_of_not_arr (natPrim_not_arr hop)] at h
    cases h
  | some r =>
    rw [hs] at h
    cases r with
    | nat n =>
      cases h
      exact .inl ⟨n, rfl, rfl⟩
    | bool b =>
      dsimp only at h
      cases hb : Fir.boolVal F b with
      | none => rw [hb] at h; cases h
      | some w =>
        rw [hb] at h
        cases h
        exact .inr ⟨b, rfl, hb⟩

/-- The only `Fir.Val` whose `obsV` is `some (.nat n)` is `.lit (.nat n)`. -/
theorem fir_obsV_nat_inv {w : Fir.Val} {n : Nat} (h : Fir.obsV w = some (.nat n)) :
    w = .lit (.nat n) := by
  cases w with
  | lit l =>
    cases l with
    | nat m => simp only [Fir.obsV, Option.some.injEq, Obs.nat.injEq] at h; rw [h]
    | str _ => simp [Fir.obsV] at h
  | ctor c fs =>
    simp only [Fir.obsV] at h
    cases hk : c.key with
    | src cid =>
      rw [hk] at h
      obtain ⟨os, _, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
    | arr =>
      rw [hk] at h
      obtain ⟨os, _, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
    | clo _ _ => rw [hk] at h; cases h
  | erased => simp [Fir.obsV] at h

/-- A `Fir.Val` related by `ArrVR` whose `obsV` is a nullary constructor `some (.ctor cid [])`
equals `.ctor cInfo []` where `F.ctorInfo? (.src cid) = some cInfo`. -/
theorem fir_arrVR_ctor_nil_inv {A : Anf.Program} {F : Fir.Program} (hct : F.ctors = A.ctors)
    {av : Anf.Val} {w : Fir.Val} {cid : Src.CId} {cInfo : Fir.CtorInfo}
    (hvr : Fir.Proof.ArrVR A av w) (hobs : Fir.obsV w = some (.ctor cid []))
    (hinfo : F.ctorInfo? (.src cid) = some cInfo) :
    w = .ctor cInfo [] := by
  match hvr with
  | .lit l => cases l <;> simp [Fir.obsV] at hobs
  | .box => simp [Fir.obsV] at hobs
  | .arr _ =>
    simp only [Fir.obsV, Fir.arrInfo] at hobs
    obtain ⟨os, _, heq⟩ := Option.map_eq_some_iff.mp hobs
    cases heq
  | .con (c := key) (info := info) (ws := ws) _ row _ _ =>
    have hkey := Fir.Proof.ofKey_key row
    cases key with
    | clo _ _ => simp [Fir.obsV, hkey] at hobs
    | arr =>
      simp only [Fir.obsV, hkey] at hobs
      obtain ⟨os, _, heq⟩ := Option.map_eq_some_iff.mp hobs
      cases heq
    | src cid' =>
      simp only [Fir.obsV, hkey] at hobs
      obtain ⟨os, hos, heq⟩ := Option.map_eq_some_iff.mp hobs
      cases heq
      have hws : ws = [] := by
        cases ws with
        | nil => rfl
        | cons u us =>
          simp only [Fir.obsList] at hos
          cases hu : Fir.obsV u with
          | none => simp [hu] at hos
          | some ou =>
            cases hus : Fir.obsList us with
            | none => simp [hu, hus] at hos
            | some ous => simp [hu, hus] at hos
      subst hws
      unfold Fir.Program.ctorInfo? at hinfo
      rw [hct, row] at hinfo
      cases hinfo
      rfl

/-! ## Section 4: Front-to-Cells-FIR retained refinement -/

/-- Retained source-to-FIR refinement for the counted-cells front pipeline
(`Lam.erase` → `anfOf` → `Fir.lowerArr` → `FirOpt.runRaw` → `Box.run` → `plainLowerFir`). -/
theorem cells_src_fir_retained {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert} {anf : Anf.Program}
    {cap : Nat} {rawFir F : Fir.Program} {copyGate : Own.Plain.CopyGate.Gate}
    (her : Lam.erase src checked = .ok (lam, st))
    (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir))) :
    F.ctors = anf.ctors ∧
    F.known = (Lam.Erase.Input.ofProgram src checked).lamKnown ∧
    ∀ i, Recheck.CoveredAt c.mid src lam anf cap i →
      Behaviour.Refines
        (fun x w => SourceArrFirWitness anf (Lang.obs (S := CheckedProgram) x) w)
        (Lang.behaviour (⟨src, checked⟩ : CheckedProgram) i)
        (Lang.behaviour F i) := by
  have hct : F.ctors = anf.ctors := by
    rw [hF, Own.Plain.plainLowerFir_ctors, boxRun_ctors, Own.Plain.FirOpt.runRaw_ctors,
      (Fir.Proof.lowerArr_fields hfir).2.2.1]
  have hkn : F.known = (Lam.Erase.Input.ofProgram src checked).lamKnown := by
    rw [hF, Own.Plain.plainLowerFir_known, boxRun_known, Own.Plain.FirOpt.runRaw_known,
      (Fir.Proof.lowerArr_fields hfir).2.2.2, Recheck.anfOf_known hanf, Recheck.erase_known her]
  refine ⟨hct, hkn, fun i hi => ?_⟩
  have hfront := Sem.RefinesOn.refines_trans (Lam.Erase.Proof.erase_refines her)
    (Recheck.anfOf_refines_cap hanf) i hi
  have hraw := (lowerArr_retained hfir i).refines (Lang.mono anf i) (Lang.mono rawFir i)
  have hopt := (Own.Plain.FirOpt.runRaw_sim (A := copyGate) rawFir i).refines
    (Lang.mono rawFir i) (Lang.mono (Own.Plain.FirOpt.runRaw copyGate rawFir) i)
  have hbox := (Cfg.Rc.NatCells.Box.run_sim (Own.Plain.FirOpt.runRaw copyGate rawFir) i).refines
    (Lang.mono (Own.Plain.FirOpt.runRaw copyGate rawFir) i)
    (Lang.mono (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)) i)
  have hpl : Behaviour.Refines Eq
      (Lang.behaviour (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)) i)
      (Lang.behaviour F i) := by
    rw [hF]
    have hsim : Sim Eq id
        (Fir.firRun (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)) i)
        (Fir.firRun
          (Own.Plain.plainLowerFir
            (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir))) i) :=
      Cfg.Rc.NatCells.Box.sim_of_soe fun k => by
        rw [Own.Plain.FirOpt.firRun_plainLowerFir]
        exact Cfg.Rc.NatCells.Box.SoE.refl _
    exact hsim.refines (Lang.mono _ i) (Lang.mono _ i)
  have htail : Behaviour.Refines (ArrFirWitness anf)
      (Lang.behaviour anf i) (Lang.behaviour F i) :=
    (((hraw.trans hopt).trans hbox).trans hpl).mono fun _ _ ⟨_, ⟨_, ⟨_, hw, e1⟩, e2⟩, e3⟩ => by
      subst e1; subst e2; subst e3; exact hw
  exact (hfront.trans htail).mono fun _ _ ⟨value, observed, retained⟩ =>
    ⟨value, observed.symm, retained⟩

/-- Same as `cells_src_fir_retained`, when `Own.Plain.FirOpt.run` is used before `Box.run`. -/
theorem cells_src_fir_retained_of_run {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert} {anf : Anf.Program}
    {cap : Nat} {rawFir F : Fir.Program} {copyGate : Own.Plain.CopyGate.Gate}
    (her : Lam.erase src checked = .ok (lam, st))
    (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.run copyGate rawFir))) :
    F.ctors = anf.ctors ∧
    F.known = (Lam.Erase.Input.ofProgram src checked).lamKnown ∧
    ∀ i, Recheck.CoveredAt c.mid src lam anf cap i →
      Behaviour.Refines
        (fun x w => SourceArrFirWitness anf (Lang.obs (S := CheckedProgram) x) w)
        (Lang.behaviour (⟨src, checked⟩ : CheckedProgram) i)
        (Lang.behaviour F i) := by
  have hct : F.ctors = anf.ctors := by
    rw [hF, Own.Plain.plainLowerFir_ctors, boxRun_ctors, Own.Plain.FirOpt.run_ctors,
      (Fir.Proof.lowerArr_fields hfir).2.2.1]
  have hkn : F.known = (Lam.Erase.Input.ofProgram src checked).lamKnown := by
    rw [hF, Own.Plain.plainLowerFir_known, boxRun_known, Own.Plain.FirOpt.run_known,
      (Fir.Proof.lowerArr_fields hfir).2.2.2, Recheck.anfOf_known hanf, Recheck.erase_known her]
  refine ⟨hct, hkn, fun i hi => ?_⟩
  have hfront := Sem.RefinesOn.refines_trans (Lam.Erase.Proof.erase_refines her)
    (Recheck.anfOf_refines_cap hanf) i hi
  have hraw := (lowerArr_retained hfir i).refines (Lang.mono anf i) (Lang.mono rawFir i)
  have hopt := (Own.Plain.FirOpt.run_sim (A := copyGate) rawFir i).refines
    (Lang.mono rawFir i) (Lang.mono (Own.Plain.FirOpt.run copyGate rawFir) i)
  have hbox := (Cfg.Rc.NatCells.Box.run_sim (Own.Plain.FirOpt.run copyGate rawFir) i).refines
    (Lang.mono (Own.Plain.FirOpt.run copyGate rawFir) i)
    (Lang.mono (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.run copyGate rawFir)) i)
  have hpl : Behaviour.Refines Eq
      (Lang.behaviour (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.run copyGate rawFir)) i)
      (Lang.behaviour F i) := by
    rw [hF]
    have hsim : Sim Eq id
        (Fir.firRun (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.run copyGate rawFir)) i)
        (Fir.firRun
          (Own.Plain.plainLowerFir
            (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.run copyGate rawFir))) i) :=
      Cfg.Rc.NatCells.Box.sim_of_soe fun k => by
        rw [Own.Plain.FirOpt.firRun_plainLowerFir]
        exact Cfg.Rc.NatCells.Box.SoE.refl _
    exact hsim.refines (Lang.mono _ i) (Lang.mono _ i)
  have htail : Behaviour.Refines (ArrFirWitness anf)
      (Lang.behaviour anf i) (Lang.behaviour F i) :=
    (((hraw.trans hopt).trans hbox).trans hpl).mono fun _ _ ⟨_, ⟨_, ⟨_, hw, e1⟩, e2⟩, e3⟩ => by
      subst e1; subst e2; subst e3; exact hw
  exact (hfront.trans htail).mono fun _ _ ⟨value, observed, retained⟩ =>
    ⟨value, observed.symm, retained⟩

/-- Observation of a pinned `Bool` constructor value (at any universe list `ls`) in a checked
source program erased by `Lam.erase`. -/
theorem src_bool_obs {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} (her : Lam.erase src checked = .ok (lam, st))
    {cc : Src.CId} (hcc : src.known.boolFalse = some cc ∨ src.known.boolTrue = some cc)
    (hl : (Lam.Erase.Input.ofProgram src checked).lvls cc = 0) (ls : Src.Levels) :
    Lang.obs (S := CheckedProgram)
      (Lam.Erase.Input.ofProgram src checked, .con cc ls [] []) = some (.ctor cc []) := by
  obtain ⟨G, hprog, hknown, hsucc, harr, -⟩ := Lam.Erase.Proof.erase_spec her
  let S : Lam.Erase.Proof.Setting := ⟨src, checked, lam, G, hprog, hknown, hsucc, harr⟩
  have wf := Lam.Erase.Proof.erase_progWF her
  have hvr := S.vr_bool wf hcc
  have hobs0 : obsOf (Lam.Erase.Input.ofProgram src checked) (.con cc [] [] []) =
      some (.ctor cc []) :=
    Lam.Erase.Proof.vr_obs hvr
  exact (obsOf_con hl ls []).trans hobs0

/-! ## Section 5: Grounded `Bool` entry soundness at arbitrary universe lists -/

/-- Generalization of `groundNatEntries_src_sound` at a `Bool` result to any universe list `ls`
on the returned constructor value `.con cc ls [] []`. -/
theorem groundNatEntries_src_sound_bool_con {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {ann : Src.Relevance.Ann}
    {E : List (Lam.Prim × Src.CId × Src.CId)} (M : Model V k.acc.env)
    (h : groundNatEntries k src ann E = .ok ())
    {op : Lam.Prim} {e thm : Src.CId} (he : (op, e, thm) ∈ E)
    {ns : List Nat} {b : Bool} (hsem : op.sem ns = some (.bool b))
    {fuel : Nat} {cc : Src.CId} {ls : Src.Levels}
    (hrun : IxCC.Src.run src fuel e (ns.map Src.Value.lit) = .ok (.con cc ls [] []))
    (hcc : some cc = src.known.boolTrue ∨ some cc = src.known.boolFalse) :
    some cc = (if b then src.known.boolTrue else src.known.boolFalse) := by
  rcases groundNatEntries_ok h with hE | ⟨lpsOf, Sl, Inst, aux, hok⟩
  · subst hE; cases he
  obtain ⟨hchk, hnc, hld, hinst, hhr, hbok, hEq, hBB, hNR, hBR, hent⟩ :=
    groundOkNatEntriesB_sound hok
  have hchk' := groundCheckBigNatL_of_natEntry noLimbKeys hchk
  have hbok' : bigNatOkB src ann Inst = true := by rw [← bigNatOkPB_eq]; exact hbok
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check hinst
  have hmem : e ∈ E.map (·.2.1) := List.mem_map.mpr ⟨_, he, rfl⟩
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS (sansKS_of_checkBigNatL hchk')
      (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk')) (caseRecK_of_checkBigNatL hchk')
  have hAll := allPK_of_checkBigNatL (M := M) hchk' hnc hld hinst hhr hbok'
  have hEB := eqBasis_of_check hEq
  have hB : BoolBasis k.acc.env := boolBasis_of_check (by rw [← boolBasisPB_eq]; exact hBB)
  have hBRS := boolRecStored_of_check (by rw [← boolRecPB_eq]; exact hBR)
  obtain ⟨hst, hkind⟩ := natEntryOk_sound (hent _ he)
  obtain ⟨⟨o, ho, -⟩, -, -⟩ := natEntryStored_of_check hst
  obtain ⟨hlen, hsN, -⟩ := natEntry_sem ho hsem
  have hmodel := natEntryStored_model M hLN.core.nat_accel hN hB hEB hst oneLv hsem
  rw [← List.foldl_map] at hmodel
  have hF := natFacts M hN oneLv
  let ρ0 : BVarIdx → V := fun _ => empty
  have hA : FoArgs src (keyMap k.rd) (List.replicate op.arity .nat) (ns.map Src.Value.lit)
      (ns.map fun n => (litE n : KExpr)) := by
    rw [← hlen]; exact foArgs_nats src (keyMap k.rd) ns
  rcases hkind with ⟨hb, -⟩ | ⟨D, hb, hrc, hpt, hpf⟩
  · obtain ⟨n, hn⟩ := hsN hb
    cases hn
  · have hR := rootFacts_of_check hrc
    have hXof : Denotes M.cval k.acc.env oneLv ρ0
        (Expr.mkAppN (.const (keyMap k.rd e) []) (ns.map fun n => (litE n : KExpr)))
        ((ns.map (litSet M oneLv)).foldl app (M.cval (keyMap k.rd e) oneLv)) := by
      obtain ⟨ci, hfr, hlr, -⟩ := hR.stored
      exact (den_mkAppN _).mpr
        ⟨_, _, (den_const0 hfr hlr).mpr rfl, denotesList_lits M hF ρ0 ns, rfl⟩
    obtain ⟨b', hpin⟩ : ∃ b' : Bool,
        (if b' then src.known.boolTrue else src.known.boolFalse) = some cc := by
      rcases hcc with hct | hcf
      · exact ⟨true, hct.symm⟩
      · exact ⟨false, hcf.symm⟩
    have hpin' : boolPinOkB src (keyMap k.rd) D (if b' then boolTrueName else boolFalseName)
        (some cc) = true := by
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpin ⊢; rw [← hpin]; exact hpf
      · simp only [↓reduceIte] at hpin ⊢; rw [← hpin]; exact hpt
    obtain ⟨hk, s, lv, i, ty, hdc⟩ := boolPinOk_some hpin'
    have hcan : CanonAt src (.enum D) (.con cc ls [] []) := ⟨cc, ls, [], s, lv, i, ty, rfl, hdc⟩
    have hd := rootCanon_faithWK hLN.core hfaith hN hR hAll ⟨hR.ok, hseeds e hmem⟩ hA
      hrun hcan oneLv ρ0 _ hXof
    simp only [canonTerm, hk] at hd
    have hXb : (ns.map (litSet M oneLv)).foldl app (M.cval (keyMap k.rd e) oneLv) =
        boolSet M oneLv b' := by
      cases b'
      · obtain ⟨cv, hf, hl, -⟩ := hB.bFalse
        exact (den_const0 hf hl).mp hd
      · obtain ⟨cv, hf, hl, -⟩ := hB.bTrue
        exact (den_const0 hf hl).mp hd
    rw [hmodel] at hXb
    have hbb : b' = b := boolSet_inj (bool_true_ne_false_iota M hB hBRS oneLv) hXb.symm
    subst hbb
    exact hpin.symm

/-! ## Section 6: Entry safety/shape contracts and `Cells.NatLibEqns` -/

/-- Decidable check that every constructor listed by the shape certificate `sc` for the pinned
`Bool` inductive is one of `boolTrue`/`boolFalse` and declared as a level-monomorphic nullary
constructor of `Bool`. -/
def boolEnumOkB (src : Src.Program) (sc : SrcShape.Cert) : Bool :=
  match src.known.bool with
  | none => true
  | some D =>
    match sc.sig.enums D with
    | none => true
    | some cs =>
      cs.all fun c =>
        (some c == src.known.boolTrue || some c == src.known.boolFalse) &&
        match src.decl? c with
        | some (.ctor _ 0 D' _ 0 0 _) => D' == D
        | _ => false

/-- Decidable check that every `Nat` library entry in `E` has declared parameter count equal to
its primitive's arity. -/
def entriesDeclaredArityB (src : Src.Program) (E : List Recheck.NatLib.Entry) : Bool :=
  E.all fun ent => Recheck.declaredParams src ent.entry == some ent.op.arity

/-- Per-entry arity, source safety (never stuck/trap/resource), and canonical result shape for
the `Nat` library entries `E` in `src`. -/
structure NatLibEntriesOk (src : Src.Program) (E : List Recheck.NatLib.Entry) : Prop where
  arity : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
    Recheck.declaredParams src ent.entry = some ent.op.arity
  safe : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
    ∀ ns : List Nat, ns.length = ent.op.arity →
      ∀ fuel, ¬ (IxCC.Src.run src fuel ent.entry (ns.map Src.Value.lit)).GoesWrong
  canon : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
    ∀ ns : List Nat, ns.length = ent.op.arity →
      ∀ fuel sv, IxCC.Src.run src fuel ent.entry (ns.map Src.Value.lit) = .ok sv →
        (Src.Table.natEntryBool ent.op = false → ∃ m, sv = .lit m) ∧
        (Src.Table.natEntryBool ent.op = true →
          ∃ cc ls, sv = .con cc ls [] [] ∧
            (some cc = src.known.boolTrue ∨ some cc = src.known.boolFalse) ∧
            ∃ s D i ty, src.decl? cc = some (.ctor s 0 D i 0 0 ty))

private theorem boolEnumOk_mem {src : Src.Program} {sc : SrcShape.Cert} {D : Src.CId}
    {cs : List Src.CId} (hb : boolEnumOkB src sc = true) (hD : src.known.bool = some D)
    (hI : sc.sig.enums D = some cs) {cc : Src.CId} (hc : cc ∈ cs) :
    (some cc = src.known.boolTrue ∨ some cc = src.known.boolFalse) ∧
    ∃ s i cty, src.decl? cc = some (.ctor s 0 D i 0 0 cty) := by
  unfold boolEnumOkB at hb
  rw [hD] at hb
  dsimp only at hb
  rw [hI] at hb
  dsimp only at hb
  have h1 := List.all_eq_true.mp hb cc hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  refine ⟨h1.1, ?_⟩
  cases hcd : src.decl? cc with
  | none => rw [hcd] at h1; cases h1.2
  | some d =>
    rw [hcd] at h1
    cases d with
    | ctor s lv D' i np nf cty =>
      cases lv <;> cases np <;> cases nf <;> simp at h1
      obtain ⟨_, rfl⟩ := h1
      exact ⟨s, i, cty, rfl⟩
    | _ => simp at h1

/-- Discharge `NatLibEntriesOk` from `SrcShape.certOkT` (arrays/limbs) plus `boolEnumOkB`,
`entriesDeclaredArityB`, per-entry `shapeRootB`, and per-entry `noTrap`. -/
theorem natLibEntriesOk_of_shapeT {src : Src.Program} {E : List Recheck.NatLib.Entry}
    {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT src sc = true) (hbool : boolEnumOkB src sc = true)
    (harity : entriesDeclaredArityB src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy src ent.op = some res ∧
        shapeRootB src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap) :
    NatLibEntriesOk src E where
  arity ent hmem _ := beq_iff_eq.mp (List.all_eq_true.mp harity ent hmem)
  safe ent hmem hop ns hlen fuel := by
    obtain ⟨res, -, hs⟩ := hshape ent hmem hop
    have hsig := SrcShape.sigOkT_of_certT hc
    have hnt := hnoTrap ent hmem hop ns hlen fuel
    cases res with
    | nat =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [← hlen] at hs
      rcases SrcShape.run_okT hsig ns hs.1 fuel with h | h | ⟨w, h, -⟩
      · rw [h]; simp [Result.GoesWrong]
      · exact absurd h hnt
      · rw [h]; simp [Result.GoesWrong]
    | enum D =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [← hlen] at hs
      rcases SrcShape.run_okT hsig ns hs.1 fuel with h | h | ⟨w, h, -⟩
      · rw [h]; simp [Result.GoesWrong]
      · exact absurd h hnt
      · rw [h]; simp [Result.GoesWrong]
  canon ent hmem hop ns hlen fuel sv hrun := by
    obtain ⟨res, hres, hs⟩ := hshape ent hmem hop
    have hsig := SrcShape.sigOkT_of_certT hc
    refine ⟨fun hnb => ?_, fun hnb => ?_⟩
    · unfold natEntryResTy at hres
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [← hlen] at hs
      rcases SrcShape.run_okT hsig ns hs.1 fuel with h | h | ⟨w, h, hw⟩
      · rw [hrun] at h; cases h
      · rw [hrun] at h; cases h
      · rw [hrun] at h; cases h; exact hw.nat_inv
    · unfold natEntryResTy at hres
      simp only [hnb, ↓reduceIte] at hres
      cases hD : src.known.bool with
      | none => simp [hD] at hres
      | some D =>
        simp only [hD, Option.map_some, Option.some.injEq] at hres
        subst hres
        simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [← hlen] at hs
        rcases SrcShape.run_okT hsig ns hs.1 fuel with h | h | ⟨w, h, hw⟩
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
        · rw [hrun] at h
          cases h
          obtain ⟨cc, ls, cs, rfl, hI, hcc⟩ := hw.enum_inv
          obtain ⟨hpin, s, i, cty, hdc⟩ := boolEnumOk_mem hbool hD hI hcc
          exact ⟨cc, ls, rfl, hpin, s, D, i, cty, hdc⟩

/-- Discharge `NatLibEntriesOk` from scalar `SrcShape.certOk` (no `noTrap` hypothesis needed)
plus `boolEnumOkB`, `entriesDeclaredArityB`, and per-entry `shapeRootB`. -/
theorem natLibEntriesOk_of_shape {src : Src.Program} {E : List Recheck.NatLib.Entry}
    {sc : SrcShape.Cert}
    (hc : SrcShape.certOk src sc = true) (hbool : boolEnumOkB src sc = true)
    (harity : entriesDeclaredArityB src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy src ent.op = some res ∧
        shapeRootB src sc ent.entry ent.op.arity res = true) :
    NatLibEntriesOk src E := by
  have hcT : SrcShape.certOkT src sc = true := SrcShape.certOkT_of_certOk hc
  refine natLibEntriesOk_of_shapeT hcT hbool harity hshape ?_
  intro ent hmem hop ns hlen fuel
  obtain ⟨res, -, hs⟩ := hshape ent hmem hop
  have hsig := SrcShape.sigOk_of_cert hc
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [← hlen] at hs
    rcases SrcShape.run_ok hsig ns hs.1 fuel with h | ⟨_, h, -⟩
    · rw [h]; intro h'; cases h'
    · rw [h]; intro h'; cases h'
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [← hlen] at hs
    rcases SrcShape.run_ok hsig ns hs.1 fuel with h | ⟨_, h, -⟩
    · rw [h]; intro h'; cases h'
    · rw [h]; intro h'; cases h'

/-! ## Core bridge to `Cells.NatLibEqns` -/

private theorem natEntryBool_of_sem {op : Lam.Prim} (hop : op ∈ Rt.NatCells.natPrims)
    {ns : List Nat} :
    (∀ n, op.sem ns = some (.nat n) → Src.Table.natEntryBool op = false) ∧
    (∀ b, op.sem ns = some (.bool b) → Src.Table.natEntryBool op = true) := by
  simp only [Rt.NatCells.natPrims, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> intro _ hsem <;>
    (cases ns with
      | nil => simp [Lam.Prim.sem] at hsem
      | cons a rest =>
        cases rest with
        | nil =>
          simp [Lam.Prim.sem, IxCC.Src.PrimOp.eval2, Src.Table.natEntryBool] at hsem ⊢
        | cons b rest' =>
          cases rest' with
          | nil =>
            simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
              Src.Table.natEntryBool] at hsem ⊢
          | cons _ _ => simp [Lam.Prim.sem] at hsem)

private theorem input_lvls_zero_of_ctor {src : Src.Program} {checked : Src.Relevance.Checked}
    {cc D : Src.CId} {s : Bool} {i : Nat} {ty : Src.Term}
    (hd : src.decl? cc = some (.ctor s 0 D i 0 0 ty)) :
    (Lam.Erase.Input.ofProgram src checked).lvls cc = 0 := by
  have hI : (Lam.Erase.Input.ofProgram src checked).decl? cc =
      some (.ctor s 0 D i 0 0 ty) := hd
  simp [Lam.Erase.Input.lvls, hI]
  rfl

/-- Core bridge: given any `F` whose tables and retained semantics match `anf` on covered
inputs, `Recheck.NatLib.slowChecked`, `groundNatEntries`, a kernel model `M`, and
`NatLibEntriesOk`, conclude `Cells.NatLibEqns F slow`. -/
theorem natLibEqns_of_retained {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert}
    {anf : Anf.Program} {cap : Nat} {F : Fir.Program} {E : List Recheck.NatLib.Entry}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow}
    (M : Model V k.acc.env)
    (her : Lam.erase src checked = .ok (lam, st))
    (hct : F.ctors = anf.ctors)
    (hkn : F.known = (Lam.Erase.Input.ofProgram src checked).lamKnown)
    (href : ∀ i, Recheck.CoveredAt c.mid src lam anf cap i →
      Behaviour.Refines
        (fun x w => SourceArrFirWitness anf (Lang.obs (S := CheckedProgram) x) w)
        (Lang.behaviour (⟨src, checked⟩ : CheckedProgram) i)
        (Lang.behaviour F i))
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry))
    (hslow : Recheck.NatLib.slowChecked F E nUser diags = .ok slow)
    (hground : groundNatEntries k src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk src E) :
    NatLibEqns F slow := by
  obtain ⟨hslowEq, habi⟩ := natLib_slowChecked_spec hslow
  refine ⟨fun op _ g hg => ?_, fun op hop g hg ns v hprim fk hne => ?_⟩
  · rw [hslowEq] at hg
    exact natLib_slow_exported hg
  · have hg' : (Recheck.NatLib.slow E F.exports nUser).entry op = some g := hslowEq ▸ hg
    obtain ⟨j, ent, hEj, hEntOp, hExpG⟩ := natLib_slow_entry_inv hg'
    have hEntMem : ent ∈ E := List.mem_of_getElem? hEj
    obtain ⟨addr, hSrcRoot⟩ := hroots j ent hEj
    have hMemE : (op, ent.entry, ent.thm) ∈ E.map fun e => (e.op, e.entry, e.thm) :=
      List.mem_map.mpr ⟨ent, hEntMem, by simp [hEntOp]⟩
    obtain ⟨fd, hfd, hfdLen⟩ := natLib_abiRefusal_none_arity habi hop hg
    have hPrimInv := primResult_natPrim_ok_inv hop hprim
    have hlen : ns.length = op.arity := by
      rcases hPrimInv with ⟨n, hsem, -⟩ | ⟨b, hsem, -⟩
      · exact groundNatEntries_arity hground hMemE hsem
      · exact groundNatEntries_arity hground hMemE hsem
    have hfirRunEq : ∀ t, Lang.run F (nUser + j, ns) t = Fir.run F t g (Fir.Descent.lits ns) := by
      intro t
      show Fir.firRun F (nUser + j, ns) t = Fir.run F t g (Fir.Descent.lits ns)
      unfold Fir.firRun
      rw [hExpG]
      dsimp only
      rw [hfd]
      dsimp only
      simp only [Sem.entryRun, hfdLen, hlen, ↓reduceIte]
      rfl
    have hcov : Recheck.CoveredAt c.mid src lam anf cap (nUser + j, ns) := by
      refine Recheck.CoveredAt.of_exact ?_
      intro addr' c' hr' n' hn'
      rw [hSrcRoot] at hr'
      simp only [Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨-, rfl⟩ := hr'
      have har := hOk.arity ent hEntMem (hEntOp ▸ hop)
      rw [hEntOp] at har
      rw [har] at hn'
      cases hn'
      exact hlen
    have hSrcSafe : ∀ t,
        ¬ (Lang.run (⟨src, checked⟩ : CheckedProgram) (nUser + j, ns) t).GoesWrong := by
      intro t
      show ¬ (Lam.Erase.Proof.srcRun ⟨src, checked⟩ (nUser + j, ns) t).GoesWrong
      unfold Lam.Erase.Proof.srcRun
      rw [hSrcRoot]
      dsimp only
      have hs := hOk.safe ent hEntMem (hEntOp ▸ hop) ns (hEntOp ▸ hlen) t
      cases hr : IxCC.Src.run src t ent.entry (ns.map Src.Value.lit) with
      | ok _ => simp [Result.map, Result.bind, Result.GoesWrong]
      | timeout => simp [Result.map, Result.bind, Result.GoesWrong]
      | resource _ => simp [Result.map, Result.bind, Result.GoesWrong]
      | trap => rw [hr] at hs; exact absurd trivial hs
      | stuck => rw [hr] at hs; exact absurd trivial hs
    have hrefI := href (nUser + j, ns) hcov
    have hNotWrong : ¬ (Lang.run F (nUser + j, ns) fk).GoesWrong := by
      intro hwrong
      have hneF : Lang.run F (nUser + j, ns) fk ≠ .timeout := by rw [hfirRunEq]; exact hne
      have hbWrong : (Lang.behaviour F (nUser + j, ns)).GoesWrong := by
        unfold Lang.behaviour
        rw [Sem.behaviour_of_ne_timeout (Lang.mono F (nUser + j, ns)) hneF]
        exact Behaviour.goesWrong_toBehaviour.2 hwrong
      have hsb := hrefI.goesWrong hbWrong
      unfold Lang.behaviour at hsb
      by_cases hex : ∃ t, Lang.run (⟨src, checked⟩ : CheckedProgram) (nUser + j, ns) t ≠ .timeout
      · obtain ⟨t, ht⟩ := hex
        rw [Sem.behaviour_of_ne_timeout (Lang.mono _ _) ht] at hsb
        exact hSrcSafe t (Behaviour.goesWrong_toBehaviour.1 hsb)
      · rw [Sem.behaviour_of_forall_timeout fun t =>
          Classical.byContradiction fun ht => hex ⟨t, ht⟩] at hsb
        exact hsb
    obtain ⟨w, hw⟩ : ∃ w, Fir.run F fk g (Fir.Descent.lits ns) = .ok w := by
      cases hr : Fir.run F fk g (Fir.Descent.lits ns) with
      | ok w => exact ⟨w, rfl⟩
      | timeout => exact absurd hr hne
      | resource fl => exact absurd hr (Recheck.fir_run_ne_resource F fk g _ fl)
      | trap =>
        have htr : (Lang.run F (nUser + j, ns) fk).GoesWrong := by
          rw [hfirRunEq, hr]; trivial
        exact absurd htr hNotWrong
      | stuck =>
        have hst : (Lang.run F (nUser + j, ns) fk).GoesWrong := by
          rw [hfirRunEq, hr]; trivial
        exact absurd hst hNotWrong
    have hbF : Lang.behaviour F (nUser + j, ns) = .terminates w :=
      (Sem.behaviour_eq_terminates_iff (Lang.mono F (nUser + j, ns))).2
        ⟨fk, (hfirRunEq fk).trans hw⟩
    rw [hbF] at hrefI
    rcases hrefI.of_terminates with ⟨⟨I', sv⟩, htermS, hwit⟩ | hstuckS
    · obtain ⟨t', ht'⟩ := (Sem.behaviour_eq_terminates_iff
        (Lang.mono (⟨src, checked⟩ : CheckedProgram) (nUser + j, ns))).1 htermS
      have ht'' : Lam.Erase.Proof.srcRun ⟨src, checked⟩ (nUser + j, ns) t' = .ok (I', sv) := ht'
      unfold Lam.Erase.Proof.srcRun at ht''
      rw [hSrcRoot] at ht''
      dsimp only at ht''
      cases hSrcRun : IxCC.Src.run src t' ent.entry (ns.map Src.Value.lit) with
      | timeout | resource _ | trap | stuck => simp [hSrcRun, Result.map, Result.bind] at ht''
      | ok sv' =>
        simp only [hSrcRun, Result.map, Result.bind, Result.ok.injEq, Prod.mk.injEq] at ht''
        obtain ⟨rfl, rfl⟩ := ht''
        have hcan := hOk.canon ent hEntMem (hEntOp ▸ hop) ns (hEntOp ▸ hlen) t' sv' hSrcRun
        rw [hEntOp] at hcan
        rcases hPrimInv with ⟨n, hsem, rfl⟩ | ⟨b, hsem, hbv⟩
        · have hnb := (natEntryBool_of_sem hop).1 n hsem
          obtain ⟨m, rfl⟩ := hcan.1 hnb
          have hmEq : m = n :=
            (groundNatEntries_src_sound M hground hMemE hsem hSrcRun).1 n m rfl rfl
          subst hmEq
          have hobsS : Lang.obs (S := CheckedProgram)
              (Lam.Erase.Input.ofProgram src checked, .lit m) = some (.nat m) :=
            obsOf_lit _ m
          rw [hobsS] at hwit
          have hobsW : Fir.obsV w = some (.nat m) := hwit.observations
          rw [hw, fir_obsV_nat_inv hobsW]
        · have hnb := (natEntryBool_of_sem hop).2 b hsem
          obtain ⟨cc, ls, rfl, hccPin, s, D, i, ty, hdc⟩ := hcan.2 hnb
          have hccEq :=
            groundNatEntries_src_sound_bool_con M hground hMemE hsem hSrcRun hccPin
          have hccOr : src.known.boolFalse = some cc ∨ src.known.boolTrue = some cc := by
            rcases hccPin with h1 | h2
            · exact .inr h1.symm
            · exact .inl h2.symm
          have hobsS := src_bool_obs her hccOr (input_lvls_zero_of_ctor hdc) ls
          rw [hobsS] at hwit
          obtain ⟨av, hvr, hobsW⟩ := hwit.value
          unfold Fir.boolVal at hbv
          rw [hkn] at hbv
          have hkeyEq : (if b then (Lam.Erase.Input.ofProgram src checked).lamKnown.boolTrue
              else (Lam.Erase.Input.ofProgram src checked).lamKnown.boolFalse) =
              some (.src cc) := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hccEq ⊢
              simp [Lam.Erase.Input.lamKnown, Lam.Erase.Input.ofProgram, ← hccEq]
            · simp only [↓reduceIte] at hccEq ⊢
              simp [Lam.Erase.Input.lamKnown, Lam.Erase.Input.ofProgram, ← hccEq]
          rw [hkeyEq] at hbv
          dsimp only at hbv
          obtain ⟨cInfo, hinfo, rfl⟩ := Option.map_eq_some_iff.mp hbv
          rw [hw, fir_arrVR_ctor_nil_inv hct hvr hobsW hinfo]
    · obtain ⟨t', ht'⟩ := (Sem.behaviour_eq_stuck_iff
        (Lang.mono (⟨src, checked⟩ : CheckedProgram) (nUser + j, ns))).1 hstuckS
      exact absurd (by rw [ht']; trivial) (hSrcSafe t')

/-- **Headline bridge (`FirOpt.runRaw` + `Box.run` + `plainLowerFir`)**: derives
`Cells.NatLibEqns F slow` for the counted-cells front pipeline. -/
theorem natLibEqns_of_front_ground {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert}
    {anf : Anf.Program} {cap : Nat} {rawFir F : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate} {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow}
    (M : Model V k.acc.env)
    (her : Lam.erase src checked = .ok (lam, st))
    (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry))
    (hslow : Recheck.NatLib.slowChecked F E nUser diags = .ok slow)
    (hground : groundNatEntries k src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk src E) :
    NatLibEqns F slow := by
  obtain ⟨hct, hkn, href⟩ := cells_src_fir_retained her hanf hfir hF
  exact natLibEqns_of_retained M her hct hkn href hroots hslow hground hOk

/-- **Headline bridge (`FirOpt.run` + `Box.run` + `plainLowerFir`)**: derives
`Cells.NatLibEqns F slow` when `Own.Plain.FirOpt.run` runs before `Box.run`. -/
theorem natLibEqns_of_front_ground_of_run {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert}
    {anf : Anf.Program} {cap : Nat} {rawFir F : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate} {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow}
    (M : Model V k.acc.env)
    (her : Lam.erase src checked = .ok (lam, st))
    (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.run copyGate rawFir)))
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry))
    (hslow : Recheck.NatLib.slowChecked F E nUser diags = .ok slow)
    (hground : groundNatEntries k src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk src E) :
    NatLibEqns F slow := by
  obtain ⟨hct, hkn, href⟩ := cells_src_fir_retained_of_run her hanf hfir hF
  exact natLibEqns_of_retained M her hct hkn href hroots hslow hground hOk

/-- **End-to-end `Cells.NatLibEqns` from `SrcShape.certOkT` + per-entry `noTrap`**. -/
theorem natLibEqns_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert}
    {anf : Anf.Program} {cap : Nat} {rawFir F : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate} {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow} {sc : SrcShape.Cert}
    (M : Model V k.acc.env)
    (her : Lam.erase src checked = .ok (lam, st))
    (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry))
    (hslow : Recheck.NatLib.slowChecked F E nUser diags = .ok slow)
    (hground : groundNatEntries k src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT src sc = true) (hbool : boolEnumOkB src sc = true)
    (harity : entriesDeclaredArityB src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy src ent.op = some res ∧
        shapeRootB src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap) :
    NatLibEqns F slow :=
  natLibEqns_of_front_ground M her hanf hfir hF hroots hslow hground
    (natLibEntriesOk_of_shapeT hc hbool harity hshape hnoTrap)

/-- **End-to-end `Cells.NatLibEqns` from scalar `SrcShape.certOk` (no `noTrap` needed)**. -/
theorem natLibEqns_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {lam : Lam.Program} {st : Lam.Erase.Stats} {c : Recheck.Cert}
    {anf : Anf.Program} {cap : Nat} {rawFir F : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate} {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow} {sc : SrcShape.Cert}
    (M : Model V k.acc.env)
    (her : Lam.erase src checked = .ok (lam, st))
    (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry))
    (hslow : Recheck.NatLib.slowChecked F E nUser diags = .ok slow)
    (hground : groundNatEntries k src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk src sc = true) (hbool : boolEnumOkB src sc = true)
    (harity : entriesDeclaredArityB src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy src ent.op = some res ∧
        shapeRootB src sc ent.entry ent.op.arity res = true) :
    NatLibEqns F slow :=
  natLibEqns_of_front_ground M her hanf hfir hF hroots hslow hground
    (natLibEntriesOk_of_shape hc hbool harity hshape)

end IxCC.Correct
