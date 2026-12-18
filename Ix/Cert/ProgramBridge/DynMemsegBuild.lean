import Ix.Cert.ProgramBridge.DynMemsegBase
import Ix.Cert.ProgramBridge.DynMemsegSplit

set_option autoImplicit false

/-! # Loop-Level Decomposition of `BoolAnalysis.build`

`split_forIn_bodies` lifts every outermost loop body of `BoolAnalysis.buildInner` into a named
definition `BI.loopN`. `build_decomp` then states `BoolAnalysis.build nodes zeros affs` as an
explicit record over the results of those loops, so that every per-loop lemma is a separate,
small declaration about `forIn xs init (BI.loopN …)`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

split_forIn_bodies BoolAnalysis.buildInner as BI

/-- `BoolAnalysis.build`, loop by loop (only the loops whose results feed the fields used by the
dynamic-channel `MEMSEG` certificate are named; the others are existential). -/
theorem build_decomp (nodes : Array NodeView) (zeros : Array Nat) (affs : Array (Option Affine))
    (P : BoolAnalysis → Prop)
    (hP : ∀ (s1 : BuildState) (rz : BuildState × Array (Nat × Nat × Nat) × Array Affine)
      (bp bl zf : Nat)
      (out : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) ×
        Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
      (d1 d2 d3 : Array (Array Nat)) (tagEqs : Std.HashMap.Raw Nat (Array (Nat × Nat)))
      (vb : Std.HashSet.Raw Nat × Array Nat)
      (vl1 le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (leVec : Std.HashMap.Raw Nat (Array Nat))
      (va : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Array Nat))
      (mb gv : Array Nat) (vps : Std.HashMap.Raw Nat (Array Nat)),
      s1 = (markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2 →
      rz = (forIn zeros (s1, #[], #[]) (BI.loop1 nodes affs none)).run →
      out = buildInnerFixpoint none bp bl zf rz.2.1 rz.2.2 128 true 0 0 (sortPairs rz.1)
        rawMapEmpty rawMapEmpty →
      d1 = (forIn out.1.prodPairs (Array.replicate out.1.affs.size #[]) (BI.loop2 out.1)).run →
      d2 = (forIn out.1.prodPairs d1 (BI.loop3 out.1)).run →
      tagEqs = (forIn out.1.prodPairs rawMapEmpty (BI.loop4 out.1)).run →
      d3 = (forIn tagEqs d2 BI.loop5).run →
      vb = (forIn [:out.1.affs.size] (rawSetEmpty, #[]) (BI.loop6 out.1)).run →
      le2 = (forIn out.2.2 out.2.1 (BI.loop8 out.1)).run →
      leVec = (forIn le2 rawMapEmpty BI.loop9).run →
      va = (forIn vb.1 (vl1, rawMapEmpty) (BI.loop10 out.1 leVec)).run →
      P {
        internMap := out.1.internMap, affs := out.1.affs, isBool := out.1.isBool,
        multiBoolIds := mb, zeroVars := out.1.zeroVars, varBool := vb.1, varLe := va.1,
        zwoCols := out.2.2, varAnc := va.2, leEdges := leVec, varPosSums := vps,
        disjAdj := d3.map sortedDedup, prodSet := out.1.prodSet, gateVars := gv }) :
    P (BoolAnalysis.build nodes zeros affs) := by
  unfold BoolAnalysis.build BoolAnalysis.buildInner
  prog_step 2
  generalize hm0 : markBoolSt _ (Affine.constant 0) = m0
  obtain ⟨b0, s0⟩ := m0
  prog_step
  generalize hm1 : markBoolSt s0 (Affine.constant 1) = m1
  obtain ⟨b1, s1⟩ := m1
  prog_step 4
  rw [Id.run_bind]
  generalize hrz : (forIn (m := Id) zeros _ _).run = rz
  replace hrz : (forIn zeros (s1, #[], #[]) (BI.loop1 nodes affs none)).run = rz := hrz
  prog_step 10
  generalize hout : buildInnerFixpoint none _ _ _ _ _ 128 true 0 0 _ _ _ = out
  obtain ⟨st2, le2, zw2⟩ := out
  prog_step 5
  rw [Id.run_bind]
  generalize hd1 : (forIn (m := Id) st2.prodPairs _ _).run = d1
  replace hd1 : (forIn st2.prodPairs (Array.replicate st2.affs.size #[]) (BI.loop2 st2)).run = d1 := hd1
  prog_step 1
  rw [Id.run_bind]
  generalize hd2 : (forIn (m := Id) st2.prodPairs _ _).run = d2
  replace hd2 : (forIn st2.prodPairs d1 (BI.loop3 st2)).run = d2 := hd2
  prog_step 2
  rw [Id.run_bind]
  generalize htg : (forIn (m := Id) st2.prodPairs _ _).run = tg
  replace htg : (forIn st2.prodPairs rawMapEmpty (BI.loop4 st2)).run = tg := htg
  prog_step 1
  rw [Id.run_bind]
  generalize hd3 : (forIn (m := Id) tg _ _).run = d3
  replace hd3 : (forIn tg d2 BI.loop5).run = d3 := hd3
  prog_step 1
  prog_step 3
  rw [Id.run_bind]
  generalize hvb : (forIn (m := Id) [:st2.affs.size] _ _).run = vb
  replace hvb : (forIn [:st2.affs.size] (rawSetEmpty, #[]) (BI.loop6 st2)).run = vb := hvb
  prog_step 5
  rw [ite_eq_left (show (none : Option Nat).isNone = true from rfl)]
  rw [Id.run_bind]
  generalize hgs : (forIn (m := Id) rz.2.1 _ _).run = gs
  prog_step 4
  rw [Id.run_bind]
  generalize hvl1 : (forIn (m := Id) zw2 _ _).run = vl1
  prog_step 1
  rw [Id.run_bind]
  generalize hle3 : (forIn (m := Id) zw2 _ _).run = le3
  replace hle3 : (forIn zw2 le2 (BI.loop8 st2)).run = le3 := hle3
  prog_step 2
  rw [Id.run_bind]
  generalize hlv : (forIn (m := Id) le3 _ _).run = lv
  replace hlv : (forIn le3 rawMapEmpty BI.loop9).run = lv := hlv
  prog_step 2
  rw [Id.run_bind]
  generalize hva : (forIn (m := Id) vb.1 _ _).run = va
  replace hva : (forIn vb.1 (vl1, rawMapEmpty) (BI.loop10 st2 lv)).run = va := hva
  prog_step 3
  rw [Id.run_bind]
  generalize hps : (forIn (m := Id) [:st2.affs.size] _ _).run = ps
  prog_step 2
  rw [Id.run_bind]
  generalize hpss : (forIn (m := Id) ps _ _).run = pss
  prog_step 1
  exact hP s1 rz _ _ _ (st2, le2, zw2) d1 d2 d3 tg vb vl1 le3 lv va _ _ _
    (by rw [hm0, hm1]) hrz.symm hout.symm hd1.symm hd2.symm htg.symm hd3.symm hvb.symm hle3.symm
    hlv.symm hva.symm

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_decomp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms build_decomp

end Ix.Cert.ProgramBridge.DynamicMemsegCert
