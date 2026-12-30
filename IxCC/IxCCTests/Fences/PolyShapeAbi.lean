import IxCC.Fir.PolyShape

/-! Required axiom fences for certified polyvariant container specialization
(`IxCC.Fir.PolyShape`).

Note: `IxCCGrounding.RootCheckExt` pins its own `#guard_msgs in #print axioms` internally so
that `IxCCTests.Fences` never imports `IxCCGrounding` (preserving the build graph boundary). -/

/-- info: 'IxCC.Fir.PolyShape.specializeFir_ok_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_ok_iff

/-- info: 'IxCC.Fir.PolyShape.specializeFir_ctors_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_ctors_nodup

/-- info: 'IxCC.Fir.PolyShape.specializeFir_eval_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_eval_backward

/-- info: 'IxCC.Fir.PolyShape.specializeFir_eval_timeout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_eval_timeout

/-- info: 'IxCC.Fir.PolyShape.specializeFir_export_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_export_backward

/-- info: 'IxCC.Fir.PolyShape.specializeFir_eval_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_eval_equiv

/-- info: 'IxCC.Fir.PolyShape.specializeFir_export_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.specializeFir_export_exists

/-- info: 'IxCC.Fir.PolyShape.obsV_erasePolyVal_nat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.PolyShape.obsV_erasePolyVal_nat
