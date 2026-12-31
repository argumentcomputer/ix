import IxCCAiur.IxVM.V7VerifiedLeaf
import Aiur.MultiStarkBridgeV7

/-! # Bounded VM execution from a vectorized certificate

The input wires decode to the public fields, and the output decodes to
unit. Both adapters require execution evidence. Reading a row from an
envelope does not supply a trace or establish verifier acceptance. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace IxCCAiur.IxVM.V7VectorRun

open Aiur
open Aiur.Library.U32.Goldilocks (modulus)
open Aiur.MultiStarkSpec (goldilocksV7ExtDegree)
open Aiur.MultiStarkBridge
open Aiur.MultiStarkBridgeV7
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open IxCCAiur.IxVM.CompiledChain (evalFnBoundedCells_of_vectorizedCheckMemo)
open IxCCAiur.IxVM.V7VerifiedLeaf (Run Applied)

variable {source : Aiur.Generic.Source Fp} {entry : String} {id : String → Except String Nat}
  {cap : Nat}

/-- A successful vectorized memo check gives the bounded execution on
the same source, entry, ROM and decoded arguments. -/
theorem run_of_checkMemo (vcert : CompiledVectorizedCertOf source entry id)
    {args : List Fp} {rom : WidthROM Fp} {vrows : List (Optimized.Vectorize.VecPlanRow Fp)}
    {wires : List (WireValue Fp)} {output : WireValue Fp} {root : Circuit.Message Fp}
    (valid : rom.Valid) (romBound : rom.entries.length ≤ cap)
    (signed : Circuit.Erasure.Signed vcert.base.compiled.system ⟨entry, wires, output⟩)
    (rooted : Optimized.Depth.erase vcert.base.cfg root =
      Circuit.Erasure.message vcert.base.compiled.system ⟨entry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    (rowBound : vcert.vplan.weightedRowCount vrows ≤ cap) (capBound : cap ≤ 2 ^ 39)
    (checked : vcert.vplan.checkMemo (Circuit.Erasure.rawROM rom) root vrows = .ok ())
    (arguments : DecodesValues vcert.base.specialized.program.enums wires
      (entryValues (args.map .field)))
    (decoded : output.decode vcert.base.specialized.program.enums = some (.tuple [])) :
    Run cap vcert.base args := by
  obtain ⟨rows, value, heap, rowLen, _, ev, rep, cells, trace⟩ :=
    evalFnBoundedCells_of_vectorizedCheckMemo vcert valid signed rooted outside
      rowBound capBound checked arguments decoded
  cases rep
  rename_i empty
  cases empty
  exact ⟨rom, rows, heap, valid, romBound, rowLen, cells, trace, ev⟩

/-- The segmented v7 system supplies both the ROM validity proof and the
memo check. The same lookup policy, query count and traces enter each bound. -/
theorem run_of_lowered (vcert : CompiledVectorizedCertOf source entry id)
    {args : List Fp} {wires : List (WireValue Fp)} {output : WireValue Fp}
    {root : Circuit.Message Fp} (capBound : cap ≤ 2 ^ 39)
    (signed : Circuit.Erasure.Signed vcert.base.compiled.system ⟨entry, wires, output⟩)
    (rooted : Optimized.Depth.erase vcert.base.cfg root =
      Circuit.Erasure.message vcert.base.compiled.system ⟨entry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    (arguments : DecodesValues vcert.base.specialized.program.enums wires
      (entryValues (args.map .field)))
    (decoded : output.decode vcert.base.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames vcert.vplan.base).Nodup)
    (fixedMaps : List MultiStarkSpec.FixedMapMeta)
    (widths : List Nat) (nodup : widths.Nodup) (layout : MultiStarkSpec.RomLayout)
    (isZk : Bool) (numQueries : Nat) (intervals : Nat → List (Nat × Nat))
    (disjoint : ∀ w ∈ widths, DisjointIntervalsP modulus (intervals w))
    (traces : List (CircuitTrace Fp))
    (satisfied : LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan
      fixedMaps widths 3 true goldilocksV7ExtDegree layout isZk numQueries .friAware root
      (memsegPreambleLedger widths intervals) traces)
    (rowBound : totalWeightedRows callableId vcert.vplan traces ≤ cap)
    (romBound : (extractWidthROM widths layout
      (vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ cap)
    (budget : systemLookupBudget
      (lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps widths
        3 true goldilocksV7ExtDegree layout isZk numQueries .friAware) traces < modulus)
    (romCount : List.Forall₂ (fun w tr => (extractRomEntries w layout tr).length + 1 < modulus)
      widths (vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces))
    (widthBound : ∀ w ∈ widths, w < modulus)
    (memBound : ∀ c ∈ Tiling.Grouped.allChips vcert.vplan.base,
      ∀ m ∈ c.memory, m.value.words.length < modulus)
    (shaped : Tiling.Bridge.Shaped.check
      (Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system)
      (Tiling.Grouped.allChips vcert.vplan.base) callableId root modulus = true)
    (initial : (Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    Run cap vcert.base args := by
  let rom := extractWidthROM widths layout
    (vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
  have valid : rom.Valid :=
    lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod
      goldilocks_sixteen_lt_modulus callableId idOk vcert.vplan vcert.valid
      vcert.base.wellFormedActivation names fixedMaps widths nodup widthBound
      3 goldilocksV7ExtDegree layout isZk numQueries .friAware root intervals
      disjoint traces satisfied romCount
  have ctx : (Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
      (Circuit.Erasure.rawROM rom) root = .ok () := by
    obtain ⟨formed, pub, _, wf⟩ := Circuit.System.checkContext_iff.mp initial
    exact Circuit.System.checkContext_iff.mpr
      ⟨formed, pub, Circuit.Erasure.rawROM_valid valid, wf⟩
  obtain ⟨vrows, count, checked⟩ :=
    lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo
      callableId idOk vcert.vplan vcert.valid vcert.base.wellFormedActivation names
      fixedMaps widths 3 true goldilocksV7ExtDegree layout isZk numQueries .friAware
      root (memsegPreambleLedger widths intervals) traces satisfied
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus
      budget widthBound memBound shaped ctx
  exact run_of_checkMemo vcert valid romBound signed rooted outside
    (count.trans rowBound) capBound checked arguments decoded

/-- The singleton transparent body supplies the exact argument list.
Only the channel and entry index are removed. The caller separately
establishes envelope acceptance and the VM row layout. -/
theorem run_of_verified_leaf (vcert : CompiledVectorizedCertOf source entry id)
    {env : ByteArray} {row : Array Cryptix.CertiFRI.P3.Goldilocks}
    (body : bodyClaims false (env.extract 141 env.size) = some #[row])
    {rom : WidthROM Fp} {vrows : List (Optimized.Vectorize.VecPlanRow Fp)}
    {wires : List (WireValue Fp)} {output : WireValue Fp} {root : Circuit.Message Fp}
    (valid : rom.Valid) (romBound : rom.entries.length ≤ cap)
    (signed : Circuit.Erasure.Signed vcert.base.compiled.system ⟨entry, wires, output⟩)
    (rooted : Optimized.Depth.erase vcert.base.cfg root =
      Circuit.Erasure.message vcert.base.compiled.system ⟨entry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    (rowBound : vcert.vplan.weightedRowCount vrows ≤ cap) (capBound : cap ≤ 2 ^ 39)
    (checked : vcert.vplan.checkMemo (Circuit.Erasure.rawROM rom) root vrows = .ok ())
    (arguments : DecodesValues vcert.base.specialized.program.enums wires
      (entryValues (((row.toList.map baseToFp).drop 2).map .field)))
    (decoded : output.decode vcert.base.specialized.program.enums = some (.tuple [])) :
    Applied cap vcert.base env :=
  ⟨row, body, run_of_checkMemo vcert valid romBound signed rooted outside
    rowBound capBound checked arguments decoded⟩

/-- info: 'IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_of_checkMemo

/-- info: 'IxCCAiur.IxVM.V7VectorRun.run_of_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_of_lowered

/-- info: 'IxCCAiur.IxVM.V7VectorRun.run_of_verified_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_of_verified_leaf

end IxCCAiur.IxVM.V7VectorRun
