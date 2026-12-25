import Ix.Cert.MultiStark.KeyGraph
import Ix.Cert.MultiStark.FixedTables
import Ix.Cert.MultiStark.FieldModel
import Aiur.Optimized.Vectorize.Plan

/-! # A verifying key computed in Lean from the Aiur lowering

`formalKeyOf params inputs tables` is the whole verifying key of a lowered Aiur system:

* its circuits are `KeyGraph.keyCircuitsOf` of the circuit inputs, each against its lowered
  circuit (`KeyGraph.lowerInput`), with constants read into `Goldilocks` by `toFelt`;
* its preprocessed indices rank the circuits with a fixed trace;
* its digest is `vkDigestOf` of the circuits, with the root degrees `KeyCircuit.validate`
  returns;
* its preprocessed commitment, when some circuit has a fixed trace, is the one root
  `FixedKeygen.fixedRoot sys T` of the fixed traces `T = FixedTables.fixedTrace sys tables`, `sys`
  the pinned system of the key's template (`Pinned.templateKey`).

It fails closed: the key must pass `Key.check`, `Key.wireOk`, and, with fixed traces,
`FixedTables.fixedCheck`. `lowerFullInputs` is the list of circuit inputs that
`lowerFullSystem` compiles, so `lowerFullSystem = (lowerFullInputs …).map lowerInput`
(`lowerFullSystem_eq_map_lowerInput`). `compileGraph` normalizes through `AirExpr.ofOps`
(`Ix/Cert/MultiStark/ExprOps.lean`) to match Rust `multi-stark`'s frontend constant folding.

### Verifying-Key Provenance & Trust Boundary
1. **Kernel-checked refinement:** `formalKeyOf_refines_lowerFullSystem` and
   `keyBytes_refines_lowerFullSystem` (audited in `Ix/Cert/MultiStark/FormalKeyAudit.lean`,
   standard axioms only) prove `KeyGraphRefinesLowering` and `decodeKey (encodeKey k) = .ok k`;
   `formalKeyOfCert_fixedTableSem` (`CertFixedTables.lean`) links the preprocessed commitment
   to `FixedTableSem` when `key.preprocessedCommit.isSome = true`.
2. **Evaluated pin parity (not kernel-checked):** `lake env lean --run Scripts/CheckFormalKeys.lean`
   (running `Tests/Ix/KeyParity.lean pins tools/formal-aiur.keys`) checks in compiled Lean that
   `BLAKE3(encodeKey (formalKey P)) = pin` and matches the Rust prover's derived key bytes
   (so the Rust key builder stays outside the trust boundary under BLAKE3 collision resistance).
3. **Runtime check:** `ix verify` requires `BLAKE3(keyBytes) = pin` against `tools/formal-aiur.keys`,
   which pins `ixvm-a`, `ixvm-c`, `ixvm-c-pin`, `verifier`, `aggregation`, `aggregation-c`,
   six 1-hop `compiled-trace-v1` shrinker keys, and six 4-hop `lean-tiling2-v1` shrinker keys
   (backed by `tools/ep1-tiling2/` and `OuterTiling2Key`).
4. **Regenerating pins:** build `lake build formal-keys`, run
   `lake env lean --run Scripts/CheckFormalKeys.lean --update` (or `--update-tiling2` for 4-hop
   EP1 keys), and review `git diff tools/formal-aiur.keys`.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.KeyGraph

/-- A `Fp` value as a key constant: its canonical representative. -/
def toFelt (x : Fp) : Goldilocks := Goldilocks.ofNat x.val

instance : Hashable Fp := ⟨fun x => hash x.val⟩

/-- The circuit inputs `lowerFullSystem` compiles: function circuits, fixed tables, memory. -/
def lowerFullInputs {F : Type} [Field F] [DecidableEq F] {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Optimized.Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup : Nat) (segmented : Bool)
    (romLayout : RomLayout := .vectorized) : List (CircuitInput F) :=
  lowerPlanFunctionsOrdered callableId plan ++
    lowerFixedTables (F := F) fixedMaps logBlowup ++
    lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout

theorem lowerFullSystem_eq_map_lowerInput {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Optimized.Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup : Nat) (segmented : Bool)
    (extDegree : Nat) (romLayout : RomLayout) :
    lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout =
      (lowerFullInputs callableId plan fixedMaps romWidths logBlowup segmented romLayout).map
        (lowerInput logBlowup extDegree) := rfl

/-- The circuit inputs `lowerVectorizedFullSystem` compiles: vectorized/grouped function circuits,
fixed tables, and memory circuits. -/
def lowerVectorizedFullInputs {F : Type} [Field F] [DecidableEq F] {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Optimized.Vectorize.VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup : Nat) (segmented : Bool)
    (romLayout : RomLayout := .vectorized) : List (CircuitInput F) :=
  Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan ++
    lowerFixedTables (F := F) fixedMaps logBlowup ++
    lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout

theorem lowerVectorizedFullSystem_eq_map_lowerInput {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Optimized.Vectorize.VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup : Nat) (segmented : Bool)
    (extDegree : Nat) (romLayout : RomLayout) :
    Optimized.Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup
        segmented extDegree romLayout =
      (lowerVectorizedFullInputs callableId vplan fixedMaps romWidths logBlowup segmented
        romLayout).map (lowerInput logBlowup extDegree) := rfl

/-- The preprocessed index of each circuit: its rank among the circuits with a fixed trace. -/
def prepIndices (circuits : Array KeyCircuit) : Array (Option Nat) :=
  (circuits.foldl (init := (#[], 0)) fun (out, k) c =>
    if c.preprocessedHeight != 0 then (out.push (some k), k + 1) else (out.push none, k)).1

/-- A key from its parameters, circuits and preprocessed commitment, with the digest of its
circuits; fails unless it passes `Key.check` and `Key.wireOk`. -/
def assembleKey (params : KeyParams) (circuits : Array KeyCircuit)
    (commit : Option (Array Digest)) : Except String Key :=
  match circuits.mapM (KeyCircuit.validate params.logBlowup) with
  | none => .error "a circuit record fails KeyCircuit.validate"
  | some userMax =>
    let k : Key :=
      { vkDigest := vkDigestOf circuits userMax
        params
        circuits
        preprocessedCommit := commit
        preprocessedIndices := prepIndices circuits }
    if k.check && k.wireOk then .ok k
    else .error "the key fails Key.check or does not fit the wire format"

/-- The key with fixed traces: the template's circuits with the one root of the fixed traces of
the template's pinned system. -/
def withFixedRoot (template : Key) (tables : Array FixedTables.Table) : Except String Key :=
  match template.toPinnedSystem with
  | none => .error "the key has no pinned system"
  | some sys =>
    let T := FixedTables.fixedTrace sys tables
    let k := { template with preprocessedCommit := some #[FixedKeygen.fixedRoot sys T] }
    if k.check && k.wireOk && FixedTables.fixedCheck k T then .ok k
    else .error "the key with its fixed root fails Key.check, the wire format or fixedCheck"

/-- **The verifying key of a lowered Aiur system**, computed in Lean. -/
def formalKeyOf (params : KeyParams) (inputs : List (CircuitInput Fp))
    (tables : Array FixedTables.Table) : Except String Key :=
  match keyCircuitsOf toFelt params.logBlowup goldilocksExtDegree inputs with
  | .error e => .error e
  | .ok cs =>
    if cs.toArray.all (·.preprocessedHeight == 0) then assembleKey params cs.toArray none
    else
      match assembleKey params cs.toArray (some #[default]) with
      | .error e => .error e
      | .ok template => withFixedRoot template tables

end Ix.Cert.MultiStark.FormalKey
