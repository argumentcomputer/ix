import IxCCAiur.Compression.Refine.Rep.Proof

/-! # System keys in the heap (`Refine.Rep.Sys`)

The representation relations of the values `SystemDeserialize::read_system` builds against the
mirror's key (`StarkWire.SysKey`):

| deployed (`SystemDeserialize::…`) | mirror (`StarkWire.…`) | relation                       |
|-----------------------------------|------------------------|--------------------------------|
| `SysNode`                         | `SysNode`              | `RepSysNode` (`sysNodeV`)      |
| `SysLookup`                       | `SysLookup`            | `RepSysLookup`                 |
| `SysCircuit`                      | `SysCircuit`           | `RepSysCircuit`                |
| `SysParams`                       | `SysParams`            | `RepSysParams` (`sysParamsV`)  |
| `OptCommit`                       | `OptCommit`            | `RepOptCommit`                 |
| `OptIdx`                          | `OptIdx`               | `RepOptIdx` (`optIdxV`)        |
| `Sys`                             | `SysKey`               | `RepSys`                       |

with the lists `Rep…List`. Every scalar is a canonical field element (`…Canon`); the
preprocessed commitment is a `ProofDeserialize::MerkleCap` (`RepMerkleCap`), the transcript limbs
a `Lists::List<UInt64::U64>` (`RepU64List`). Every relation is monotone in the heap. -/

set_option autoImplicit false

namespace Refine

open Aiur Aiur.Generic
open Aiur.Library.List (RepList repList_heapMono₂)
open StarkWire
open MultiStark (F)

def sysNodeNodeEnum : String := namedNodeEnum "SystemDeserialize::SysNode"
def sysLookupNodeEnum : String := namedNodeEnum "SystemDeserialize::SysLookup"
def sysCircuitNodeEnum : String := namedNodeEnum "SystemDeserialize::SysCircuit"
def optIdxNodeEnum : String := namedNodeEnum "SystemDeserialize::OptIdx"

/-- A mirror expression node as the deployed `SystemDeserialize::SysNode`. -/
def sysNodeV : SysNode → SourceValue F
  | .const c => .construct "SystemDeserialize::SysNode" "Const" [natV c]
  | .var s o i => .construct "SystemDeserialize::SysNode" "Var" [natV s, natV o, natV i]
  | .pub i => .construct "SystemDeserialize::SysNode" "Public" [natV i]
  | .isFirstRow => .construct "SystemDeserialize::SysNode" "IsFirstRow" []
  | .isLastRow => .construct "SystemDeserialize::SysNode" "IsLastRow" []
  | .isTransition => .construct "SystemDeserialize::SysNode" "IsTransition" []
  | .add a b => .construct "SystemDeserialize::SysNode" "Add" [natV a, natV b]
  | .sub a b => .construct "SystemDeserialize::SysNode" "Sub" [natV a, natV b]
  | .mul a b => .construct "SystemDeserialize::SysNode" "Mul" [natV a, natV b]
  | .neg a => .construct "SystemDeserialize::SysNode" "Neg" [natV a]

/-- The fields of a node are canonical field elements. -/
def SysNodeCanon : SysNode → Prop
  | .const c => Canon c
  | .var s o i => Canon s ∧ Canon o ∧ Canon i
  | .pub i => Canon i
  | .isFirstRow | .isLastRow | .isTransition => True
  | .add a b | .sub a b | .mul a b => Canon a ∧ Canon b
  | .neg a => Canon a

def RepSysNode (_h : Heap F) (n : SysNode) (v : SourceValue F) : Prop :=
  v = sysNodeV n ∧ SysNodeCanon n

/-- `Lists::List<SysNode>`. -/
def RepSysNodeList (h : Heap F) (xs : SysNodeList) (v : SourceValue F) : Prop :=
  RepList sysNodeNodeEnum RepSysNode h xs.toL v

/-- `SystemDeserialize::SysLookup::Mk(multiplicity node, argument nodes)`. -/
def RepSysLookup (h : Heap F) (l : SysLookup) (v : SourceValue F) : Prop :=
  ∃ a, v = .construct "SystemDeserialize::SysLookup" "Mk" [natV l.multNode, a] ∧
    Canon l.multNode ∧ RepNatList h l.args a

/-- `Lists::List<SysLookup>`. -/
def RepSysLookupList (h : Heap F) (xs : SysLookupList) (v : SourceValue F) : Prop :=
  RepList sysLookupNodeEnum RepSysLookup h xs.toL v

/-- The scalars of a circuit are canonical field elements. -/
def SysCircuitCanon (c : SysCircuit) : Prop :=
  Canon c.nodeCount ∧ Canon c.maxDegree ∧ Canon c.lookupGroupSize ∧ Canon c.mainWidth ∧
    Canon c.prepWidth ∧ Canon c.prepHeight ∧ Canon c.stage2Width

/-- `SystemDeserialize::SysCircuit::Mk(nodes, ncount, zeros, md, lks, k, mw, pw, ph, s2w)`. -/
def RepSysCircuit (h : Heap F) (c : SysCircuit) (v : SourceValue F) : Prop :=
  ∃ n z l, v = .construct "SystemDeserialize::SysCircuit" "Mk"
      [n, natV c.nodeCount, z, natV c.maxDegree, l, natV c.lookupGroupSize, natV c.mainWidth,
        natV c.prepWidth, natV c.prepHeight, natV c.stage2Width] ∧
    RepSysNodeList h c.nodes n ∧ RepNatList h c.zeros z ∧ RepSysLookupList h c.lookups l ∧
    SysCircuitCanon c

/-- `Lists::List<SysCircuit>`. -/
def RepSysCircuitList (h : Heap F) (xs : SysCircuitList) (v : SourceValue F) : Prop :=
  RepList sysCircuitNodeEnum RepSysCircuit h xs.toL v

/-- Mirror parameters as the deployed `SystemDeserialize::SysParams`. -/
def sysParamsV (s : SysParams) : SourceValue F :=
  .construct "SystemDeserialize::SysParams" "Mk"
    [natV s.logBlowup, natV s.capHeight, natV s.logFinalPolyLen, natV s.maxLogArity,
      natV s.numQueries, natV s.commitPowBits, natV s.queryPowBits, natV s.pinning]

def SysParamsCanon (s : SysParams) : Prop :=
  Canon s.logBlowup ∧ Canon s.capHeight ∧ Canon s.logFinalPolyLen ∧ Canon s.maxLogArity ∧
    Canon s.numQueries ∧ Canon s.commitPowBits ∧ Canon s.queryPowBits ∧ Canon s.pinning

def RepSysParams (_h : Heap F) (s : SysParams) (v : SourceValue F) : Prop :=
  v = sysParamsV s ∧ SysParamsCanon s

/-- `SystemDeserialize::OptCommit`. -/
def RepOptCommit (h : Heap F) : OptCommit → SourceValue F → Prop
  | .noCommit, v => v = .construct "SystemDeserialize::OptCommit" "NoCommit" []
  | .someCommit c, v =>
    ∃ a, v = .construct "SystemDeserialize::OptCommit" "SomeCommit" [a] ∧ RepMerkleCap h c a

/-- A mirror index as the deployed `SystemDeserialize::OptIdx`. -/
def optIdxV : OptIdx → SourceValue F
  | .noIdx => .construct "SystemDeserialize::OptIdx" "NoIdx" []
  | .someIdx i => .construct "SystemDeserialize::OptIdx" "SomeIdx" [natV i]

def OptIdxCanon : OptIdx → Prop
  | .noIdx => True
  | .someIdx i => Canon i

def RepOptIdx (_h : Heap F) (o : OptIdx) (v : SourceValue F) : Prop := v = optIdxV o ∧ OptIdxCanon o

/-- `Lists::List<OptIdx>`. -/
def RepOptIdxList (h : Heap F) (xs : OptIdxList) (v : SourceValue F) : Prop :=
  RepList optIdxNodeEnum RepOptIdx h xs.toL v

/-- **A deployed `SystemDeserialize::Sys`** `Mk(params, transcript limbs, circuits, preprocessed
commitment, preprocessed indices)` holding the mirror key `k`. -/
def RepSys (h : Heap F) (k : SysKey) (v : SourceValue F) : Prop :=
  ∃ l c o i, v = .construct "SystemDeserialize::Sys" "Mk" [sysParamsV k.params, l, c, o, i] ∧
    SysParamsCanon k.params ∧ RepU64List h k.transcriptLimbs l ∧
    RepSysCircuitList h k.circuits c ∧ RepOptCommit h k.prepCommit o ∧
    RepOptIdxList h k.prepIndices i

theorem repSysNode_mono : HeapMono₂ RepSysNode := fun _ _ _ _ _ r => r

theorem repSysNodeList_mono : HeapMono₂ RepSysNodeList :=
  fun _ _ _ _ ext r => repList_heapMono₂ sysNodeNodeEnum repSysNode_mono ext r

theorem repSysLookup_mono : HeapMono₂ RepSysLookup := by
  intro h₁ h₂ l v ext ⟨a, hv, hc, ha⟩
  exact ⟨a, hv, hc, repNatList_mono ext ha⟩

theorem repSysLookupList_mono : HeapMono₂ RepSysLookupList :=
  fun _ _ _ _ ext r => repList_heapMono₂ sysLookupNodeEnum repSysLookup_mono ext r

theorem repSysCircuit_mono : HeapMono₂ RepSysCircuit := by
  intro h₁ h₂ c v ext ⟨n, z, l, hv, hn, hz, hl, hc⟩
  exact ⟨n, z, l, hv, repSysNodeList_mono ext hn, repNatList_mono ext hz,
    repSysLookupList_mono ext hl, hc⟩

theorem repSysCircuitList_mono : HeapMono₂ RepSysCircuitList :=
  fun _ _ _ _ ext r => repList_heapMono₂ sysCircuitNodeEnum repSysCircuit_mono ext r

theorem repSysParams_mono : HeapMono₂ RepSysParams := fun _ _ _ _ _ r => r

theorem repOptCommit_mono : HeapMono₂ RepOptCommit := by
  intro h₁ h₂ o v ext r
  cases o with
  | noCommit => exact r
  | someCommit c =>
    obtain ⟨a, hv, ha⟩ := r
    exact ⟨a, hv, repMerkleCap_mono ext ha⟩

theorem repOptIdx_mono : HeapMono₂ RepOptIdx := fun _ _ _ _ _ r => r

theorem repOptIdxList_mono : HeapMono₂ RepOptIdxList :=
  fun _ _ _ _ ext r => repList_heapMono₂ optIdxNodeEnum repOptIdx_mono ext r

theorem repSys_mono : HeapMono₂ RepSys := by
  intro h₁ h₂ k v ext ⟨l, c, o, i, hv, hp, hl, hc, ho, hi⟩
  exact ⟨l, c, o, i, hv, hp, repU64List_mono ext hl, repSysCircuitList_mono ext hc,
    repOptCommit_mono ext ho, repOptIdxList_mono ext hi⟩

end Refine
