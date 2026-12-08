import IxCCAiur.Compression.Refine.ProofDes.Wf

/-! # Representation of keys and batch proofs (`Refine.StarkVerifier.BatchRep`)

PROVISIONAL: these relations stand in for the compound representations of `Refine.Rep` until
those are published; the statements of `Refine.StarkVerifier.Batch*` change to the published
names, not their meaning.

A deployed verifying key (`SystemDeserialize::Sys`) and batch proof (`ProofDeserialize::Batch`)
are trees of enum values (`.construct name "Mk" [...]`), field elements and pointers into the
heap (lists through `Aiur.Library.List.RepList`, digests through a pointer to their four words).
Each relation below states that a source value is the deployed layout of a mirror value; each is
monotone in the heap. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL capsL u64sssL
  openingsL stepsL)

/-! ## Types and list enums -/

abbrev u64T : Generic.Ty := .array .field 8
abbrev extT : Generic.Ty := .array .field 3
abbrev digT : Generic.Ty := .ptr (.array u64T 4)
/-- The type of a deployed list `Lists::List<t>`. -/
abbrev lnT (t : Generic.Ty) : Generic.Ty := .ptr (.named "Lists::Node" [t])
abbrev namedT (n : String) : Generic.Ty := .named n []

def extNodeEnum : String := Aiur.Library.List.nodeEnumName extT
def extListNodeEnum : String := Aiur.Library.List.nodeEnumName (lnT extT)
def roundNodeEnum : String := Aiur.Library.List.nodeEnumName (lnT (lnT extT))
def digNodeEnum : String := Aiur.Library.List.nodeEnumName digT
def capNodeEnum : String := Aiur.Library.List.nodeEnumName (lnT digT)
def u64ListListNodeEnum : String := Aiur.Library.List.nodeEnumName (lnT (lnT u64T))
def sysNodeNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "SystemDeserialize::SysNode")
def lookupNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "SystemDeserialize::SysLookup")
def circuitNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "SystemDeserialize::SysCircuit")
def optIdxNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "SystemDeserialize::OptIdx")
def headerNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "ProofDeserialize::ShardHeader")
def messageNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "ProofDeserialize::BatchMessage")
def proofNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "ProofDeserialize::Proof")
def openingNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "ProofDeserialize::BatchMultiOpening")
def stepNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (namedT "ProofDeserialize::CommitPhaseMultiStep")

/-! ## Mirror lists as lists -/

def sysNodesL : SysNodeList → List SysNode
  | .nil => []
  | .cons x xs => x :: sysNodesL xs

def lookupsL : SysLookupList → List SysLookup
  | .nil => []
  | .cons x xs => x :: lookupsL xs

def circuitsL : SysCircuitList → List SysCircuit
  | .nil => []
  | .cons x xs => x :: circuitsL xs

def optIdxsL : OptIdxList → List OptIdx
  | .nil => []
  | .cons x xs => x :: optIdxsL xs

/-! ## Extension elements, rounds, digests -/

/-- An extension element with canonical coordinates. -/
def RepExt (_h : Heap F) (e : ExtGl) (v : SourceValue F) : Prop := v = extV e ∧ ExtOk e

def RepExtList (h : Heap F) (es : ExtGlList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList extNodeEnum RepExt h (extsL es) v

def RepExtListList (h : Heap F) (ess : ExtGlListList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList extListNodeEnum RepExtList h (extssL ess) v

/-- An opened round (`ProofDeserialize::OpenedRound`), also the pinned values of a batch. -/
def RepRound (h : Heap F) (r : OpenedRound) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList roundNodeEnum RepExtListList h (roundL r) v

/-- A digest pointer (`ProofDeserialize::DigestP`): a pointer to the digest's four words. -/
def RepDigestP (h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  DigestOk d ∧ ∃ (t : Aiur.Ty) (a : Nat), v = .ptr t a ∧ h[a]? = some (digestV d)

/-- A Merkle cap or opening path (`Lists::List<DigestP>`). -/
def RepDigestList (h : Heap F) (ds : DigestBytesList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList digNodeEnum RepDigestP h (digestsL ds) v

def RepCapList (h : Heap F) (cs : MerkleCapList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList capNodeEnum RepDigestList h (capsL cs) v

def RepU64List3 (h : Heap F) (x : U64List3) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList u64ListListNodeEnum RepU64ListList h (u64sssL x) v

theorem repExt_mono : HeapMono₂ RepExt := fun _ _ _ _ _ r => r

theorem repExtList_mono : HeapMono₂ RepExtList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repExt_mono ext r

theorem repExtListList_mono : HeapMono₂ RepExtListList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repExtList_mono ext r

theorem repRound_mono : HeapMono₂ RepRound :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repExtListList_mono ext r

theorem repDigestP_mono : HeapMono₂ RepDigestP := by
  intro _ _ _ _ ext ⟨ok, t, a, hv, ha⟩
  exact ⟨ok, t, a, hv, Heap.Extends.getElem?_eq ext ha⟩

theorem repDigestList_mono : HeapMono₂ RepDigestList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repDigestP_mono ext r

theorem repCapList_mono : HeapMono₂ RepCapList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repDigestList_mono ext r

theorem repU64List3_mono : HeapMono₂ RepU64List3 :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repU64ListList_mono ext r

/-! ## The verifying key -/

def sysNodeE : String := "SystemDeserialize::SysNode"

/-- A circuit node (`SystemDeserialize::SysNode`), its fields canonical. -/
def RepSysNode (_h : Heap F) : SysNode → SourceValue F → Prop
  | .const n, v => v = .construct sysNodeE "Const" [natV n] ∧ Canon n
  | .var a b c, v => v = .construct sysNodeE "Var" [natV a, natV b, natV c] ∧
      Canon a ∧ Canon b ∧ Canon c
  | .pub n, v => v = .construct sysNodeE "Public" [natV n] ∧ Canon n
  | .isFirstRow, v => v = .construct sysNodeE "IsFirstRow" []
  | .isLastRow, v => v = .construct sysNodeE "IsLastRow" []
  | .isTransition, v => v = .construct sysNodeE "IsTransition" []
  | .add a b, v => v = .construct sysNodeE "Add" [natV a, natV b] ∧ Canon a ∧ Canon b
  | .sub a b, v => v = .construct sysNodeE "Sub" [natV a, natV b] ∧ Canon a ∧ Canon b
  | .mul a b, v => v = .construct sysNodeE "Mul" [natV a, natV b] ∧ Canon a ∧ Canon b
  | .neg a, v => v = .construct sysNodeE "Neg" [natV a] ∧ Canon a

def RepSysNodes (h : Heap F) (ns : SysNodeList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList sysNodeNodeEnum RepSysNode h (sysNodesL ns) v

/-- A lookup descriptor (`SystemDeserialize::SysLookup`). -/
def RepSysLookup (h : Heap F) (lk : SysLookup) (v : SourceValue F) : Prop :=
  ∃ av, v = .construct "SystemDeserialize::SysLookup" "Mk" [natV lk.multNode, av] ∧
    Canon lk.multNode ∧ RepNatList h lk.args av

def RepSysLookups (h : Heap F) (ls : SysLookupList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList lookupNodeEnum RepSysLookup h (lookupsL ls) v

/-- A circuit descriptor (`SystemDeserialize::SysCircuit`). -/
def RepSysCircuit (h : Heap F) (c : SysCircuit) (v : SourceValue F) : Prop :=
  ∃ nv zv lv, v = .construct "SystemDeserialize::SysCircuit" "Mk"
      [nv, natV c.nodeCount, zv, natV c.maxDegree, lv, natV c.lookupGroupSize,
        natV c.mainWidth, natV c.prepWidth, natV c.prepHeight, natV c.stage2Width] ∧
    Canon c.nodeCount ∧ Canon c.maxDegree ∧ Canon c.lookupGroupSize ∧ Canon c.mainWidth ∧
    Canon c.prepWidth ∧ Canon c.prepHeight ∧ Canon c.stage2Width ∧
    RepSysNodes h c.nodes nv ∧ RepNatList h c.zeros zv ∧ RepSysLookups h c.lookups lv

def RepSysCircuits (h : Heap F) (cs : SysCircuitList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList circuitNodeEnum RepSysCircuit h (circuitsL cs) v

/-- The parameters (`SystemDeserialize::SysParams`), all canonical. -/
def RepSysParams (_h : Heap F) (p : SysParams) (v : SourceValue F) : Prop :=
  v = .construct "SystemDeserialize::SysParams" "Mk"
      [natV p.logBlowup, natV p.capHeight, natV p.logFinalPolyLen, natV p.maxLogArity,
        natV p.numQueries, natV p.commitPowBits, natV p.queryPowBits, natV p.pinning] ∧
    Canon p.logBlowup ∧ Canon p.capHeight ∧ Canon p.logFinalPolyLen ∧ Canon p.maxLogArity ∧
    Canon p.numQueries ∧ Canon p.commitPowBits ∧ Canon p.queryPowBits ∧ Canon p.pinning

/-- The fixed-trace commitment (`SystemDeserialize::OptCommit`). -/
def RepOptCommit (h : Heap F) : OptCommit → SourceValue F → Prop
  | .noCommit, v => v = .construct "SystemDeserialize::OptCommit" "NoCommit" []
  | .someCommit cap, v => ∃ cv, v = .construct "SystemDeserialize::OptCommit" "SomeCommit" [cv] ∧
      RepDigestList h cap cv

def RepOptIdx (_h : Heap F) : OptIdx → SourceValue F → Prop
  | .noIdx, v => v = .construct "SystemDeserialize::OptIdx" "NoIdx" []
  | .someIdx i, v => v = .construct "SystemDeserialize::OptIdx" "SomeIdx" [natV i] ∧ Canon i

def RepOptIdxs (h : Heap F) (xs : OptIdxList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList optIdxNodeEnum RepOptIdx h (optIdxsL xs) v

/-- **A verifying key** (`SystemDeserialize::Sys`). -/
def RepSys (h : Heap F) (S : SysKey) (v : SourceValue F) : Prop :=
  ∃ pv tv cv ov iv, v = .construct "SystemDeserialize::Sys" "Mk" [pv, tv, cv, ov, iv] ∧
    RepSysParams h S.params pv ∧ RepU64List h S.transcriptLimbs tv ∧
    RepSysCircuits h S.circuits cv ∧ RepOptCommit h S.prepCommit ov ∧
    RepOptIdxs h S.prepIndices iv

theorem repSysNode_mono : HeapMono₂ RepSysNode := fun _ _ _ _ _ r => r

theorem repSysNodes_mono : HeapMono₂ RepSysNodes :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repSysNode_mono ext r

theorem repSysLookup_mono : HeapMono₂ RepSysLookup := by
  intro _ _ _ _ ext ⟨av, hv, c, ha⟩
  exact ⟨av, hv, c, repNatList_mono ext ha⟩

theorem repSysLookups_mono : HeapMono₂ RepSysLookups :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repSysLookup_mono ext r

theorem repSysCircuit_mono : HeapMono₂ RepSysCircuit := by
  intro _ _ _ _ ext ⟨nv, zv, lv, hv, c1, c2, c3, c4, c5, c6, c7, hn, hz, hl⟩
  exact ⟨nv, zv, lv, hv, c1, c2, c3, c4, c5, c6, c7, repSysNodes_mono ext hn,
    repNatList_mono ext hz, repSysLookups_mono ext hl⟩

theorem repSysCircuits_mono : HeapMono₂ RepSysCircuits :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repSysCircuit_mono ext r

theorem repSysParams_mono : HeapMono₂ RepSysParams := fun _ _ _ _ _ r => r

theorem repOptCommit_mono : HeapMono₂ RepOptCommit := by
  intro _ _ x _ ext r
  cases x with
  | noCommit => exact r
  | someCommit cap =>
    obtain ⟨cv, hv, hc⟩ := r
    exact ⟨cv, hv, repDigestList_mono ext hc⟩

theorem repOptIdx_mono : HeapMono₂ RepOptIdx := fun _ _ _ _ _ r => r

theorem repOptIdxs_mono : HeapMono₂ RepOptIdxs :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repOptIdx_mono ext r

theorem repSys_mono : HeapMono₂ RepSys := by
  intro _ _ _ _ ext ⟨pv, tv, cv, ov, iv, hv, hp, ht, hc, ho, hi⟩
  exact ⟨pv, tv, cv, ov, iv, hv, repSysParams_mono ext hp, repU64List_mono ext ht,
    repSysCircuits_mono ext hc, repOptCommit_mono ext ho, repOptIdxs_mono ext hi⟩

/-! ## The batch proof -/

/-- A shard header (`ProofDeserialize::ShardHeader`). -/
def RepHeader (h : Heap F) (hd : ShardHeader) (v : SourceValue F) : Prop :=
  ∃ av cv lv kv, v = .construct "ProofDeserialize::ShardHeader" "Mk" [av, cv, lv, kv] ∧
    RepNatList h hd.active av ∧ RepDigestList h hd.stage1 cv ∧
    RepNatList h hd.logDegrees lv ∧ RepU64ListList h hd.claims kv

def RepHeaders (h : Heap F) (hs : ShardHeaderList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList headerNodeEnum RepHeader h (headersL hs) v

/-- A closure message (`ProofDeserialize::BatchMessage`). -/
def RepMessage (h : Heap F) (m : BatchMessage) (v : SourceValue F) : Prop :=
  ∃ av, v = .construct "ProofDeserialize::BatchMessage" "Mk" [av, u64V m.multiplicity] ∧
    RepU64List h m.args av ∧ U64Ok m.multiplicity

def RepMessages (h : Heap F) (ms : BatchMessageList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList messageNodeEnum RepMessage h (messagesL ms) v

def RepCommitments (h : Heap F) (c : Commitments) (v : SourceValue F) : Prop :=
  ∃ a b q, v = .construct "ProofDeserialize::Commitments" "Mk" [a, b, q] ∧
    RepDigestList h c.stage1 a ∧ RepDigestList h c.stage2 b ∧ RepDigestList h c.quotient q

def RepOpening (h : Heap F) (o : BatchMultiOpening) (v : SourceValue F) : Prop :=
  ∃ a b, v = .construct "ProofDeserialize::BatchMultiOpening" "Mk" [a, b] ∧
    RepU64List3 h o.openedValues a ∧ RepDigestList h o.openingProof b

def RepOpenings (h : Heap F) (os : BatchMultiOpeningList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList openingNodeEnum RepOpening h (openingsL os) v

def RepStep (h : Heap F) (s : CommitPhaseMultiStep) (v : SourceValue F) : Prop :=
  ∃ a b, v = .construct "ProofDeserialize::CommitPhaseMultiStep" "Mk" [natV s.logArity, a, b] ∧
    Canon s.logArity ∧ RepExtListList h s.siblingValues a ∧ RepDigestList h s.openingProof b

def RepSteps (h : Heap F) (ss : CommitPhaseMultiStepList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList stepNodeEnum RepStep h (stepsL ss) v

def RepFriProof (h : Heap F) (f : FriProof) (v : SourceValue F) : Prop :=
  ∃ a b c d e, v = .construct "ProofDeserialize::FriProof" "Mk"
      [a, b, c, d, e, u64V f.queryPowWitness] ∧
    RepCapList h f.commitPhaseCommits a ∧ RepU64List h f.commitPowWitnesses b ∧
    RepOpenings h f.inputOpenings c ∧ RepSteps h f.commitPhaseOpenings d ∧
    RepExtList h f.finalPoly e ∧ U64Ok f.queryPowWitness

def RepPrepOpt (h : Heap F) : PreprocessedOpt → SourceValue F → Prop
  | .noPreprocessed, v => v = .construct "ProofDeserialize::PreprocessedOpt" "NoPreprocessed" []
  | .somePreprocessed r, v =>
    ∃ rv, v = .construct "ProofDeserialize::PreprocessedOpt" "SomePreprocessed" [rv] ∧
      RepRound h r rv

/-- A shard proof (`ProofDeserialize::Proof`). -/
def RepProof (h : Heap F) (p : ShardProof) (v : SourceValue F) : Prop :=
  ∃ av cv xv lv ov qv pv s1 s2, v = .construct "ProofDeserialize::Proof" "Mk"
      [av, cv, xv, lv, ov, qv, pv, s1, s2] ∧
    RepNatList h p.active av ∧ RepCommitments h p.commitments cv ∧
    RepExtList h p.intermediateAccs xv ∧ RepNatList h p.logDegrees lv ∧
    RepFriProof h p.openingProof ov ∧ RepRound h p.quotientOpened qv ∧
    RepPrepOpt h p.preprocessedOpened pv ∧ RepRound h p.stage1Opened s1 ∧
    RepRound h p.stage2Opened s2

def RepProofs (h : Heap F) (ps : ShardProofList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList proofNodeEnum RepProof h (proofsL ps) v

/-- **A batch proof** (`ProofDeserialize::Batch`). -/
def RepBatch (h : Heap F) (B : BatchProof) (v : SourceValue F) : Prop :=
  ∃ hv mv pv nv, v = .construct "ProofDeserialize::Batch" "Mk" [hv, mv, pv, nv] ∧
    RepHeaders h B.headers hv ∧ RepMessages h B.messages mv ∧ RepProofs h B.proofs pv ∧
    RepRound h B.pinned nv

theorem repHeader_mono : HeapMono₂ RepHeader := by
  intro _ _ _ _ ext ⟨av, cv, lv, kv, hv, ha, hc, hl, hk⟩
  exact ⟨av, cv, lv, kv, hv, repNatList_mono ext ha, repDigestList_mono ext hc,
    repNatList_mono ext hl, repU64ListList_mono ext hk⟩

theorem repHeaders_mono : HeapMono₂ RepHeaders :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repHeader_mono ext r

theorem repMessage_mono : HeapMono₂ RepMessage := by
  intro _ _ _ _ ext ⟨av, hv, ha, ok⟩
  exact ⟨av, hv, repU64List_mono ext ha, ok⟩

theorem repMessages_mono : HeapMono₂ RepMessages :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repMessage_mono ext r

theorem repCommitments_mono : HeapMono₂ RepCommitments := by
  intro _ _ _ _ ext ⟨a, b, q, hv, ha, hb, hq⟩
  exact ⟨a, b, q, hv, repDigestList_mono ext ha, repDigestList_mono ext hb,
    repDigestList_mono ext hq⟩

theorem repOpening_mono : HeapMono₂ RepOpening := by
  intro _ _ _ _ ext ⟨a, b, hv, ha, hb⟩
  exact ⟨a, b, hv, repU64List3_mono ext ha, repDigestList_mono ext hb⟩

theorem repOpenings_mono : HeapMono₂ RepOpenings :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repOpening_mono ext r

theorem repStep_mono : HeapMono₂ RepStep := by
  intro _ _ _ _ ext ⟨a, b, hv, c, ha, hb⟩
  exact ⟨a, b, hv, c, repExtListList_mono ext ha, repDigestList_mono ext hb⟩

theorem repSteps_mono : HeapMono₂ RepSteps :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repStep_mono ext r

theorem repFriProof_mono : HeapMono₂ RepFriProof := by
  intro _ _ _ _ ext ⟨a, b, c, d, e, hv, ha, hb, hc, hd, he, ok⟩
  exact ⟨a, b, c, d, e, hv, repCapList_mono ext ha, repU64List_mono ext hb,
    repOpenings_mono ext hc, repSteps_mono ext hd, repExtList_mono ext he, ok⟩

theorem repPrepOpt_mono : HeapMono₂ RepPrepOpt := by
  intro _ _ x _ ext r
  cases x with
  | noPreprocessed => exact r
  | somePreprocessed rd =>
    obtain ⟨rv, hv, hr⟩ := r
    exact ⟨rv, hv, repRound_mono ext hr⟩

theorem repProof_mono : HeapMono₂ RepProof := by
  intro _ _ _ _ ext ⟨av, cv, xv, lv, ov, qv, pv, s1, s2, hv, ha, hc, hx, hl, ho, hq, hp, h1, h2⟩
  exact ⟨av, cv, xv, lv, ov, qv, pv, s1, s2, hv, repNatList_mono ext ha,
    repCommitments_mono ext hc, repExtList_mono ext hx, repNatList_mono ext hl,
    repFriProof_mono ext ho, repRound_mono ext hq, repPrepOpt_mono ext hp,
    repRound_mono ext h1, repRound_mono ext h2⟩

theorem repProofs_mono : HeapMono₂ RepProofs :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repProof_mono ext r

theorem repBatch_mono : HeapMono₂ RepBatch := by
  intro _ _ _ _ ext ⟨hv, mv, pv, nv, e, hh, hm, hp, hn⟩
  exact ⟨hv, mv, pv, nv, e, repHeaders_mono ext hh, repMessages_mono ext hm,
    repProofs_mono ext hp, repRound_mono ext hn⟩

end Refine.StarkVerifier
