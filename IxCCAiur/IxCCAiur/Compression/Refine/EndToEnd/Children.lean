import IxCCAiur.Compression.Refine.Aggr.Slice
import IxCCAiur.Compression.Refine.EndToEnd.AggrChildren
import IxCCAiur.Compression.Refine.EndToEnd.RunChainChildrenV2

/-! # The children of an `ix_aggr` execution by kind, read off its recorded calls (`Refine.EndToEnd.Children`)

`Refine.Aggr.childDec R cs i` reads the `i`-th child check of an execution off its calls (key
bytes of the last `read_system` before the check, claims bytes of the next `read_claims`, the
canonical encoding of the batch the next `verify_batch` checks). This file classifies the checks
and adds the IxVM batches of range roots, so that the children of an execution, by kind
(`WireBridge.AggrChildren.AggrChild`), are a definition of its calls.

* The kind of a check: the last of `Aggregation::aggr_load_sys` and `Aggregation::aggr_dynamic_link`
  before it. Under `aggr_dynamic_link` it is the external check of shape `17`, whose output
  statement bytes are the stream argument of the next `Aggregation::aggr_parse_dynamic_link`; under
  `aggr_load_sys(kind, …)` it is an IxVM batch when `kind = 0` and a recursive proof otherwise.
* A range root (a call of `Aggregation::aggr_range_root`) holds the IxVM batch it closes: its key
  bytes are the stream argument of the last `read_system` before the root's
  `Aggregation::aggr_load_preamble`, and its preamble bytes the stream argument of the next
  `Blake3::bytes_to_addr` after it (the hash of the preamble against the statement's batch
  digest). The range leaves are not in the root's calls: they are the shard proofs verified by the
  range leaves below the root, which `AggrChild.range` carries.
* `aggrChildrenDec R cs`: the classified child checks in call order, then the range batches.
* `execChildrenDec R dV dA`: the relation of the calls of an execution to the nodes of its
  children (`Ix.Cert.Aggr.RecursionIx.AggregateExecution`, `RecursionPcdDepth.AggrWitnessed`): some
  children by kind whose skeleton is `aggrChildrenDec R cs`, each accepted as its kind requires,
  with their nodes.
* `AggrExecH2 R`: the refinement facts this needs and the module owners prove, as hypotheses with
  their exact statements: every non-range child of an accepting execution is accepted as its kind
  requires, for the digests of the allowed blob. `aggrExecH2_uniform` derives from it the
  conclusion of `Refine.Aggr.ix_aggr_children_accepted` (uniform child check, or the external
  check with the core): `AggrExecH2` adds to `IxAggrGood` that the key digest a check is held to
  is the one its `aggr_load_sys` kind selects, and the security envelope and the address binding
  of the external key of shape `17`. -/

set_option autoImplicit false

namespace Refine.EndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open Refine.Aggr
open WireBridge.AggrChildren
open MultiStarkSource.Aggregate (W)
open Ix.Cert.Aggr.Recursion (ByteNode)

def rangeRootName : String := "Aggregation::aggr_range_root"
def loadPreambleName : String := "Aggregation::aggr_load_preamble"
def bytesToAddrName : String := "Blake3::bytes_to_addr"
def parseDynLinkName : String := "Aggregation::aggr_parse_dynamic_link"

/-- The positions of the calls named `n`, in call order. -/
def positions (n : String) (cs : List (Call F)) : List Nat :=
  (List.range cs.length).filter fun j => (cs[j]?.map (·.name == n)).getD false

/-- The position of the first call named `n` after position `j`. -/
def nextPos (n : String) (cs : List (Call F)) (j : Nat) : Option Nat :=
  ((List.range cs.length).filter fun k => j < k && (cs[k]?.map (·.name == n)).getD false).head?

/-- The kind argument of `aggr_load_sys(kind, …)` is `0`. -/
def isKindZero : List (SourceValue F) → Bool
  | .field x :: _ => x == 0
  | _ => false

/-- **The kind of the check at position `j`**, with the node it reads. -/
def kindAt (cs : List (Call F)) (j : Nat) (n : ByteNode) : AggrChild :=
  match lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j with
  | some cE =>
    if cE.name = dynLinkName then
      .external n (((nextCall parseDynLinkName cs j).bind streamArg).getD [])
    else if isKindZero cE.args then .vm n else .aggr n
  | none => .aggr n

/-- The `i`-th child check, classified. -/
def checkChild (R : RepIface) (cs : List (Call F)) (i : Nat) : AggrChild :=
  match checkIdx cs i with
  | some j => kindAt cs j (childDec R cs i)
  | none => .aggr (childDec R cs i)

/-- The IxVM batch of the range root at position `j`, without its range leaves. -/
def rangeAt (cs : List (Call F)) (j : Nat) : AggrChild :=
  match nextPos loadPreambleName cs j with
  | some p =>
    .range (((lastCall (·.name == readSystemName) cs p).bind streamArg).getD [])
      (((nextCall bytesToAddrName cs p).bind streamArg).getD []) []
  | none => .range [] [] []

/-- **The children of an execution with calls `cs`, by kind**: its child checks in call order,
classified, then the IxVM batches of its range roots (without their leaves). -/
def aggrChildrenDec (R : RepIface) (cs : List (Call F)) : List AggrChild :=
  (List.range (Ix.Cert.Aggr.RecursionIx.childChecks cs).length).map (checkChild R cs) ++
    (positions rangeRootName cs).map (rangeAt cs)

/-- **The children of an execution as nodes.** Some children by kind, whose skeleton is
`aggrChildrenDec R cs`, each accepted as its kind requires with the digests `dV`, `dA`, and the
nodes `ns` are their nodes (byte nodes of the checks, assembled nodes of the range batches). -/
def execChildrenDec (R : RepIface) (dV dA : Digest32Words) (cs : List (Call F))
    (ns : List Ix.Cert.Aggr.Recursion.ByteNode) : Prop :=
  ∃ acs : List AggrChild, acs.map AggrChild.skeleton = aggrChildrenDec R cs ∧
    ns = acs.map AggrChild.node ∧ ∀ c ∈ acs, AggrChildAccepted dV dA c

theorem skeleton_rangeAt (cs : List (Call F)) (j : Nat) :
    (rangeAt cs j).skeleton = rangeAt cs j := by
  unfold rangeAt
  split <;> rfl

theorem skeleton_kindAt (cs : List (Call F)) (j : Nat) (n : ByteNode) :
    (kindAt cs j n).skeleton = kindAt cs j n := by
  unfold kindAt
  repeat' split
  all_goals rfl

/-- The decoder lists skeletons. -/
theorem skeleton_aggrChildrenDec (R : RepIface) (cs : List (Call F)) :
    (aggrChildrenDec R cs).map AggrChild.skeleton = aggrChildrenDec R cs := by
  unfold aggrChildrenDec
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    show (checkChild R cs i).skeleton = checkChild R cs i
    unfold checkChild
    split
    · exact skeleton_kindAt cs _ _
    · rfl
  · exact List.map_congr_left fun j _ => skeleton_rangeAt cs j

/-! ## The refinement facts, as hypotheses -/

/-- **The refinement facts the children by kind need** (their owners prove them): on every
accepting execution of `MultiStark::ix_aggr` within the execution bound there is the 80-byte
allowed blob whose packed BLAKE3 digest is the first public input, and every child check of the
execution, classified, is accepted as its kind requires with the key digests the blob pins
(`IxAggrGood` with the kind of each check and the dynamic-link checks of shape `17`). -/
structure AggrExecH2 (R : RepIface) : Prop where
  children_accepted : ∀ {args : List (SourceValue F)} {r : SourceValue F} {h : Heap F}
    {cs : List (Call F)},
    ObsFn W "MultiStark::ix_aggr" args [] r h cs → FieldArgsBounded cs callBound →
    ∃ blob : List UInt8, blob.length = 80 ∧ args.head? = some (wordsV (keyDigest blob)) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        AggrChildAccepted (allowedV blob) (allowedA blob) (checkChild R cs i)

/-- **The non-range children of an execution are accepted.** Under `AggrExecH2`, every child
check of an accepting execution within the bound is accepted as its kind requires. -/
theorem checkChild_accepted {R : RepIface} (H : AggrExecH2 R) {args : List (SourceValue F)}
    {r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" args [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 80 ∧ args.head? = some (wordsV (keyDigest blob)) ∧
      ∀ c ∈ (List.range (Ix.Cert.Aggr.RecursionIx.childChecks cs).length).map (checkChild R cs),
        AggrChildAccepted (allowedV blob) (allowedA blob) c := by
  obtain ⟨blob, hl, ha, hall⟩ := H.children_accepted ob hb
  refine ⟨blob, hl, ha, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  exact hall i (List.mem_range.1 hi)

/-- **The classification of a child check.** The `i`-th child, classified, is the node of the
check as an IxVM batch, as a recursive proof, or, when the check is the external one of
`aggr_dynamic_link`, as the external child with some output statement bytes. -/
theorem checkChild_cases (R : RepIface) (cs : List (Call F)) (i : Nat) :
    checkChild R cs i = .vm (childDec R cs i) ∨ checkChild R cs i = .aggr (childDec R cs i) ∨
      (ExternalCheck cs i ∧ ∃ out, checkChild R cs i = .external (childDec R cs i) out) := by
  unfold checkChild
  cases hj : checkIdx cs i with
  | none => exact Or.inr (Or.inl rfl)
  | some j =>
    dsimp only
    unfold kindAt
    cases hE : lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j with
    | none => exact Or.inr (Or.inl rfl)
    | some cE =>
      dsimp only
      by_cases hn : cE.name = dynLinkName
      · exact Or.inr (Or.inr ⟨⟨j, cE, hj, hE, hn⟩,
          ((nextCall parseDynLinkName cs j).bind streamArg).getD [], by simp only [hn, ↓reduceIte]⟩)
      · by_cases hk : isKindZero cE.args = true
        · exact Or.inl (by simp only [hn, hk, ↓reduceIte])
        · exact Or.inr (Or.inl (by simp only [hn, hk, Bool.false_eq_true, ↓reduceIte]))

/-- **What the circuit checks of a classified child gives the uniform form.** A child check
accepted as its kind requires is accepted by the uniform child check `ChildAcceptedInCircuit`
or is the external check of `aggr_dynamic_link` with the decode/verify core accepting. -/
theorem uniform_of_checkChild {R : RepIface} {cs : List (Call F)} {i : Nat}
    {dV dA : Digest32Words} (h : AggrChildAccepted dV dA (checkChild R cs i)) :
    IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit dV dA (childDec R cs i) ∨
      (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) := by
  rcases checkChild_cases R cs i with he | he | ⟨hx, out, he⟩
  · rw [he] at h
    exact Or.inl ⟨0, h⟩
  · rw [he] at h
    exact Or.inl ⟨1, h⟩
  · rw [he] at h
    exact Or.inr ⟨hx, h.2.2.2.2⟩

/-- **`AggrExecH2` gives the conclusion of `Refine.Aggr.ix_aggr_children_accepted`.** -/
theorem aggrExecH2_uniform {R : RepIface} (H : AggrExecH2 R) {args : List (SourceValue F)}
    {r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" args [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 80 ∧ args.head? = some (wordsV (keyDigest blob)) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit (allowedV blob) (allowedA blob)
          (childDec R cs i) ∨ (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) := by
  obtain ⟨blob, hl, ha, hall⟩ := H.children_accepted ob hb
  exact ⟨blob, hl, ha, fun i hi => uniform_of_checkChild (hall i hi)⟩

/-! ## The pipeline's root relation at the decoder -/

/-- The root relation of the pipeline at the decoder of this file: `RunChain.AggrExecChildren` with
`chDec := aggrChildrenDec R`. -/
abbrev AggrExecChildrenDec (R : RepIface) (dV dA : Digest32Words) (c : List UInt8)
    (cs : List AggrChild) : Prop :=
  IxCCAiur.Compression.RunChain.AggrExecChildren dV dA (aggrChildrenDec R) c cs

end Refine.EndToEnd
