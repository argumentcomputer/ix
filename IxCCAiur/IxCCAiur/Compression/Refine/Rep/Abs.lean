import IxCCAiur.Compression.Refine.Rep.Sys

/-! # Decoding heap values back to the mirror (`Refine.Rep.Abs`)

Total decoders `abs… : Heap F → SourceValue F → Option …` from deployed values to mirror values,
one per representation relation, with soundness `Rep… h x v → abs… h v = some x`
(`abs…_sound`). Lists are decoded by `decList` with fuel `h.length`, enough for every
represented list (`RepLinkedList.length_lt`). A field element decodes to its canonical natural,
so the canonicity in the relations is what makes decoding exact.

The children of an aggregation execution are defined through these decoders: the batch a
recorded `StarkVerifier::verify_batch` call verified is `absBatch c.heap c.args[1]`, its key
`absSys`, its bytes `absBytes`. -/

set_option autoImplicit false

namespace Refine

open Aiur Aiur.Generic
open StarkWire
open MultiStark (F)

/-! ## Scalars -/

/-- A field element as its canonical natural. -/
def decNat : SourceValue F → Option Nat
  | .field x => some x.val
  | _ => none

theorem decNat_natV {n : Nat} (hn : Canon n) : decNat (natV n) = some n := by
  simp only [decNat, Option.some.injEq]
  exact ZMod.val_cast_of_lt hn

theorem canon_of_byte {n : Nat} (hn : n < 256) : Canon n := by
  unfold Canon; exact Nat.lt_of_lt_of_le hn (by decide)

/-- A word: eight field elements. -/
def decU64 : SourceValue F → Option U64Bytes
  | .tuple [.field a0, .field a1, .field a2, .field a3, .field a4, .field a5, .field a6,
      .field a7] =>
    some ⟨a0.val, a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, a7.val⟩
  | _ => none

theorem decU64_u64V {x : U64Bytes} (hx : U64Ok x) : decU64 (u64V x) = some x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [decU64, u64V, natV, ZMod.val_cast_of_lt (canon_of_byte h0),
    ZMod.val_cast_of_lt (canon_of_byte h1), ZMod.val_cast_of_lt (canon_of_byte h2),
    ZMod.val_cast_of_lt (canon_of_byte h3), ZMod.val_cast_of_lt (canon_of_byte h4),
    ZMod.val_cast_of_lt (canon_of_byte h5), ZMod.val_cast_of_lt (canon_of_byte h6),
    ZMod.val_cast_of_lt (canon_of_byte h7)]

/-- An extension element: three field elements. -/
def decExt : SourceValue F → Option ExtGl
  | .tuple [.field a, .field b, .field c] => some { c0 := a.val, c1 := b.val, c2 := c.val }
  | _ => none

theorem decExt_extV {e : ExtGl} (he : ExtOk e) : decExt (extV e) = some e := by
  obtain ⟨h0, h1, h2⟩ := he
  simp only [decExt, extV, natV, ZMod.val_cast_of_lt h0, ZMod.val_cast_of_lt h1,
    ZMod.val_cast_of_lt h2]

/-- A digest: four words. -/
def decDigest : SourceValue F → Option DigestBytes
  | .tuple [w0, w1, w2, w3] =>
    match decU64 w0, decU64 w1, decU64 w2, decU64 w3 with
    | some d0, some d1, some d2, some d3 => some { d0 := d0, d1 := d1, d2 := d2, d3 := d3 }
    | _, _, _, _ => none
  | _ => none

theorem decDigest_digestV {d : DigestBytes} (hd : DigestOk d) : decDigest (digestV d) = some d := by
  obtain ⟨h0, h1, h2, h3⟩ := hd
  simp [decDigest, digestV, decU64_u64V h0, decU64_u64V h1, decU64_u64V h2, decU64_u64V h3]

/-- A digest pointer: the digest in its cell. -/
def absDigestP (h : Heap F) : SourceValue F → Option DigestBytes
  | .ptr _ a =>
    match h[a]? with
    | some v => decDigest v
    | none => none
  | _ => none

theorem absNat_sound {h : Heap F} {n : Nat} {v : SourceValue F} (r : RepNat h n v) :
    decNat v = some n := by
  obtain ⟨rfl, hn⟩ := r; exact decNat_natV hn

theorem absU64_sound {h : Heap F} {x : U64Bytes} {v : SourceValue F} (r : RepU64 h x v) :
    decU64 v = some x := by
  obtain ⟨rfl, hx⟩ := r; exact decU64_u64V hx

theorem absExt_sound {h : Heap F} {x : ExtGl} {v : SourceValue F} (r : RepExt h x v) :
    decExt v = some x := by
  obtain ⟨rfl, hx⟩ := r; exact decExt_extV hx

theorem absDigestP_sound {h : Heap F} {d : DigestBytes} {v : SourceValue F}
    (r : RepDigestP h d v) : absDigestP h v = some d := by
  obtain ⟨a, rfl, ha, hd⟩ := r
  simp [absDigestP, ha, decDigest_digestV hd]

/-! ## Lists -/

/-- `Lists::List<Field>` as canonical naturals. -/
def absNatList (h : Heap F) (v : SourceValue F) : Option NatList :=
  (decList decNat h h.length v).map NatList.ofL

/-- `Lists::List<UInt64::U64>`. -/
def absU64List (h : Heap F) (v : SourceValue F) : Option U64List :=
  (decList decU64 h h.length v).map U64List.ofL

/-- `Lists::List<Lists::List<UInt64::U64>>`. -/
def absU64ListList (h : Heap F) (v : SourceValue F) : Option U64ListList :=
  (decList (absU64List h) h h.length v).map U64ListList.ofL

def absU64List3 (h : Heap F) (v : SourceValue F) : Option U64List3 :=
  (decList (absU64ListList h) h h.length v).map U64List3.ofL

def absExtList (h : Heap F) (v : SourceValue F) : Option ExtGlList :=
  (decList decExt h h.length v).map ExtGlList.ofL

def absExtListList (h : Heap F) (v : SourceValue F) : Option ExtGlListList :=
  (decList (absExtList h) h h.length v).map ExtGlListList.ofL

def absOpenedRound (h : Heap F) (v : SourceValue F) : Option OpenedRound :=
  (decList (absExtListList h) h h.length v).map OpenedRound.ofL

def absMerkleCap (h : Heap F) (v : SourceValue F) : Option DigestBytesList :=
  (decList (absDigestP h) h h.length v).map DigestBytesList.ofL

def absMerkleCapList (h : Heap F) (v : SourceValue F) : Option MerkleCapList :=
  (decList (absMerkleCap h) h h.length v).map MerkleCapList.ofL

theorem absNatList_sound {h : Heap F} {xs : NatList} {v : SourceValue F}
    (r : RepNatList h xs v) : absNatList h v = some xs := by
  simp [absNatList, decList_sound absNat_sound r]

theorem absU64List_sound {h : Heap F} {xs : U64List} {v : SourceValue F}
    (r : RepU64List h xs v) : absU64List h v = some xs := by
  simp [absU64List, decList_sound absU64_sound r]

theorem absU64ListList_sound {h : Heap F} {xs : U64ListList} {v : SourceValue F}
    (r : RepU64ListList h xs v) : absU64ListList h v = some xs := by
  simp [absU64ListList, decList_sound absU64List_sound r]

theorem absU64List3_sound {h : Heap F} {xs : U64List3} {v : SourceValue F}
    (r : RepU64List3 h xs v) : absU64List3 h v = some xs := by
  simp [absU64List3, decList_sound absU64ListList_sound r]

theorem absExtList_sound {h : Heap F} {xs : ExtGlList} {v : SourceValue F}
    (r : RepExtList h xs v) : absExtList h v = some xs := by
  simp [absExtList, decList_sound absExt_sound r]

theorem absExtListList_sound {h : Heap F} {xs : ExtGlListList} {v : SourceValue F}
    (r : RepExtListList h xs v) : absExtListList h v = some xs := by
  simp [absExtListList, decList_sound absExtList_sound r]

theorem absOpenedRound_sound {h : Heap F} {xs : OpenedRound} {v : SourceValue F}
    (r : RepOpenedRound h xs v) : absOpenedRound h v = some xs := by
  simp [absOpenedRound, decList_sound absExtListList_sound r]

theorem absMerkleCap_sound {h : Heap F} {xs : DigestBytesList} {v : SourceValue F}
    (r : RepMerkleCap h xs v) : absMerkleCap h v = some xs := by
  simp [absMerkleCap, decList_sound absDigestP_sound r]

theorem absMerkleCapList_sound {h : Heap F} {xs : MerkleCapList} {v : SourceValue F}
    (r : RepMerkleCapList h xs v) : absMerkleCapList h v = some xs := by
  simp [absMerkleCapList, decList_sound absMerkleCap_sound r]

/-! ## The batch -/

def absCommitments (h : Heap F) : SourceValue F → Option Commitments
  | .construct _ _ [a, b, q] =>
    match absMerkleCap h a, absMerkleCap h b, absMerkleCap h q with
    | some s1, some s2, some s3 => some { stage1 := s1, stage2 := s2, quotient := s3 }
    | _, _, _ => none
  | _ => none

theorem absCommitments_sound {h : Heap F} {c : Commitments} {v : SourceValue F}
    (r : RepCommitments h c v) : absCommitments h v = some c := by
  obtain ⟨a, b, q, rfl, ha, hb, hq⟩ := r
  simp [absCommitments, absMerkleCap_sound ha, absMerkleCap_sound hb, absMerkleCap_sound hq]

def absBatchOpening (h : Heap F) : SourceValue F → Option BatchMultiOpening
  | .construct _ _ [a, p] =>
    match absU64List3 h a, absMerkleCap h p with
    | some o, some q => some { openedValues := o, openingProof := q }
    | _, _ => none
  | _ => none

theorem absBatchOpening_sound {h : Heap F} {b : BatchMultiOpening} {v : SourceValue F}
    (r : RepBatchOpening h b v) : absBatchOpening h v = some b := by
  obtain ⟨a, p, rfl, ha, hp⟩ := r
  simp [absBatchOpening, absU64List3_sound ha, absMerkleCap_sound hp]

def absBatchOpeningList (h : Heap F) (v : SourceValue F) : Option BatchMultiOpeningList :=
  (decList (absBatchOpening h) h h.length v).map BatchMultiOpeningList.ofL

theorem absBatchOpeningList_sound {h : Heap F} {xs : BatchMultiOpeningList} {v : SourceValue F}
    (r : RepBatchOpeningList h xs v) : absBatchOpeningList h v = some xs := by
  simp [absBatchOpeningList, decList_sound absBatchOpening_sound r]

def absCommitStep (h : Heap F) : SourceValue F → Option CommitPhaseMultiStep
  | .construct _ _ [l, a, p] =>
    match decNat l, absExtListList h a, absMerkleCap h p with
    | some n, some s, some q => some { logArity := n, siblingValues := s, openingProof := q }
    | _, _, _ => none
  | _ => none

theorem absCommitStep_sound {h : Heap F} {s : CommitPhaseMultiStep} {v : SourceValue F}
    (r : RepCommitStep h s v) : absCommitStep h v = some s := by
  obtain ⟨a, p, rfl, hc, ha, hp⟩ := r
  simp [absCommitStep, decNat_natV hc, absExtListList_sound ha, absMerkleCap_sound hp]

def absCommitStepList (h : Heap F) (v : SourceValue F) : Option CommitPhaseMultiStepList :=
  (decList (absCommitStep h) h h.length v).map CommitPhaseMultiStepList.ofL

theorem absCommitStepList_sound {h : Heap F} {xs : CommitPhaseMultiStepList} {v : SourceValue F}
    (r : RepCommitStepList h xs v) : absCommitStepList h v = some xs := by
  simp [absCommitStepList, decList_sound absCommitStep_sound r]

def absFriProof (h : Heap F) : SourceValue F → Option FriProof
  | .construct _ _ [a, b, c, d, e, w] =>
    match absMerkleCapList h a, absU64List h b, absBatchOpeningList h c, absCommitStepList h d,
      absExtList h e, decU64 w with
    | some a', some b', some c', some d', some e', some w' =>
      some { commitPhaseCommits := a', commitPowWitnesses := b', inputOpenings := c'
             commitPhaseOpenings := d', finalPoly := e', queryPowWitness := w' }
    | _, _, _, _, _, _ => none
  | _ => none

theorem absFriProof_sound {h : Heap F} {f : FriProof} {v : SourceValue F}
    (r : RepFriProof h f v) : absFriProof h v = some f := by
  obtain ⟨a, b, c, d, e, rfl, ha, hb, hc, hd, he, hq⟩ := r
  simp [absFriProof, absMerkleCapList_sound ha, absU64List_sound hb,
    absBatchOpeningList_sound hc, absCommitStepList_sound hd, absExtList_sound he,
    decU64_u64V hq]

def absPrepOpt (h : Heap F) : SourceValue F → Option PreprocessedOpt
  | .construct _ ctor args =>
    if ctor = "NoPreprocessed" then some .noPreprocessed
    else
      match args with
      | [a] => (absOpenedRound h a).map .somePreprocessed
      | _ => none
  | _ => none

theorem absPrepOpt_sound {h : Heap F} {x : PreprocessedOpt} {v : SourceValue F}
    (r : RepPrepOpt h x v) : absPrepOpt h v = some x := by
  cases x with
  | noPreprocessed => cases r; simp [absPrepOpt]
  | somePreprocessed rd =>
    obtain ⟨a, rfl, ha⟩ := r
    simp [absPrepOpt, absOpenedRound_sound ha]

def absProof (h : Heap F) : SourceValue F → Option ShardProof
  | .construct _ _ [a, c, i, l, f, qo, po, s1, s2] =>
    match absNatList h a, absCommitments h c, absExtList h i, absNatList h l, absFriProof h f,
      absOpenedRound h qo, absPrepOpt h po, absOpenedRound h s1, absOpenedRound h s2 with
    | some a', some c', some i', some l', some f', some qo', some po', some s1', some s2' =>
      some { active := a', commitments := c', intermediateAccs := i', logDegrees := l'
             openingProof := f', quotientOpened := qo', preprocessedOpened := po'
             stage1Opened := s1', stage2Opened := s2' }
    | _, _, _, _, _, _, _, _, _ => none
  | _ => none

theorem absProof_sound {h : Heap F} {q : ShardProof} {v : SourceValue F}
    (r : RepProof h q v) : absProof h v = some q := by
  obtain ⟨a, c, i, l, f, qo, po, s1, s2, rfl, ha, hc, hi, hl, hf, hqo, hpo, hs1, hs2⟩ := r
  simp [absProof, absNatList_sound ha, absCommitments_sound hc, absExtList_sound hi,
    absNatList_sound hl, absFriProof_sound hf, absOpenedRound_sound hqo, absPrepOpt_sound hpo,
    absOpenedRound_sound hs1, absOpenedRound_sound hs2]

def absProofList (h : Heap F) (v : SourceValue F) : Option ShardProofList :=
  (decList (absProof h) h h.length v).map ShardProofList.ofL

theorem absProofList_sound {h : Heap F} {xs : ShardProofList} {v : SourceValue F}
    (r : RepProofList h xs v) : absProofList h v = some xs := by
  simp [absProofList, decList_sound absProof_sound r]

def absShardHeader (h : Heap F) : SourceValue F → Option ShardHeader
  | .construct _ _ [a, b, c, d] =>
    match absNatList h a, absMerkleCap h b, absNatList h c, absU64ListList h d with
    | some a', some b', some c', some d' =>
      some { active := a', stage1 := b', logDegrees := c', claims := d' }
    | _, _, _, _ => none
  | _ => none

theorem absShardHeader_sound {h : Heap F} {s : ShardHeader} {v : SourceValue F}
    (r : RepShardHeader h s v) : absShardHeader h v = some s := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := r
  simp [absShardHeader, absNatList_sound ha, absMerkleCap_sound hb, absNatList_sound hc,
    absU64ListList_sound hd]

def absShardHeaderList (h : Heap F) (v : SourceValue F) : Option ShardHeaderList :=
  (decList (absShardHeader h) h h.length v).map ShardHeaderList.ofL

theorem absShardHeaderList_sound {h : Heap F} {xs : ShardHeaderList} {v : SourceValue F}
    (r : RepShardHeaderList h xs v) : absShardHeaderList h v = some xs := by
  simp [absShardHeaderList, decList_sound absShardHeader_sound r]

def absBatchMessage (h : Heap F) : SourceValue F → Option BatchMessage
  | .construct _ _ [a, m] =>
    match absU64List h a, decU64 m with
    | some a', some m' => some { args := a', multiplicity := m' }
    | _, _ => none
  | _ => none

theorem absBatchMessage_sound {h : Heap F} {m : BatchMessage} {v : SourceValue F}
    (r : RepBatchMessage h m v) : absBatchMessage h v = some m := by
  obtain ⟨a, rfl, ha, hm⟩ := r
  simp [absBatchMessage, absU64List_sound ha, decU64_u64V hm]

def absBatchMessageList (h : Heap F) (v : SourceValue F) : Option BatchMessageList :=
  (decList (absBatchMessage h) h h.length v).map BatchMessageList.ofL

theorem absBatchMessageList_sound {h : Heap F} {xs : BatchMessageList} {v : SourceValue F}
    (r : RepBatchMessageList h xs v) : absBatchMessageList h v = some xs := by
  simp [absBatchMessageList, decList_sound absBatchMessage_sound r]

/-- **The batch a deployed `ProofDeserialize::Batch` value holds.** -/
def absBatch (h : Heap F) : SourceValue F → Option BatchProof
  | .construct _ _ [a, b, c, d] =>
    match absShardHeaderList h a, absBatchMessageList h b, absProofList h c,
      absOpenedRound h d with
    | some a', some b', some c', some d' =>
      some { headers := a', messages := b', proofs := c', pinned := d' }
    | _, _, _, _ => none
  | _ => none

theorem absBatch_sound {h : Heap F} {B : BatchProof} {v : SourceValue F}
    (r : RepBatch h B v) : absBatch h v = some B := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := r
  simp [absBatch, absShardHeaderList_sound ha, absBatchMessageList_sound hb,
    absProofList_sound hc, absOpenedRound_sound hd]

/-! ## The system key -/

/-- An expression node, by constructor. -/
def absSysNode : SourceValue F → Option SysNode
  | .construct _ ctor args =>
    match ctor, args.map decNat with
    | "Const", [some c] => some (.const c)
    | "Var", [some s, some o, some i] => some (.var s o i)
    | "Public", [some i] => some (.pub i)
    | "IsFirstRow", [] => some .isFirstRow
    | "IsLastRow", [] => some .isLastRow
    | "IsTransition", [] => some .isTransition
    | "Add", [some a, some b] => some (.add a b)
    | "Sub", [some a, some b] => some (.sub a b)
    | "Mul", [some a, some b] => some (.mul a b)
    | "Neg", [some a] => some (.neg a)
    | _, _ => none
  | _ => none

theorem absSysNode_sound {h : Heap F} {n : SysNode} {v : SourceValue F}
    (r : RepSysNode h n v) : absSysNode v = some n := by
  obtain ⟨rfl, hn⟩ := r
  cases n <;> simp_all [absSysNode, sysNodeV, SysNodeCanon, decNat_natV]

def absSysNodeList (h : Heap F) (v : SourceValue F) : Option SysNodeList :=
  (decList absSysNode h h.length v).map SysNodeList.ofL

theorem absSysNodeList_sound {h : Heap F} {xs : SysNodeList} {v : SourceValue F}
    (r : RepSysNodeList h xs v) : absSysNodeList h v = some xs := by
  simp [absSysNodeList, decList_sound absSysNode_sound r]

def absSysLookup (h : Heap F) : SourceValue F → Option SysLookup
  | .construct _ _ [m, a] =>
    match decNat m, absNatList h a with
    | some m', some a' => some { multNode := m', args := a' }
    | _, _ => none
  | _ => none

theorem absSysLookup_sound {h : Heap F} {l : SysLookup} {v : SourceValue F}
    (r : RepSysLookup h l v) : absSysLookup h v = some l := by
  obtain ⟨a, rfl, hm, ha⟩ := r
  simp [absSysLookup, decNat_natV hm, absNatList_sound ha]

def absSysLookupList (h : Heap F) (v : SourceValue F) : Option SysLookupList :=
  (decList (absSysLookup h) h h.length v).map SysLookupList.ofL

theorem absSysLookupList_sound {h : Heap F} {xs : SysLookupList} {v : SourceValue F}
    (r : RepSysLookupList h xs v) : absSysLookupList h v = some xs := by
  simp [absSysLookupList, decList_sound absSysLookup_sound r]

def absSysCircuit (h : Heap F) : SourceValue F → Option SysCircuit
  | .construct _ _ [n, nc, z, md, l, k, mw, pw, ph, s2] =>
    match absSysNodeList h n, decNat nc, absNatList h z, decNat md, absSysLookupList h l,
      decNat k, decNat mw, decNat pw, decNat ph, decNat s2 with
    | some n', some nc', some z', some md', some l', some k', some mw', some pw', some ph',
        some s2' =>
      some { nodes := n', nodeCount := nc', zeros := z', maxDegree := md', lookups := l'
             lookupGroupSize := k', mainWidth := mw', prepWidth := pw', prepHeight := ph'
             stage2Width := s2' }
    | _, _, _, _, _, _, _, _, _, _ => none
  | _ => none

theorem absSysCircuit_sound {h : Heap F} {c : SysCircuit} {v : SourceValue F}
    (r : RepSysCircuit h c v) : absSysCircuit h v = some c := by
  obtain ⟨n, z, l, rfl, hn, hz, hl, h1, h2, h3, h4, h5, h6, h7⟩ := r
  simp [absSysCircuit, absSysNodeList_sound hn, absNatList_sound hz, absSysLookupList_sound hl,
    decNat_natV h1, decNat_natV h2, decNat_natV h3, decNat_natV h4, decNat_natV h5,
    decNat_natV h6, decNat_natV h7]

def absSysCircuitList (h : Heap F) (v : SourceValue F) : Option SysCircuitList :=
  (decList (absSysCircuit h) h h.length v).map SysCircuitList.ofL

theorem absSysCircuitList_sound {h : Heap F} {xs : SysCircuitList} {v : SourceValue F}
    (r : RepSysCircuitList h xs v) : absSysCircuitList h v = some xs := by
  simp [absSysCircuitList, decList_sound absSysCircuit_sound r]

def absSysParams : SourceValue F → Option SysParams
  | .construct _ _ [a0, a1, a2, a3, a4, a5, a6, a7] =>
    match decNat a0, decNat a1, decNat a2, decNat a3, decNat a4, decNat a5, decNat a6,
      decNat a7 with
    | some p0, some p1, some p2, some p3, some p4, some p5, some p6, some p7 =>
      some { logBlowup := p0, capHeight := p1, logFinalPolyLen := p2, maxLogArity := p3
             numQueries := p4, commitPowBits := p5, queryPowBits := p6, pinning := p7 }
    | _, _, _, _, _, _, _, _ => none
  | _ => none

theorem absSysParams_sound {s : SysParams} (hs : SysParamsCanon s) :
    absSysParams (sysParamsV s) = some s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  simp [absSysParams, sysParamsV, decNat_natV h0, decNat_natV h1, decNat_natV h2,
    decNat_natV h3, decNat_natV h4, decNat_natV h5, decNat_natV h6, decNat_natV h7]

def absOptCommit (h : Heap F) : SourceValue F → Option OptCommit
  | .construct _ ctor args =>
    if ctor = "NoCommit" then some .noCommit
    else
      match args with
      | [a] => (absMerkleCap h a).map .someCommit
      | _ => none
  | _ => none

theorem absOptCommit_sound {h : Heap F} {o : OptCommit} {v : SourceValue F}
    (r : RepOptCommit h o v) : absOptCommit h v = some o := by
  cases o with
  | noCommit => cases r; simp [absOptCommit]
  | someCommit c =>
    obtain ⟨a, rfl, ha⟩ := r
    simp [absOptCommit, absMerkleCap_sound ha]

def absOptIdx : SourceValue F → Option OptIdx
  | .construct _ ctor args =>
    if ctor = "NoIdx" then some .noIdx
    else
      match args with
      | [i] => (decNat i).map .someIdx
      | _ => none
  | _ => none

theorem absOptIdx_sound {h : Heap F} {o : OptIdx} {v : SourceValue F}
    (r : RepOptIdx h o v) : absOptIdx v = some o := by
  obtain ⟨rfl, ho⟩ := r
  cases o with
  | noIdx => simp [absOptIdx, optIdxV]
  | someIdx i => simp [absOptIdx, optIdxV, decNat_natV (show Canon i from ho)]

def absOptIdxList (h : Heap F) (v : SourceValue F) : Option OptIdxList :=
  (decList absOptIdx h h.length v).map OptIdxList.ofL

theorem absOptIdxList_sound {h : Heap F} {xs : OptIdxList} {v : SourceValue F}
    (r : RepOptIdxList h xs v) : absOptIdxList h v = some xs := by
  simp [absOptIdxList, decList_sound absOptIdx_sound r]

/-- **The key a deployed `SystemDeserialize::Sys` value holds.** -/
def absSys (h : Heap F) : SourceValue F → Option SysKey
  | .construct _ _ [p, l, c, o, i] =>
    match absSysParams p, absU64List h l, absSysCircuitList h c, absOptCommit h o,
      absOptIdxList h i with
    | some p', some l', some c', some o', some i' =>
      some { params := p', transcriptLimbs := l', circuits := c', prepCommit := o'
             prepIndices := i' }
    | _, _, _, _, _ => none
  | _ => none

theorem absSys_sound {h : Heap F} {k : SysKey} {v : SourceValue F}
    (r : RepSys h k v) : absSys h v = some k := by
  obtain ⟨l, c, o, i, rfl, hp, hl, hc, ho, hi⟩ := r
  simp [absSys, absSysParams_sound hp, absU64List_sound hl, absSysCircuitList_sound hc,
    absOptCommit_sound ho, absOptIdxList_sound hi]

/-! ## Byte streams -/

/-- A byte of a stream: a field element below `256`. -/
def decByte : SourceValue F → Option UInt8
  | .field x => if x.val < 256 then some (UInt8.ofNat x.val) else none
  | _ => none

/-- **The bytes a deployed `Bytes::Stream` holds**, as the mirror's byte list. -/
def absBytes (h : Heap F) (v : SourceValue F) : Option ByteList :=
  (decList decByte h h.length v).map WireBridge.ofBytes

theorem decByte_sound {h : Heap F} {b : UInt8} {v : SourceValue F}
    (r : Aiur.Library.RepU8 h b v) : decByte v = some b := by
  rw [Aiur.Library.RepU8] at r
  subst r
  have hb := b.toNat_lt
  have hv : ((b.toNat : F)).val = b.toNat := ZMod.val_cast_of_lt (canon_of_byte hb)
  simp [decByte, hv, hb]

theorem absBytes_sound {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (r : RepBytes h bs v) : absBytes h v = some bs := by
  obtain ⟨l, rfl, s⟩ := r
  simp [absBytes, decList_sound decByte_sound s]

end Refine
