import IxCCAiur.Compression.Refine.Core

/-! # Well-formed batch proofs (`Refine.ProofDes.Wf`)

The deployed reader `ProofDeserialize::read_batch` takes the proof as advice: every byte it reads
is a hint, so a derivation fixes only the shape of what it parses. The shape is a mirror
`BatchProof` with the invariants the reader's checks enforce:

* every byte is below `256`, every word is eight bytes (`U64Ok`), every extension element has
  canonical coordinates (`ExtOk`), every digest is four words;
* every Merkle cap has exactly one digest (`read_merkle_cap_at` asserts the count `1`);
* the claims of a header, the arguments and the multiplicity of a message are words below the
  Goldilocks order (`assert_u64_list_lt_p`, `gl_lt_p`);
* the pinned values are empty without pinning (`pin = 0`), and read under pinning (`pin = 1`);
* every list has fewer than `L` elements.

The deployed counts are words below `2^56` (`UInt64::to_field` asserts the top byte zero); the
mirror's `readCount` accepts counts below `2^32`. The predicates therefore carry the length
bound `L` as a parameter: the deployed reader yields `L = 2^56` (`countBound`), the mirror's
encoding round trip needs `L ≤ 2^32`. -/

set_option autoImplicit false

namespace Refine.ProofDes

open StarkWire

/-- The deployed bound on counts: `UInt64::to_field` accepts words whose top byte is zero. -/
abbrev countBound : Nat := 2 ^ 56

/-! ## The elements of the mirror's lists -/

/-- The elements of a mirror list of word lists of word lists. -/
def u64sssL : U64List3 → List U64ListList
  | .nil => []
  | .cons x xs => x :: u64sssL xs

/-- The elements of a mirror digest list. -/
def digestsL : DigestBytesList → List DigestBytes
  | .nil => []
  | .cons x xs => x :: digestsL xs

/-- The elements of a mirror list of Merkle caps. -/
def capsL : MerkleCapList → List DigestBytesList
  | .nil => []
  | .cons x xs => x :: capsL xs

/-- The elements of a mirror extension list. -/
def extsL : ExtGlList → List ExtGl
  | .nil => []
  | .cons x xs => x :: extsL xs

/-- The elements of a mirror list of extension lists. -/
def extssL : ExtGlListList → List ExtGlList
  | .nil => []
  | .cons x xs => x :: extssL xs

/-- The elements of a mirror opened round. -/
def roundL : OpenedRound → List ExtGlListList
  | .nil => []
  | .cons x xs => x :: roundL xs

/-- The elements of a mirror list of batch openings. -/
def openingsL : BatchMultiOpeningList → List BatchMultiOpening
  | .nil => []
  | .cons x xs => x :: openingsL xs

/-- The elements of a mirror list of commit-phase steps. -/
def stepsL : CommitPhaseMultiStepList → List CommitPhaseMultiStep
  | .nil => []
  | .cons x xs => x :: stepsL xs

/-- The elements of a mirror list of shard headers. -/
def headersL : ShardHeaderList → List ShardHeader
  | .nil => []
  | .cons x xs => x :: headersL xs

/-- The elements of a mirror list of messages. -/
def messagesL : BatchMessageList → List BatchMessage
  | .nil => []
  | .cons x xs => x :: messagesL xs

/-- The elements of a mirror list of shard proofs. -/
def proofsL : ShardProofList → List ShardProof
  | .nil => []
  | .cons x xs => x :: proofsL xs

/-! ## Well-formedness -/

/-- A byte list (`Lists::List<UInt8::U8>`, or the active flags as `Lists::List<Field>`). -/
def U8ListWf (L : Nat) (xs : NatList) : Prop :=
  xs.toL.length < L ∧ ∀ b ∈ xs.toL, b < 256

/-- A word list. -/
def U64ListWf (L : Nat) (xs : U64List) : Prop :=
  xs.toL.length < L ∧ ∀ x ∈ xs.toL, U64Ok x

/-- A list of word lists. -/
def U64ListListWf (L : Nat) (xss : U64ListList) : Prop :=
  xss.toL.length < L ∧ ∀ xs ∈ xss.toL, U64ListWf L xs

/-- A list of lists of word lists (opened rows per query). -/
def U64List3Wf (L : Nat) (xsss : U64List3) : Prop :=
  (u64sssL xsss).length < L ∧ ∀ xss ∈ u64sssL xsss, U64ListListWf L xss

/-- An extension list. -/
def ExtListWf (L : Nat) (es : ExtGlList) : Prop :=
  (extsL es).length < L ∧ ∀ e ∈ extsL es, ExtOk e

/-- A list of extension lists. -/
def ExtListListWf (L : Nat) (ess : ExtGlListList) : Prop :=
  (extssL ess).length < L ∧ ∀ es ∈ extssL ess, ExtListWf L es

/-- An opened round. -/
def OpenedRoundWf (L : Nat) (r : OpenedRound) : Prop :=
  (roundL r).length < L ∧ ∀ ess ∈ roundL r, ExtListListWf L ess

/-- A digest list (a Merkle opening path). -/
def DigestListWf (L : Nat) (ds : DigestBytesList) : Prop :=
  (digestsL ds).length < L ∧ ∀ d ∈ digestsL ds, DigestOk d

/-- A Merkle cap: exactly one digest. -/
def CapWf (c : DigestBytesList) : Prop :=
  ∃ d, c = .cons d .nil ∧ DigestOk d

/-- A list of Merkle caps. -/
def CapListWf (L : Nat) (cs : MerkleCapList) : Prop :=
  (capsL cs).length < L ∧ ∀ c ∈ capsL cs, CapWf c

def CommitmentsWf (c : Commitments) : Prop :=
  CapWf c.stage1 ∧ CapWf c.stage2 ∧ CapWf c.quotient

def BatchOpeningWf (L : Nat) (bo : BatchMultiOpening) : Prop :=
  U64List3Wf L bo.openedValues ∧ DigestListWf L bo.openingProof

def BatchOpeningListWf (L : Nat) (bos : BatchMultiOpeningList) : Prop :=
  (openingsL bos).length < L ∧ ∀ bo ∈ openingsL bos, BatchOpeningWf L bo

def CommitStepWf (L : Nat) (st : CommitPhaseMultiStep) : Prop :=
  st.logArity < 256 ∧ ExtListListWf L st.siblingValues ∧ DigestListWf L st.openingProof

def CommitStepListWf (L : Nat) (sts : CommitPhaseMultiStepList) : Prop :=
  (stepsL sts).length < L ∧ ∀ st ∈ stepsL sts, CommitStepWf L st

def FriProofWf (L : Nat) (fp : FriProof) : Prop :=
  CapListWf L fp.commitPhaseCommits ∧ U64ListWf L fp.commitPowWitnesses ∧
    BatchOpeningListWf L fp.inputOpenings ∧ CommitStepListWf L fp.commitPhaseOpenings ∧
    ExtListWf L fp.finalPoly ∧ U64Ok fp.queryPowWitness

def PrepWf (L : Nat) : PreprocessedOpt → Prop
  | .noPreprocessed => True
  | .somePreprocessed r => OpenedRoundWf L r

def ShardProofWf (L : Nat) (p : ShardProof) : Prop :=
  U8ListWf L p.active ∧ CommitmentsWf p.commitments ∧ ExtListWf L p.intermediateAccs ∧
    U8ListWf L p.logDegrees ∧ FriProofWf L p.openingProof ∧ OpenedRoundWf L p.quotientOpened ∧
    PrepWf L p.preprocessedOpened ∧ OpenedRoundWf L p.stage1Opened ∧
    OpenedRoundWf L p.stage2Opened

def ShardProofListWf (L : Nat) (ps : ShardProofList) : Prop :=
  (proofsL ps).length < L ∧ ∀ p ∈ proofsL ps, ShardProofWf L p

/-- Every word of a list is below the Goldilocks order. -/
def AllLtP (xs : U64List) : Prop := ∀ x ∈ xs.toL, glLtPBytes x = 1

def ShardHeaderWf (L : Nat) (hd : ShardHeader) : Prop :=
  U8ListWf L hd.active ∧ CapWf hd.stage1 ∧ U8ListWf L hd.logDegrees ∧
    U64ListListWf L hd.claims ∧ ∀ xs ∈ hd.claims.toL, AllLtP xs

def ShardHeaderListWf (L : Nat) (hs : ShardHeaderList) : Prop :=
  (headersL hs).length < L ∧ ∀ hd ∈ headersL hs, ShardHeaderWf L hd

def BatchMessageWf (L : Nat) (m : BatchMessage) : Prop :=
  U64ListWf L m.args ∧ AllLtP m.args ∧ U64Ok m.multiplicity ∧ glLtPBytes m.multiplicity = 1

def BatchMessageListWf (L : Nat) (ms : BatchMessageList) : Prop :=
  (messagesL ms).length < L ∧ ∀ m ∈ messagesL ms, BatchMessageWf L m

/-- The pinned values: empty without pinning, an opened round under pinning. -/
def PinnedWf (L : Nat) (pin : Nat) (r : OpenedRound) : Prop :=
  (pin = 0 ∧ r = .nil) ∨ (pin = 1 ∧ OpenedRoundWf L r)

/-- **A well-formed batch proof** for the pinning flag `pin`, every list shorter than `L`. -/
def BatchProofWf (L : Nat) (pin : Nat) (B : BatchProof) : Prop :=
  ShardHeaderListWf L B.headers ∧ BatchMessageListWf L B.messages ∧
    ShardProofListWf L B.proofs ∧ PinnedWf L pin B.pinned

/-- **What the deployed reader yields**: a well-formed batch proof whose lists are shorter than
the deployed count bound `2^56`. -/
abbrev BatchProofOk (pin : Nat) (B : BatchProof) : Prop := BatchProofWf countBound pin B

end Refine.ProofDes
