import IxCCAiur.Compression.Refine.ProofDes.Wf
import IxCCAiur.Compression.Refine.Rep.Wire

/-! # The encoding round trip of the batch reader (`Refine.ProofDes.RoundTrip`)

`StarkWire.readBatchProof pin` reads back every batch proof `B` with `BatchProofWf L pin B` from
its canonical encoding `StarkWire.encodeBatchProof pin B`, with no bytes left, whenever
`L ≤ 2^32` (the mirror's `readCount` accepts counts below `2^32`).

The reader-by-reader round trip is `Refine.Wire.readBatchProof_encode`, stated for the recursive
predicate `Refine.BatchProofOk`. This file shows that `BatchProofWf L pin` implies it: every list
length is the length of the element list (`…Len_eq`), so it is below `L ≤ 2^32`; every
element-wise condition over the element list is the recursive one (`…_of`); the canonicality
conditions `AllLtP` are the reader's checks `u64ListAllLtP = 1`, `u64ListListAllLtP = 1`.

It also shows that the well-formedness predicates are monotone in the length bound (`….mono`),
so a proof well formed for the deployed bound `2^56` is well formed for every larger bound. -/

set_option autoImplicit false

namespace Refine.ProofDes

open StarkWire

/-! ## Lengths -/

theorem natListLen_eq : ∀ xs : NatList, natListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ r => by simp only [natListLen, NatList.toL, List.length_cons, natListLen_eq r]; omega

theorem u64ListLen_eq : ∀ xs : U64List, u64ListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ r => by simp only [u64ListLen, U64List.toL, List.length_cons, u64ListLen_eq r]; omega

theorem u64ListListLen_eq : ∀ xs : U64ListList, u64ListListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ r => by
    simp only [u64ListListLen, U64ListList.toL, List.length_cons, u64ListListLen_eq r]; omega

theorem u64List3Len_eq : ∀ xs : U64List3, u64List3Len xs = (u64sssL xs).length
  | .nil => rfl
  | .cons _ r => by simp only [u64List3Len, u64sssL, List.length_cons, u64List3Len_eq r]; omega

theorem extGlListLen_eq : ∀ xs : ExtGlList, extGlListLen xs = (extsL xs).length
  | .nil => rfl
  | .cons _ r => by simp only [extGlListLen, extsL, List.length_cons, extGlListLen_eq r]; omega

theorem extGlListListLen_eq : ∀ xs : ExtGlListList, extGlListListLen xs = (extssL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [extGlListListLen, extssL, List.length_cons, extGlListListLen_eq r]; omega

theorem openedRoundLen_eq : ∀ xs : OpenedRound, openedRoundLen xs = (roundL xs).length
  | .nil => rfl
  | .cons _ r => by simp only [openedRoundLen, roundL, List.length_cons, openedRoundLen_eq r]; omega

theorem digestBytesListLen_eq : ∀ xs : DigestBytesList,
    digestBytesListLen xs = (digestsL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [digestBytesListLen, digestsL, List.length_cons, digestBytesListLen_eq r]; omega

theorem merkleCapListLen_eq : ∀ xs : MerkleCapList, merkleCapListLen xs = (capsL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [merkleCapListLen, capsL, List.length_cons, merkleCapListLen_eq r]; omega

theorem batchOpeningListLen_eq : ∀ xs : BatchMultiOpeningList,
    batchOpeningListLen xs = (openingsL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [batchOpeningListLen, openingsL, List.length_cons, batchOpeningListLen_eq r]; omega

theorem commitStepListLen_eq : ∀ xs : CommitPhaseMultiStepList,
    commitStepListLen xs = (stepsL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [commitStepListLen, stepsL, List.length_cons, commitStepListLen_eq r]; omega

theorem shardProofListLen_eq : ∀ xs : ShardProofList, shardProofListLen xs = (proofsL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [shardProofListLen, proofsL, List.length_cons, shardProofListLen_eq r]; omega

theorem shardHeaderListLen_eq : ∀ xs : ShardHeaderList,
    shardHeaderListLen xs = (headersL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [shardHeaderListLen, headersL, List.length_cons, shardHeaderListLen_eq r]; omega

theorem batchMessageListLen_eq : ∀ xs : BatchMessageList,
    batchMessageListLen xs = (messagesL xs).length
  | .nil => rfl
  | .cons _ r => by
    simp only [batchMessageListLen, messagesL, List.length_cons, batchMessageListLen_eq r]; omega

/-! ## Monotonicity in the length bound -/

section Mono

variable {L L' : Nat} (hLL : L ≤ L')
include hLL

theorem U8ListWf.mono {xs : NatList} (w : U8ListWf L xs) : U8ListWf L' xs :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, w.2⟩

theorem U64ListWf.mono {xs : U64List} (w : U64ListWf L xs) : U64ListWf L' xs :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, w.2⟩

theorem U64ListListWf.mono {xss : U64ListList} (w : U64ListListWf L xss) :
    U64ListListWf L' xss :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun xs hx => (w.2 xs hx).mono hLL⟩

theorem U64List3Wf.mono {xsss : U64List3} (w : U64List3Wf L xsss) : U64List3Wf L' xsss :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun xs hx => (w.2 xs hx).mono hLL⟩

theorem ExtListWf.mono {es : ExtGlList} (w : ExtListWf L es) : ExtListWf L' es :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, w.2⟩

theorem ExtListListWf.mono {ess : ExtGlListList} (w : ExtListListWf L ess) :
    ExtListListWf L' ess :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun es he => (w.2 es he).mono hLL⟩

theorem OpenedRoundWf.mono {r : OpenedRound} (w : OpenedRoundWf L r) : OpenedRoundWf L' r :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun ess he => (w.2 ess he).mono hLL⟩

theorem DigestListWf.mono {ds : DigestBytesList} (w : DigestListWf L ds) : DigestListWf L' ds :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, w.2⟩

theorem CapListWf.mono {cs : MerkleCapList} (w : CapListWf L cs) : CapListWf L' cs :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, w.2⟩

theorem BatchOpeningWf.mono {bo : BatchMultiOpening} (w : BatchOpeningWf L bo) :
    BatchOpeningWf L' bo :=
  ⟨w.1.mono hLL, w.2.mono hLL⟩

theorem BatchOpeningListWf.mono {bos : BatchMultiOpeningList} (w : BatchOpeningListWf L bos) :
    BatchOpeningListWf L' bos :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun bo hb => (w.2 bo hb).mono hLL⟩

theorem CommitStepWf.mono {st : CommitPhaseMultiStep} (w : CommitStepWf L st) :
    CommitStepWf L' st :=
  ⟨w.1, w.2.1.mono hLL, w.2.2.mono hLL⟩

theorem CommitStepListWf.mono {sts : CommitPhaseMultiStepList} (w : CommitStepListWf L sts) :
    CommitStepListWf L' sts :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun st hs => (w.2 st hs).mono hLL⟩

theorem FriProofWf.mono {fp : FriProof} (w : FriProofWf L fp) : FriProofWf L' fp :=
  ⟨w.1.mono hLL, w.2.1.mono hLL, w.2.2.1.mono hLL, w.2.2.2.1.mono hLL, w.2.2.2.2.1.mono hLL,
    w.2.2.2.2.2⟩

theorem PrepWf.mono {po : PreprocessedOpt} (w : PrepWf L po) : PrepWf L' po := by
  cases po with
  | noPreprocessed => trivial
  | somePreprocessed r => exact OpenedRoundWf.mono hLL (L := L) w

theorem ShardProofWf.mono {sp : ShardProof} (w : ShardProofWf L sp) : ShardProofWf L' sp := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := w
  exact ⟨h0.mono hLL, h1, h2.mono hLL, h3.mono hLL, h4.mono hLL, h5.mono hLL, h6.mono hLL,
    h7.mono hLL, h8.mono hLL⟩

theorem ShardProofListWf.mono {ps : ShardProofList} (w : ShardProofListWf L ps) :
    ShardProofListWf L' ps :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun sp hs => (w.2 sp hs).mono hLL⟩

theorem ShardHeaderWf.mono {hd : ShardHeader} (w : ShardHeaderWf L hd) : ShardHeaderWf L' hd :=
  ⟨w.1.mono hLL, w.2.1, w.2.2.1.mono hLL, w.2.2.2.1.mono hLL, w.2.2.2.2⟩

theorem ShardHeaderListWf.mono {hs : ShardHeaderList} (w : ShardHeaderListWf L hs) :
    ShardHeaderListWf L' hs :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun hd hh => (w.2 hd hh).mono hLL⟩

theorem BatchMessageWf.mono {m : BatchMessage} (w : BatchMessageWf L m) : BatchMessageWf L' m :=
  ⟨w.1.mono hLL, w.2⟩

theorem BatchMessageListWf.mono {ms : BatchMessageList} (w : BatchMessageListWf L ms) :
    BatchMessageListWf L' ms :=
  ⟨Nat.lt_of_lt_of_le w.1 hLL, fun m hm => (w.2 m hm).mono hLL⟩

theorem PinnedWf.mono {pin : Nat} {r : OpenedRound} (w : PinnedWf L pin r) :
    PinnedWf L' pin r := by
  rcases w with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2.mono hLL⟩

/-- **Monotonicity in the length bound.** -/
theorem BatchProofWf.mono {pin : Nat} {B : BatchProof} (w : BatchProofWf L pin B) :
    BatchProofWf L' pin B :=
  ⟨w.1.mono hLL, w.2.1.mono hLL, w.2.2.1.mono hLL, w.2.2.2.mono hLL⟩

end Mono

/-! ## Element-wise conditions -/

theorem natListBytes_of : ∀ xs : NatList, (∀ b ∈ xs.toL, b < 256) → NatListBytes xs
  | .nil, _ => trivial
  | .cons b r, h => by
    simp only [NatList.toL, List.forall_mem_cons] at h
    exact ⟨h.1, natListBytes_of r h.2⟩

theorem u64ListAll_of : ∀ xs : U64List, (∀ x ∈ xs.toL, U64Ok x) → U64ListAll xs
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [U64List.toL, List.forall_mem_cons] at h
    exact ⟨h.1, u64ListAll_of r h.2⟩

theorem extListAll_of : ∀ xs : ExtGlList, (∀ e ∈ extsL xs, ExtOk e) → ExtListAll xs
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [extsL, List.forall_mem_cons] at h
    exact ⟨h.1, extListAll_of r h.2⟩

theorem digestListAll_of : ∀ xs : DigestBytesList, (∀ d ∈ digestsL xs, DigestOk d) →
    DigestListAll xs
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [digestsL, List.forall_mem_cons] at h
    exact ⟨h.1, digestListAll_of r h.2⟩

theorem capOk_of {c : DigestBytesList} (h : CapWf c) : CapOk c := h

theorem capListAll_of : ∀ xs : MerkleCapList, (∀ c ∈ capsL xs, CapWf c) → CapListAll xs
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [capsL, List.forall_mem_cons] at h
    exact ⟨h.1, capListAll_of r h.2⟩

theorem u64ListAllLtP_of : ∀ xs : U64List, AllLtP xs → u64ListAllLtP xs = 1
  | .nil, _ => rfl
  | .cons x r, h => by
    have hx : glLtPBytes x = 1 := h x (by simp [U64List.toL])
    have hr : AllLtP r := fun y hy => h y (by simp [U64List.toL, hy])
    simp [u64ListAllLtP, hx, u64ListAllLtP_of r hr]

theorem u64ListListAllLtP_of : ∀ xss : U64ListList, (∀ xs ∈ xss.toL, AllLtP xs) →
    u64ListListAllLtP xss = 1
  | .nil, _ => rfl
  | .cons xs r, h => by
    simp only [U64ListList.toL, List.forall_mem_cons] at h
    simp [u64ListListAllLtP, u64ListAllLtP_of xs h.1, u64ListListAllLtP_of r h.2]

/-! ## From well-formedness to the reader's conditions -/

section ToOk

variable {L : Nat} (hL : L ≤ 2 ^ 32)
include hL

theorem U8ListWf.toOk {xs : NatList} (w : U8ListWf L xs) : U8VecOk xs :=
  ⟨natListBytes_of xs w.2, by rw [natListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem U64ListWf.toOk {xs : U64List} (w : U64ListWf L xs) : U64VecOk xs :=
  ⟨u64ListAll_of xs w.2, by rw [u64ListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem u64ListListAll_of : ∀ xss : U64ListList, (∀ xs ∈ xss.toL, U64ListWf L xs) →
    U64ListListAll xss
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [U64ListList.toL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, u64ListListAll_of r h.2⟩

theorem U64ListListWf.toOk {xss : U64ListList} (w : U64ListListWf L xss) : U64VecVecOk xss :=
  ⟨u64ListListAll_of hL xss w.2, by rw [u64ListListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem u64List3All_of : ∀ xsss : U64List3, (∀ xss ∈ u64sssL xsss, U64ListListWf L xss) →
    U64List3All xsss
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [u64sssL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, u64List3All_of r h.2⟩

theorem U64List3Wf.toOk {xsss : U64List3} (w : U64List3Wf L xsss) : U64VecVecVecOk xsss :=
  ⟨u64List3All_of hL xsss w.2, by rw [u64List3Len_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem ExtListWf.toOk {es : ExtGlList} (w : ExtListWf L es) : ExtVecOk es :=
  ⟨extListAll_of es w.2, by rw [extGlListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem extListListAll_of : ∀ ess : ExtGlListList, (∀ es ∈ extssL ess, ExtListWf L es) →
    ExtListListAll ess
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [extssL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, extListListAll_of r h.2⟩

theorem ExtListListWf.toOk {ess : ExtGlListList} (w : ExtListListWf L ess) : ExtVecVecOk ess :=
  ⟨extListListAll_of hL ess w.2, by rw [extGlListListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem openedRoundAll_of : ∀ r : OpenedRound, (∀ ess ∈ roundL r, ExtListListWf L ess) →
    OpenedRoundAll r
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [roundL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, openedRoundAll_of r h.2⟩

theorem OpenedRoundWf.toOk {r : OpenedRound} (w : OpenedRoundWf L r) : OpenedRoundOk r :=
  ⟨openedRoundAll_of hL r w.2, by rw [openedRoundLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem DigestListWf.toOk {ds : DigestBytesList} (w : DigestListWf L ds) : DigestVecOk ds :=
  ⟨digestListAll_of ds w.2, by rw [digestBytesListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem CapListWf.toOk {cs : MerkleCapList} (w : CapListWf L cs) : CapVecOk cs :=
  ⟨capListAll_of cs w.2, by rw [merkleCapListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem BatchOpeningWf.toOk {bo : BatchMultiOpening} (w : BatchOpeningWf L bo) :
    BatchOpeningOk bo :=
  ⟨w.1.toOk hL, w.2.toOk hL⟩

theorem batchOpeningListAll_of : ∀ bos : BatchMultiOpeningList,
    (∀ bo ∈ openingsL bos, BatchOpeningWf L bo) → BatchOpeningListAll bos
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [openingsL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, batchOpeningListAll_of r h.2⟩

theorem BatchOpeningListWf.toOk {bos : BatchMultiOpeningList} (w : BatchOpeningListWf L bos) :
    BatchOpeningVecOk bos :=
  ⟨batchOpeningListAll_of hL bos w.2, by
    rw [batchOpeningListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem CommitStepWf.toOk {st : CommitPhaseMultiStep} (w : CommitStepWf L st) :
    CommitStepOk st :=
  ⟨w.1, w.2.1.toOk hL, w.2.2.toOk hL⟩

theorem commitStepListAll_of : ∀ sts : CommitPhaseMultiStepList,
    (∀ st ∈ stepsL sts, CommitStepWf L st) → CommitStepListAll sts
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [stepsL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, commitStepListAll_of r h.2⟩

theorem CommitStepListWf.toOk {sts : CommitPhaseMultiStepList} (w : CommitStepListWf L sts) :
    CommitStepVecOk sts :=
  ⟨commitStepListAll_of hL sts w.2, by
    rw [commitStepListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem FriProofWf.toOk {fp : FriProof} (w : FriProofWf L fp) : FriProofOk fp :=
  ⟨w.1.toOk hL, w.2.1.toOk hL, w.2.2.1.toOk hL, w.2.2.2.1.toOk hL, w.2.2.2.2.1.toOk hL,
    w.2.2.2.2.2⟩

theorem PrepWf.toOk {po : PreprocessedOpt} (w : PrepWf L po) : PrepOptOk po := by
  cases po with
  | noPreprocessed => trivial
  | somePreprocessed r => exact OpenedRoundWf.toOk hL (L := L) w

theorem ShardProofWf.toOk {sp : ShardProof} (w : ShardProofWf L sp) : ShardProofOk sp := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := w
  exact ⟨h0.toOk hL, ⟨capOk_of h1.1, capOk_of h1.2.1, capOk_of h1.2.2⟩, h2.toOk hL,
    h3.toOk hL, h4.toOk hL, h5.toOk hL, h6.toOk hL, h7.toOk hL, h8.toOk hL⟩

theorem shardProofListAll_of : ∀ ps : ShardProofList,
    (∀ sp ∈ proofsL ps, ShardProofWf L sp) → ShardProofListAll ps
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [proofsL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, shardProofListAll_of r h.2⟩

theorem ShardProofListWf.toOk {ps : ShardProofList} (w : ShardProofListWf L ps) :
    ShardProofVecOk ps :=
  ⟨shardProofListAll_of hL ps w.2, by
    rw [shardProofListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem ShardHeaderWf.toOk {hd : ShardHeader} (w : ShardHeaderWf L hd) : ShardHeaderOk hd :=
  ⟨w.1.toOk hL, capOk_of w.2.1, w.2.2.1.toOk hL, w.2.2.2.1.toOk hL,
    u64ListListAllLtP_of hd.claims w.2.2.2.2⟩

theorem shardHeaderListAll_of : ∀ hs : ShardHeaderList,
    (∀ hd ∈ headersL hs, ShardHeaderWf L hd) → ShardHeaderListAll hs
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [headersL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, shardHeaderListAll_of r h.2⟩

theorem ShardHeaderListWf.toOk {hs : ShardHeaderList} (w : ShardHeaderListWf L hs) :
    ShardHeaderVecOk hs :=
  ⟨shardHeaderListAll_of hL hs w.2, by
    rw [shardHeaderListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

theorem BatchMessageWf.toOk {m : BatchMessage} (w : BatchMessageWf L m) : BatchMessageOk m :=
  ⟨w.1.toOk hL, u64ListAllLtP_of m.args w.2.1, w.2.2.1, w.2.2.2⟩

theorem batchMessageListAll_of : ∀ ms : BatchMessageList,
    (∀ m ∈ messagesL ms, BatchMessageWf L m) → BatchMessageListAll ms
  | .nil, _ => trivial
  | .cons x r, h => by
    simp only [messagesL, List.forall_mem_cons] at h
    exact ⟨h.1.toOk hL, batchMessageListAll_of r h.2⟩

theorem BatchMessageListWf.toOk {ms : BatchMessageList} (w : BatchMessageListWf L ms) :
    BatchMessageVecOk ms :=
  ⟨batchMessageListAll_of hL ms w.2, by
    rw [batchMessageListLen_eq]; exact Nat.lt_of_lt_of_le w.1 hL⟩

/-- A batch proof well formed for a bound `L ≤ 2^32` is one the reader accepts. -/
theorem BatchProofWf.toOk {pin : Nat} {B : BatchProof} (w : BatchProofWf L pin B) :
    Refine.BatchProofOk pin B := by
  refine ⟨w.1.toOk hL, w.2.1.toOk hL, w.2.2.1.toOk hL, ?_⟩
  rcases w.2.2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · subst h0
    simpa using h1
  · subst h0
    simpa using h1.toOk hL

end ToOk

/-! ## The round trip -/

/-- **The round trip of the batch reader**: `readBatchProof pin` reads back every batch proof
well formed for a length bound `L ≤ 2^32` from its canonical encoding, with no bytes left. -/
theorem readBatchProof_encode {L pin : Nat} {B : StarkWire.BatchProof} (hL : L ≤ 2 ^ 32)
    (wf : BatchProofWf L pin B) :
    StarkWire.readBatchProof pin (StarkWire.encodeBatchProof pin B) =
      { ok := 1, val := B, rest := .nil } :=
  Wire.readBatchProof_encode (wf.toOk hL)

end Refine.ProofDes
