import IxCCAiur.Compression.Refine.Pcs.OpenTensor
import IxCCAiur.Compression.Refine.Pcs.EntryLeaves
import Ix.Cert.MultiStarkSource.Obs.Pcs2

/-! # The PCS entry `Pcs::pcs_fri_verify` against the mirror (`Refine.Pcs.Verify`)

`pcs_fri_verify_refines`: every derivation of the deployed entry on represented arguments
that returns `1` is a run of the mirror's `CompressWrapPure.pcsFriVerify` that accepts, at the
deployed parameters (`log_final_poly_len = 0`, `max_log_arity = 1`) and on the rounds with the
pins at `z₀` appended (`pinStage1`, `pinPrep`), given the callees' refinements (`PcsLeaves`),
the bounds of the data (`PcsWf`) and the challenger side condition (`PcsSamplesOk`). The
derivation also fixes `pinning ∈ {0, 1}` and, under pinning, that the pins fit the rounds
(`PinsFit`).

The callees' refinements are `PcsEntryLeaves`; the commit phase's Merkle checks and the MMCS
verifier are applied directly (`verify_commit_multi_ok`, `mmcs_verify_multi_pcs`), with the
leaf hash's size condition on the input openings' rows (`PcsRowsNative`) as a hypothesis. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library.List
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## Library calls of the entry -/

/-- `Lists::length` at an instance named `ln`. -/
theorem length_at {α : Type} (t : Generic.Ty) {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {ln : String} (hn : ln = (Instance.mk "Lists::length" [t]).symbol)
    {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W ln [l] h r h' cs)
    (hl : RepList (Instance.mk "Lists::Node" [t]).symbol R h xs l) :
    r = .field (xs.length : F) ∧ h' = h := by
  subst hn
  exact length_spec ev hl

theorem byteStreamEnum_eq :
    IxVM.Refinement.byteStreamEnum = (Instance.mk "Lists::Node" [.field]).symbol := by
  decide +kernel

theorem fieldNode_eq :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» =
      (Instance.mk "Lists::Node" [.field]).symbol := by
  decide +kernel

theorem bytes_nil (h : Heap F) :
    RepBytes (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») h.length) := by
  refine ⟨[], rfl, ?_⟩
  rw [fieldNode_eq, ← byteStreamEnum_eq]
  exact MultiStarkSource.Aggregate.Leaf.stream_nil_snoc h

theorem ofBytes_append' : ∀ a b : List UInt8,
    byteListAppend (WireBridge.ofBytes a) (WireBridge.ofBytes b) = WireBridge.ofBytes (a ++ b)
  | [], b => by simp [WireBridge.ofBytes, byteListAppend]
  | x :: a, b => by
    simp only [WireBridge.ofBytes, List.cons_append]
    rw [byteListAppend, ofBytes_append' a b]

/-- `Lists::concat` of two byte streams. -/
theorem concat_bytes {a b : ByteList} {ap bp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<Field>» [ap, bp] h r h' cs)
    (ha : RepBytes h a ap) (hb : RepBytes h b bp) :
    Heap.Extends h h' ∧ RepBytes h' (byteListAppend a b) r := by
  obtain ⟨la, rfl, sa⟩ := ha
  obtain ⟨lb, rfl, sb⟩ := hb
  have e1 : MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<Field>» =
      (Instance.mk "Lists::concat" [.field]).symbol := by decide +kernel
  rw [e1] at ev
  have sa' : RepList (Instance.mk "Lists::Node" [.field]).symbol Aiur.Library.RepU8 h la ap := by
    rw [← byteStreamEnum_eq]; exact sa
  have sb' : RepList (Instance.mk "Lists::Node" [.field]).symbol Aiur.Library.RepU8 h lb bp := by
    rw [← byteStreamEnum_eq]; exact sb
  refine ⟨ev.heap_extends, la ++ lb, ofBytes_append' la lb, ?_⟩
  have := concat_spec Aiur.Library.repU8_heapMono₂ ev sa' sb'
  rw [← byteStreamEnum_eq] at this
  exact this

/-! ## Lengths -/

theorem merkleCapListLen_toL : ∀ xs : MerkleCapList, merkleCapListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by simp only [merkleCapListLen, MerkleCapList.toL, List.length_cons,
      merkleCapListLen_toL xs]; omega

theorem u64ListLen_toL : ∀ xs : U64List, u64ListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by simp only [u64ListLen, U64List.toL, List.length_cons, u64ListLen_toL xs]; omega

theorem batchOpeningListLen_toL : ∀ xs : BatchMultiOpeningList,
    batchOpeningListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by simp only [batchOpeningListLen, BatchMultiOpeningList.toL, List.length_cons,
      batchOpeningListLen_toL xs]; omega

theorem commitStepListLen_toL : ∀ xs : CommitPhaseMultiStepList,
    commitStepListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by simp only [commitStepListLen, CommitPhaseMultiStepList.toL,
      List.length_cons, commitStepListLen_toL xs]; omega

theorem natListLen_toL : ∀ xs : NatList, natListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by simp only [natListLen, NatList.toL, List.length_cons, natListLen_toL xs]; omega

theorem capsL_eq : ∀ xs : MerkleCapList, ProofDes.capsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [ProofDes.capsL, MerkleCapList.toL, capsL_eq xs]

theorem openingsL_eq : ∀ xs : BatchMultiOpeningList, ProofDes.openingsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [ProofDes.openingsL, BatchMultiOpeningList.toL, openingsL_eq xs]

theorem stepsL_eq : ∀ xs : CommitPhaseMultiStepList, ProofDes.stepsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [ProofDes.stepsL, CommitPhaseMultiStepList.toL, stepsL_eq xs]

/-- Two lengths below the count bound whose field difference is zero are equal. -/
theorem len_eq {a b : Nat} (ha : a < ProofDes.countBound) (hb : b < ProofDes.countBound)
    (h : (a : F) - (b : F) = 0) : a = b :=
  (sub_eq_zero_iff (lt_trans ha countBound_lt_p) (lt_trans hb countBound_lt_p)).1 h

/-! ## Heights -/

theorem mem_insertHeightDesc : ∀ (hs : NatList) (lh x : Nat),
    x ∈ (insertHeightDesc hs lh).toL → x ∈ hs.toL ∨ x = lh
  | .nil, lh, x, hx => by simp [insertHeightDesc, NatList.toL] at hx; exact .inr hx
  | .cons h rest, lh, x, hx => by
    simp only [insertHeightDesc] at hx
    split at hx
    · exact .inl (by simpa [NatList.toL] using hx)
    · split at hx
      · simp only [NatList.toL, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact .inr rfl
        · exact .inl (by simpa [NatList.toL] using hx)
      · simp only [NatList.toL, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact .inl (.inl rfl)
        · rcases mem_insertHeightDesc rest lh x hx with h1 | h1
          · exact .inl (.inr h1)
          · exact .inr h1

theorem mem_collectHeightsDesc : ∀ (lds : NatList) (lb : Nat) (acc : NatList) (x : Nat),
    x ∈ (collectHeightsDesc lds lb acc).toL → x ∈ acc.toL ∨ ∃ ld ∈ lds.toL, x = ld + lb
  | .nil, lb, acc, x, hx => .inl hx
  | .cons ld rest, lb, acc, x, hx => by
    simp only [collectHeightsDesc] at hx
    rcases mem_collectHeightsDesc rest lb _ x hx with h1 | ⟨l, hl, rfl⟩
    · rcases mem_insertHeightDesc acc _ x h1 with h2 | rfl
      · exact .inl h2
      · exact .inr ⟨ld, by simp [NatList.toL], rfl⟩
    · exact .inr ⟨l, by simp [NatList.toL, hl], rfl⟩

theorem heightsFit_one : ∀ (lds : NatList) (lb g : Nat), heightsFit lds lb g = 1 →
    ∀ ld ∈ lds.toL, ld + lb ≤ g
  | .nil, _, _, _ => by simp [NatList.toL]
  | .cons l rest, lb, g, h => by
    simp only [heightsFit] at h
    split at h
    · rename_i hl
      intro ld hld
      simp only [NatList.toL, List.mem_cons] at hld
      rcases hld with rfl | hld
      · exact hl
      · exact heightsFit_one rest lb g h ld hld
    · simp at h

theorem heightsFit_le : ∀ (lds : NatList) (lb g : Nat), heightsFit lds lb g ≤ 1
  | .nil, _, _ => by simp [heightsFit]
  | .cons l rest, lb, g => by
    simp only [heightsFit]
    split
    · exact heightsFit_le rest lb g
    · omega

theorem mem_heightsPrep : ∀ (lds : NatList) (lb : Nat) (pis : OptIdxList) (x : Nat),
    x ∈ (heightsPrep lds lb pis).toL → ∃ ld ∈ lds.toL, x = ld + lb
  | .nil, _, _, x, hx => by simp [heightsPrep, NatList.toL] at hx
  | .cons ld rest, lb, .nil, x, hx => by simp [heightsPrep, NatList.toL] at hx
  | .cons ld rest, lb, .cons pi pis, x, hx => by
    cases pi with
    | noIdx =>
      simp only [heightsPrep] at hx
      obtain ⟨l, hl, rfl⟩ := mem_heightsPrep rest lb pis x hx
      exact ⟨l, by simp [NatList.toL, hl], rfl⟩
    | someIdx j =>
      simp only [heightsPrep, NatList.toL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨ld, by simp [NatList.toL], rfl⟩
      · obtain ⟨l, hl, rfl⟩ := mem_heightsPrep rest lb pis x hx
        exact ⟨l, by simp [NatList.toL, hl], rfl⟩

theorem heightsMax_le : ∀ (hs : NatList) (g : Nat), (∀ x ∈ hs.toL, x ≤ g) → heightsMax hs ≤ g
  | .nil, _, _ => by simp [heightsMax]
  | .cons x rest, g, hall => by
    simp only [heightsMax, max2Nat]
    have h1 := hall x (by simp [NatList.toL])
    have h2 := heightsMax_le rest g (fun y hy => hall y (by simp [NatList.toL, hy]))
    split <;> omega

def HeightsDesc (prevH : Nat) : NatList → Prop
  | .nil => True
  | .cons h rest => h ≤ prevH ∧ HeightsDesc h rest

theorem heightsDesc_insertHeightDesc : ∀ (hs : NatList) (lh prevH : Nat),
    HeightsDesc prevH hs → lh ≤ prevH → HeightsDesc prevH (insertHeightDesc hs lh)
  | .nil, lh, prevH, _, hle => ⟨hle, trivial⟩
  | .cons h rest, lh, prevH, ⟨hh, hrest⟩, hle => by
    simp only [insertHeightDesc]
    split
    · exact ⟨hh, hrest⟩
    · split
      · rename_i hlt
        exact ⟨hle, Nat.le_of_lt hlt, hrest⟩
      · rename_i hne hge
        exact ⟨hh, heightsDesc_insertHeightDesc rest lh h hrest (by omega)⟩

theorem heightsDesc_collectHeightsDesc : ∀ (lds : NatList) (lb : Nat) (acc : NatList)
    (prevH : Nat), HeightsDesc prevH acc → (∀ ld ∈ lds.toL, ld + lb ≤ prevH) →
    HeightsDesc prevH (collectHeightsDesc lds lb acc)
  | .nil, _, _, _, hacc, _ => hacc
  | .cons ld rest, lb, acc, prevH, hacc, hall =>
    heightsDesc_collectHeightsDesc rest lb _ prevH
      (heightsDesc_insertHeightDesc acc (ld + lb) prevH hacc (hall ld (by simp [NatList.toL])))
      (fun x hx => hall x (by simp [NatList.toL, hx]))

theorem bucketsDesc_buildInitBuckets : ∀ (hs : NatList) (ow : ExtGlList) (prevH : Nat),
    HeightsDesc prevH hs → BucketsDesc prevH (buildInitBuckets hs ow)
  | .nil, _, _, _ => trivial
  | .cons h rest, ow, _, ⟨hh, hrest⟩ =>
    ⟨hh, bucketsDesc_buildInitBuckets rest ow h hrest⟩

theorem tncFuel_le : ∀ (f n pow k : Nat), tensorNumChallengesFuel f n pow k ≤ k + f
  | 0, _, _, _ => by simp [tensorNumChallengesFuel]
  | f + 1, n, pow, k => by
    simp only [tensorNumChallengesFuel]
    split
    · have := tncFuel_le f n (pow + pow) (k + 1); omega
    · omega

theorem tnc_canon (n : Nat) : Canon (tensorNumChallenges n) := by
  have := tncFuel_le 32 n 1 0
  unfold Canon p tensorNumChallenges
  show _ < 18446744069414584321
  omega

/-! ## Batch openings -/

theorem batchOpenings_cons {h : Heap F} {io : BatchMultiOpeningList} {p x y : SourceValue F}
    (hr : RepBatchOpeningList h io p)
    (hl : loadValue h p = .ok (.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<ProofDeserialize::BatchMultiOpening>»
      "Cons" [x, y])) :
    ∃ bo io', io = .cons bo io' ∧ RepBatchOpening h bo x ∧ RepBatchOpeningList h io' y := by
  unfold RepBatchOpeningList at hr
  rw [batchOpeningNodeEnum_eq] at hr
  obtain ⟨z, zs, hzs, hz, hrest⟩ := IxVM.Refinement.Lib.rep_cons_of_load hr hl
  cases io with
  | nil => simp [BatchMultiOpeningList.toL] at hzs
  | cons bo io' =>
    simp only [BatchMultiOpeningList.toL, List.cons.injEq] at hzs
    obtain ⟨rfl, rfl⟩ := hzs
    refine ⟨bo, io', rfl, hz, ?_⟩
    unfold RepBatchOpeningList
    rw [batchOpeningNodeEnum_eq]
    exact hrest

theorem batchOpenings_nil {h : Heap F} {io : BatchMultiOpeningList} {p : SourceValue F}
    (hr : RepBatchOpeningList h io p)
    (hl : loadValue h p = .ok (.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<ProofDeserialize::BatchMultiOpening>»
      "Nil" [])) : io = .nil := by
  unfold RepBatchOpeningList at hr
  rw [batchOpeningNodeEnum_eq] at hr
  have := IxVM.Refinement.Lib.rep_nil_of_load hr hl
  cases io with
  | nil => rfl
  | cons _ _ => simp [BatchMultiOpeningList.toL] at this

theorem batchOpening_mk {h : Heap F} {bo : BatchMultiOpening} {a b : SourceValue F}
    (hr : RepBatchOpening h bo (.construct "ProofDeserialize::BatchMultiOpening" "Mk" [a, b])) :
    RepU64List3 h bo.openedValues a ∧ RepMerkleCap h bo.openingProof b := by
  obtain ⟨a', b', hv, ha, hb⟩ := hr
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨ha, hb⟩

theorem u64List3_store_nil (h : Heap F) :
    RepU64List3 (h ++ [.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»
      "Nil" []]) .nil
      (.ptr (.enum
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»)
        h.length) := by
  unfold RepU64List3
  rw [u64List3NodeEnum_eq]
  exact IxVM.Refinement.Lib.rep_store_nil h

theorem prep_shape {h : Heap F} {po : PreprocessedOpt} {v : SourceValue F} (hp : RepPrep h po v) :
    (po = .noPreprocessed ∧ v = .construct "ProofDeserialize::PreprocessedOpt" "NoPreprocessed" []) ∨
    ∃ rd a, po = .somePreprocessed rd ∧
      v = .construct "ProofDeserialize::PreprocessedOpt" "SomePreprocessed" [a] ∧ RepRound h rd a := by
  cases po with
  | noPreprocessed => exact .inl ⟨rfl, hp⟩
  | somePreprocessed rd =>
    obtain ⟨a, ha, hr⟩ := hp
    exact .inr ⟨rd, a, rfl, ha, hr⟩

/-! ## The entry -/

/-- The call lists of the callees of a derivation are among its calls. -/
local macro "sub%" hcl:ident : term =>
  `(fun c hc => by rw [$hcl:ident]; simp [hc])

set_option maxRecDepth 4000 in
/-- **`Pcs::pcs_fri_verify` refines `pcsFriVerify`.** A derivation of the deployed entry on
represented arguments, with the log blowup below `2^32` and the proof-of-work bits at most `32`,
fixes `pinning ∈ {0, 1}`, under pinning makes the pins fit the rounds, and when it returns `1`
the mirror's entry accepts the rounds with the pins appended at the deployed parameters
(`logFinalPolyLen = 0`, `maxLogArity = 1`), given the callees' refinements `L`, the data's bounds
`wf`, the leaf hash's size condition `hnat` and the challenger side condition `hsamp`. -/
theorem pcs_fri_verify_refines (L : PcsEntryLeaves)
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hlb : logBlowup < 2 ^ 32)
    (hnq : Canon numQueries) (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32)
    (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hnat : PcsRowsNative opening)
    (hsamp : PcsSamplesOk postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees logBlowup prepIndices pinning
      commitPowBits)
    (hb : FieldArgsBounded cs callBound)
    (ob : ObsFn W "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerify postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1) := by
  have extAll := ob.heap_extends
  obtain ⟨x_cpc, x_pw, x_io, x_cpo, x_fp, x_qpw, m1, cs1, s1v, pov, vlc, m2, cs2, vz1, m3, cs3,
    vsub1, vlpw, m4, cs4, vlio, v3pc, m5, cs5, m6, vpc', cs6, vz2, m7, cs7, vsub2, vlcpo, m8, cs8,
    vfe, vfpn, vobs, m9, cs9, vro2, m10, cs10, vro1, m11, cs11, vpro, m12, cs12, m13, vin0, m14,
    cs14, vhs, m15, cs15, m16, vw0, m17, cs17, vw1, m18, cs18, vw2, m19, cs19, vw, m20, cs20, vmo,
    m21, cs21, vk1, m22, cs22, vk2, m23, cs23, vklt, m23b, cs23b, vksum, m24, cs24, m25, vcol, vin1, vout1, m26, cs26,
    vopen, vin2, vout2, vcw, m27, cs27, vow, m28, cs28, m29, cs29, vbetas, vin3, vin4, m30, cs30,
    verow, m31, cs31, m32, vola, m33, cs33, m34, cs34, vin5, vout5, vgmax, vlt, m35, cs35, vhf,
    m36, cs36, vidx, m37, cs37, io1, io2, io3, s1rows, s1proof, s2rows, s2proof, qrows, qproof,
    vhall, m38, cs38, vm1, m39, cs39, vm2, m40, cs40, vm3, m41, cs41, vprows, m42, cs42, vib, m43,
    cs43, vhi, m44, cs44, vss, m45, cs45, vfri, m46, cs46, cs47,
    hopeq, seg1, evLenC, evLenPw, opS1, evZ1, hz1, evLenIo, evPC, opA3, hio3, evLenCpo, opS2, evZ2,
    hz2, ldfp, ldfpn, rfl, evPO, evRO1, evRO2, evRO3, evCat, rfl, evCH, evW0, evW1, evW2, seg2,
    evMO, evK1, evK2, opK, evKLt, hkLt1, rfl, evS1, evS2, evTW1, evTW2, evB, rfl, evER, evCat2, evOLA, evPW, opG,
    evLt, hlt1, evHF, hhf1, evSQ, ldio, ldio1, ldio2, evHA, evM1, hm1, evM2, hm2, evM3, hm3, seg3,
    evIB, evHI, evES, evQL, evVC, hcl⟩ := MultiStarkSource.Aggregate.Obs.«Pcs::pcs_fri_verify».obs ob
  have bnd : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → FieldArgsBounded l callBound :=
    fun s => hb.mono s
  -- the FRI proof's fields
  obtain ⟨a1, a2, a3, a4, a5, hopv, hcpcR, hpwR, hioR, hcpoR, hfpR, hqpwOk⟩ := hop
  rw [hopv] at hopeq
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hopeq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hopeq
  obtain ⟨wfS1, wfS2, wfQ, wfP, wfF, wfL⟩ := wf
  obtain ⟨wfC, wfW, wfIO, wfSt, wfFP, -⟩ := wfF
  -- the pinned rounds
  have key : Heap.Extends h m1 ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      RepRound m1 (pinStage1 pinning stage1 mainPins) s1v ∧
      RepPrep m1 (pinPrep pinning prepOpt fixedPins) pov := by
    rcases seg1 with ⟨hp0, hres, rfl, rfl⟩ |
      ⟨v, m, cs', hp0, hp1, hpov, lfp, hres, evap, rfl, rfl⟩ |
      ⟨rd, v1, m1', cs1', v2, m2', cs2', hp0, hp1, hne, hpov, evap1, hres, evap2, rfl, rfl⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 0 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp0)
      subst this
      exact ⟨Heap.Extends.refl _, .inl rfl, by simp, by simpa [pinStage1] using hs1,
        by simpa [pinPrep] using hpo⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 1 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      subst this
      cases prepOpt with
      | somePreprocessed rd =>
        obtain ⟨q', hq', -⟩ := hpo
        rw [hq'] at hpov
        simp at hpov
      | noPreprocessed =>
        rcases extListList_inv hfp lfp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        swap
        · simp at he
        obtain ⟨ext1, hok, hrep⟩ := L.appendPinRows hs1 hmp evap (bnd (sub% hcl))
        refine ⟨ext1, .inr rfl, fun _ => ⟨hok, rfl⟩, by simpa [pinStage1] using hrep, ?_⟩
        simpa [pinPrep, RepPrepOpt] using hpov
    · have : pinning = 1 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      subst this
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      cases prepOpt with
      | noPreprocessed => exact absurd hpo (hne [] rfl)
      | somePreprocessed rr =>
        obtain ⟨q', hq', hrr⟩ := hpo
        rw [hq'] at hpov
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpov
        subst hpov
        obtain ⟨ext1, hok1, hrep1⟩ := L.appendPinRows hrr hfp evap1 (bnd (sub% hcl))
        obtain ⟨ext2, hok2, hrep2⟩ := L.appendPinRows (repRound_mono ext1 hs1)
          (repExtListList_mono ext1 hmp) evap2 (bnd (sub% hcl))
        refine ⟨ext1.trans ext2, .inr rfl, fun _ => ⟨hok2, hok1⟩,
          by simpa [pinStage1] using hrep2, ?_⟩
        simp only [pinPrep, ↓reduceIte]
        exact ⟨_, rfl, repRound_mono ext2 hrep1⟩
  obtain ⟨ext1, hpin01, hfit, hS1, hPO⟩ := key
  refine ⟨extAll, hpin01, hfit, ?_⟩
  intro hr1
  have hcpLt := wfC.1
  rw [capsL_eq] at hcpLt
  have hpwLt := wfW.1
  have hioLt := wfIO.1
  rw [openingsL_eq] at hioLt
  have hstLt := wfSt.1
  rw [stepsL_eq] at hstLt
  have hldLt := wfL.1
  have hldB := wfL.2
  have hldR : RepU8List h logDegrees vld := hld
  -- the lengths
  obtain ⟨rfl, rfl⟩ := length_at (listTy digestPTy) (by decide +kernel) evLenC
    (repMerkleCapList_mono ext1 hcpcR)
  obtain ⟨rfl, rfl⟩ := length_at (.array .field 8) (by decide +kernel) evLenPw
    (repU64List_mono ext1 hpwR)
  obtain rfl := sub_eval opS1
  subst hz1
  obtain ⟨hz1', rfl⟩ := isZero_one evZ1
  have hpwEq := len_eq hpwLt hcpLt hz1'
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::BatchMultiOpening" [])
    (by decide +kernel) evLenIo (repBatchOpeningList_mono ext1 hioR)
  obtain ⟨rfl, rfl⟩ := prep_count_refines hPO evPC
  obtain rfl := add_eval opA3
  have hioEq : opening.inputOpenings.toL.length = 3 + prepCnt (pinPrep pinning prepOpt fixedPins) := by
    have hcl3 : prepCnt (pinPrep pinning prepOpt fixedPins) ≤ 1 := by
      unfold prepCnt; split <;> omega
    have hc : Canon (3 + prepCnt (pinPrep pinning prepOpt fixedPins)) := by
      unfold Canon p; show _ < 18446744069414584321; omega
    apply natCast_inj (lt_trans hioLt countBound_lt_p) hc
    have := Value.field.inj hio3
    rw [this]
    push_cast
    rfl
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::CommitPhaseMultiStep" [])
    (by decide +kernel) evLenCpo (repCommitStepList_mono ext1 hcpoR)
  obtain rfl := sub_eval opS2
  subst hz2
  obtain ⟨hz2', rfl⟩ := isZero_one evZ2
  have hcpoEq := len_eq hstLt hcpLt hz2'
  -- the final polynomial
  rcases extList_inv (repExtList_mono ext1 hfpR) ldfp with ⟨-, he⟩ |
    ⟨fe, fs, q1, hfpEq, he, hfe, hfs⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hfs ldfpn with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
  swap
  · simp at he
  -- the opened values onto the transcript
  have e13 : Heap.Extends h (m7 ++ [.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []]) :=
    ext1.trans (Heap.Extends.snoc _ _)
  obtain ⟨x12, hpro⟩ := L.prepOnto (repPrep_mono (Heap.Extends.snoc _ _) hPO) (bytes_nil m7) evPO
    (bnd (sub% hcl))
  obtain ⟨x11, hro1⟩ := L.roundOnto (repRound_mono (e13.trans x12) hq) hpro evRO1 (bnd (sub% hcl))
  obtain ⟨x10, hro2⟩ := L.roundOnto (repRound_mono ((e13.trans x12).trans x11) hs2) hro1 evRO2
    (bnd (sub% hcl))
  obtain ⟨x9, hro3⟩ := L.roundOnto
    (repRound_mono (((Heap.Extends.snoc _ _).trans x12).trans (x11.trans x10)) hS1) hro2 evRO3
    (bnd (sub% hcl))
  have e9 : Heap.Extends h m9 := (((e13.trans x12).trans x11).trans x10).trans x9
  obtain ⟨x14, hin0⟩ := concat_bytes evCat (RepBytes.mono e9 hin) hro3
  have e14 := e9.trans x14
  -- the distinct heights
  obtain ⟨x15, hhs⟩ := collect_heights_desc_obs logBlowup hlb logDegrees
    (repU8List_mono (e14.trans (Heap.Extends.snoc _ _)) hldR) (natList_store_nil m14) evCH
  have e15 := (e14.trans (Heap.Extends.snoc _ _)).trans x15
  -- the widths
  have e0 : (.field 0 : SourceValue F) = natV 0 := by simp [natV]
  rw [e0] at evW0 evMO
  have rows (r' : OpenedRound) (hw : ProofDes.OpenedRoundWf ProofDes.countBound r') :
      ∀ mat ∈ r'.toL, ∀ row ∈ mat.toL, extGlListLen row < p :=
    fun mat hm row hr => lt_trans (rows_lt hw mat hm row hr) countBound_lt_p
  have y7 : Heap.Extends m7 m9 := (((Heap.Extends.snoc _ _).trans x12).trans x11).trans x10 |>.trans x9
  have y9 : Heap.Extends m9 m15 := x14.trans ((Heap.Extends.snoc _ _).trans x15)
  obtain ⟨rfl, rfl, hw0⟩ := L.roundMaxWidth (repRound_mono (y7.trans y9) hS1)
    (by norm_num) (rows _ wfS1) evW0 (bnd (sub% hcl))
  obtain ⟨rfl, rfl, hw1⟩ := L.roundMaxWidth (repRound_mono e15 hs2) hw0 (rows _ wfS2) evW1
    (bnd (sub% hcl))
  obtain ⟨rfl, rfl, hw2⟩ := L.roundMaxWidth (repRound_mono e15 hq) hw1 (rows _ wfQ) evW2
    (bnd (sub% hcl))
  have hW : vw = natV (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) ∧
      pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins) < 2 ^ 32 ∧ m20 = m19 := by
    rcases prep_shape (repPrep_mono (y7.trans y9) hPO) with ⟨hP, hv⟩ | ⟨rd, a, hP, hv, hrd⟩
    · rw [hP]
      rcases seg2 with ⟨-, rfl, rfl, -⟩ | ⟨pr, cs', hne, hpo2, -, -⟩
      · exact ⟨rfl, hw2, rfl⟩
      · rw [hv] at hpo2; simp at hpo2
    · rw [hP] at wfP
      rw [hP]
      rcases seg2 with ⟨hpo2, -, -, -⟩ | ⟨pr, cs', hne, hpo2, evw, hcs2⟩
      · rw [hv] at hpo2; simp at hpo2
      · rw [hv] at hpo2
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpo2
        subst hpo2
        obtain ⟨rfl, rfl, hw3⟩ := L.roundMaxWidth hrd hw2 (rows _ wfP) evw
          (bnd (fun c hc => by rw [hcl]; simp [hcs2, hc]))
        exact ⟨rfl, hw3, rfl⟩
  obtain ⟨rfl, hWlt, rfl⟩ := hW
  -- the openings per height
  have hldLen : natListLen logDegrees < 2 ^ 56 := by rw [natListLen_toL]; exact hldLt
  obtain ⟨rfl, rfl, hmoLt⟩ := L.maxOpenings hhs hlb (repU8List_mono e15 hldR)
    (repPrep_mono (y7.trans y9) hPO) (repOptIdxList_mono e15 hpi)
    hpin01 (by norm_num) hldLen evMO (bnd (sub% hcl))
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hWlt) evK1
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hmoLt) evK2
  obtain rfl := add_eval opK
  subst hkLt1
  have hk33C : Canon (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0)) := by
    have h1 := tncFuel_le 32 (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) 1 0
    have h2 := tncFuel_le 32 (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
      logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0) 1 0
    unfold Canon p tensorNumChallenges; show _ < 18446744069414584321; omega
  have hkSumN : (.field (((tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) : Nat) : F) +
      ((tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0) : Nat) : F)) :
      SourceValue F) = natV (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0)) := by simp [natV]
  rw [hkSumN, show (.field 33 : SourceValue F) = natV 33 by simp [natV]] at evKLt
  obtain ⟨hk33, -, -, hm23b⟩ := lt_one hk33C
    (by unfold Canon p; show 33 < 18446744069414584321; omega) evKLt
  subst m23b
  -- the challenges
  simp only [PcsSamplesOk, pcsOpenState, HashableLen] at hsamp
  obtain ⟨hH0, hcolOk, hopenOk, hbetasOk, hinp2⟩ := hsamp
  obtain ⟨x24, vl, vi', vo', heq1, hcolR, hin1R, hout1R, hlen1⟩ :=
    L.sampleExtN (st := ⟨byteListAppend postZetaInput
        (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)), .nil⟩)
      (RepBytes.mono (((Heap.Extends.snoc _ _).trans x15).trans (Heap.Extends.snoc _ _)) hin0)
      (bytes_nil m23) hH0 (tnc_canon _) hcolOk evS1 (bnd (sub% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl, rfl⟩ := heq1
  obtain ⟨x26, vl, vi', vo', heq2, hopenR, hin2R, hout2R, hlen2⟩ :=
    L.sampleExtN hin1R hout1R hlen1 (tnc_canon _) hopenOk evS2 (bnd (sub% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl, rfl⟩ := heq2
  obtain ⟨x27, hcwR⟩ := L.tensorWeights (repExtList_mono x26 hcolR) hWlt evTW1 (bnd (sub% hcl))
  obtain ⟨x28, hlowR⟩ := L.tensorWeights (repExtList_mono x27 hopenR) hmoLt evTW2 (bnd (sub% hcl))
  have e28 : Heap.Extends h m28 :=
    (((e14.trans ((Heap.Extends.snoc _ _).trans x15)).trans (Heap.Extends.snoc _ _)).trans
      (x24.trans x26)).trans (x27.trans x28)
  -- the commit phase
  have hlenW : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits := by
    rw [u64ListLen_toL, merkleCapListLen_toL, hpwEq]
  obtain ⟨x29, hbOk, vb, vi3, heq3, hbetR, hin3R⟩ := L.pcsBetas
    (RepBytes.mono (x27.trans x28) hin2R) (repMerkleCapList_mono e28 hcpcR)
    (repU64List_mono e28 hpwR) hcb hlenW hbetasOk evB (bnd (sub% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq3
  obtain ⟨rfl, rfl⟩ := heq3
  have e29 := e28.trans x29
  obtain ⟨x31, hrowR⟩ := L.extRowOnto
    (repExtList_mono (e29.trans (Heap.Extends.snoc _ _)) hfpR) (bytes_nil m29) evER (bnd (sub% hcl))
  obtain ⟨x30, hin4R⟩ := concat_bytes evCat2
    (RepBytes.mono ((Heap.Extends.snoc _ _).trans x31) hin3R) hrowR
  have e30 := ((e29.trans (Heap.Extends.snoc _ _)).trans x31).trans x30
  obtain ⟨x33, holaR⟩ := L.obsLogArities hin4R (repMerkleCapList_mono e30 hcpcR) evOLA
    (bnd (sub% hcl))
  obtain ⟨x34, hqOk, vi5, vo5, heq4, hin5R, hout5R, hlen5⟩ := L.pcsCheckWitness holaR hqpwOk hqb
    hinp2 evPW (bnd (sub% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq4
  obtain ⟨rfl, rfl⟩ := heq4
  have e34 := (e30.trans x33).trans x34
  -- the folding height
  obtain rfl := add_eval opG
  subst hlt1
  have h33 : (.field 33 : SourceValue F) = natV 33 := by simp [natV]
  have hgN : (.field (((opening.commitPhaseCommits.toL.length : Nat) : F) + (logBlowup : F)) :
      SourceValue F) = natV (opening.commitPhaseCommits.toL.length + logBlowup) := by simp [natV]
  rw [h33, hgN] at evLt
  rw [hgN] at evHF evSQ evM1 evM2 evM3 seg3 evQL evVC
  have hgC : Canon (opening.commitPhaseCommits.toL.length + logBlowup) := by
    unfold Canon p; show _ < 18446744069414584321
    have := lt_trans hcpLt (show ProofDes.countBound < 2 ^ 57 by decide)
    omega
  obtain ⟨hg33, -, -, rfl⟩ := lt_one hgC (by unfold Canon p; show 33 < 18446744069414584321; omega)
    evLt
  rw [hnc] at evHF
  obtain ⟨rfl, rfl⟩ := heights_fit_obs logBlowup _ hlb (by omega) logDegrees
    (repU8List_mono e34 hldR) (lt_trans (by rw [natListLen_toL]; exact hldLt) countBound_lt_p) evHF
  have hfit1 : heightsFit logDegrees logBlowup
      (opening.commitPhaseCommits.toL.length + logBlowup) = 1 := by
    have hle := heightsFit_le logDegrees logBlowup (opening.commitPhaseCommits.toL.length + logBlowup)
    exact natCast_inj (by unfold Canon p; show _ < 18446744069414584321; omega)
      (by unfold Canon p; show 1 < 18446744069414584321; omega)
      (by simpa using Value.field.inj hhf1)
  -- the query indices
  obtain ⟨x37, hidxR⟩ := L.sampleQueryIndices hin5R hout5R hlen5 hnq (by omega) evSQ
    (bnd (sub% hcl))
  have e37 := e34.trans x37
  obtain ⟨bo1, io1', hioE, hbo1, hio1R⟩ := batchOpenings_cons (repBatchOpeningList_mono e37 hioR) ldio
  obtain ⟨bo2, io2', rfl, hbo2, hio2R⟩ := batchOpenings_cons hio1R ldio1
  obtain ⟨bo3, io3', rfl, hbo3, hio3R⟩ := batchOpenings_cons hio2R ldio2
  obtain ⟨hr1R, hp1R⟩ := batchOpening_mk hbo1
  obtain ⟨hr2R, hp2R⟩ := batchOpening_mk hbo2
  obtain ⟨hr3R, hp3R⟩ := batchOpening_mk hbo3
  -- the MMCS side conditions of the input openings
  have hg32 : opening.commitPhaseCommits.toL.length + logBlowup ≤ 32 := by omega
  have hioWf : ∀ bo ∈ opening.inputOpenings.toL, ProofDes.BatchOpeningWf ProofDes.countBound bo :=
    fun bo hbo => wfIO.2 bo (by rw [openingsL_eq]; exact hbo)
  have hshape := sampleQueryIndices_shape numQueries
    (pcsCheckWitness (obsOnes (byteListAppend
      (pcsBetas (sampleExtN (sampleExtN ⟨byteListAppend postZetaInput
        (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)), .nil⟩
        (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)))).state
        (tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
          (pinPrep pinning prepOpt fixedPins) prepIndices pinning))).state.input
        opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits).state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits)
      opening.queryPowWitness queryPowBits).state
    (opening.commitPhaseCommits.toL.length + logBlowup)
  have hidxLen := sampleQueryIndices_len numQueries
    (pcsCheckWitness (obsOnes (byteListAppend
      (pcsBetas (sampleExtN (sampleExtN ⟨byteListAppend postZetaInput
        (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)), .nil⟩
        (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)))).state
        (tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
          (pinPrep pinning prepOpt fixedPins) prepIndices pinning))).state.input
        opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits).state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits)
      opening.queryPowWitness queryPowBits).state
    (opening.commitPhaseCommits.toL.length + logBlowup)
  have hmem1 : bo1 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem2 : bo2 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem3 : bo3 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  -- the Merkle openings
  obtain ⟨x38, hallR⟩ := heights_all_obs logBlowup hlb logDegrees (repU8List_mono e37 hldR) evHA
  obtain ⟨x39, hmm1⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono (e37.trans x38) hs1c)
    (repU64List3_mono x38 hr1R) hallR (repBitListList_mono x38 hidxR) (repMerkleCap_mono x38 hp1R)
    hgC (leavesOk_of hg32 hshape (hnat bo1 hmem1))
    ⟨(batchOpening_lens (hioWf bo1 hmem1)).1, by rw [hidxLen]; exact hnq,
      (batchOpening_lens (hioWf bo1 hmem1)).2⟩ evM1
  obtain ⟨x40, hmm2⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono ((e37.trans x38).trans x39) hs2c)
    (repU64List3_mono (x38.trans x39) hr2R) (repNatList_mono x39 hallR)
    (repBitListList_mono (x38.trans x39) hidxR) (repMerkleCap_mono (x38.trans x39) hp2R)
    hgC (leavesOk_of hg32 hshape (hnat bo2 hmem2))
    ⟨(batchOpening_lens (hioWf bo2 hmem2)).1, by rw [hidxLen]; exact hnq,
      (batchOpening_lens (hioWf bo2 hmem2)).2⟩ evM2
  obtain ⟨x41, hmm3⟩ := mmcs_verify_multi_pcs
    (repMerkleCap_mono (((e37.trans x38).trans x39).trans x40) hqc)
    (repU64List3_mono ((x38.trans x39).trans x40) hr3R) (repNatList_mono (x39.trans x40) hallR)
    (repBitListList_mono ((x38.trans x39).trans x40) hidxR)
    (repMerkleCap_mono ((x38.trans x39).trans x40) hp3R) hgC
    (leavesOk_of hg32 hshape (hnat bo3 hmem3))
    ⟨(batchOpening_lens (hioWf bo3 hmem3)).1, by rw [hidxLen]; exact hnq,
      (batchOpening_lens (hioWf bo3 hmem3)).2⟩ evM3
  have e41 : Heap.Extends h m41 := (((e37.trans x38).trans x39).trans x40).trans x41
  have x3741 : Heap.Extends m37 m41 := ((x38.trans x39).trans x40).trans x41
  have hfitAll := heightsFit_one logDegrees logBlowup _ hfit1
  -- the fixed matrices
  have hprep : ∃ prowsV : U64List3, RepU64List3 m42 prowsV vprows ∧ Heap.Extends m41 m42 ∧
      PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV (fun boP =>
            mmcsVerifyMulti prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
              (dropIndexBits (sampleQueryIndices (pcsCheckWitness (obsOnes (byteListAppend
                (pcsBetas (sampleExtN (sampleExtN ⟨byteListAppend postZetaInput
                  (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
                    (pinPrep pinning prepOpt fixedPins)), .nil⟩
                  (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
                    (pinPrep pinning prepOpt fixedPins)))).state
                  (tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
                    (pinPrep pinning prepOpt fixedPins) prepIndices pinning))).state.input
                  opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits).state.input
                (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits)
                opening.queryPowWitness queryPowBits).state numQueries
                (opening.commitPhaseCommits.toL.length + logBlowup))
                (opening.commitPhaseCommits.toL.length + logBlowup -
                  heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
              boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1) := by
    rcases seg3 with ⟨hpo3, ld3, rfl, rfl, -⟩ |
      ⟨rd, io4, pr, pproof, vhp, ma, csa, vhm, mb, csb, vpidx, mc, csc, vsub, vmm, md, csd, hne,
        hpo3, ld3, ld4, evhp, evhm, opP, evdrop, evmm, hmm, rfl, rfl, hcs3⟩
    · refine ⟨.nil, u64List3_store_nil m41, Heap.Extends.snoc _ _, ?_⟩
      rcases prep_shape hPO with ⟨hP, -⟩ | ⟨rd, a, -, hv, -⟩
      · rw [hP]
        exact ⟨batchOpenings_nil (repBatchOpeningList_mono x3741 hio3R) ld3, rfl⟩
      · rw [hv] at hpo3
        simp at hpo3
    · rcases prep_shape hPO with ⟨-, hv⟩ | ⟨rd', a, hP, -, -⟩
      · exact absurd hv (hne [] rfl)
      · rw [hP]
        obtain ⟨boP, io4', rfl, hboP, hio4R⟩ := batchOpenings_cons (repBatchOpeningList_mono x3741 hio3R) ld3
        have := batchOpenings_nil hio4R ld4
        subst this
        obtain ⟨hrPR, hpPR⟩ := batchOpening_mk hboP
        obtain ⟨xa, hphR⟩ := heights_prep_obs logBlowup hlb logDegrees (repU8List_mono e41 hldR)
          (repOptIdxList_mono e41 hpi) evhp
        obtain ⟨rfl, hmC, rfl⟩ := heights_max_obs _ hphR evhm
        have hmle : heightsMax (heightsPrep logDegrees logBlowup prepIndices) ≤
            opening.commitPhaseCommits.toL.length + logBlowup := by
          apply heightsMax_le
          intro x hx
          obtain ⟨ld, hld', rfl⟩ := mem_heightsPrep _ _ _ x hx
          exact hfitAll ld hld'
        obtain rfl := sub_eval opP
        have hsubN : (.field (((opening.commitPhaseCommits.toL.length + logBlowup : Nat) : F) -
            ((heightsMax (heightsPrep logDegrees logBlowup prepIndices) : Nat) : F)) : SourceValue F) =
            natV (opening.commitPhaseCommits.toL.length + logBlowup -
              heightsMax (heightsPrep logDegrees logBlowup prepIndices)) := by
          simp only [natV, Nat.cast_sub hmle]
        rw [hsubN] at evdrop
        obtain ⟨xc, hdropR⟩ := L.dropIndexBits (repBitListList_mono (x3741.trans xa) hidxR)
          (by unfold Canon p at hgC ⊢; omega) evdrop (bnd (fun c hc => by rw [hcl]; simp [hcs3, hc]))
        have hmemP : boP ∈ opening.inputOpenings.toL := by
          rw [hioE]; simp [BatchMultiOpeningList.toL]
        obtain ⟨xd, hmmP⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono ((e41.trans xa).trans xc) hpc)
          (repU64List3_mono (xa.trans xc) hrPR) (repNatList_mono xc hphR) hdropR
          (repMerkleCap_mono (xa.trans xc) hpPR) hmC
          (leavesOk_of hg32 (dropIndexBits_shape _ _ _ hshape) (hnat boP hmemP))
          ⟨(batchOpening_lens (hioWf boP hmemP)).1,
            by rw [dropIndexBits_len, hidxLen]; exact hnq,
            (batchOpening_lens (hioWf boP hmemP)).2⟩ evmm
        rw [hP] at hmmP
        exact ⟨_, repU64List3_mono ((xa.trans xc).trans xd) hrPR, (xa.trans xc).trans xd,
          ⟨boP, rfl, rfl, hmmP hmm⟩⟩
  obtain ⟨prowsV, hprowsR, x42, hprepM⟩ := hprep
  have e42 := e41.trans x42
  -- the buckets
  have y29 : Heap.Extends m29 m42 := (Heap.Extends.snoc m29 _).trans x31 |>.trans x30
    |>.trans x33 |>.trans x34 |>.trans x37 |>.trans x3741 |>.trans x42
  have y28 : Heap.Extends m28 m42 := x29.trans y29
  have y15 : Heap.Extends m23 m42 := (Heap.Extends.snoc m23 _).trans x24 |>.trans x26 |>.trans x27
    |>.trans x28 |>.trans y28
  obtain ⟨x43, hibR⟩ := build_init_buckets_obs _ (repNatList_mono y15 hhs) (repExtList_mono y28 hlowR)
    evIB
  have hhsB : ∀ x ∈ (collectHeightsDesc logDegrees logBlowup .nil).toL, logBlowup ≤ x ∧ x ≤ 32 := by
    intro x hx
    rcases mem_collectHeightsDesc _ _ _ x hx with h0 | ⟨ld, hld', rfl⟩
    · simp [NatList.toL] at h0
    · have := hfitAll ld hld'
      omega
  obtain ⟨x44, hhiR⟩ := L.buildHeightInfos (repNatList_mono (y15.trans x43) hhs) hlb hzeta hhsB evHI
    (bnd (sub% hcl))
  obtain ⟨x45, hssR⟩ := L.extractStepSibs (repCommitStepList_mono ((e42.trans x43).trans x44) hcpoR)
    evES (bnd (sub% hcl))
  have y42 : Heap.Extends m42 m45 := (x43.trans x44).trans x45
  have y27 : Heap.Extends m27 m45 := (x28.trans y28).trans y42
  -- the query loop
  have hbLen := pcsBetas_len _ _ _ _ hbOk
  have hnR : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits := by
    rw [commitStepListLen_toL, merkleCapListLen_toL, hcpoEq]
  obtain ⟨x46, hqlOk, hfriR⟩ := L.queryLoop (arities := onesList (commitStepListLen opening.commitPhaseOpenings))
    (repBitListList_mono (x3741.trans (x42.trans y42)) hidxR)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr1R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr2R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr3R)
    (repU64List3_mono y42 hprowsR) hssR (repBucketList_mono (x44.trans x45) hibR)
    (repHeightInfoList_mono x45 hhiR) (repExtList_mono y27 hcwR)
    (repRound_mono ((y7.trans y9).trans (y15.trans y42)) hS1)
    (repRound_mono (e42.trans y42) hs2) (repRound_mono (e42.trans y42) hq)
    (repPrep_mono ((y7.trans y9).trans (y15.trans y42)) hPO)
    (repOptIdxList_mono (e42.trans y42) hpi) (repU8List_mono (e42.trans y42) hldR) hzeta hlb hgC
    (repExtList_mono (y29.trans y42) hbetR) hfe hpin01 hz0
    (onesList_one _) (by rw [onesList_len, hbLen, hnR])
    (by rw [sibs_len, hbLen, hnR]) hg32 (by rw [hbLen, merkleCapListLen_toL]; omega)
    (bucketsDesc_buildInitBuckets _ _ _ (heightsDesc_collectHeightsDesc _ _ _ _ trivial hfitAll))
    evQL (bnd (sub% hcl))
  -- the commit phase openings
  have hstWf : ∀ st ∈ opening.commitPhaseOpenings.toL,
      ProofDes.CommitStepWf ProofDes.countBound st :=
    fun st hst => wfSt.2 st (by rw [stepsL_eq]; exact hst)
  obtain ⟨hvc, hAr⟩ := verify_commit_multi_ok _ (repCommitStepList_mono
      (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpoR)
    (repMerkleCapList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpcR) hfriR
    (repBitListList_mono ((x3741.trans (x42.trans y42)).trans x46) hidxR) hgC hcpoEq.symm
    (by omega) (fun st hst => (commitStep_lens (hstWf st hst)).1)
    (by rw [hidxLen]; exact hnq) (indicesShape_mono hg32 hshape)
    (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    (lt_of_le_of_lt (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2
      (by rw [hidxLen]; exact hnq))
    (fun st hst => (commitStep_lens (hstWf st hst)).2) evVC
    (bnd (sub% hcl)) hr1
  -- the mirror accepts
  have hOO : ∀ X, obsLogArities X opening.commitPhaseOpenings = obsOnes X opening.commitPhaseCommits :=
    fun X => obsLogArities_eq _ X _ hAr hnR
  have hG : sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + 0) =
      opening.commitPhaseCommits.toL.length + logBlowup := by
    simp only [sum_arities _ hAr, hnR, merkleCapListLen_toL, Nat.add_zero]
  have hArE := arities_eq_ones _ hAr
  rw [hioE] at hioEq
  refine pcsFriVerify_one (boS1 := bo1) (boS2 := bo2) (boQ := bo3) (io3 := io3') (prows := prowsV)
    rfl rfl rfl rfl rfl hlenW ?_ hnR ?_ hk33 hcolOk hopenOk hbOk ?_ ?_ ?_ hioE ?_ ?_ ?_ ?_ rfl ?_ ?_
  · rw [hioE, batchOpeningListLen_toL]
    simpa [BatchMultiOpeningList.toL] using hioEq
  · rw [hfpEq]; rfl
  · rw [hOO]; exact hqOk
  · rw [hG]; exact hg33
  · rw [hG]; exact hfit1
  · rw [hG, hOO]; exact hmm1 hm1
  · rw [hG, hOO]; exact hmm2 hm2
  · rw [hG, hOO]; exact hmm3 hm3
  · rw [hG, hOO]; exact hprepM
  · rw [hG, hOO, hArE]; simpa [hfpEq, pcsMaxOpen, pcsMaxW, pcsObs] using hqlOk
  · rw [hG, hOO, hArE]; simpa [hfpEq, pcsMaxOpen, pcsMaxW, pcsObs] using hvc

end Refine.Pcs
