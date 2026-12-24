import IxCCAiur.Compression.Refine.Aggr.FixedActive
import IxCCAiur.Compression.Refine.Aggr.FixedSplit
import IxCCAiur.Compression.Refine.Aggr.FixedShardPath

/-! # Refinement of an individual fixed-key shard

Recover the key parameters, activation list, pin projections, transcript
and PCS test from a single observed execution. The remaining obligation
is the check of the out-of-domain evaluations on the selected circuits.
-/

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Refine.Aggr.FixedShard

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure Refine.StarkVerifier
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Transfer
open Refine.Lenient
open Refine.Pcs (pinStage1 pinPrep PinsFit pcsObs pcs_fri_verify_refinesF PcsWf RepU8List)
open Refine.ProofDes (countBound)
open MultiStarkSource.Aggregate.Obs.Names
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource
open private len_at isZero_eq_zero isZero_eq_one repRound_of_rep_ext byteListLen_accsOnto
  byteListLen_roundOnto_le roundBounded_mono from IxCCAiur.Compression.Refine.StarkVerifier.VerifyShard

private def roots : List String :=
  ["UInt32::less_than_fields", «Lists::length<[Field; 3]>», "Fields::is_zero",
    «Lists::length<&Lists::Node<&Lists::Node<[Field; 3]>>>», «Lists::length<Field>»,
    "StarkVerifier::assert_bits", "StarkVerifier::assert_same_bits",
    "StarkVerifier::assert_same_cap", "StarkVerifier::assert_same_u8s",
    "StarkVerifier::assert_log_degrees_ok", "StarkVerifier::count_ones",
    "StarkVerifier::pinning_point_ok", "Transcript::shard_fiat_shamir",
    "StarkVerifier::ext_is_zero", "StarkVerifier::claims_acc", "Pcs::pcs_fri_verify",
    "StarkVerifier::last_acc"]

def check (s : Source F) (tbl : FlatIxvmTables) (S : SysKey) : Bool :=
  FixedDispatch.matchesFunction s "FixedIxvmKey::verify_shard_fixed"
    FixedShardPath.Code.FixedIxvmKey.verify_shard_fixed &&
  FixedShardPath.constants s S && S.params.pinning == 1 &&
  FixedActive.check s tbl S.circuits S.prepIndices && FixedSplit.check s tbl S.circuits &&
  FixedPrep.check s (optCommitCap S.prepCommit) &&
  sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots)

private theorem shared {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots) = true)
    (mem : name ∈ roots) (ob : ObsFn s.world name args h r t cs) : ObsFn W name args h r t cs :=
  obs_of_sharedCalls ok (List.mem_append_left _ mem) ob

private theorem count (C : SysCircuitList) : sysCircuitListLen C = C.toL.length := by
  induction C with
  | nil => rfl
  | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega

private theorem ud {lb : Nat} (hlb : Canon lb)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (s : FixedShardPath.Paths.«FixedIxvmKey::verify_shard_fixed».Seg_bkcbjuvi
      a1 a2 a3 a4 a5 a6 (natV lb) a7 a8 a9 a10 a11 a12 a13 a14 h r h' cs) :
    (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ r = natV (vsUd lb) ∧ h' = h ∧ cs = [] := by
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) → lb = k :=
    fun k hk e => natCast_inj hlb (canon_of_lt (by omega)) (Value.field.inj e)
  cases s with
  | n1 e hr hh hc =>
    have := arm 1 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n2 _ e hr hh hc =>
    have := arm 2 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n3 _ _ e hr hh hc =>
    have := arm 3 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n4 _ _ _ e hr hh hc =>
    have := arm 4 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩

/-- Local refinement needed at the fixed out-of-domain loop. -/
def Ood (s : Source F) (S : SysKey) : Prop :=
  ∀ {ids : NatList} {circs : SysCircuitList} {pis : OptIdxList} {lds : NatList}
    {accs : ExtGlList} {s1 s2 q : OpenedRound} {po : PreprocessedOpt}
    {accp lch fch alpha zeta : ExtGl}
    {vc vp vl va v1 v2 vpo vq vaccp vlch vfch valpha vzeta r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)},
    WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL →
    ∀ (_hc : RepNatList h ids vc) (_hp : RepOptIdxList h pis vp) (_hl : RepNatList h lds vl)
    (_ha : Refine.RepExtList h accs va) (_h1 : RepOpenedRound h s1 v1) (_h2 : RepOpenedRound h s2 v2)
    (_hpo : RepPrepOpt h po vpo) (_hq : RepOpenedRound h q vq)
    (_haccp : Refine.RepExt h accp vaccp) (_hlch : Refine.RepExt h lch vlch) (_hfch : Refine.RepExt h fch vfch)
    (_halpha : Refine.RepExt h alpha valpha) (_hzeta : Refine.RepExt h zeta vzeta)
    (_key : OodKeyOk circs pis)
    (_short : RoundShort s1 ∧ RoundShort s2 ∧ RoundShort q ∧ PrepShort po)
    (_ev : ObsFn s.world "FixedIxvmKey::ood_loop_fixed"
      [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls),
    oodLoop circs pis lds accs s1 s2 po q accp lch fch alpha zeta = 1

local macro "sub%" hcl:ident : term =>
  `(fun c hc => by rw [$hcl:ident]; simp [hc])

theorem result {fuel : Nat} {s : Source F} {tbl : FlatIxvmTables}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ok : check s tbl S = true) (ood : Ood s S) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFn s.world "FixedIxvmKey::verify_shard_fixed"
      [hv, natV shard, qv, iv, zv, lv, fv, nv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r := by
  have extAll := ob.heap_extends
  simp only [check, Bool.and_eq_true, beq_iff_eq, and_assoc] at ok
  obtain ⟨code, literals, pin, selectOk, splitOk, prepOk, transfer⟩ := ok
  obtain ⟨v1, m1, cs1, v2, m2, cs2, v3, m3, cs3, v4, m4, cs4, v5, m5, cs5, v6, m6, cs6,
    vpkn, xtn, ved, m7, cs7, vt7, m8, cs8, vcres, xmfn, yfdn, vfix, xcgi, vqdc, m9, cs9,
    vxha, xnbb, ydau, vblo, m10, cs10,
    xHact, xHcap, xHlds, xHcl, xAct, xAccs, xLds, xQop, xPop, xS1, xS2,
    xFc, xCpw, xFio, xFcpo, xFfp, xQpw, vrxb, m11, cs11, vszk, m12, cs12,
    vNc, m13, cs13, vNc0, m14, cs14, vLs1, m15, cs15, vLs2, m16, cs16, vLq, m17, cs17,
    vAb, m18, cs18, vZact, m19, cs19, vSub1, xLa, m21, csLa,
    m23, cs23, vAc, vAp, vZac, m24, cs24, vSub2, m25, xLac, yLacc, m26, csLac, csLacc,
    xS1c, xS2c, xQc, vSb, m27, cs27, vSc, m28, cs28, vSu, m29, cs29, vLdok, m30, cs30,
    vCo, vLld, m31, cs31, m32, cs32, vPt, mPt, csPt, mSplit, csSplit, xFp, xMp,
    vPcap, m33, cs33, vPm, m34, cs34, m35, cs35,
    xAlpha, xZeta, xPzi, vZ0, m36, cs36, vAcc0, m37, cs37,
    vQd, mQd, csQd, vPow2, mPow2, csPow2,
    vOod, m38, cs38, vPcs, m40, cs40, cs41,
    hch0, hlf0, hmla1, l1, e1, l2, e2, l3, e3, l4, e4, l5, e5,
    m1op, m2op, l6, e6, segUd, m3op, m4op, m5op, l7, e7, m6op, m7op, m8op, m9op, m10op, l8, e8,
    hlb2, l9, e9, hqpb20, hhdEq, hprEq, segCpw, segQpw,
    evLacc, evNc0, hNc0, evLs1, hLs1, evLs2, hLs2, evLq, hLq, evAb, hAb,
    evLa, opSub1, evZ1, hZ1, evAc, evLac, evLacc2, opSub2, evZ2, hZ2,
    evSb, hSb, evSc, hSc, evSu, hSu, evLdok, hLdok, evCo, evLld, hCoEq,
    evPt, hPt, evSplit, evPcap, segPm, evSfs, evZeta0, hZeta0, evClAcc,
    evPow2, evQdOk, hQdOk,
    evOod, evPcs, hPcs1, evLast, hcl⟩ :=
    FixedShardPath.Paths.«FixedIxvmKey::verify_shard_fixed».obs literals
      (FixedDispatch.lookup_of_match code) ob
  have l1 := shared transfer (by decide +kernel) l1
  have l2 := shared transfer (by decide +kernel) l2
  have l3 := shared transfer (by decide +kernel) l3
  have l4 := shared transfer (by decide +kernel) l4
  have l5 := shared transfer (by decide +kernel) l5
  have l6 := shared transfer (by decide +kernel) l6
  have l7 := shared transfer (by decide +kernel) l7
  have l8 := shared transfer (by decide +kernel) l8
  have l9 := shared transfer (by decide +kernel) l9
  have evLacc := shared transfer (by decide +kernel) evLacc
  have evNc0 := shared transfer (by decide +kernel) evNc0
  have evLs1 := shared transfer (by decide +kernel) evLs1
  have evLs2 := shared transfer (by decide +kernel) evLs2
  have evLq := shared transfer (by decide +kernel) evLq
  have evAb := shared transfer (by decide +kernel) evAb
  have evLa := shared transfer (by decide +kernel) evLa
  have evZ1 := shared transfer (by decide +kernel) evZ1
  have evLac := shared transfer (by decide +kernel) evLac
  have evLacc2 := shared transfer (by decide +kernel) evLacc2
  have evZ2 := shared transfer (by decide +kernel) evZ2
  have evSb := shared transfer (by decide +kernel) evSb
  have evSc := shared transfer (by decide +kernel) evSc
  have evSu := shared transfer (by decide +kernel) evSu
  have evLdok := shared transfer (by decide +kernel) evLdok
  have evCo := shared transfer (by decide +kernel) evCo
  have evLld := shared transfer (by decide +kernel) evLld
  have evPt := shared transfer (by decide +kernel) evPt
  have evSfs := shared transfer (by decide +kernel) evSfs
  have evZeta0 := shared transfer (by decide +kernel) evZeta0
  have evClAcc := shared transfer (by decide +kernel) evClAcc
  have evPcs := shared transfer (by decide +kernel) evPcs
  have evLast := shared transfer (by decide +kernel) evLast
  obtain ⟨haH, hcH, hlH, hclH, hHdv, hHactR, hHcapR, hHldsR, hHclR⟩ := hHd
  rw [hHdv] at hhdEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hhdEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hhdEq
  obtain ⟨aP, cP, iP, lP, fP, qoP, poP, s1P, s2P, hQv, hPactR, hPcomR, hPaccR, hPldsR,
    hPfriR, hPqR, hPpoR, hPs1R, hPs2R⟩ := hQ
  rw [hQv] at hprEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hprEq
  obtain ⟨rfl, hcPeq, rfl, rfl, hfPeq, rfl, rfl, rfl, rfl⟩ := hprEq
  obtain ⟨s1cV, s2cV, qcV, hComPv, hS1cR, hS2cR, hQcR⟩ := hPcomR
  rw [hComPv] at hcPeq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hcPeq
  obtain ⟨rfl, rfl, rfl⟩ := hcPeq
  -- Unpack key checks
  have clb : Canon S.params.logBlowup := canon_of_lt (by have := hSok.1; omega)
  have cch : Canon S.params.capHeight := canon_of_lt (by have := hSok.2.1; omega)
  have clf : Canon S.params.logFinalPolyLen := canon_of_lt (by have := hSok.2.2.1; omega)
  have cmla : Canon S.params.maxLogArity := canon_of_lt (by have := hSok.2.2.2.1; omega)
  have cnq : Canon S.params.numQueries := canon_of_lt (by have := hSok.2.2.2.2.1; omega)
  have ccp : Canon S.params.commitPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.1; omega)
  have cqp : Canon S.params.queryPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.2.1; omega)
  have cpin : Canon S.params.pinning := canon_of_lt (by have := hSok.pinning_lt; omega)
  have hChEq : S.params.capHeight = 0 :=
    natCast_inj cch (by simp [Canon, p]) (by simpa using Value.field.inj hch0)
  have hLfEq : S.params.logFinalPolyLen = 0 :=
    natCast_inj clf (by simp [Canon, p]) (by simpa using Value.field.inj hlf0)
  have hMlaEq : S.params.maxLogArity = 1 :=
    natCast_inj cmla (by simp [Canon, p]) (by simpa using Value.field.inj hmla1)
  obtain ⟨-, hUdEq, hm7, -⟩ := ud clb segUd
  subst m7
  obtain ⟨hm9, hKf⟩ := vs_key_checks clb cnq ccp cqp l1 e1 l2 e2 l3 e3 l4 e4 l5 e5
    m1op m2op l6 e6 hUdEq m3op m4op m5op l7 e7 m6op m7op m8op m9op m10op l8 e8
  subst m9
  have hLb2 : S.params.logBlowup = 2 :=
    natCast_inj clb (canon_of_lt (by omega)) (by simpa using Value.field.inj hlb2)
  have hQp20 : S.params.queryPowBits = 20 :=
    natCast_inj cqp (canon_of_lt (by omega)) (by simpa using Value.field.inj hqpb20)
  rw [vsk_natV_lit 127] at l9
  obtain ⟨hNq127, -, hm10⟩ := vsk_lt cnq (by rw [p_eq]; omega) l9 e9
  subst m10
  have hInnerPreset : isInnerProvedPreset S.params = true := by
    have hnq128 : 128 ≤ S.params.numQueries := by omega
    have hcp32 : S.params.commitPowBits ≤ 32 := by have := hKf.cp_le; omega
    simp [isInnerProvedPreset, hChEq, hLb2, hLfEq, hMlaEq, hQp20, hnq128, hcp32]
  have hFloor : checkSecurityFloor S.params = 1 :=
    checkSecurityFloor_of hKf.lb_pos hKf.lb_lt hKf.nq_pos hKf.cp_le hKf.qp_le
      hKf.floor hKf.ud hKf.johnson (by split_ifs <;> simp [hInnerPreset])
  have x11 : Heap.Extends h m11 := by
    cases segCpw with
    | n0 _ _ _ _ ob' _ _ hh _ => rw [hh]; exact ob'.heap_extends
    | other _ _ hh _ => rw [hh]
  have x12 : Heap.Extends m11 m12 := by
    cases segQpw with
    | n0 _ _ _ _ ob' _ _ hh _ => rw [hh]; exact ob'.heap_extends
    | other _ _ hh _ => rw [hh]
  have e12 : Heap.Extends h m12 := x11.trans x12
  -- Unpack Wf components
  obtain ⟨wfPact, _, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  obtain ⟨wfHact, _, wfHlds, wfHcl, wfHclP⟩ := wfHd
  -- Lengths: accs, stage1, stage2, qOpened
  have hAccR12 : Refine.RepExtList m12 q.intermediateAccs iP := Refine.repExtList_mono e12 hPaccR
  obtain ⟨hm13, hVnc⟩ := len_at (t := Refine.extTy) (by decide +kernel) hAccR12 evLacc
  subst m13
  rw [hVnc] at evNc0 hLs1 hLs2 hLq evPcs
  rw [hNc0] at evNc0
  obtain ⟨hNcNe0, hm14⟩ := isZero_eq_zero evNc0
  subst m14
  have hAccLenLt : q.intermediateAccs.toL.length < countBound := by
    rw [← extsL_toL]; exact wfPacc.1
  have hNcPos : extGlListLen q.intermediateAccs ≠ 0 := by
    rw [extGlListLen_toL', extsL_toL]
    intro h0; exact hNcNe0 (by simp [h0])
  obtain ⟨hm15, hLs1Eq⟩ := len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs1R)) evLs1
  subst m15
  obtain ⟨hm16, hLs2Eq⟩ := len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs2R)) evLs2
  subst m16
  obtain ⟨hm17, hLqEq⟩ := len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPqR)) evLq
  subst m17
  have hpB : countBound < p := by decide
  have hS1Len : openedRoundLen q.stage1Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs1.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs1Eq.symm.trans hLs1))
  have hS2Len : openedRoundLen q.stage2Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs2.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs2Eq.symm.trans hLs2))
  have hQLen : openedRoundLen q.quotientOpened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPq.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLqEq.symm.trans hLq))
  -- assert_bits, active.length = circuits.length
  obtain ⟨hm18, -, hBits1⟩ := assert_bits_refines q.active (Refine.repNatList_mono e12 hPactR) evAb
  subst m18
  obtain ⟨hm21, hLaEq⟩ := len_at (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e12 hPactR) evLa
  subst m21; subst hLaEq
  rw [count] at opSub1
  rw [sub_field] at opSub1; cases opSub1
  rw [hZ1] at evZ1
  obtain ⟨hSub1z, hm19⟩ := isZero_eq_one evZ1
  subst m19
  have hCircLenLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hActLenEq : q.active.toL.length = S.circuits.toL.length :=
    natCast_inj (lt_trans wfPact.1 hpB) (canon_of_lt (by omega)) (sub_eq_zero.mp hSub1z)
  have hActLenEq' : natListLen q.active = sysCircuitListLen S.circuits := by
    rw [natListLen_toL', hActLenEq, count]
  obtain ⟨hAcOk, hApOk, ids, hAcR23, hApR, rel⟩ :=
    FixedActive.result selectOk (Refine.repNatList_mono e12 hPactR) evAc
  have e23 := e12.trans evAc.heap_extends
  have hApR23 : Refine.RepOptIdxList m23 (selectActivePrep S.prepIndices q.active).prepIndices vAp :=
    (repOptIdxs_iff_rep).1 hApR
  -- acirc.length = accs.length
  obtain ⟨hm26, hLacEq⟩ := len_at (t := .field) (by decide +kernel)
    hAcR23 evLac
  subst m26; subst hLacEq
  obtain ⟨hm25, hLaccEq⟩ := len_at (t := Refine.extTy) (by decide +kernel)
    (Refine.repExtList_mono e23 hPaccR) evLacc2
  subst m25; subst hLaccEq
  rw [sub_field] at opSub2; cases opSub2
  rw [hZ2] at evZ2
  obtain ⟨hSub2z, hm24⟩ := isZero_eq_one evZ2
  subst m24
  obtain ⟨hAcLenLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  rw [WireBridge.LRel.length_eq rel] at hSub2z
  have hAcLenEq : (selectActiveCircuits S.circuits q.active).circuits.toL.length =
      q.intermediateAccs.toL.length :=
    natCast_inj (canon_of_lt (by omega)) (lt_trans hAccLenLt hpB) (sub_eq_zero.mp hSub2z)
  have hAcLenEq' : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
      extGlListLen q.intermediateAccs := by
    rw [count, hAcLenEq, extGlListLen_toL', extsL_toL]
  -- assert_same_bits, assert_same_cap, assert_same_u8s, assert_log_degrees_ok, count_ones
  obtain ⟨hm27, -, hSameAct⟩ := assert_same_bits_refines hd.active
    (Refine.repNatList_mono e23 hHactR) (Refine.repNatList_mono e23 hPactR) evSb
  subst m27
  obtain ⟨hm28, -, hSameCap⟩ := assert_same_cap_refines hd.stage1
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hHcapR))
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hS1cR)) evSc
  subst m28
  obtain ⟨hm29, -, hSameLds⟩ := assert_same_u8s_refines hd.logDegrees
    (Refine.repNatList_mono e23 hHldsR) (Refine.repNatList_mono e23 hPldsR) evSu
  subst m29
  obtain ⟨hm30, -, hLdOk⟩ := assert_log_degrees_ok_refines q.logDegrees
    (Refine.repNatList_mono e23 hPldsR) evLdok
  subst m30
  obtain ⟨hm31, hCoVal⟩ := count_ones_refines q.active (Refine.repNatList_mono e23 hPactR) evCo
  subst m31; subst hCoVal
  obtain ⟨hm32, hLldVal⟩ := len_at (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e23 hPldsR) evLld
  subst m32; subst hLldVal
  have hCoLe : countOnes q.active ≤ q.active.toL.length := by
    rw [← natListLen_toL']; exact countOnes_le q.active hBits1
  have hCoEqLds : countOnes q.active = natListLen q.logDegrees := by
    rw [natListLen_toL']
    exact natCast_inj (canon_of_lt (by omega)) (lt_trans wfPlds.1 hpB) (Value.field.inj hCoEq)
  -- The fixed program splits pins before deriving the shard transcript.
  have hLdsU8 : RepU8List m23 q.logDegrees lP :=
    ⟨Refine.repNatList_mono e23 hPldsR, wfPlds.2⟩
  obtain ⟨xPt, -, hPptOk⟩ := pinning_point_ok_refines (Refine.repExt_mono e23 hZ0) hLdsU8
    hSok.1 evPt
  obtain ⟨hSpOk, main, fixed⟩ := FixedSplit.result splitOk
    (Refine.repNatList_mono xPt hAcR23) (repOptIdxs_mono xPt hApR) rel
    (Refine.repExtListList_mono (e23.trans xPt) hPins) wfPins evSplit
  have hPcapR := FixedPrep.merkle prepOk evPcap
  have xCap := evPcap.heap_extends
  have x33 := xPt.trans (evSplit.heap_extends.trans xCap)
  have e33 := e23.trans x33
  have hPm : ((S.prepCommit = .noCommit ∧ q.preprocessedOpened = .noPreprocessed) ∨
      (∃ c rd, S.prepCommit = .someCommit c ∧ q.preprocessedOpened = .somePreprocessed rd)) ∧
      m34 = m33 := by
    cases segPm with
    | n0 hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | someCommit _ =>
        simp [hSc, FixedShardPath.flag] at hc
      | noCommit =>
        cases hPp : q.preprocessedOpened with
        | somePreprocessed _ =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          obtain ⟨_, hv', -⟩ := hPpoR; rw [hv'] at hpo; simp at hpo
        | noPreprocessed => exact ⟨.inl ⟨rfl, rfl⟩, hh⟩
    | other hc _ hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | noCommit =>
        simp [hSc, FixedShardPath.flag] at hc
      | someCommit c =>
        cases hPp : q.preprocessedOpened with
        | noPreprocessed =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          rw [hPpoR] at hpo; simp at hpo
        | somePreprocessed rd => exact ⟨.inr ⟨c, rd, rfl, rfl⟩, hh⟩
  obtain ⟨hPrepMatch, hm34⟩ := hPm
  subst m34
  -- shard_fiat_shamir
  have hShardInpOk : Refine.Transcript.ShardInputOk inp shard q.commitments.stage2 q.intermediateAccs := by
    unfold Refine.Transcript.ShardInputOk
    rw [CompressWrapSpec.byteListLen_append, byteListLen_accsOnto, byteListLen]
    have hcap := Refine.Transcript.len_snocCap_le (snocU64 inp (u64BytesOfU32 shard)) q.commitments.stage2
    have hu64 : byteListLen (snocU64 inp (u64BytesOfU32 shard)) = byteListLen inp + 8 := by
      simp [snocU64, CompressWrapSpec.byteListLen_append, byteListLen]
    omega
  obtain ⟨x35, hSfsOk, hPzi32, vA, vZ, vI, hSfsR, hAlphaR, hZetaR, hPziR⟩ :=
    Refine.Transcript.shard_fiat_shamir_refinesF (RepBytes.mono e33 hInp) hShard
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hS2cR))
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hQcR))
      ((repExtList_iff_rep).2 (Refine.repExtList_mono e33 hPaccR))
      hShardInpOk (hsamp.mono (sub% hcl)) evSfs
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSfsR
  obtain ⟨hvA, hvZ, hvI⟩ := hSfsR
  subst vA; subst vZ; subst vI
  have e35 := e33.trans x35
  -- ext_is_zero zeta = 0
  obtain ⟨x36, hZ0Eq⟩ := ext_is_zero_refines hZetaR evZeta0
  have hZetaNz : extIsZero (shardFiatShamirF fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta = 0 := by
    rcases WireBridge.extIsZero_zero_or_one _ with e | e
    · exact e
    · rw [e] at hZ0Eq; rw [hZ0Eq] at hZeta0; simp [natV] at hZeta0
  have e36 := e35.trans x36
  -- claims_acc
  obtain ⟨hLv, hLchOk⟩ := (repExt_iff_rep).2 hLch
  obtain ⟨hFv, hFchOk⟩ := (repExt_iff_rep).2 hFch
  subst lv; subst fv
  have hZeroV : Value.tuple [Value.field 0, Value.field 0, Value.field 0] = extV extZero := by
    simp [extV, extZero, natV]
  rw [hZeroV] at evClAcc
  obtain ⟨hm37, hClAccOk, hVacc0, hAcc0Ok⟩ := claims_acc_refines hd.claims extOk_zero hLchOk hFchOk
    (Refine.repU64ListList_mono e36 hHclR) evClAcc
  subst m37; subst vAcc0
  have xQd : Heap.Extends m36 mQd := evPow2.heap_extends.trans evQdOk.heap_extends
  have e36q := e36.trans xQd
  -- ood_loop
  have hOodAc := oodKeyOk_select S.circuits S.prepIndices q.active hOod hAcOk hApOk
  have hShort : RoundShort q.stage1Opened ∧ RoundShort q.stage2Opened ∧
      RoundShort q.quotientOpened ∧ PrepShort q.preprocessedOpened :=
    ⟨roundShort_of_wf wfPs1, roundShort_of_wf wfPs2, roundShort_of_wf wfPq, prepShort_of_wf wfPpo⟩
  have hOodOk := ood rel
    (Refine.repNatList_mono (x33.trans (x35.trans (x36.trans xQd))) hAcR23)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans xQd))) hApR23)
    (Refine.repNatList_mono e36q hPldsR)
    (Refine.repExtList_mono e36q hPaccR)
    (Refine.repOpenedRound_mono e36q hPs1R)
    (Refine.repOpenedRound_mono e36q hPs2R)
    (Refine.repPrepOpt_mono e36q hPpoR)
    (Refine.repOpenedRound_mono e36q hPqR)
    ⟨rfl, hAcc0Ok⟩ ⟨rfl, hLchOk⟩ ⟨rfl, hFchOk⟩
    ((repExt_iff_rep).1 (repExt_mono (x36.trans xQd) hAlphaR))
    ((repExt_iff_rep).1 (repExt_mono (x36.trans xQd) hZetaR))
    hOodAc hShort evOod
  have x38 : Heap.Extends m36 m38 := xQd.trans evOod.heap_extends
  have e38 := e36.trans x38
  -- Extract round bounds from oodLoop = 1
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hSok.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOodOk
  let mp := (splitPins (selectActiveCircuits S.circuits q.active).circuits
    (selectActivePrep S.prepIndices q.active).prepIndices pins).mains
  let fp := (splitPins (selectActiveCircuits S.circuits q.active).circuits
    (selectActivePrep S.prepIndices q.active).prepIndices pins).fixeds
  have tail := xCap.trans (x35.trans (x36.trans x38))
  have hMpR := Refine.repExtListList_mono tail main
  have hFpR := Refine.repExtListList_mono tail fixed
  have hPinWf := splitPins_wf_and_bounds _ _ _ wfPins (hPinsSmall pin) hSpOk
  -- Build PcsWf and byteListLen < 2^60 for pcs_fri_verify_refinesF!
  have hNumCirc : q.intermediateAccs.toL.length = natListLen q.logDegrees := by
    rw [← hCoEqLds, ← selectActiveCircuits_len S.circuits q.active hBits1 hAcOk, hAcLenEq',
      extGlListLen_toL', extsL_toL]
  have hNumCirc28 : q.intermediateAccs.toL.length < 2 ^ 28 := by omega
  have hS1Pin : ProofDes.OpenedRoundWf countBound (pinStage1 S.params.pinning q.stage1Opened mp) ∧
      RoundBounded (2 ^ 16) 3 (2 ^ 17) (pinStage1 S.params.pinning q.stage1Opened mp) := by
    unfold pinStage1
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      obtain ⟨hMw, -, hM17, -⟩ := hPinWf
      exact appendPinRows_wf_and_bounds q.stage1Opened mp (2 ^ 16) wfPs1
        (roundBounded_mono (by omega) (le_refl _) (le_refl _) hB1) hMw hM17
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPs1, roundBounded_mono (by omega) (by omega) (by omega) hB1⟩
  have hPoPin : ProofDes.PrepWf countBound (pinPrep S.params.pinning q.preprocessedOpened fp) ∧
      ∀ rd, pinPrep S.params.pinning q.preprocessedOpened fp = .somePreprocessed rd →
        RoundBounded (2 ^ 16) 3 (2 ^ 17) rd := by
    unfold pinPrep
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      cases hPpo : q.preprocessedOpened with
      | noPreprocessed => exact ⟨trivial, fun _ hc => by cases hc⟩
      | somePreprocessed rd0 =>
        rw [hPpo] at wfPpo
        obtain ⟨-, hFw, -, hF17⟩ := hPinWf
        obtain ⟨hwf', hb'⟩ := appendPinRows_wf_and_bounds rd0 fp (2 ^ 16) wfPpo
          (roundBounded_mono (by omega) (le_refl _) (le_refl _) (hBp rd0 hPpo)) hFw hF17
        exact ⟨hwf', fun _ hc => by cases hc; exact hb'⟩
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPpo, fun rd hrd => roundBounded_mono (by omega) (by omega) (by omega) (hBp rd hrd)⟩
  have hPcsWf : PcsWf (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
      (pinPrep S.params.pinning q.preprocessedOpened fp) q.openingProof q.logDegrees :=
    ⟨hS1Pin.1, wfPs2, wfPq, hPoPin.1, wfPfri, wfPlds⟩
  have hObsLt : byteListLen (byteListAppend
      (shardFiatShamirF fuel inp shard q.commitments.stage2 q.commitments.quotient
        q.intermediateAccs).postZetaInput
      (pcsObs (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
        (pinPrep S.params.pinning q.preprocessedOpened fp))) < 2 ^ 60 := by
    rw [CompressWrapSpec.byteListLen_append, hPzi32]
    unfold pcsObs
    have hLpo : byteListLen (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil) ≤
        24 * (2 ^ 16) * 3 * (2 ^ 17) := by
      cases hEq : pinPrep S.params.pinning q.preprocessedOpened fp with
      | noPreprocessed => simp [prepOnto]
      | somePreprocessed rd =>
        have h := byteListLen_roundOnto_le rd .nil (hPoPin.2 rd hEq)
        simp only [prepOnto, byteListLen, Nat.add_zero] at h ⊢
        exact h
    have hLq := byteListLen_roundOnto_le q.quotientOpened
      (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hBq)
    have hLs2 := byteListLen_roundOnto_le q.stage2Opened
      (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil))
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hB2)
    have hLs1 := byteListLen_roundOnto_le (pinStage1 S.params.pinning q.stage1Opened mp)
      (roundOnto q.stage2Opened
        (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)))
      hS1Pin.2
    omega
  -- Invoke pcs_fri_verify_refinesF!
  obtain ⟨hZv, hZ0Ok⟩ := (repExt_iff_rep).2 hZ0
  subst zv
  have hZetaR39 : Refine.RepExt m38 (shardFiatShamirF fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta xZeta :=
    (repExt_iff_rep).1 (repExt_mono (x36.trans x38) hZetaR)
  obtain ⟨hXzeta, hZetaOk⟩ := hZetaR39
  subst xZeta
  have hNcV : (Value.field (q.intermediateAccs.toL.length : F) : SourceValue F) =
      natV q.intermediateAccs.toL.length := rfl
  rw [hNcV] at evPcs
  have hFri39 : Refine.RepFriProof m38 q.openingProof
      (.construct "ProofDeserialize::FriProof" "Mk" [xFc, xCpw, xFio, xFcpo, xFfp, xQpw]) := by
    rw [← hfPeq]; exact Refine.repFriProof_mono e38 hPfriR
  have pv : (Value.field 1 : SourceValue F) = natV S.params.pinning := by simp [natV, pin]
  rw [pv] at evPcs
  obtain ⟨x40, _hPin01, hPinsFit, hPcsOkFn⟩ := pcs_fri_verify_refinesF
    (RepBytes.mono (x36.trans x38) hPziR)
    (Refine.repOpenedRound_mono e38 hPs1R)
    (Refine.repOpenedRound_mono e38 hPs2R)
    (Refine.repOpenedRound_mono e38 hPqR)
    (Refine.repPrepOpt_mono e38 hPpoR)
    hFri39
    (Refine.repMerkleCap_mono e38 hS1cR)
    (Refine.repMerkleCap_mono e38 hS2cR)
    (Refine.repMerkleCap_mono e38 hQcR)
    (Refine.repMerkleCap_mono (x35.trans (x36.trans x38)) hPcapR)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans x38))) hApR23)
    ⟨Refine.repNatList_mono e38 hPldsR, wfPlds.2⟩
    hZetaOk hZ0Ok hMpR hFpR hNumCirc hNumCirc28
    (by have := hSok.1; omega) cnq (by have := hKf.cp_le; omega) (by have := hKf.qp_le; omega)
    cpin hPcsWf hObsLt (hb.mono (sub% hcl)) (hsamp.mono (sub% hcl)) evPcs
  have hPcsOk := hPcsOkFn hPcs1
  -- last_acc
  have e40 := e38.trans x40
  obtain ⟨hm41, -, hLastR⟩ := last_acc_refines q.intermediateAccs
    ((repExtList_iff_rep).2 (Refine.repExtList_mono e40 hPaccR)) evLast
  -- Assemble verifyShardWithFloorF fuel 1 = { ok := 1, lastAcc := lastAcc q.intermediateAccs }
  have hPoEq : pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
      (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened =
      { ok := 1
        stage1 := pinStage1 S.params.pinning q.stage1Opened mp
        prepOpt := pinPrep S.params.pinning q.preprocessedOpened fp } := by
    rw [pin]
    exact pinnedOpenings_pinned hPptOk hSpOk (hPinsFit pin)
  have hShardEq : verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins =
      { ok := 1, lastAcc := lastAcc q.intermediateAccs } := by
    unfold verifyShardWithFloorF
    have hLbGe1 : ¬ (S.params.logBlowup < 1) := by have := hKf.lb_pos; omega
    have hNqGe1 : ¬ (S.params.numQueries < 1) := by have := hKf.nq_pos; omega
    have hCpLe32 : ¬ (S.params.commitPowBits > 32) := by have := hKf.cp_le; omega
    have hQpLe32 : ¬ (S.params.queryPowBits > 32) := by have := hKf.qp_le; omega
    simp only [hChEq, hMlaEq, hLfEq, hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
      hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
      hLdOk, hCoEqLds, hSfsOk, hZetaNz, hClAccOk, hOodOk, hPoEq, mp, fp, hPcsOk,
      bne_self_eq_false, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2]
  rw [hShardEq]
  exact ⟨extAll, rfl, by rw [hm41]; exact (repExt_iff_rep).1 hLastR⟩

/-- info: 'Refine.Aggr.FixedShard.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedShard
