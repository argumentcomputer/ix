import Ix.Cert.MultiStark.OuterCompiled.ProofsKey
import Ix.Cert.MultiStark.OuterCompiled.ProofsCompact
import Ix.Cert.MultiStark.OuterCompiled.ProofsFri

/-! # Compiled Outer Verifier STARK & Top-Level Proofs (`Ix.Cert.MultiStark.OuterCompiled.ProofsStark`)

Exact equivalence lemmas for the single-proof multi-arity tensor STARK verifier
(`verifyTensorMultiArity32_eq`), key wire bounds, `verifyCompactBalanced32_eq`, and the
top-level framed Path 1A theorem `verifyEp1BalancedCompiled_eq`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Proofs

/-! ### 10.10 Monomorphic Single-Proof STARK Verifier & Top-Level Equivalence -/

def CircuitSmall (c : Circuit Goldilocks) : Prop :=
  c.mainWidth < 2 ^ 16 ∧
  c.preprocessedWidth < 2 ^ 16 ∧
  c.preprocessedHeight < 2 ^ 32 ∧
  c.maxConstraintDegree < 2 ^ 16 ∧
  c.lookupGroupSize < 2 ^ 8 ∧
  c.stage2Width < 2 ^ 32 ∧
  c.constraintCount < 2 ^ 32

def SystemSmall (sys : System Goldilocks Digest) : Prop :=
  sys.circuits.size < 2 ^ 16 ∧
  sys.maxLogDegree ≤ 31 ∧
  sys.fri.maxLogArity < 2 ^ 64 ∧
  ∀ c ∈ sys.circuits.toList, CircuitSmall c

private theorem circuitSmall_default : CircuitSmall (default : Circuit Goldilocks) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem systemSmall_getD {sys : System Goldilocks Digest} (hsys : SystemSmall sys) (ci : Nat) :
    CircuitSmall (sys.circuits.getD ci default) := by
  by_cases h : ci < sys.circuits.size
  · rw [array_getD_lt _ _ h]
    exact hsys.2.2.2 sys.circuits[ci] (Array.getElem_mem_toList h)
  · rw [array_getD_ge _ _ h]
    exact circuitSmall_default

private theorem circuit_quotientDegree_le {c : Circuit Goldilocks} (hc : c.maxConstraintDegree < 2 ^ 16) :
    c.quotientDegree ≤ 2 ^ 16 := by
  unfold Circuit.quotientDegree
  exact Nat.nextPowerOfTwo_le (by omega) ⟨16, rfl⟩

private theorem array_map_getD_ofCircuit (cs : Array (Circuit Goldilocks)) (ci : Nat) :
    (cs.map ofCircuit).getD ci default = ofCircuit (cs.getD ci default) := by
  by_cases h : ci < cs.size
  · have hM : ci < (cs.map ofCircuit).size := by simpa using h
    rw [array_getD_lt _ _ hM, array_getD_lt _ _ h, Array.getElem_map]
  · have hM : ¬ (ci < (cs.map ofCircuit).size) := by simpa using h
    rw [array_getD_ge _ _ hM, array_getD_ge _ _ h]
    show Circuit.mk ⟨#[], #[], #[]⟩ 0 0 0 0 0 0 0 =
      ofCircuit (Circuit.mk ⟨#[], #[], #[]⟩ 0 0 0 0 0 0 0)
    simp [ofCircuit, ofGraph]

private theorem array_map_getD_matE32 (xs : Array (Array (Array GoldilocksExt3))) (i : Nat) :
    ((xs.map ofMatE).getD i MatE32.empty).rows = (xs.getD i #[]).map (Array.map ofE) := by
  by_cases h : i < xs.size
  · have hM : i < (xs.map ofMatE).size := by simpa using h
    rw [array_getD_lt _ _ hM, array_getD_lt _ _ h, Array.getElem_map]; rfl
  · have hM : ¬ (i < (xs.map ofMatE).size) := by simpa using h
    rw [array_getD_ge _ _ hM, array_getD_ge _ _ h, Array.map_empty]; rfl

private theorem array_map_getD_rowE32 (xs : Array (Array GoldilocksExt3)) (i : Nat) :
    (xs.map (Array.map ofE)).getD i #[] = (xs.getD i #[]).map ofE := by
  by_cases h : i < xs.size
  · have hM : i < (xs.map (Array.map ofE)).size := by simpa using h
    rw [array_getD_lt _ _ hM, array_getD_lt _ _ h, Array.getElem_map]
  · have hM : ¬ (i < (xs.map (Array.map ofE)).size) := by simpa using h
    rw [array_getD_ge _ _ hM, array_getD_ge _ _ h, Array.map_empty]

theorem v6SingleInit32_eq (k : Key) :
    v6SingleInit32 (ofKey k) = v6SingleInit k := by
  unfold v6SingleInit32 v6SingleInit
  dsimp only [ofKey, Challenger.observeAll, List.foldl_cons, List.foldl_nil, ChallengerState.new]
  rw [v6Seed32_eq, chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega), chalObserveDigest_eq]

private theorem rowsOk32_eq (rows : Array (Array GoldilocksExt3)) (count width : Nat) :
    rowsOk32 (rows.map (Array.map ofE)) count width = rowsOk rows count width := by
  unfold rowsOk32 rowsOk
  rw [Array.size_map]
  congr 1
  exact allArrayLoop_eq rows (fun r => r.size == width) (rowsOk32Loop (rows.map (Array.map ofE)) width)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold rowsOk32Loop
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map])

private theorem preprocessedRows32_eq (sys : System Goldilocks Digest) (p : ShardProof) (ci : Nat) :
    preprocessedRows32 (ofSystem sys) (ofProof p) ci = (preprocessedRows sys p ci).map (Array.map ofE) := by
  unfold preprocessedRows32 preprocessedRows
  dsimp only [ofSystem, ofProof]
  cases sys.preprocessedIndices.getD ci none with
  | none => simp
  | some slot => exact array_map_getD_matE32 p.preprocessedOpened slot

private theorem countSomePrepLoop_eq (ps : Array (Option Nat)) :
    ∀ (rem i acc : Nat), i + rem = ps.size →
      countSomePrepLoop ps i rem acc = acc + ((ps.toList.drop i).filter Option.isSome).length
  | 0, i, acc, h => by
    have hge : ps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [countSomePrepLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold countSomePrepLoop
    have hi : i < ps.size := by omega
    have hiL : i < ps.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [countSomePrepLoop_eq ps rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      List.filter_cons, Array.getElem_toList]
    cases ps[i].isSome <;> simp <;> omega

private theorem inactivePrepShapeLoop_eq (sys : System Goldilocks Digest) (p : ShardProof) :
    inactivePrepShapeLoop (ofSystem sys) (ofProof p) 0 sys.circuits.size =
      (List.range sys.circuits.size).all (fun ci =>
        p.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
          || rowsOk (preprocessedRows sys p ci) 1 (sys.circuits.getD ci default).preprocessedWidth) :=
  allRangeLoop_eq _ (inactivePrepShapeLoop (ofSystem sys) (ofProof p))
    (fun _ => rfl) (fun ci rem _ => by
      conv => lhs; unfold inactivePrepShapeLoop
      rw [preprocessedRows32_eq]
      have h1 : (ofProof p).active = p.active := rfl
      have h2 : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
      have h3 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
      rw [h1, h2, h3, array_map_getD_ofCircuit, rowsOk32_eq]
      rfl)

private theorem activeShapeLoop_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (hsys : SystemSmall sys) :
    ∀ (act : List Nat) (pos : Nat),
      activeShapeLoop (ofSystem sys) (ofProof p) act pos =
        (act.zipIdx pos).all (fun pr =>
          let c := sys.circuits.getD pr.1 default
          let k := p.logDegrees.getD pr.2 0
          decide (k ≤ sys.maxLogDegree)
            && decide (k + Nat.log2 c.quotientDegree ≤ sys.maxLogDegree)
            && (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)
            && rowsOk (p.stage1Opened.getD pr.2 #[]) 2 c.mainWidth
            && rowsOk (p.stage2Opened.getD pr.2 #[]) 2 c.stage2Width
            && ((sys.preprocessedIndices.getD pr.1 none).isNone
              || rowsOk (preprocessedRows sys p pr.1) 2 c.preprocessedWidth)
            && rowsOk (p.quotientOpened.getD pr.2 #[]) 1 (c.quotientDegree * 3))
  | [], _ => rfl
  | ci :: rest, pos => by
    unfold activeShapeLoop
    rw [List.zipIdx_cons, List.all_cons, activeShapeLoop_eq sys p hsys rest (pos + 1)]
    have ⟨_, _, _, hdeg, _, _, _⟩ := systemSmall_getD hsys ci
    have hqd_le : (sys.circuits.getD ci default).quotientDegree ≤ 2 ^ 16 :=
      circuit_quotientDegree_le hdeg
    have hqd_eq : nextPow2 (max (sys.circuits.getD ci default).maxConstraintDegree 2 - 1) =
        (sys.circuits.getD ci default).quotientDegree := by
      unfold Circuit.quotientDegree
      exact nextPow2_eq (by omega)
    have hlog_eq : natLog2 (sys.circuits.getD ci default).quotientDegree =
        Nat.log2 (sys.circuits.getD ci default).quotientDegree :=
      natLog2_eq (by omega)
    rw [preprocessedRows32_eq]
    have h1 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
    have h2 : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
    have h3 : (ofSystem sys).maxLogDegree = sys.maxLogDegree := rfl
    have h4 : (ofProof p).logDegrees = p.logDegrees := rfl
    have h5 : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
    have h6 : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
    have h7 : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
    simp only [h1, h2, h3, h4, h5, h6, h7, array_map_getD_ofCircuit, array_map_getD_matE32,
      ofCircuit, hqd_eq, hlog_eq, rowsOk32_eq]
    cases (decide (p.logDegrees.getD pos 0 ≤ sys.maxLogDegree) &&
        decide (p.logDegrees.getD pos 0 + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤ sys.maxLogDegree) &&
        ((sys.circuits.getD ci default).preprocessedHeight == 0 ||
          2 ^ p.logDegrees.getD pos 0 == (sys.circuits.getD ci default).preprocessedHeight) &&
        rowsOk (p.stage1Opened.getD pos #[]) 2 (sys.circuits.getD ci default).mainWidth &&
        rowsOk (p.stage2Opened.getD pos #[]) 2 (sys.circuits.getD ci default).stage2Width &&
        ((sys.preprocessedIndices.getD ci none).isNone ||
          rowsOk (preprocessedRows sys p ci) 2 (sys.circuits.getD ci default).preprocessedWidth) &&
        rowsOk (p.quotientOpened.getD pos #[]) 1 ((sys.circuits.getD ci default).quotientDegree * 3)) <;> rfl

private theorem shapeOkStark32_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (hsys : SystemSmall sys) :
    shapeOkStark32 (ofSystem sys) (ofProof p) = Stark.shapeOk sys p := by
  unfold shapeOkStark32 Stark.shapeOk
  have h1 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
  have h2 : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
  have h3 : (ofSystem sys).preprocessedCommit = sys.preprocessedCommit := rfl
  have h4 : (ofProof p).active = p.active := rfl
  have h5 : (ofProof p).logDegrees = p.logDegrees := rfl
  have h6 : (ofProof p).preprocessedOpened = p.preprocessedOpened.map ofMatE := rfl
  have h7 : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
  have h8 : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
  have h9 : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
  have h10 : (ofProof p).intermediateAccumulators = p.intermediateAccumulators.map ofE := rfl
  have hd : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  simp only [hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Array.size_map, activeIndices32_eq,
    countSomePrepLoop_eq _ _ 0 0 (Nat.zero_add _), List.drop_zero, Nat.zero_add]
  rw [inactivePrepShapeLoop_eq, activeShapeLoop_eq sys p hsys]

private theorem residual32_eq (p : ShardProof) :
    residual32 (ofProof p) = ofE (residual p) := by
  unfold residual32 residual
  dsimp only [ofProof]
  simp only [Array.size_map]
  by_cases h : 0 < p.intermediateAccumulators.size
  · have hlt : p.intermediateAccumulators.size - 1 < p.intermediateAccumulators.size := by omega
    simp only [h, ↓reduceDIte, Array.getElem_map, Array.back?, Array.getElem?_eq_getElem hlt,
      Option.getD_some]
  · have h0 : p.intermediateAccumulators.size = 0 := by omega
    have hnone : p.intermediateAccumulators[0]? = none := Array.getElem?_eq_none (by omega)
    simp only [h, ↓reduceDIte]
    rw [Array.back?, h0, Nat.zero_sub, hnone, Option.getD_none]
    exact ofE_zero.symm

/-! #### First Message, Challenges & Public Claims Accumulator -/

private theorem observeCircuitsShape_eq (cs : Array (Circuit Goldilocks))
    (hcs : ∀ c ∈ cs.toList, CircuitSmall c) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = cs.size →
      observeCircuitsShape (cs.map ofCircuit) i rem s =
        challenger3V6Single.observeAll s ((cs.toList.drop i).flatMap fun c =>
          [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
            observeNat c.preprocessedHeight, observeNat c.preprocessedWidth, observeNat c.mainWidth,
            observeNat c.stage2Width, observeNat c.lookupGroupSize])
  | 0, i, s, h => by
    have hge : cs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeCircuitsShape, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeCircuitsShape
    have hi : i < cs.size := by omega
    have hiM : i < (cs.map ofCircuit).size := by simpa using hi
    have hiL : i < cs.toList.length := by simpa using hi
    have ⟨hmw, hpw, hph, hmd, hlgs, hs2, hcc⟩ := hcs cs[i] (Array.getElem_mem_toList hi)
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofCircuit]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons, observeAll_append]
    simp only [Array.getElem_toList]
    have hstep :
        chalObserveNat (chalObserveNat (chalObserveNat (chalObserveNat (chalObserveNat
          (chalObserveNat (chalObserveNat s cs[i].constraintCount) cs[i].maxConstraintDegree)
          cs[i].preprocessedHeight) cs[i].preprocessedWidth) cs[i].mainWidth) cs[i].stage2Width)
          cs[i].lookupGroupSize =
        challenger3V6Single.observeAll s
          [observeNat cs[i].constraintCount, observeNat cs[i].maxConstraintDegree,
            observeNat cs[i].preprocessedHeight, observeNat cs[i].preprocessedWidth,
            observeNat cs[i].mainWidth, observeNat cs[i].stage2Width, observeNat cs[i].lookupGroupSize] := by
      dsimp only [Challenger.observeAll, List.foldl_cons, List.foldl_nil]
      rw [chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega),
        chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega),
        chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega),
        chalObserveNat_eq _ (by omega)]
    rw [hstep]
    exact observeCircuitsShape_eq cs hcs rem (i + 1) _ (by omega)

private theorem observeActive32_eq (active : Array Bool) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = active.size →
      observeActive32 active i rem s =
        challenger3V6Single.observeAll s ((active.toList.drop i).map fun a => .base (if a then 1 else 0))
  | 0, i, s, h => by
    have hge : active.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeActive32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeActive32
    have hi : i < active.size := by omega
    have hiL : i < active.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    have h1 : (if active[i] = true then F32.one else F32.zero) =
        ofG (if active[i] = true then (1 : Goldilocks) else 0) := by
      cases active[i]
      · exact ofG_zero.symm
      · exact ofG_one.symm
    rw [h1, chalObserveBase_eq]
    exact observeActive32_eq active rem (i + 1) _ (by omega)

private theorem observeNatArr32_eq (xs : Array Nat) (hxs : ∀ x ∈ xs.toList, x < 2 ^ 64) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = xs.size →
      observeNatArr32 xs i rem s =
        challenger3V6Single.observeAll s ((xs.toList.drop i).map observeNat)
  | 0, i, s, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeNatArr32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeNatArr32
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    have hx := hxs xs[i] (Array.getElem_mem_toList hi)
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    rw [chalObserveNat_eq _ hx]
    exact observeNatArr32_eq xs hxs rem (i + 1) _ (by omega)

private theorem observeF32Arr32_eq (xs : Array Goldilocks) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = xs.size →
      observeF32Arr32 (xs.map ofG) i rem s =
        challenger3V6Single.observeAll s ((xs.toList.drop i).map .base)
  | 0, i, s, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeF32Arr32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeF32Arr32
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofG).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    rw [chalObserveBase_eq]
    exact observeF32Arr32_eq xs rem (i + 1) _ (by omega)

private theorem observeClaims32_eq (claims : Array (Array Goldilocks))
    (hcl : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = claims.size →
      observeClaims32 (claims.map (Array.map ofG)) i rem s =
        challenger3V6Single.observeAll s ((claims.toList.drop i).flatMap fun cl =>
          observeNat cl.size :: cl.toList.map .base)
  | 0, i, s, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeClaims32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeClaims32
    have hi : i < claims.size := by omega
    have hiL : i < claims.toList.length := by simpa using hi
    have hci := hcl claims[i] (Array.getElem_mem_toList hi)
    simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons, observeAll_append]
    simp only [Array.getElem_toList]
    rw [chalObserveNat_eq _ hci, observeF32Arr32_eq _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    have hcons :
        challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat claims[i].size))
          (claims[i].toList.map .base) =
        challenger3V6Single.observeAll s (observeNat claims[i].size :: claims[i].toList.map .base) := rfl
    rw [hcons]
    exact observeClaims32_eq claims hcl rem (i + 1) _ (by omega)

private theorem observeFirstMessage32_eq (s : ChallengerState) (sys : System Goldilocks Digest)
    (p : ShardProof) (claims : Array (Array Goldilocks))
    (hsys : SystemSmall sys)
    (hld : ∀ k ∈ p.logDegrees.toList, k < 2 ^ 64)
    (hcs : claims.size < 2 ^ 64)
    (hcl : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64) :
    observeFirstMessage32 s (ofSystem sys) (ofProof p) (claims.map (Array.map ofG)) =
      challenger3V6Single.observeAll s (Stark.firstMessage sys p claims) := by
  unfold observeFirstMessage32 Stark.firstMessage shapeMessage claimsMessage
  dsimp only [ofSystem, ofProof]
  simp only [Array.size_map]
  have hactMsg : (p.active.toList.map fun a => Observation.base (F := Goldilocks)
      (EF := GoldilocksExt3) (D := Digest) (if a then 1 else 0)) = activeMessage p.active := by
    unfold activeMessage
    congr 1
  rw [chalObserveNat_eq s (by have := hsys.1; omega),
    observeCircuitsShape_eq sys.circuits hsys.2.2.2 _ 0 _ (Nat.zero_add _), List.drop_zero,
    observeActive32_eq p.active _ 0 _ (Nat.zero_add _), List.drop_zero, hactMsg]
  have hfix :
      (match sys.preprocessedCommit with
        | some c => chalObserveDigest
            (challenger3V6Single.observeAll
              (challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat sys.circuits.size))
                (sys.circuits.toList.flatMap fun c =>
                  [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
                    observeNat c.preprocessedHeight, observeNat c.preprocessedWidth,
                    observeNat c.mainWidth, observeNat c.stage2Width, observeNat c.lookupGroupSize]))
              (activeMessage p.active)) c
        | none =>
          challenger3V6Single.observeAll
            (challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat sys.circuits.size))
              (sys.circuits.toList.flatMap fun c =>
                [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
                  observeNat c.preprocessedHeight, observeNat c.preprocessedWidth,
                  observeNat c.mainWidth, observeNat c.stage2Width, observeNat c.lookupGroupSize]))
            (activeMessage p.active)) =
      challenger3V6Single.observeAll
        (challenger3V6Single.observeAll
          (challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat sys.circuits.size))
            (sys.circuits.toList.flatMap fun c =>
              [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
                observeNat c.preprocessedHeight, observeNat c.preprocessedWidth,
                observeNat c.mainWidth, observeNat c.stage2Width, observeNat c.lookupGroupSize]))
          (activeMessage p.active))
        (fixedMessage sys) := by
    unfold fixedMessage
    cases sys.preprocessedCommit with
    | none => rfl
    | some c => simp [Challenger.observeAll, chalObserveDigest_eq]
  refine (congrArg (fun x => observeClaims32 (claims.map (Array.map ofG)) 0 claims.size
    (chalObserveNat (observeNatArr32 p.logDegrees 0 p.logDegrees.size
      (chalObserveDigest x p.stage1Commit)) claims.size)) hfix).trans ?_
  rw [chalObserveDigest_eq, observeNatArr32_eq p.logDegrees hld _ 0 _ (Nat.zero_add _),
    List.drop_zero, chalObserveNat_eq _ hcs,
    observeClaims32_eq claims hcl _ 0 _ (Nat.zero_add _), List.drop_zero]
  simp only [Challenger.observeAll, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem lookupChallenges32_eq (s : ChallengerState) :
    let lc := lookupChallenges challenger3V6Single s
    lookupChallenges32 s = (ofE lc.1, ofE lc.2.1, lc.2.2) := by
  unfold lookupChallenges32 lookupChallenges
  have h1 := chalSampleExt3_eq s
  cases hr1 : chalSampleExt3 s with
  | mk b1 s1 =>
    rw [hr1] at h1
    cases hs1 : challenger3V6Single.sampleExt s with
    | mk b1S s1S =>
      rw [hs1] at h1; rcases h1 with ⟨rfl, rfl⟩
      dsimp only
      rw [chalObserveExt_eq]
      have h2 := chalSampleExt3_eq (challenger3V6Single.observe s1 (.ext b1S))
      cases hr2 : chalSampleExt3 (challenger3V6Single.observe s1 (.ext b1S)) with
      | mk g1 s3 =>
        rw [hr2] at h2
        cases hs2 : challenger3V6Single.sampleExt (challenger3V6Single.observe s1 (.ext b1S)) with
        | mk g1S s3S =>
          rw [hs2] at h2; rcases h2 with ⟨rfl, rfl⟩
          rw [chalObserveExt_eq]

private theorem fingerprintLoop32_eq (gamma : GoldilocksExt3) (args : Array Goldilocks) :
    ∀ (n : Nat) (acc : GoldilocksExt3), n ≤ args.size →
      fingerprintLoop32 (ofE gamma) (args.map ofG) n (ofE acc) =
        ofE ((args.toList.take n).foldr (fun a r => r * gamma + ExtensionOps.embed a) acc)
  | 0, _, _ => rfl
  | n + 1, acc, hle => by
    unfold fingerprintLoop32
    dsimp only
    have hn : n < args.size := by omega
    have hnL : n < args.toList.length := by simpa using hn
    rw [array_map_getD_ofG, array_getD_lt _ _ hn, E32.mul_ofE, E32.embed_ofG, E32.add_ofE]
    have hstep : ofE ((acc.mul gamma).add (GoldilocksExt3.embed args[n])) =
        ofE (acc * gamma + ExtensionOps.embed args[n]) := rfl
    rw [hstep, fingerprintLoop32_eq gamma args n _ (by omega),
      List.take_succ_eq_append_getElem hnL, List.foldr_append]
    rfl

private theorem claimsAccumulatorLoop32_eq (beta gamma : GoldilocksExt3)
    (claims : Array (Array Goldilocks)) :
    ∀ (rem i : Nat) (ok : Bool) (total : GoldilocksExt3), i + rem = claims.size →
      claimsAccumulatorLoop32 (ofE beta) (ofE gamma) (claims.map (Array.map ofG)) i rem ok (ofE total) =
        let r := ((claims.toList.drop i).map fun cl => (cl, (1 : Goldilocks))).foldl
          (fun (acc : Bool × GoldilocksExt3) (m : Array Goldilocks × Goldilocks) =>
            let denominator := beta + fingerprint gamma m.1
            (acc.1 && !(denominator == 0), acc.2 + denominator⁻¹ * ExtensionOps.embed m.2))
          (ok, total)
        (r.1, ofE r.2)
  | 0, i, ok, total, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [claimsAccumulatorLoop32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, ok, total, h => by
    unfold claimsAccumulatorLoop32
    have hi : i < claims.size := by omega
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
    have h0E : E32.zero = ofE (0 : GoldilocksExt3) := ofE_zero.symm
    rw [h0E, fingerprintLoop32_eq gamma claims[i] claims[i].size 0 (Nat.le_refl _)]
    have hfp : (claims[i].toList.take claims[i].size).foldr
        (fun a r => r * gamma + ExtensionOps.embed a) 0 = fingerprint gamma claims[i] := by
      unfold fingerprint
      rw [← Array.length_toList, List.take_length, Array.foldr_toList, Array.length_toList]
    rw [hfp, E32.add_ofE, E32.beq_ofE, E32.inv_ofE, ← ofG_one, E32.embed_ofG,
      E32.mul_ofE, E32.add_ofE]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact claimsAccumulatorLoop32_eq beta gamma claims rem (i + 1) _ _ (by omega)

private theorem mainChallenges32_eq (s : ChallengerState) (p : ShardProof) :
    let ch := mainChallenges challenger3V6Single s p
    mainChallenges32 s (ofProof p) = { alpha := ofE ch.alpha, zeta := ofE ch.zeta, state := ch.state } := by
  unfold mainChallenges32 mainChallenges secondMessage
  dsimp only [ofProof]
  simp only [Array.size_map]
  rw [chalObserveDigest_eq, observeE32Array_eq p.intermediateAccumulators _ 0 _ (Nat.zero_add _),
    List.drop_zero]
  have hobs :
      challenger3V6Single.observeAll (challenger3V6Single.observe s (.digest p.stage2Commit))
        (p.intermediateAccumulators.toList.map .ext) =
      challenger3V6Single.observeAll s (.digest p.stage2Commit :: p.intermediateAccumulators.toList.map .ext) := rfl
  rw [hobs]
  let s2 := challenger3V6Single.observeAll s (.digest p.stage2Commit :: p.intermediateAccumulators.toList.map .ext)
  have h1 := chalSampleExt3_eq s2
  cases hr1 : chalSampleExt3 s2 with
  | mk a1 s3 =>
    rw [hr1] at h1
    cases hs1 : challenger3V6Single.sampleExt s2 with
    | mk a1S s3S =>
      rw [hs1] at h1; rcases h1 with ⟨rfl, rfl⟩
      dsimp only
      rw [chalObserveDigest_eq]
      have h2 := chalSampleExt3_eq (challenger3V6Single.observe s3 (.digest p.quotientCommit))
      cases hr2 : chalSampleExt3 (challenger3V6Single.observe s3 (.digest p.quotientCommit)) with
      | mk z1 s5 =>
        rw [hr2] at h2
        cases hs2 : challenger3V6Single.sampleExt (challenger3V6Single.observe s3 (.digest p.quotientCommit)) with
        | mk z1S s5S =>
          rw [hs2] at h2; rcases h2 with ⟨rfl, rfl⟩
          rfl

/-! #### Opening Claims, `zetaOk`, `tensorCapOk`, and Tensor Shape Bounds -/

private theorem nextPoint32_eq (k : Nat) (zeta : GoldilocksExt3) :
    nextPoint32 k (ofE zeta) = ofE (nextPoint (F := Goldilocks) k zeta) := by
  unfold nextPoint32 nextPoint
  rw [F32.twoAdicGenerator_eq, E32.embed_ofG, E32.mul_ofE]
  rfl

private theorem matrixOpening1_eq (k : Nat) (p0 : GoldilocksExt3) (rows : Array (Array GoldilocksExt3)) :
    matrixOpening1 k (ofE p0) (rows.map (Array.map ofE)) =
      ofMatrixOpening (matrixOpening k [p0] rows) := by
  unfold matrixOpening1 matrixOpening ofMatrixOpening
  dsimp only
  congr 1
  apply Array.toList_inj.mp
  cases h : rows.toList with
  | nil =>
    have hsz : rows.size = 0 := by have := congrArg List.length h; simpa using this
    simp [hsz]
  | cons r0 rs =>
    have hsz : 0 < rows.size := by have := congrArg List.length h; simp at this; omega
    have hr0 : rows[0] = r0 := by
      have := congrArg (fun l => l[0]?) h
      simpa [Array.getElem?_toList, Array.getElem?_eq_getElem hsz] using this
    have hszM : 0 < (rows.map (Array.map ofE)).size := by simpa using hsz
    simp only [hszM, ↓reduceDIte, Array.getElem_map, hr0]
    simp [ofPointOpening]

private theorem matrixOpening2_eq (k : Nat) (p0 p1 : GoldilocksExt3) (rows : Array (Array GoldilocksExt3)) :
    matrixOpening2 k (ofE p0) (ofE p1) (rows.map (Array.map ofE)) =
      ofMatrixOpening (matrixOpening k [p0, p1] rows) := by
  unfold matrixOpening2 matrixOpening ofMatrixOpening
  dsimp only
  congr 1
  apply Array.toList_inj.mp
  cases h : rows.toList with
  | nil =>
    have hsz : rows.size = 0 := by have := congrArg List.length h; simpa using this
    simp [hsz]
  | cons r0 rs =>
    cases rs with
    | nil =>
      have hsz : rows.size = 1 := by have := congrArg List.length h; simpa using this
      have h0 : 0 < rows.size := by omega
      have h1 : ¬ (1 < rows.size) := by omega
      have hr0 : rows[0] = r0 := by
        have := congrArg (fun l => l[0]?) h
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h0] using this
      have h0M : 0 < (rows.map (Array.map ofE)).size := by simpa using h0
      have h1M : ¬ (1 < (rows.map (Array.map ofE)).size) := by simpa using h1
      simp only [h1M, h0M, ↓reduceDIte, Array.getElem_map, hr0]
      simp [ofPointOpening]
    | cons r1 rs' =>
      have h1 : 1 < rows.size := by have := congrArg List.length h; simp at this; omega
      have h0 : 0 < rows.size := by omega
      have hr0 : rows[0] = r0 := by
        have := congrArg (fun l => l[0]?) h
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h0] using this
      have hr1 : rows[1] = r1 := by
        have := congrArg (fun l => l[1]?) h
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h1] using this
      have h1M : 1 < (rows.map (Array.map ofE)).size := by simpa using h1
      simp only [h1M, ↓reduceDIte, Array.getElem_map, hr0, hr1]
      simp [ofPointOpening]

private theorem zipIdx_snd_map {α β : Type} (f : Nat → β) :
    ∀ (xs : List α) (k : Nat),
      (xs.zipIdx k).map (fun pr => f pr.2) = (List.range' k xs.length 1).map f
  | [], _ => rfl
  | _ :: xs, k => by
    rw [List.zipIdx_cons, List.map_cons, List.length_cons, List.range'_succ, List.map_cons,
      zipIdx_snd_map f xs (k + 1)]

private theorem traceOpeningsTwo_eq (logDegrees : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (zeta : GoldilocksExt3) (m : Nat) :
    traceOpeningsTwo logDegrees (opened.map ofMatE) (ofE zeta) 0 m
        (Array.emptyWithCapacity m) =
      ((List.range m).map fun pos =>
        ofMatrixOpening (matrixOpening (logDegrees.getD pos 0)
          [zeta, nextPoint (F := Goldilocks) (logDegrees.getD pos 0) zeta]
          (opened.getD pos #[]))).toArray := by
  have haux : ∀ (rem pos : Nat) (acc : Array (MatrixOpening E32)), pos + rem = m →
      (traceOpeningsTwo logDegrees (opened.map ofMatE) (ofE zeta) pos rem acc).toList =
        acc.toList ++ (List.range' pos rem 1).map fun i =>
          ofMatrixOpening (matrixOpening (logDegrees.getD i 0)
            [zeta, nextPoint (F := Goldilocks) (logDegrees.getD i 0) zeta]
            (opened.getD i #[])) := by
    intro rem
    induction rem with
    | zero => intro pos acc _; simp [traceOpeningsTwo]
    | succ rem ih =>
      intro pos acc h
      unfold traceOpeningsTwo
      rw [ih (pos + 1) _ (by omega), List.range'_succ, List.map_cons, Array.toList_push,
        array_map_getD_matE32, nextPoint32_eq, matrixOpening2_eq, List.append_assoc,
        List.singleton_append]
  apply Array.toList_inj.mp
  rw [haux m 0 _ (Nat.zero_add m), List.range_eq_range']
  simp [Array.emptyWithCapacity]

private theorem traceOpeningsOne_eq (logDegrees : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (zeta : GoldilocksExt3) (m : Nat) :
    traceOpeningsOne logDegrees (opened.map ofMatE) (ofE zeta) 0 m
        (Array.emptyWithCapacity m) =
      ((List.range m).map fun pos =>
        ofMatrixOpening (matrixOpening (logDegrees.getD pos 0) [zeta] (opened.getD pos #[]))).toArray := by
  have haux : ∀ (rem pos : Nat) (acc : Array (MatrixOpening E32)), pos + rem = m →
      (traceOpeningsOne logDegrees (opened.map ofMatE) (ofE zeta) pos rem acc).toList =
        acc.toList ++ (List.range' pos rem 1).map fun i =>
          ofMatrixOpening (matrixOpening (logDegrees.getD i 0) [zeta] (opened.getD i #[])) := by
    intro rem
    induction rem with
    | zero => intro pos acc _; simp [traceOpeningsOne]
    | succ rem ih =>
      intro pos acc h
      unfold traceOpeningsOne
      rw [ih (pos + 1) _ (by omega), List.range'_succ, List.map_cons, Array.toList_push,
        array_map_getD_matE32, matrixOpening1_eq, List.append_assoc, List.singleton_append]
  apply Array.toList_inj.mp
  rw [haux m 0 _ (Nat.zero_add m), List.range_eq_range']
  simp [Array.emptyWithCapacity]

private theorem idxOfNat_eq (target : Nat) :
    ∀ (xs : List Nat) (pos : Nat),
      idxOfNat target xs pos = (xs.idxOf? target).map (· + pos)
  | [], pos => by simp [idxOfNat, List.idxOf?]
  | x :: xs, pos => by
    unfold idxOfNat
    rw [List.idxOf?_cons]
    by_cases h : x = target
    · subst h; simp
    · have hb : (x == target) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, idxOfNat_eq target xs (pos + 1),
        Option.map_map]
      cases xs.idxOf? target with
      | none => rfl
      | some k => simp only [Option.map_some, Function.comp]; congr 1; omega

private theorem fixedOpeningsLoop_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (act : List Nat) (zeta : GoldilocksExt3) (hsys : SystemSmall sys) :
    ∀ (rem ci : Nat) (acc : Array (MatrixOpening E32)), ci + rem = sys.circuits.size →
      (fixedOpeningsLoop (ofSystem sys) (ofProof p) act (ofE zeta) ci rem acc).toList =
        acc.toList ++ ((List.range' ci rem 1).filterMap fun i =>
          if (sys.preprocessedIndices.getD i none).isNone then none
          else
            let rows := preprocessedRows sys p i
            match act.idxOf? i with
            | some pos =>
              let k := p.logDegrees.getD pos 0
              some (matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] rows)
            | none =>
              some (matrixOpening (Nat.log2 (sys.circuits.getD i default).preprocessedHeight)
                [zeta] rows)).map ofMatrixOpening
  | 0, _, acc, _ => by simp [fixedOpeningsLoop]
  | rem + 1, ci, acc, h => by
    unfold fixedOpeningsLoop
    rw [List.range'_succ, List.filterMap_cons]
    have hpi : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
    rw [hpi]
    by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
    · simp only [hnone, ↓reduceIte]
      exact fixedOpeningsLoop_eq sys p act zeta hsys rem (ci + 1) acc (by omega)
    · have hnoneF : (sys.preprocessedIndices.getD ci none).isNone = false :=
        Bool.eq_false_iff.mpr hnone
      simp only [hnoneF, Bool.false_eq_true, ↓reduceIte]
      rw [fixedOpeningsLoop_eq sys p act zeta hsys rem (ci + 1) _ (by omega)]
      rw [preprocessedRows32_eq, idxOfNat_eq]
      have hld : (ofProof p).logDegrees = p.logDegrees := rfl
      have hcs : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
      rw [hld, hcs]
      cases act.idxOf? ci with
      | some pos =>
        simp only [Option.map_some, Nat.add_zero, List.map_cons, Array.toList_push,
          nextPoint32_eq, matrixOpening2_eq, List.append_assoc, List.singleton_append]
      | none =>
        have ⟨_, _, hphLt, _, _, _, _⟩ := systemSmall_getD hsys ci
        have hph : natLog2 (sys.circuits.getD ci default).preprocessedHeight =
            Nat.log2 (sys.circuits.getD ci default).preprocessedHeight :=
          natLog2_eq (by omega)
        simp only [Option.map_none, List.map_cons, Array.toList_push, array_map_getD_ofCircuit,
          ofCircuit, hph, matrixOpening1_eq, List.append_assoc, List.singleton_append]

private theorem openingClaims32_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (zeta : GoldilocksExt3) (hsys : SystemSmall sys) :
    openingClaims32 (ofSystem sys) (ofProof p) (ofE zeta) =
      (openingClaims sys p zeta).map ofCommitmentOpening := by
  unfold openingClaims32 openingClaims
  have hactE : (ofProof p).active = p.active := rfl
  have hcsE : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
  have hpcE : (ofSystem sys).preprocessedCommit = sys.preprocessedCommit := rfl
  have hs1c : (ofProof p).stage1Commit = p.stage1Commit := rfl
  have hs2c : (ofProof p).stage2Commit = p.stage2Commit := rfl
  have hqc : (ofProof p).quotientCommit = p.quotientCommit := rfl
  have hldE : (ofProof p).logDegrees = p.logDegrees := rfl
  have hs1o : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
  have hs2o : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
  have hqo : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
  have ht1 : traceOpeningsTwo p.logDegrees (p.stage1Opened.map ofMatE)
      (ofE zeta) 0 (activeIndices p.active).length (Array.emptyWithCapacity (activeIndices p.active).length) =
      (((activeIndices p.active).zipIdx.map fun (_, pos) =>
        let k := p.logDegrees.getD pos 0
        matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage1Opened.getD pos #[])).toArray).map
        ofMatrixOpening := by
    rw [traceOpeningsTwo_eq]
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_map]
    have hfn : (ofMatrixOpening ∘ fun (pr : Nat × Nat) =>
        match pr with
        | (_, pos) =>
          let k := p.logDegrees.getD pos 0
          matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage1Opened.getD pos #[])) =
        fun pr => ofMatrixOpening (matrixOpening (p.logDegrees.getD pr.2 0)
          [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pr.2 0) zeta] (p.stage1Opened.getD pr.2 #[])) := by
      funext ⟨_, pos⟩; rfl
    rw [hfn, zipIdx_snd_map (f := fun pos => ofMatrixOpening (matrixOpening (p.logDegrees.getD pos 0)
      [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pos 0) zeta] (p.stage1Opened.getD pos #[]))),
      List.range_eq_range']
  have ht2 : traceOpeningsTwo p.logDegrees (p.stage2Opened.map ofMatE)
      (ofE zeta) 0 (activeIndices p.active).length (Array.emptyWithCapacity (activeIndices p.active).length) =
      (((activeIndices p.active).zipIdx.map fun (_, pos) =>
        let k := p.logDegrees.getD pos 0
        matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage2Opened.getD pos #[])).toArray).map
        ofMatrixOpening := by
    rw [traceOpeningsTwo_eq]
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_map]
    have hfn : (ofMatrixOpening ∘ fun (pr : Nat × Nat) =>
        match pr with
        | (_, pos) =>
          let k := p.logDegrees.getD pos 0
          matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage2Opened.getD pos #[])) =
        fun pr => ofMatrixOpening (matrixOpening (p.logDegrees.getD pr.2 0)
          [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pr.2 0) zeta] (p.stage2Opened.getD pr.2 #[])) := by
      funext ⟨_, pos⟩; rfl
    rw [hfn, zipIdx_snd_map (f := fun pos => ofMatrixOpening (matrixOpening (p.logDegrees.getD pos 0)
      [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pos 0) zeta] (p.stage2Opened.getD pos #[]))),
      List.range_eq_range']
  have ht3 : traceOpeningsOne p.logDegrees (p.quotientOpened.map ofMatE)
      (ofE zeta) 0 (activeIndices p.active).length (Array.emptyWithCapacity (activeIndices p.active).length) =
      (((activeIndices p.active).zipIdx.map fun (_, pos) =>
        let k := p.logDegrees.getD pos 0
        matrixOpening k [zeta] (p.quotientOpened.getD pos #[])).toArray).map
        ofMatrixOpening := by
    rw [traceOpeningsOne_eq]
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_map]
    have hfn : (ofMatrixOpening ∘ fun (pr : Nat × Nat) =>
        match pr with
        | (_, pos) =>
          let k := p.logDegrees.getD pos 0
          matrixOpening k [zeta] (p.quotientOpened.getD pos #[])) =
        fun pr => ofMatrixOpening (matrixOpening (p.logDegrees.getD pr.2 0)
          [zeta] (p.quotientOpened.getD pr.2 #[])) := by
      funext ⟨_, pos⟩; rfl
    rw [hfn, zipIdx_snd_map (f := fun pos => ofMatrixOpening (matrixOpening (p.logDegrees.getD pos 0)
      [zeta] (p.quotientOpened.getD pos #[]))), List.range_eq_range']
  have hfix : fixedOpeningsLoop (ofSystem sys) (ofProof p) (activeIndices p.active) (ofE zeta)
      0 sys.circuits.size #[] =
      (((List.range sys.circuits.size).filterMap fun ci =>
        if (sys.preprocessedIndices.getD ci none).isNone then none
        else
          let rows := preprocessedRows sys p ci
          match (activeIndices p.active).idxOf? ci with
          | some pos =>
            let k := p.logDegrees.getD pos 0
            some (matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] rows)
          | none =>
            some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
              [zeta] rows)).toArray).map ofMatrixOpening := by
    apply Array.toList_inj.mp
    rw [fixedOpeningsLoop_eq sys p (activeIndices p.active) zeta hsys sys.circuits.size 0 #[] (Nat.zero_add _),
      Array.toList_map, List.toList_toArray, List.range_eq_range']
    simp
  dsimp only
  simp only [hactE, activeIndices32_eq, hcsE, Array.size_map, hpcE, hs1c, hs2c, hqc, hldE,
    hs1o, hs2o, hqo, ht1, ht2, ht3, hfix]
  cases sys.preprocessedCommit with
  | none =>
    simp only [Array.append_empty]
    apply Array.toList_inj.mp
    simp [ofCommitmentOpening]
  | some c =>
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_map, List.map_cons, List.map_nil,
      ofCommitmentOpening, List.cons_append, List.nil_append, List.cons.injEq,
      CommitmentOpening.mk.injEq, true_and, and_true]
    congr 1

private theorem zetaOk32_eq (p : ShardProof) (zeta : GoldilocksExt3) :
    zetaOk32 (ofProof p) (ofE zeta) = zetaOk p zeta := by
  unfold zetaOk32 zetaOk
  dsimp only [ofProof]
  rw [← ofE_zero, E32.beq_ofE, activeIndices32_eq]
  congr 1
  exact allRangeLoop_eq _ (zetaOkLoop32 p.logDegrees (ofE zeta)) (fun _ => rfl)
    (fun pos rem _ => by
      conv => lhs; unfold zetaOkLoop32
      rw [E32.powTwo_ofE, ← ofE_one, E32.beq_ofE]
      cases (fieldPowTwo zeta (p.logDegrees.getD pos 0) == 1) <;> rfl)

private theorem tensorCapOk32_eq (params : FriParams) (shape : ClaimShape)
    (hW : maxWidth shape < 2 ^ 64)
    (hO : maxOpeningsPerHeight params.logBlowup shape < 2 ^ 64) :
    tensorCapOk32 params shape = tensorCapOk params shape := by
  unfold tensorCapOk32 tensorCapOk defaultTensorChallengeCap
  rw [maxWidth32_eq, maxOpeningsPerHeight32_eq, logMaxHeight32_eq,
    tensorNumChallenges32_eq hW, tensorNumChallenges32_eq hO]

private theorem list_foldr_max_lt (xs : List Nat) (bound : Nat) (h0 : 0 < bound)
    (hall : ∀ x ∈ xs, x < bound) : xs.foldr max 0 < bound := by
  induction xs with
  | nil => exact h0
  | cons x rest ih =>
    rw [List.foldr_cons]
    have hx := hall x List.mem_cons_self
    have hr := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_foldr_max_le (xs : List Nat) (bound : Nat)
    (hall : ∀ x ∈ xs, x ≤ bound) : xs.foldr max 0 ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    rw [List.foldr_cons]
    have hx := hall x List.mem_cons_self
    have hr := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    omega

private theorem rowsOk_getD0_size {rows : Array (Array GoldilocksExt3)} {count width : Nat}
    (h : rowsOk rows count width = true) (hpos : 0 < count) :
    (rows.getD 0 #[]).size = width := by
  unfold rowsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  have h0 : 0 < rows.size := by omega
  rw [array_getD_lt _ _ h0]
  exact h.2 0 h0

private theorem matrixOpening_claimedWidth (k : Nat) (pts : List GoldilocksExt3)
    (rows : Array (Array GoldilocksExt3)) (hpts : pts ≠ []) (hrows : 0 < rows.size) :
    claimedWidth (matrixOpening k pts rows) = (rows.getD 0 #[]).size := by
  unfold claimedWidth matrixOpening
  cases pts with
  | nil => exact absurd rfl hpts
  | cons p0 ps =>
    cases hr : rows.toList with
    | nil =>
      have hlen : rows.size = 0 := by have := congrArg List.length hr; simpa using this
      omega
    | cons r0 rs =>
      have hr0 : rows[0] = r0 := by
        have := congrArg (fun l => l[0]?) hr
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem hrows] using this
      rw [array_getD_lt rows #[] hrows, hr0]
      simp [List.zip_cons_cons]

private theorem matrixOpening_points_size_le (k : Nat) (pts : List GoldilocksExt3)
    (rows : Array (Array GoldilocksExt3)) :
    (matrixOpening k pts rows).points.size ≤ pts.length := by
  unfold matrixOpening
  rw [List.size_toArray, List.length_map, List.length_zip]
  exact Nat.min_le_left _ _

private theorem list_sum_le_mul (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x ≤ k) :
    xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.sum_cons, List.length_cons]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem list_length_filterMap_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.filterMap_cons, List.length_cons]
    cases f x <;> simp <;> omega

private theorem maxOpeningsPerHeight_le_pointRefs_length (logBlowup : Nat) (shape : ClaimShape) :
    maxOpeningsPerHeight logBlowup shape ≤ (pointRefs logBlowup shape).length := by
  unfold maxOpeningsPerHeight
  dsimp only
  apply list_foldr_max_le
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨p, _, rfl⟩
  exact List.length_filter_le _ _

private theorem pointRefs_length_eq_sum_numPoints (logBlowup : Nat) (shape : ClaimShape) :
    (pointRefs logBlowup shape).length = ((shape.flatten).map (·.numPoints)).sum := by
  unfold pointRefs
  have hinner : ∀ (batch mat : Nat) (mats : List MatrixShape),
      ((mats.zipIdx mat).flatMap fun (m, mi) =>
        List.replicate m.numPoints (⟨batch, mi, m.logDegree + logBlowup, m.width⟩ : PointRef)).length =
      (mats.map (·.numPoints)).sum := by
    intro batch mat mats
    induction mats generalizing mat with
    | nil => rfl
    | cons m rest ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons, ih (mat + 1)]
  have houter : ∀ (b : Nat) (sh : ClaimShape),
      ((sh.zipIdx b).flatMap fun (mats, batch) =>
        (mats.zipIdx).flatMap fun (m, mat) =>
          List.replicate m.numPoints (⟨batch, mat, m.logDegree + logBlowup, m.width⟩ : PointRef)).length =
      ((sh.flatten).map (·.numPoints)).sum := by
    intro b sh
    induction sh generalizing b with
    | nil => rfl
    | cons mats rest ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, hinner b 0 mats,
        List.flatten_cons, List.map_append, List.sum_append, ih (b + 1)]
  exact houter 0 shape

private theorem openingClaims_bounds (sys : System Goldilocks Digest) (p : ShardProof)
    (zeta : GoldilocksExt3) (hsys : SystemSmall sys) (hsh : Stark.shapeOk sys p = true) :
    maxWidth (claimShape (openingClaims sys p zeta)) < 2 ^ 64 ∧
      maxOpeningsPerHeight sys.fri.logBlowup (claimShape (openingClaims sys p zeta)) < 2 ^ 64 := by
  have hsh' := hsh
  unfold Stark.shapeOk at hsh'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsh'
  have hactSz : p.active.size = sys.circuits.size := hsh'.1.1.1.1.1.1.1.1.1.1.2
  have hinact := hsh'.1.2
  have hact := hsh'.2
  have hactLen : (activeIndices p.active).length ≤ sys.circuits.size := by
    unfold activeIndices
    calc ((List.range p.active.size).filter _).length
        ≤ (List.range p.active.size).length := List.length_filter_le _ _
      _ = sys.circuits.size := by rw [List.length_range, hactSz]
  have hallW : ∀ ms ∈ (claimShape (openingClaims sys p zeta)).flatten, ms.width < 2 ^ 32 := by
    intro ms hms
    unfold claimShape openingClaims at hms
    rw [List.mem_flatten] at hms
    rcases hms with ⟨batch, hbatch, hms⟩
    rw [List.mem_map] at hbatch
    rcases hbatch with ⟨co, hco, rfl⟩
    rw [List.mem_map] at hms
    rcases hms with ⟨mo, hmo, rfl⟩
    dsimp only
    rw [Array.toList_append] at hco
    rcases List.mem_append.mp hco with hmain | hprep
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
      rcases hmain with rfl | rfl | rfl
      · simp only [List.mem_map] at hmo
        rcases hmo with ⟨⟨ci, pos⟩, hpair, rfl⟩
        have ha := hact (ci, pos) hpair
        dsimp only at ha
        have hrok := ha.1.1.1.2
        have hsz : 0 < (p.stage1Opened.getD pos #[]).size := by
          unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
        rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
        have ⟨hmw, _, _, _, _, _, _⟩ := systemSmall_getD hsys ci; omega
      · simp only [List.mem_map] at hmo
        rcases hmo with ⟨⟨ci, pos⟩, hpair, rfl⟩
        have ha := hact (ci, pos) hpair
        dsimp only at ha
        have hrok := ha.1.1.2
        have hsz : 0 < (p.stage2Opened.getD pos #[]).size := by
          unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
        rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
        have ⟨_, _, _, _, _, hs2, _⟩ := systemSmall_getD hsys ci; omega
      · simp only [List.mem_map] at hmo
        rcases hmo with ⟨⟨ci, pos⟩, hpair, rfl⟩
        have ha := hact (ci, pos) hpair
        dsimp only at ha
        have hrok := ha.2
        have hsz : 0 < (p.quotientOpened.getD pos #[]).size := by
          unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
        rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
        have ⟨_, _, _, hmd, _, _, _⟩ := systemSmall_getD hsys ci
        have hqd := circuit_quotientDegree_le hmd
        have hd : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
        rw [hd]; omega
    · cases hpc : sys.preprocessedCommit with
      | none => simp [hpc] at hprep
      | some c =>
        simp only [hpc, List.mem_cons, List.not_mem_nil, or_false] at hprep
        subst hprep
        simp only [List.mem_filterMap] at hmo
        rcases hmo with ⟨ci, hci, hfm⟩
        by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
        · simp only [hnone, ↓reduceIte] at hfm; cases hfm
        · have hnoneF : (sys.preprocessedIndices.getD ci none).isNone = false :=
            Bool.eq_false_iff.mpr hnone
          simp only [hnone] at hfm
          cases hidx : (activeIndices p.active).idxOf? ci with
          | some pos =>
            rw [hidx] at hfm; injection hfm with hmo; subst hmo
            have hlt : pos < (activeIndices p.active).length := by
              have := List.idxOf?_eq_some_iff.mp hidx; exact this.1
            have hget : (activeIndices p.active)[pos] = ci := by
              have := List.idxOf?_eq_some_iff.mp hidx; simpa using this.2.1
            have hpair : (ci, pos) ∈ (activeIndices p.active).zipIdx := by
              have hlen : pos < ((activeIndices p.active).zipIdx).length := by simpa using hlt
              have hmem := List.getElem_mem hlen
              simp only [List.getElem_zipIdx, Nat.zero_add, hget] at hmem
              exact hmem
            have ha := hact (ci, pos) hpair
            simp only [Bool.or_eq_true] at ha
            have hrok : rowsOk (preprocessedRows sys p ci) 2 (sys.circuits.getD ci default).preprocessedWidth = true := by
              rcases ha.1.2 with hcontra | hok
              · rw [hnoneF] at hcontra; cases hcontra
              · exact hok
            have hsz : 0 < (preprocessedRows sys p ci).size := by
              unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
            rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
            have ⟨_, hpw, _, _, _, _, _⟩ := systemSmall_getD hsys ci; omega
          | none =>
            rw [hidx] at hfm; injection hfm with hmo; subst hmo
            have hnotmem : ci ∉ activeIndices p.active := List.idxOf?_eq_none_iff.mp hidx
            have hciLt : ci < p.active.size := by rw [hactSz]; exact List.mem_range.mp hci
            have hactF : p.active.getD ci false = false := by
              cases hget : p.active.getD ci false with
              | false => rfl
              | true =>
                exfalso; apply hnotmem
                unfold activeIndices
                rw [List.mem_filter, List.mem_range]
                exact ⟨hciLt, hget⟩
            have hi := hinact ci hci
            simp only [hactF, hnoneF, Bool.false_or] at hi
            have hsz : 0 < (preprocessedRows sys p ci).size := by
              unfold rowsOk at hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi; omega
            rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hi (by omega)]
            have ⟨_, hpw, _, _, _, _, _⟩ := systemSmall_getD hsys ci; omega
  have hW : maxWidth (claimShape (openingClaims sys p zeta)) < 2 ^ 64 := by
    unfold maxWidth
    have hlt := list_foldr_max_lt (((claimShape (openingClaims sys p zeta)).flatten).map (·.width))
      (2 ^ 32) (by decide) (fun w hw => by
        rw [List.mem_map] at hw; rcases hw with ⟨ms, hms, rfl⟩; exact hallW ms hms)
    omega
  have hO : maxOpeningsPerHeight sys.fri.logBlowup (claimShape (openingClaims sys p zeta)) < 2 ^ 64 := by
    have hle1 := maxOpeningsPerHeight_le_pointRefs_length sys.fri.logBlowup (claimShape (openingClaims sys p zeta))
    rw [pointRefs_length_eq_sum_numPoints] at hle1
    have hptsLe2 : ∀ ms ∈ (claimShape (openingClaims sys p zeta)).flatten, ms.numPoints ≤ 2 := by
      intro ms hms
      unfold claimShape openingClaims at hms
      rw [List.mem_flatten] at hms
      rcases hms with ⟨batch, hbatch, hms⟩
      rw [List.mem_map] at hbatch; rcases hbatch with ⟨co, hco, rfl⟩
      rw [List.mem_map] at hms; rcases hms with ⟨mo, hmo, rfl⟩
      dsimp only
      rw [Array.toList_append] at hco
      rcases List.mem_append.mp hco with hmain | hprep
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
        rcases hmain with rfl | rfl | rfl
        · simp only [List.mem_map] at hmo
          rcases hmo with ⟨_, _, rfl⟩
          exact matrixOpening_points_size_le _ [_, _] _
        · simp only [List.mem_map] at hmo
          rcases hmo with ⟨_, _, rfl⟩
          exact matrixOpening_points_size_le _ [_, _] _
        · simp only [List.mem_map] at hmo
          rcases hmo with ⟨_, _, rfl⟩
          exact Nat.le_trans (matrixOpening_points_size_le _ [_] _) (by simp)
      · cases hpc : sys.preprocessedCommit with
        | none => simp [hpc] at hprep
        | some c =>
          simp only [hpc, List.mem_cons, List.not_mem_nil, or_false] at hprep
          subst hprep
          simp only [List.mem_filterMap] at hmo
          rcases hmo with ⟨ci, _, hfm⟩
          by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
          · simp only [hnone, ↓reduceIte] at hfm; cases hfm
          · simp only [hnone] at hfm
            cases hidx : (activeIndices p.active).idxOf? ci with
            | some pos =>
              rw [hidx] at hfm; injection hfm with hmo; subst hmo
              exact matrixOpening_points_size_le _ [_, _] _
            | none =>
              rw [hidx] at hfm; injection hfm with hmo; subst hmo
              exact Nat.le_trans (matrixOpening_points_size_le _ [_] _) (by simp)
    have hflatLen : ((claimShape (openingClaims sys p zeta)).flatten).length ≤ 4 * sys.circuits.size := by
      unfold claimShape openingClaims
      have hlen_map : ∀ (xs : Array (CommitmentOpening GoldilocksExt3 Digest)),
          ((xs.toList.map fun c => c.matrices.toList.map fun m =>
            ({ logDegree := m.logDegree, width := claimedWidth m, numPoints := m.points.size } : MatrixShape)).flatten).length =
          (xs.toList.map fun c => c.matrices.size).sum := by
        intro xs
        induction xs.toList with
        | nil => rfl
        | cons c cs ih =>
          rw [List.map_cons, List.flatten_cons, List.length_append, List.length_map, Array.length_toList,
            List.map_cons, List.sum_cons, ih]
      rw [hlen_map]
      cases sys.preprocessedCommit with
      | none =>
        simp only [Array.append_empty, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.size_toArray, List.length_map, List.length_zipIdx]
        omega
      | some c =>
        simp only [Array.toList_append, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.size_toArray,
          List.length_map, List.length_zipIdx]
        refine Nat.le_trans (Nat.add_le_add_left
          (Nat.add_le_add_right (list_length_filterMap_le _ _) 0) _) ?_
        rw [List.length_range]; omega
    have hsumLe := list_sum_le_mul (((claimShape (openingClaims sys p zeta)).flatten).map (·.numPoints)) 2
      (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨ms, hms, rfl⟩; exact hptsLe2 ms hms)
    rw [List.length_map] at hsumLe
    have hcsz := hsys.1
    omega
  exact ⟨hW, hO⟩

/-! #### Cubic-Extension LogUp & Circuit Constraints -/

private theorem basisE0_eq : basisE0 = ofE (basisElem Goldilocks 0) := by
  unfold basisE0 basisElem ofE
  simp only [ExtensionOps.ofBasis, ExtensionOps.degree, GoldilocksExt3.ofBasis]
  rfl

private theorem basisE1_eq : basisE1 = ofE (basisElem Goldilocks 1) := by
  unfold basisE1 basisElem ofE
  simp only [ExtensionOps.ofBasis, ExtensionOps.degree, GoldilocksExt3.ofBasis]
  rfl

private theorem basisE2_eq : basisE2 = ofE (basisElem Goldilocks 2) := by
  unfold basisE2 basisElem ofE
  simp only [ExtensionOps.ofBasis, ExtensionOps.degree, GoldilocksExt3.ofBasis]
  rfl

private theorem embed_coord_eq (e : GoldilocksExt3) :
    ∀ (k : Nat), k < 3 →
    (match k with
      | 0 => E32.embed (ofE e).c0
      | 1 => E32.embed (ofE e).c1
      | 2 => E32.embed (ofE e).c2
      | _ => E32.zero) =
    ofE (ExtensionOps.embed ((ExtensionOps.toBasis (F := Goldilocks) e).getD k 0))
  | 0, _ => by rw [show (ofE e).c0 = ofG e.c0 from rfl, E32.embed_ofG]; rfl
  | 1, _ => by rw [show (ofE e).c1 = ofG e.c1 from rfl, E32.embed_ofG]; rfl
  | 2, _ => by rw [show (ofE e).c2 = ofG e.c2 from rfl, E32.embed_ofG]; rfl
  | _ + 3, hk => by omega

private theorem basisTableEntry_eq (i j k : Nat) (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    basisTableEntry i j k = ofE ((basisTable (EF := GoldilocksExt3) Goldilocks).getD ((i * 3 + j) * 3 + k) 0) := by
  have hbt : basisTable (EF := GoldilocksExt3) Goldilocks =
      Array.ofFn (n := 3 * 3 * 3) fun t =>
        let product : GoldilocksExt3 := basisElem Goldilocks (t.val / (3 * 3)) * basisElem Goldilocks (t.val / 3 % 3)
        ExtensionOps.embed (EF := GoldilocksExt3) ((ExtensionOps.toBasis (F := Goldilocks) product).getD (t.val % 3) 0) := rfl
  have hidx : (i * 3 + j) * 3 + k < (basisTable (EF := GoldilocksExt3) Goldilocks).size := by
    rw [hbt, Array.size_ofFn]; omega
  rw [array_getD_lt _ _ hidx]
  simp only [hbt, Array.getElem_ofFn]
  unfold basisTableEntry
  have h1 : ((i * 3 + j) * 3 + k) / (3 * 3) = i := by omega
  have h2 : ((i * 3 + j) * 3 + k) / 3 % 3 = j := by omega
  have h3 : ((i * 3 + j) * 3 + k) % 3 = k := by omega
  dsimp only
  rw [h1, h2, h3]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    (simp only [basisE0_eq, basisE1_eq, basisE2_eq, E32.mul_ofE]; exact embed_coord_eq _ k hk)

private theorem coordMulEntry_eq (a b : Array GoldilocksExt3) {k : Nat} (hk : k < 3) :
    coordMulEntry (a.map ofE) (b.map ofE) k =
      ofE (sumRange 3 fun i => sumRange 3 fun j =>
        a.getD i 0 * b.getD j 0 * (basisTable Goldilocks).getD ((i * 3 + j) * 3 + k) 0) := by
  unfold coordMulEntry sumRange
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  rw [hr3]
  simp only [List.foldl_cons, List.foldl_nil, array_map_getD_ofE]
  rw [basisTableEntry_eq 0 0 k (by omega) (by omega) hk,
    basisTableEntry_eq 0 1 k (by omega) (by omega) hk,
    basisTableEntry_eq 0 2 k (by omega) (by omega) hk,
    basisTableEntry_eq 1 0 k (by omega) (by omega) hk,
    basisTableEntry_eq 1 1 k (by omega) (by omega) hk,
    basisTableEntry_eq 1 2 k (by omega) (by omega) hk,
    basisTableEntry_eq 2 0 k (by omega) (by omega) hk,
    basisTableEntry_eq 2 1 k (by omega) (by omega) hk,
    basisTableEntry_eq 2 2 k (by omega) (by omega) hk,
    ← ofE_zero]
  simp only [E32.mul_ofE, E32.add_ofE]
  rfl

private theorem coordMul32_eq (a b : Array GoldilocksExt3) :
    coordMul32 (a.map ofE) (b.map ofE) = (coordMul 3 (basisTable Goldilocks) a b).map ofE := by
  unfold coordMul32 coordMul
  apply Array.ext
  · simp
  · intro k hk1 hk2
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_map, Array.getElem_ofFn]
    match k, hk with
    | 0, _ => exact coordMulEntry_eq a b (by omega)
    | 1, _ => exact coordMulEntry_eq a b (by omega)
    | 2, _ => exact coordMulEntry_eq a b (by omega)

private theorem coordOne32_eq :
    coordOne32 = (coordOne (EF := GoldilocksExt3) 3).map ofE := by
  unfold coordOne32 coordOne
  apply Array.ext
  · simp
  · intro k hk1 hk2
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_map, Array.getElem_ofFn]
    match k, hk with
    | 0, _ => exact ofE_one.symm
    | 1, _ => exact ofE_zero.symm
    | 2, _ => exact ofE_zero.symm

private theorem lookupMessageArgsLoop_eq (gamma buf : Array GoldilocksExt3) (args : Array Nat) :
    ∀ (n : Nat) (acc : Array GoldilocksExt3), n ≤ args.size →
      lookupMessageArgsLoop (gamma.map ofE) (buf.map ofE) args n (acc.map ofE) =
        ((args.toList.take n).foldr
          (fun arg a =>
            let shifted := coordMul 3 (basisTable Goldilocks) a gamma
            Array.ofFn (n := 3) fun k =>
              if k.val = 0 then shifted.getD 0 0 + buf.getD arg 0 else shifted.getD k.val 0)
          acc).map ofE
  | 0, acc, _ => by simp [lookupMessageArgsLoop]
  | n + 1, acc, hle => by
    unfold lookupMessageArgsLoop
    dsimp only
    have hn : n < args.size := by omega
    have hnL : n < args.toList.length := by simpa using hn
    rw [array_getD_lt _ _ hn, coordMul32_eq]
    have hstep :
        #[E32.add (((coordMul 3 (basisTable Goldilocks) acc gamma).map ofE).getD 0 E32.zero)
              ((buf.map ofE).getD args[n] E32.zero),
          ((coordMul 3 (basisTable Goldilocks) acc gamma).map ofE).getD 1 E32.zero,
          ((coordMul 3 (basisTable Goldilocks) acc gamma).map ofE).getD 2 E32.zero] =
        (Array.ofFn (n := 3) fun k =>
          if k.val = 0 then
            (coordMul 3 (basisTable Goldilocks) acc gamma).getD 0 0 + buf.getD args[n] 0
          else (coordMul 3 (basisTable Goldilocks) acc gamma).getD k.val 0).map ofE := by
      apply Array.ext
      · simp
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        simp only [Array.getElem_map, Array.getElem_ofFn]
        match k, hk with
        | 0, _ => simp only [array_map_getD_ofE, E32.add_ofE, ↓reduceIte]; rfl
        | 1, _ => simp only [array_map_getD_ofE]; rfl
        | 2, _ => simp only [array_map_getD_ofE]; rfl
    rw [hstep, lookupMessageArgsLoop_eq gamma buf args n _ (by omega),
      List.take_succ_eq_append_getElem hnL, List.foldr_append]
    rfl

private theorem lookupMessage32_eq (beta gamma buf : Array GoldilocksExt3) (l : Lookup) :
    lookupMessage32 (beta.map ofE) (gamma.map ofE) (buf.map ofE) l =
      (lookupMessage 3 (basisTable Goldilocks) beta gamma buf l).map ofE := by
  unfold lookupMessage32 lookupMessage
  dsimp only
  have hz : #[E32.zero, E32.zero, E32.zero] =
      (Array.ofFn (n := 3) fun _ => (0 : GoldilocksExt3)).map ofE := by
    apply Array.ext
    · simp
    · intro k hk1 _
      have hk : k < 3 := by simpa using hk1
      simp only [Array.getElem_map, Array.getElem_ofFn]
      match k, hk with
      | 0, _ => exact ofE_zero.symm
      | 1, _ => exact ofE_zero.symm
      | 2, _ => exact ofE_zero.symm
  rw [hz, lookupMessageArgsLoop_eq gamma buf l.args l.args.size _ (Nat.le_refl _)]
  have hfp : (l.args.toList.take l.args.size).foldr
      (fun arg a =>
        let shifted := coordMul 3 (basisTable Goldilocks) a gamma
        Array.ofFn (n := 3) fun k =>
          if k.val = 0 then shifted.getD 0 0 + buf.getD arg 0 else shifted.getD k.val 0)
      (Array.ofFn (n := 3) fun _ => 0) =
    l.args.foldr
      (fun arg a =>
        let shifted := coordMul 3 (basisTable Goldilocks) a gamma
        Array.ofFn (n := 3) fun k =>
          if k.val = 0 then shifted.getD 0 0 + buf.getD arg 0 else shifted.getD k.val 0)
      (Array.ofFn (n := 3) fun _ => 0) := by
    rw [← Array.length_toList, List.take_length, Array.foldr_toList, Array.length_toList]
  rw [hfp]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_map, Array.getElem_ofFn]
    match k, hk with
    | 0, _ => simp only [array_map_getD_ofE, E32.add_ofE]; rfl
    | 1, _ => simp only [array_map_getD_ofE, E32.add_ofE]; rfl
    | 2, _ => simp only [array_map_getD_ofE, E32.add_ofE]; rfl

private theorem buildChunkMsgs_eq (beta gamma buf : Array GoldilocksExt3)
    (lookups : Array Lookup) (start stop : Nat) :
    buildChunkMsgs (beta.map ofE) (gamma.map ofE) (buf.map ofE) lookups start
        (min stop lookups.size - start) (Array.emptyWithCapacity (min stop lookups.size - start)) =
      ((lookups.extract start stop).map (lookupMessage 3 (basisTable Goldilocks) beta gamma buf)).map
        (Array.map ofE) := by
  have hszEx : (lookups.extract start stop).size = min stop lookups.size - start := by
    rw [Array.size_extract]
  have haux : ∀ (rem off : Nat) (acc : Array (Array E32)), off + rem = min stop lookups.size - start →
      (buildChunkMsgs (beta.map ofE) (gamma.map ofE) (buf.map ofE) lookups (start + off) rem acc).toList =
        acc.toList ++ (((lookups.extract start stop).toList.drop off).map
          (fun l => (lookupMessage 3 (basisTable Goldilocks) beta gamma buf l).map ofE)) := by
    intro rem
    induction rem with
    | zero =>
      intro off acc h
      have hge : (lookups.extract start stop).toList.length ≤ off := by
        rw [Array.length_toList, hszEx]; omega
      rw [buildChunkMsgs, List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]
    | succ rem ih =>
      intro off acc h
      unfold buildChunkMsgs
      have hi : start + off < lookups.size := by omega
      have hoff : off < (lookups.extract start stop).size := by rw [hszEx]; omega
      have hoffL : off < (lookups.extract start stop).toList.length := by
        rw [Array.length_toList]; exact hoff
      simp only [hi, ↓reduceDIte]
      have hadd : start + off + 1 = start + (off + 1) := by omega
      rw [hadd, ih (off + 1) _ (by omega), List.drop_eq_getElem_cons hoffL, List.map_cons,
        Array.getElem_toList, Array.getElem_extract, Array.toList_push, lookupMessage32_eq,
        List.append_assoc, List.singleton_append]
  apply Array.toList_inj.mp
  have h0 := haux (min stop lookups.size - start) 0 (Array.emptyWithCapacity (min stop lookups.size - start)) (Nat.zero_add _)
  rw [Nat.add_zero, List.drop_zero] at h0
  rw [h0]
  simp only [Array.emptyWithCapacity, Array.toList_empty, List.nil_append, Array.toList_map, List.map_map]
  rfl

private theorem buildChunkMults_eq (buf : Array GoldilocksExt3) (lookups : Array Lookup)
    (start stop : Nat) :
    buildChunkMults (buf.map ofE) lookups start (min stop lookups.size - start)
        (Array.emptyWithCapacity (min stop lookups.size - start)) =
      ((lookups.extract start stop).map fun l => buf.getD l.multiplicity 0).map ofE := by
  have hszEx : (lookups.extract start stop).size = min stop lookups.size - start := by
    rw [Array.size_extract]
  have haux : ∀ (rem off : Nat) (acc : Array E32), off + rem = min stop lookups.size - start →
      (buildChunkMults (buf.map ofE) lookups (start + off) rem acc).toList =
        acc.toList ++ (((lookups.extract start stop).toList.drop off).map
          (fun l => ofE (buf.getD l.multiplicity 0))) := by
    intro rem
    induction rem with
    | zero =>
      intro off acc h
      have hge : (lookups.extract start stop).toList.length ≤ off := by
        rw [Array.length_toList, hszEx]; omega
      rw [buildChunkMults, List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]
    | succ rem ih =>
      intro off acc h
      unfold buildChunkMults
      have hi : start + off < lookups.size := by omega
      have hoff : off < (lookups.extract start stop).size := by rw [hszEx]; omega
      have hoffL : off < (lookups.extract start stop).toList.length := by
        rw [Array.length_toList]; exact hoff
      simp only [hi, ↓reduceDIte]
      have hadd : start + off + 1 = start + (off + 1) := by omega
      rw [hadd, ih (off + 1) _ (by omega), List.drop_eq_getElem_cons hoffL, List.map_cons,
        Array.getElem_toList, Array.getElem_extract, Array.toList_push, array_map_getD_ofE,
        List.append_assoc, List.singleton_append]
  apply Array.toList_inj.mp
  have h0 := haux (min stop lookups.size - start) 0 (Array.emptyWithCapacity (min stop lookups.size - start)) (Nat.zero_add _)
  rw [Nat.add_zero, List.drop_zero] at h0
  rw [h0]
  simp only [Array.emptyWithCapacity, Array.toList_empty, List.nil_append, Array.toList_map, List.map_map]
  rfl

private theorem prodAllMsgs_eq (msgs : Array (Array GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array GoldilocksExt3), i + rem = msgs.size →
      prodAllMsgs (msgs.map (Array.map ofE)) i rem (acc.map ofE) =
        ((msgs.toList.drop i).foldl (coordMul 3 (basisTable Goldilocks)) acc).map ofE
  | 0, i, acc, h => by
    have hge : msgs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [prodAllMsgs, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold prodAllMsgs
    have hi : i < msgs.size := by omega
    have hiM : i < (msgs.map (Array.map ofE)).size := by simpa using hi
    have hiL : i < msgs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [coordMul32_eq, List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact prodAllMsgs_eq msgs rem (i + 1) _ (by omega)

private theorem prodOtherMsgs_eq (msgs : Array (Array GoldilocksExt3)) (skip : Nat) :
    ∀ (rem i : Nat) (acc : Array GoldilocksExt3), i + rem = msgs.size →
      prodOtherMsgs (msgs.map (Array.map ofE)) skip i rem (acc.map ofE) =
        ((List.range' i rem 1).foldl
          (fun prod k => if k = skip then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD k #[]))
          acc).map ofE
  | 0, _, acc, _ => by simp [prodOtherMsgs]
  | rem + 1, i, acc, h => by
    unfold prodOtherMsgs
    rw [List.range'_succ, List.foldl_cons]
    by_cases he : i = skip
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte]
      exact prodOtherMsgs_eq msgs i rem (i + 1) acc (by omega)
    · have hb : (i == skip) = false := beq_false_of_ne he
      simp only [hb, he, Bool.false_eq_true, ↓reduceIte, array_map_getD_rowE32, coordMul32_eq]
      exact prodOtherMsgs_eq msgs skip rem (i + 1) _ (by omega)

private theorem groupSubLoop_eq (msgs : Array (Array GoldilocksExt3)) (mults : Array GoldilocksExt3) :
    ∀ (rem j : Nat) (acc : Array GoldilocksExt3), j + rem = msgs.size →
      groupSubLoop (msgs.map (Array.map ofE)) (mults.map ofE) j rem (acc.map ofE) =
        ((List.range' j rem 1).foldl
          (fun a idx =>
            let others := (List.range msgs.size).foldl
              (fun prod i => if i = idx then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD i #[]))
              (coordOne 3)
            Array.ofFn (n := 3) fun k => a.getD k.val 0 - others.getD k.val 0 * mults.getD idx 0)
          acc).map ofE
  | 0, _, acc, _ => by simp [groupSubLoop]
  | rem + 1, j, acc, h => by
    unfold groupSubLoop
    dsimp only
    rw [List.range'_succ, List.foldl_cons, Array.size_map, coordOne32_eq,
      prodOtherMsgs_eq msgs j msgs.size 0 (coordOne 3) (Nat.zero_add _), ← List.range_eq_range']
    let others := (List.range msgs.size).foldl
      (fun prod i => if i = j then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD i #[]))
      (coordOne 3)
    have hstep :
        #[E32.sub ((acc.map ofE).getD 0 E32.zero) (E32.mul ((others.map ofE).getD 0 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 1 E32.zero) (E32.mul ((others.map ofE).getD 1 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 2 E32.zero) (E32.mul ((others.map ofE).getD 2 E32.zero) ((mults.map ofE).getD j E32.zero))] =
        (Array.ofFn (n := 3) fun k => acc.getD k.val 0 - others.getD k.val 0 * mults.getD j 0).map ofE := by
      apply Array.ext
      · simp
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        simp only [Array.getElem_map, Array.getElem_ofFn]
        match k, hk with
        | 0, _ => simp only [array_map_getD_ofE, E32.mul_ofE, E32.sub_ofE]; rfl
        | 1, _ => simp only [array_map_getD_ofE, E32.mul_ofE, E32.sub_ofE]; rfl
        | 2, _ => simp only [array_map_getD_ofE, E32.mul_ofE, E32.sub_ofE]; rfl
    change groupSubLoop (msgs.map (Array.map ofE)) (mults.map ofE) (j + 1) rem
        #[E32.sub ((acc.map ofE).getD 0 E32.zero) (E32.mul ((others.map ofE).getD 0 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 1 E32.zero) (E32.mul ((others.map ofE).getD 1 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 2 E32.zero) (E32.mul ((others.map ofE).getD 2 E32.zero) ((mults.map ofE).getD j E32.zero))] = _
    rw [hstep]
    exact groupSubLoop_eq msgs mults rem (j + 1) _ (by omega)

private theorem groupConstraint32_eq (msgs : Array (Array GoldilocksExt3))
    (mults diff : Array GoldilocksExt3) :
    groupConstraint32 (msgs.map (Array.map ofE)) (mults.map ofE) (diff.map ofE) =
      (groupConstraint 3 (basisTable Goldilocks) msgs mults diff).map ofE := by
  unfold groupConstraint32 groupConstraint
  dsimp only
  rw [Array.size_map, coordOne32_eq,
    prodAllMsgs_eq msgs msgs.size 0 (coordOne 3) (Nat.zero_add _), List.drop_zero,
    Array.foldl_toList, coordMul32_eq,
    groupSubLoop_eq msgs mults msgs.size 0 _ (Nat.zero_add _), ← List.range_eq_range']

private theorem groupConstraint_size (msgs : Array (Array GoldilocksExt3))
    (mults diff : Array GoldilocksExt3) :
    (groupConstraint 3 (basisTable Goldilocks) msgs mults diff).size = 3 := by
  unfold groupConstraint
  have hgo : ∀ (xs : List Nat) (acc : Array GoldilocksExt3), acc.size = 3 →
      (xs.foldl (fun a j =>
        let others := (List.range msgs.size).foldl
          (fun prod i => if i = j then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD i #[]))
          (coordOne 3)
        Array.ofFn (n := 3) fun k => a.getD k.val 0 - others.getD k.val 0 * mults.getD j 0) acc).size = 3 := by
    intro xs
    induction xs with
    | nil => intro acc ha; exact ha
    | cons _ rest ih => intro acc _; rw [List.foldl_cons]; exact ih _ (by simp)
  exact hgo _ _ (by unfold coordMul; simp)

private theorem array_push3_eq_append {α : Type} [Inhabited α] (out a : Array α) (ha : a.size = 3) :
    ((out.push (a.getD 0 default)).push (a.getD 1 default)).push (a.getD 2 default) = out ++ a := by
  apply Array.toList_inj.mp
  have hlist : a.toList = [a[0]'(by omega), a[1]'(by omega), a[2]'(by omega)] := by
    apply List.ext_getElem
    · simp [ha]
    · intro i hi1 hi2
      have hi : i < 3 := by simpa [ha] using hi1
      match i, hi with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
  rw [Array.toList_push, Array.toList_push, Array.toList_push, Array.toList_append,
    array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega), hlist]
  simp [List.append_assoc]

private theorem logupGroupsLoop_eq (lookups : Array Lookup)
    (buf stage2 beta gamma wrap : Array GoldilocksExt3) (size groups : Nat) :
    ∀ (rem g : Nat) (out : Array GoldilocksExt3), g + rem = groups →
      logupGroupsLoop lookups (buf.map ofE) (stage2.map ofE) (beta.map ofE) (gamma.map ofE)
        (wrap.map ofE) size groups g rem (out.map ofE) =
      ((List.range' g rem 1).foldl
        (fun acc k =>
          let chunk := lookups.extract (k * size) ((k + 1) * size)
          let diff : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
            (if k + 1 < groups then stage2.getD ((k + 1) * 3 + j.val) 0 else wrap.getD j.val 0)
              - stage2.getD (k * 3 + j.val) 0
          acc ++ groupConstraint 3 (basisTable Goldilocks)
            (chunk.map (lookupMessage 3 (basisTable Goldilocks) beta gamma buf))
            (chunk.map fun l => buf.getD l.multiplicity 0) diff)
        out).map ofE
  | 0, _, out, _ => by simp [logupGroupsLoop]
  | rem + 1, g, out, h => by
    unfold logupGroupsLoop
    dsimp only
    rw [List.range'_succ, List.foldl_cons, buildChunkMsgs_eq, buildChunkMults_eq]
    let diffS : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
      (if g + 1 < groups then stage2.getD ((g + 1) * 3 + j.val) 0 else wrap.getD j.val 0)
        - stage2.getD (g * 3 + j.val) 0
    have hdiff :
        #[E32.sub (if g + 1 < groups then (stage2.map ofE).getD ((g + 1) * 3) E32.zero else (wrap.map ofE).getD 0 E32.zero)
            ((stage2.map ofE).getD (g * 3) E32.zero),
          E32.sub (if g + 1 < groups then (stage2.map ofE).getD ((g + 1) * 3 + 1) E32.zero else (wrap.map ofE).getD 1 E32.zero)
            ((stage2.map ofE).getD (g * 3 + 1) E32.zero),
          E32.sub (if g + 1 < groups then (stage2.map ofE).getD ((g + 1) * 3 + 2) E32.zero else (wrap.map ofE).getD 2 E32.zero)
            ((stage2.map ofE).getD (g * 3 + 2) E32.zero)] = diffS.map ofE := by
      apply Array.ext
      · simp [diffS]
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        simp only [diffS, Array.getElem_map, Array.getElem_ofFn]
        match k, hk with
        | 0, _ =>
          by_cases hg : g + 1 < groups <;> simp only [hg, ↓reduceIte, array_map_getD_ofE, E32.sub_ofE, Nat.add_zero] <;> rfl
        | 1, _ =>
          by_cases hg : g + 1 < groups <;> simp only [hg, ↓reduceIte, array_map_getD_ofE, E32.sub_ofE] <;> rfl
        | 2, _ =>
          by_cases hg : g + 1 < groups <;> simp only [hg, ↓reduceIte, array_map_getD_ofE, E32.sub_ofE] <;> rfl
    rw [hdiff, groupConstraint32_eq]
    let gc := groupConstraint 3 (basisTable Goldilocks)
      ((lookups.extract (g * size) ((g + 1) * size)).map (lookupMessage 3 (basisTable Goldilocks) beta gamma buf))
      ((lookups.extract (g * size) ((g + 1) * size)).map fun l => buf.getD l.multiplicity 0) diffS
    have hgcSz : (gc.map ofE).size = 3 := by rw [Array.size_map]; exact groupConstraint_size _ _ _
    have hpush : (((out.map ofE).push ((gc.map ofE).getD 0 E32.zero)).push
        ((gc.map ofE).getD 1 E32.zero)).push ((gc.map ofE).getD 2 E32.zero) = (out ++ gc).map ofE := by
      have he : (default : E32) = E32.zero := rfl
      rw [← he, array_push3_eq_append (out.map ofE) (gc.map ofE) hgcSz, Array.map_append]
    change logupGroupsLoop lookups (buf.map ofE) (stage2.map ofE) (beta.map ofE) (gamma.map ofE)
      (wrap.map ofE) size groups (g + 1) rem
      ((((out.map ofE).push ((gc.map ofE).getD 0 E32.zero)).push
        ((gc.map ofE).getD 1 E32.zero)).push ((gc.map ofE).getD 2 E32.zero)) = _
    rw [hpush]
    exact logupGroupsLoop_eq lookups buf stage2 beta gamma wrap size groups rem (g + 1) (out ++ gc) (by omega)

private def ofRowValues (v : RowValues GoldilocksExt3) : RowValues E32 where
  preprocessed := v.preprocessed.map ofE
  preprocessedNext := v.preprocessedNext.map ofE
  main := v.main.map ofE
  mainNext := v.mainNext.map ofE
  stage2 := v.stage2.map ofE
  stage2Next := v.stage2Next.map ofE
  publics := v.publics.map ofE
  isFirstRow := ofE v.isFirstRow
  isLastRow := ofE v.isLastRow
  isTransition := ofE v.isTransition

private theorem rowVar32_eq (v : RowValues GoldilocksExt3) (col : ColRef) :
    rowVar32 (ofRowValues v) col = ofE (v.var col) := by
  unfold rowVar32 RowValues.var ofRowValues
  cases col.source <;> cases col.next <;> exact array_map_getD_ofE _ _

private theorem evalNode32_eq (v : RowValues GoldilocksExt3) (buf : Array GoldilocksExt3)
    (nd : Node Goldilocks) :
    evalNode32 (ofRowValues v) (buf.map ofE) (ofNode nd) = ofE (evalNode v buf nd) := by
  cases nd with
  | const c => dsimp only [evalNode32, evalNode, ofNode]; rw [E32.embed_ofG]; rfl
  | var col => dsimp only [evalNode32, evalNode, ofNode]; exact rowVar32_eq v col
  | pub idx => dsimp only [evalNode32, evalNode, ofNode, ofRowValues]; exact array_map_getD_ofE _ _
  | isFirstRow => rfl
  | isLastRow => rfl
  | isTransition => rfl
  | add a b => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, array_map_getD_ofE, E32.add_ofE]; rfl
  | sub a b => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, array_map_getD_ofE, E32.sub_ofE]; rfl
  | mul a b => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, array_map_getD_ofE, E32.mul_ofE]; rfl
  | neg a => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, E32.neg_ofE]; rfl

private theorem graphSweepLoop32_eq (nodes : Array (Node Goldilocks)) (v : RowValues GoldilocksExt3) :
    ∀ (rem i : Nat) (buf : Array GoldilocksExt3), i + rem = nodes.size →
      graphSweepLoop32 (nodes.map ofNode) (ofRowValues v) i rem (buf.map ofE) =
        ((nodes.toList.drop i).foldl (fun b nd => b.push (evalNode v b nd)) buf).map ofE
  | 0, i, buf, h => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [graphSweepLoop32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold graphSweepLoop32
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [evalNode32_eq, ← Array.map_push, List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact graphSweepLoop32_eq nodes v rem (i + 1) _ (by omega)

private theorem collectZeroValsLoop_eq (zeros : Array Nat) (buf : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (acc : Array GoldilocksExt3), i + rem = zeros.size →
      collectZeroValsLoop zeros (buf.map ofE) i rem (acc.map ofE) =
        (acc ++ ((zeros.toList.drop i).map fun idx => buf.getD idx 0).toArray).map ofE
  | 0, i, acc, h => by
    have hge : zeros.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectZeroValsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectZeroValsLoop
    have hi : i < zeros.size := by omega
    have hiL : i < zeros.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [array_map_getD_ofE, ← Array.map_push, collectZeroValsLoop_eq zeros buf rem (i + 1) _ (by omega),
      List.drop_eq_getElem_cons hiL, List.map_cons]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem foldCompositionLoop_eq (vals : Array GoldilocksExt3) (alpha : GoldilocksExt3) :
    ∀ (rem i : Nat) (folded : GoldilocksExt3), i + rem = vals.size →
      foldCompositionLoop (vals.map ofE) (ofE alpha) i rem (ofE folded) =
        ofE ((vals.toList.drop i).foldl (fun f v => f * alpha + v) folded)
  | 0, i, folded, h => by
    have hge : vals.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [foldCompositionLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, folded, h => by
    unfold foldCompositionLoop
    have hi : i < vals.size := by omega
    have hiM : i < (vals.map ofE).size := by simpa using hi
    have hiL : i < vals.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [E32.mul_ofE, E32.add_ofE, List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact foldCompositionLoop_eq vals alpha rem (i + 1) _ (by omega)

private theorem goldilocksExt3_zero_eq : GoldilocksExt3.zero = (0 : GoldilocksExt3) := rfl
private theorem goldilocksExt3_add_eq (a b : GoldilocksExt3) : a.add b = a + b := rfl
private theorem goldilocksExt3_sub_eq (a b : GoldilocksExt3) : a.sub b = a - b := rfl
private theorem goldilocksExt3_mul_eq (a b : GoldilocksExt3) : a.mul b = a * b := rfl
private theorem goldilocksExt3_embed_eq (a : Goldilocks) :
    GoldilocksExt3.embed a = ExtensionOps.embed a := rfl
private theorem goldilocks_inv_eq (a : Goldilocks) : a.inv = a⁻¹ := rfl

private theorem fromExtBasis3_of_steps (r : Array E32) (b : Nat) {x1 x2 x3 : E32}
    (h1 : (if b < r.size then E32.add E32.zero (E32.mul (r.getD b E32.zero) basisE0) else E32.zero) = x1)
    (h2 : (if b + 1 < r.size then E32.add x1 (E32.mul (r.getD (b + 1) E32.zero) basisE1) else x1) = x2)
    (h3 : (if b + 2 < r.size then E32.add x2 (E32.mul (r.getD (b + 2) E32.zero) basisE2) else x2) = x3) :
    fromExtBasis3 r b = x3 := by
  subst h1; subst h2; exact h3

private theorem fromExtBasis3_step_ofE (row : Array GoldilocksExt3) (s : GoldilocksExt3)
    (k : Nat) (b : E32) (be : GoldilocksExt3) (hb : b = ofE be) :
    (if k < (row.map ofE).size then
      E32.add (ofE s) (E32.mul ((row.map ofE).getD k E32.zero) b)
    else ofE s) =
    ofE (if k < row.size then s + row.getD k 0 * be else s) := by
  rw [Array.size_map]
  by_cases hk : k < row.size
  · simp only [hk, ↓reduceIte]
    rw [array_map_getD_ofE, hb, E32.mul_ofE, E32.add_ofE, goldilocksExt3_mul_eq, goldilocksExt3_add_eq]
  · simp only [hk, ↓reduceIte]

private theorem fromExtBasis_sz0 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 0) :
    fromExtBasis F coords = 0 := by
  unfold fromExtBasis
  rw [h, List.range_zero, List.foldl_nil]

private theorem fromExtBasis_sz1 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 1) :
    fromExtBasis F coords = 0 + coords.getD 0 0 * basisElem F 0 := by
  unfold fromExtBasis
  rw [h, show List.range 1 = [0] from rfl]
  rfl

private theorem fromExtBasis_sz2 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 2) :
    fromExtBasis F coords =
      (0 + coords.getD 0 0 * basisElem F 0) + coords.getD 1 0 * basisElem F 1 := by
  unfold fromExtBasis
  rw [h, show List.range 2 = [0, 1] from rfl]
  rfl

private theorem fromExtBasis_sz3 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 3) :
    fromExtBasis F coords =
      ((0 + coords.getD 0 0 * basisElem F 0) + coords.getD 1 0 * basisElem F 1) +
        coords.getD 2 0 * basisElem F 2 := by
  unfold fromExtBasis
  rw [h, show List.range 3 = [0, 1, 2] from rfl]
  rfl

private theorem fromExtBasis3_eq (row : Array GoldilocksExt3) (i : Nat) :
    fromExtBasis3 (row.map ofE) (i * 3) =
      ofE (fromExtBasis Goldilocks (row.extract (i * 3) ((i + 1) * 3))) := by
  let s1 : GoldilocksExt3 :=
    if i * 3 < row.size then (0 : GoldilocksExt3) + row.getD (i * 3) 0 * basisElem Goldilocks 0 else 0
  have h1 : (if i * 3 < (row.map ofE).size then
      E32.add E32.zero (E32.mul ((row.map ofE).getD (i * 3) E32.zero) basisE0) else E32.zero) =
      ofE s1 := by
    rw [← ofE_zero, goldilocksExt3_zero_eq]
    exact fromExtBasis3_step_ofE row 0 (i * 3) basisE0 (basisElem Goldilocks 0) basisE0_eq
  let s2 : GoldilocksExt3 :=
    if i * 3 + 1 < row.size then s1 + row.getD (i * 3 + 1) 0 * basisElem Goldilocks 1 else s1
  have h2 : (if i * 3 + 1 < (row.map ofE).size then
      E32.add (ofE s1) (E32.mul ((row.map ofE).getD (i * 3 + 1) E32.zero) basisE1) else ofE s1) =
      ofE s2 :=
    fromExtBasis3_step_ofE row s1 (i * 3 + 1) basisE1 (basisElem Goldilocks 1) basisE1_eq
  have h3 := fromExtBasis3_step_ofE row s2 (i * 3 + 2) basisE2 (basisElem Goldilocks 2) basisE2_eq
  rw [fromExtBasis3_of_steps (row.map ofE) (i * 3) h1 h2 h3]
  apply congrArg ofE
  have hstop : (i + 1) * 3 = i * 3 + 3 := by omega
  rw [hstop]
  have hget : ∀ o, o < min (i * 3 + 3) row.size - i * 3 →
      (row.extract (i * 3) (i * 3 + 3)).getD o 0 = row.getD (i * 3 + o) 0 := fun o ho =>
    extract_getD_eq row (i * 3) (i * 3 + 3) o ho
  by_cases h0 : i * 3 < row.size
  · have hs1 : s1 = (0 : GoldilocksExt3) + row.getD (i * 3) 0 * basisElem Goldilocks 0 := by
      simp only [s1, h0, ↓reduceIte]
    by_cases h1' : i * 3 + 1 < row.size
    · have hs2 : s2 = s1 + row.getD (i * 3 + 1) 0 * basisElem Goldilocks 1 := by
        simp only [s2, h1', ↓reduceIte]
      by_cases h2' : i * 3 + 2 < row.size
      · have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 3 := by rw [Array.size_extract]; omega
        rw [fromExtBasis_sz3 _ hsz]
        simp only [h2', ↓reduceIte, hs2, hs1, hget 0 (by omega), hget 1 (by omega),
          hget 2 (by omega), Nat.add_zero]
      · have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 2 := by rw [Array.size_extract]; omega
        rw [fromExtBasis_sz2 _ hsz]
        simp only [h2', ↓reduceIte, hs2, hs1, hget 0 (by omega), hget 1 (by omega), Nat.add_zero]
    · have h2' : ¬ (i * 3 + 2 < row.size) := by omega
      have hs2 : s2 = s1 := by simp only [s2, h1', ↓reduceIte]
      have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 1 := by rw [Array.size_extract]; omega
      rw [fromExtBasis_sz1 _ hsz]
      simp only [h2', ↓reduceIte, hs2, hs1, hget 0 (by omega), Nat.add_zero]
  · have h1' : ¬ (i * 3 + 1 < row.size) := by omega
    have h2' : ¬ (i * 3 + 2 < row.size) := by omega
    have hs1 : s1 = 0 := by simp only [s1, h0, ↓reduceIte]
    have hs2 : s2 = s1 := by simp only [s2, h1', ↓reduceIte]
    have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 0 := by rw [Array.size_extract]; omega
    rw [fromExtBasis_sz0 _ hsz]
    simp only [h2', ↓reduceIte, hs2, hs1]

private theorem quotientValueLoop32_eq (zetaPowN : GoldilocksExt3) (row : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (acc pow : GoldilocksExt3),
      quotientValueLoop32 (ofE zetaPowN) (row.map ofE) i rem (ofE acc) (ofE pow) =
        ofE (((List.range' i rem 1).foldl
          (fun (st : GoldilocksExt3 × GoldilocksExt3) j =>
            (st.1 + st.2 * fromExtBasis Goldilocks (row.extract (j * 3) ((j + 1) * 3)), st.2 * zetaPowN))
          (acc, pow)).1)
  | 0, _, _, _ => rfl
  | rem + 1, i, acc, pow => by
    unfold quotientValueLoop32
    dsimp only
    rw [fromExtBasis3_eq, E32.mul_ofE, E32.add_ofE, E32.mul_ofE, List.range'_succ, List.foldl_cons]
    exact quotientValueLoop32_eq zetaPowN row rem (i + 1) _ _

private theorem array_ofFn3_toList {α : Type} (f : Fin 3 → α) :
    (Array.ofFn f).toList = [f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩] := by
  apply List.ext_getElem
  · simp
  · intro m hm1 _
    have hm : m < 3 := by simpa using hm1
    match m, hm with | 0, _ => simp | 1, _ => simp | 2, _ => simp

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
private theorem circuitOk32_eq (c : Circuit Goldilocks) (k : Nat)
    (beta gamma acc nextAcc alpha zeta : GoldilocksExt3)
    (preprocessed main stage2 : Array (Array GoldilocksExt3)) (quotientRow : Array GoldilocksExt3)
    (hk : k ≤ 31) (hdeg : c.maxConstraintDegree < 2 ^ 16) :
    circuitOk32 (ofCircuit c) k (ofE beta) (ofE gamma) (ofE acc) (ofE nextAcc) (ofE alpha) (ofE zeta)
        (preprocessed.map (Array.map ofE)) (main.map (Array.map ofE)) (stage2.map (Array.map ofE))
        (quotientRow.map ofE) =
      circuitOk c k beta gamma acc nextAcc alpha zeta preprocessed main stage2 quotientRow := by
  rw [circuitOk32.eq_def, circuitOk.eq_def]
  dsimp only [ofCircuit, ofGraph]
  have hd : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  let sels := selectorsAt (F := Goldilocks) k zeta
  have hzp : E32.powTwo (ofE zeta) k = ofE (fieldPowTwo zeta k) := E32.powTwo_ofE zeta k
  have hvan : E32.sub (ofE (fieldPowTwo zeta k)) E32.one = ofE (fieldPowTwo zeta k - 1) := by
    rw [← ofE_one, E32.sub_ofE]; rfl
  have hginv : F32.inv (F32.twoAdicGenerator k) = ofG (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ := by
    rw [F32.twoAdicGenerator_eq, F32.inv_ofG]; rfl
  have hlast : E32.embed (ofG (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) =
      ofE (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) := by
    rw [E32.embed_ofG]; rfl
  have hifr : E32.mul (ofE (fieldPowTwo zeta k - 1)) (E32.inv (E32.sub (ofE zeta) E32.one)) =
      ofE sels.isFirstRow := by
    unfold sels selectorsAt
    dsimp only
    rw [← ofE_one, E32.sub_ofE, E32.inv_ofE, E32.mul_ofE]; rfl
  have hitr : E32.sub (ofE zeta) (ofE (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹)) =
      ofE sels.isTransition := by
    unfold sels selectorsAt
    dsimp only
    rw [E32.sub_ofE]; rfl
  have hilr : E32.mul (ofE (fieldPowTwo zeta k - 1)) (E32.inv (ofE sels.isTransition)) =
      ofE sels.isLastRow := by
    unfold sels selectorsAt
    dsimp only
    rw [E32.inv_ofE, E32.mul_ofE]; rfl
  have hinvV : E32.inv (ofE (fieldPowTwo zeta k - 1)) = ofE sels.invVanishing := by
    unfold sels selectorsAt
    dsimp only
    exact E32.inv_ofE _
  let publics := lookupPublics (F := Goldilocks) beta gamma acc nextAcc
  have hpub : #[E32.embed (ofE beta).c0, E32.embed (ofE beta).c1, E32.embed (ofE beta).c2,
      E32.embed (ofE gamma).c0, E32.embed (ofE gamma).c1, E32.embed (ofE gamma).c2,
      E32.embed (ofE acc).c0, E32.embed (ofE acc).c1, E32.embed (ofE acc).c2,
      E32.embed (ofE nextAcc).c0, E32.embed (ofE nextAcc).c1, E32.embed (ofE nextAcc).c2] =
      publics.map ofE := by
    unfold publics lookupPublics
    have h1 : ∀ e : GoldilocksExt3, (ofE e).c0 = ofG e.c0 ∧ (ofE e).c1 = ofG e.c1 ∧ (ofE e).c2 = ofG e.c2 :=
      fun _ => ⟨rfl, rfl, rfl⟩
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray]
    simp only [h1, E32.embed_ofG, ExtensionOps.toBasis, GoldilocksExt3.toBasis, ExtensionOps.embed,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  let view : RowValues GoldilocksExt3 :=
    { preprocessed := preprocessed.getD 0 #[]
      preprocessedNext := preprocessed.getD 1 #[]
      main := main.getD 0 #[]
      mainNext := main.getD 1 #[]
      stage2 := stage2.getD 0 #[]
      stage2Next := stage2.getD 1 #[]
      publics := publics
      isFirstRow := sels.isFirstRow
      isLastRow := sels.isLastRow
      isTransition := sels.isTransition }
  have hview :
      ({ preprocessed := (preprocessed.map (Array.map ofE)).getD 0 #[]
         preprocessedNext := (preprocessed.map (Array.map ofE)).getD 1 #[]
         main := (main.map (Array.map ofE)).getD 0 #[]
         mainNext := (main.map (Array.map ofE)).getD 1 #[]
         stage2 := (stage2.map (Array.map ofE)).getD 0 #[]
         stage2Next := (stage2.map (Array.map ofE)).getD 1 #[]
         publics := publics.map ofE
         isFirstRow := ofE sels.isFirstRow
         isLastRow := ofE sels.isLastRow
         isTransition := ofE sels.isTransition } : RowValues E32) = ofRowValues view := by
    simp only [view, ofRowValues, array_map_getD_rowE32]
  have h2k : 2 ^ k < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk; omega
  let lastRowVal : Goldilocks := fieldOfNat (2 ^ k) * TwoAdicOps.twoAdicGenerator (F := Goldilocks) k
  have hlr : F32.mul (F32.ofNat (2 ^ k)) (F32.twoAdicGenerator k) = ofG lastRowVal := by
    rw [F32.ofNat_eq h2k, F32.twoAdicGenerator_eq, F32.mul_ofG]; rfl
  let deltaScaled : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
    (publics.getD (3 * 3 + j.val) 0 - publics.getD (2 * 3 + j.val) 0) * ExtensionOps.embed lastRowVal⁻¹
  let wrapS : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
    view.stage2Next.getD j.val 0 + sels.isLastRow * deltaScaled.getD j.val 0
  have hwrap :
      #[E32.add (((stage2.map (Array.map ofE)).getD 1 #[]).getD 0 E32.zero)
          (E32.mul (ofE sels.isLastRow) (E32.mul (E32.sub ((publics.map ofE).getD 9 E32.zero) ((publics.map ofE).getD 6 E32.zero))
            (E32.embed (F32.inv (ofG lastRowVal))))),
        E32.add (((stage2.map (Array.map ofE)).getD 1 #[]).getD 1 E32.zero)
          (E32.mul (ofE sels.isLastRow) (E32.mul (E32.sub ((publics.map ofE).getD 10 E32.zero) ((publics.map ofE).getD 7 E32.zero))
            (E32.embed (F32.inv (ofG lastRowVal))))),
        E32.add (((stage2.map (Array.map ofE)).getD 1 #[]).getD 2 E32.zero)
          (E32.mul (ofE sels.isLastRow) (E32.mul (E32.sub ((publics.map ofE).getD 11 E32.zero) ((publics.map ofE).getD 8 E32.zero))
            (E32.embed (F32.inv (ofG lastRowVal)))))] = wrapS.map ofE := by
    have hds : ∀ (m : Nat) (hm : m < 3),
        deltaScaled.getD m 0 =
        (publics.getD (9 + m) 0 - publics.getD (6 + m) 0) * ExtensionOps.embed lastRowVal⁻¹ := by
      intro m hm
      have hszD : deltaScaled.size = 3 := Array.size_ofFn
      rw [array_getD_lt deltaScaled 0 (by omega)]
      unfold deltaScaled
      simp only [Array.getElem_ofFn]
    apply Array.toList_inj.mp
    rw [Array.toList_map, show wrapS.toList = _ from array_ofFn3_toList _,
      List.map_cons, List.map_cons, List.map_cons, List.map_nil]
    rw [hds 0 (by omega), hds 1 (by omega), hds 2 (by omega),
      array_map_getD_rowE32,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      F32.inv_ofG, E32.embed_ofG,
      E32.sub_ofE, E32.sub_ofE, E32.sub_ofE,
      E32.mul_ofE, E32.mul_ofE, E32.mul_ofE,
      E32.mul_ofE, E32.mul_ofE, E32.mul_ofE,
      E32.add_ofE, E32.add_ofE, E32.add_ofE,
      goldilocks_inv_eq, goldilocksExt3_embed_eq,
      goldilocksExt3_sub_eq, goldilocksExt3_sub_eq, goldilocksExt3_sub_eq,
      goldilocksExt3_mul_eq, goldilocksExt3_mul_eq, goldilocksExt3_mul_eq,
      goldilocksExt3_mul_eq, goldilocksExt3_mul_eq, goldilocksExt3_mul_eq,
      goldilocksExt3_add_eq, goldilocksExt3_add_eq, goldilocksExt3_add_eq]
  have hpubSz : publics.size = 12 := by
    unfold publics lookupPublics; simp [ExtensionOps.toBasis, GoldilocksExt3.toBasis]
  have hExt3 : ∀ (start : Nat), start + 3 ≤ publics.size →
      #[(publics.map ofE).getD start E32.zero, (publics.map ofE).getD (start + 1) E32.zero,
        (publics.map ofE).getD (start + 2) E32.zero] = (publics.extract start (start + 3)).map ofE := by
    intro start hst
    have hexSz : (publics.extract start (start + 3)).size = 3 := by rw [Array.size_extract]; omega
    have hlist : (publics.extract start (start + 3)).toList =
        [publics[start]'(by omega), publics[start + 1]'(by omega), publics[start + 2]'(by omega)] := by
      apply List.ext_getElem
      · simp only [Array.length_toList, hexSz, List.length_cons, List.length_nil]
      · intro j hj1 _
        have hj : j < 3 := by rw [Array.length_toList, hexSz] at hj1; exact hj1
        simp only [Array.getElem_toList, Array.getElem_extract]
        match j, hj with
        | 0, _ => simp
        | 1, _ => rfl
        | 2, _ => rfl
    apply Array.toList_inj.mp
    rw [Array.toList_map, hlist, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega)]
  have hbetaArr : #[(publics.map ofE).getD 0 E32.zero, (publics.map ofE).getD 1 E32.zero,
      (publics.map ofE).getD 2 E32.zero] = (publics.extract 0 3).map ofE :=
    hExt3 0 (by omega)
  have hgammaArr : #[(publics.map ofE).getD 3 E32.zero, (publics.map ofE).getD 4 E32.zero,
      (publics.map ofE).getD 5 E32.zero] = (publics.extract 3 6).map ofE :=
    hExt3 3 (by omega)
  have hbuf : graphSweepLoop32 (c.graph.nodes.map ofNode) (ofRowValues view) 0 c.graph.nodes.size
      (Array.emptyWithCapacity c.graph.nodes.size) = (c.graph.sweep view).map ofE := by
    have hemp : Array.emptyWithCapacity c.graph.nodes.size = (#[] : Array GoldilocksExt3).map ofE := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, graphSweepLoop32_eq c.graph.nodes view c.graph.nodes.size 0 #[] (Nat.zero_add _),
      List.drop_zero, Array.foldl_toList]
    unfold Graph.sweep
    have hemp2 : Array.mkEmpty c.graph.nodes.size = (#[] : Array GoldilocksExt3) := by
      apply Array.toList_inj.mp; simp [Array.mkEmpty]
    rw [hemp2]
  have hvals0 : collectZeroValsLoop c.graph.zeros ((c.graph.sweep view).map ofE) 0 c.graph.zeros.size
      (Array.emptyWithCapacity (c.graph.zeros.size + max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1 * 3)) =
      (c.graph.constraintValues (c.graph.sweep view)).map ofE := by
    have hemp : Array.emptyWithCapacity (c.graph.zeros.size +
        max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1 * 3) =
        (#[] : Array GoldilocksExt3).map ofE := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, collectZeroValsLoop_eq c.graph.zeros (c.graph.sweep view) c.graph.zeros.size 0 #[] (Nat.zero_add _),
      List.drop_zero]
    exact congrArg (Array.map ofE) (by
      unfold Graph.constraintValues
      apply Array.toList_inj.mp
      simp [Array.toList_map])
  have hlogup :
      logupGroupsLoop c.graph.lookups ((c.graph.sweep view).map ofE) ((stage2.map (Array.map ofE)).getD 0 #[])
        ((publics.extract 0 3).map ofE) ((publics.extract 3 6).map ofE) (wrapS.map ofE)
        (max c.lookupGroupSize 1)
        (max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1)
        0 (max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1)
        ((c.graph.constraintValues (c.graph.sweep view)).map ofE) =
      (c.graph.constraintValues (c.graph.sweep view) ++
        logupConstraintValues Goldilocks c.graph.lookups (c.graph.sweep view) view.stage2
          view.stage2Next publics deltaScaled sels.isLastRow c.lookupGroupSize).map ofE := by
    rw [array_map_getD_rowE32]
    rw [logupGroupsLoop_eq c.graph.lookups (c.graph.sweep view) view.stage2
      (publics.extract 0 3) (publics.extract 3 6) wrapS (max c.lookupGroupSize 1)
      (max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1)
      _ 0 _ (Nat.zero_add _), ← List.range_eq_range']
    exact congrArg (Array.map ofE) (by
      unfold logupConstraintValues lookupGroups
      dsimp only [hd]
      have hfold_shift : ∀ (xs : List Nat) (f : Nat → Array GoldilocksExt3) (init a0 : Array GoldilocksExt3),
          xs.foldl (fun a g => a ++ f g) (a0 ++ init) = a0 ++ xs.foldl (fun a g => a ++ f g) init := by
        intro xs f
        induction xs with
        | nil => intro init a0; rfl
        | cons x rest ih =>
          intro init a0
          rw [List.foldl_cons, List.foldl_cons, Array.append_assoc, ih (init ++ f x) a0]
      have hinit : c.graph.constraintValues (c.graph.sweep view) =
          c.graph.constraintValues (c.graph.sweep view) ++ #[] := Array.append_empty.symm
      conv => lhs; rw [hinit]
      exact hfold_shift _ _ #[] (c.graph.constraintValues (c.graph.sweep view)))
  have hqd : nextPow2 (max c.maxConstraintDegree 2 - 1) = c.quotientDegree := by
    unfold Circuit.quotientDegree; exact nextPow2_eq (by omega)
  simp only [hzp, hvan, hginv, hlast, hifr, hilr, hitr, hinvV, hpub, hview, Array.size_map, hbuf,
    hlr, hwrap, hbetaArr, hgammaArr, hvals0, hlogup, hqd]
  have h0E : E32.zero = ofE (0 : GoldilocksExt3) := ofE_zero.symm
  have h1E : E32.one = ofE (1 : GoldilocksExt3) := ofE_one.symm
  rw [h0E, h1E, foldCompositionLoop_eq _ alpha _ 0 0 (Nat.zero_add _), List.drop_zero,
    Array.foldl_toList, E32.mul_ofE,
    quotientValueLoop32_eq (fieldPowTwo zeta k) quotientRow c.quotientDegree 0 0 1,
    ← List.range_eq_range', E32.beq_ofE]
  rfl

private theorem constraintsOkLoop32_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (beta gamma acc alpha zeta : GoldilocksExt3) (hsys : SystemSmall sys) :
    ∀ (act : List Nat) (pos : Nat),
      (∀ pr ∈ act.zipIdx pos, p.logDegrees.getD pr.2 0 ≤ 31) →
      constraintsOkLoop32 (ofSystem sys) (ofProof p) (ofE beta) (ofE gamma) (ofE acc)
        (ofE alpha) (ofE zeta) act pos =
      (act.zipIdx pos).all fun (ci, idx) =>
        circuitOk (sys.circuits.getD ci default) (p.logDegrees.getD idx 0) beta gamma
          (if idx = 0 then acc else p.intermediateAccumulators.getD (idx - 1) 0)
          (p.intermediateAccumulators.getD idx 0) alpha zeta
          (preprocessedRows sys p ci) (p.stage1Opened.getD idx #[])
          (p.stage2Opened.getD idx #[]) ((p.quotientOpened.getD idx #[]).getD 0 #[])
  | [], _, _ => rfl
  | ci :: rest, pos, hk => by
    unfold constraintsOkLoop32
    rw [List.zipIdx_cons, List.all_cons, preprocessedRows32_eq]
    have hkp : p.logDegrees.getD pos 0 ≤ 31 := hk (ci, pos) (by simp)
    have hkr : ∀ pr ∈ rest.zipIdx (pos + 1), p.logDegrees.getD pr.2 0 ≤ 31 := fun pr hpr =>
      hk pr (by simp [hpr])
    have ⟨_, _, _, hdeg, _, _, _⟩ := systemSmall_getD hsys ci
    have hin : (if (pos == 0) = true then ofE acc
        else (ofProof p).intermediateAccumulators.getD (pos - 1) E32.zero) =
        ofE (if pos = 0 then acc else p.intermediateAccumulators.getD (pos - 1) 0) := by
      by_cases hp0 : pos = 0
      · subst hp0; simp
      · have hb : (pos == 0) = false := beq_false_of_ne hp0
        simp only [hp0, hb, Bool.false_eq_true, ↓reduceIte, ofProof, array_map_getD_ofE]
    rw [hin]
    have h1 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
    have h2 : (ofProof p).logDegrees = p.logDegrees := rfl
    have h3 : (ofProof p).intermediateAccumulators = p.intermediateAccumulators.map ofE := rfl
    have h4 : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
    have h5 : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
    have h6 : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
    rw [h1, h2, h3, h4, h5, h6, array_map_getD_ofCircuit, array_map_getD_ofE,
      array_map_getD_matE32, array_map_getD_matE32, array_map_getD_matE32, array_map_getD_rowE32]
    dsimp only
    rw [circuitOk32_eq _ _ _ _ _ _ _ _ _ _ _ _ hkp hdeg,
      constraintsOkLoop32_eq sys p beta gamma acc alpha zeta hsys rest (pos + 1) hkr]
    cases circuitOk (sys.circuits.getD ci default) (p.logDegrees.getD pos 0) beta gamma
      (if pos = 0 then acc else p.intermediateAccumulators.getD (pos - 1) 0)
      (p.intermediateAccumulators.getD pos 0) alpha zeta (preprocessedRows sys p ci)
      (p.stage1Opened.getD pos #[]) (p.stage2Opened.getD pos #[])
      ((p.quotientOpened.getD pos #[]).getD 0 #[]) <;> rfl

theorem verifyTensorMultiArity32_eq (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof)
    (hsys : SystemSmall sys) (hcs : claims.size < 2 ^ 64)
    (hcl : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64) :
    verifyTensorMultiArity32 init (ofSystem sys) (claims.map (Array.map ofG)) (ofProof p) =
      Stark.verifyTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single init sys claims p := by
  unfold verifyTensorMultiArity32 Stark.verifyTensorMultiArity
  rw [shapeOkStark32_eq sys p hsys]
  have hshCast : Stark.shapeOk (InputProof := v6InputMmcs.MultiProof)
      (CommitProof := v6FriMmcs.MultiProof) sys p = Stark.shapeOk sys p := rfl
  have hresCast : residual (InputProof := v6InputMmcs.MultiProof)
      (CommitProof := v6FriMmcs.MultiProof) p = residual p := rfl
  rw [hshCast, hresCast]
  cases hsh : Stark.shapeOk sys p with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    rw [residual32_eq, ← ofE_zero, E32.beq_ofE]
    cases hres : residual p == 0 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hsh' := hsh
      unfold Stark.shapeOk at hsh'
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsh'
      have hldSz : p.logDegrees.size = (activeIndices p.active).length := hsh'.1.1.1.1.1.1.1.1.2
      have hact := hsh'.2
      have hkZip : ∀ pr ∈ (activeIndices p.active).zipIdx, p.logDegrees.getD pr.2 0 ≤ 31 := by
        intro pr hpr
        have ha := hact pr hpr
        have h1 := ha.1.1.1.1.1.1
        have h2 := hsys.2.1
        omega
      have hldSmall : ∀ k ∈ p.logDegrees.toList, k < 2 ^ 64 := by
        intro k hk
        rw [List.mem_iff_getElem] at hk
        rcases hk with ⟨pos, hpos, rfl⟩
        have hposA : pos < p.logDegrees.size := by simpa using hpos
        have hposZ : pos < ((activeIndices p.active).zipIdx).length := by
          rw [List.length_zipIdx]; omega
        have hmem := List.getElem_mem hposZ
        simp only [List.getElem_zipIdx, Nat.zero_add] at hmem
        have hle := hkZip _ hmem
        rw [array_getD_lt _ _ hposA] at hle
        simp only [Array.getElem_toList]
        omega
      have hfmCast : Stark.firstMessage (InputProof := v6InputMmcs.MultiProof)
          (CommitProof := v6FriMmcs.MultiProof) sys p claims = Stark.firstMessage sys p claims := rfl
      rw [hfmCast, observeFirstMessage32_eq init sys p claims hsys hldSmall hcs hcl]
      let s1 := challenger3V6Single.observeAll init (Stark.firstMessage sys p claims)
      have hlc := lookupChallenges32_eq s1
      let lc := lookupChallenges challenger3V6Single s1
      have hlc' : lookupChallenges32 s1 = (ofE lc.1, ofE lc.2.1, lc.2.2) := hlc
      rw [hlc']
      dsimp only
      have h0G : GoldilocksExt3.zero = (0 : GoldilocksExt3) := rfl
      rw [Array.size_map, h0G,
        claimsAccumulatorLoop32_eq lc.1 lc.2.1 claims claims.size 0 true 0 (Nat.zero_add _),
        List.drop_zero]
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      have haccEq :
          ((claims.toList.map fun cl => (cl, (1 : Goldilocks))).foldl
            (fun (a : Bool × GoldilocksExt3) (m : Array Goldilocks × Goldilocks) =>
              let denominator := lc.1 + fingerprint lc.2.1 m.1
              (a.1 && !(denominator == 0), a.2 + denominator⁻¹ * ExtensionOps.embed m.2))
            (true, 0)) = acc := rfl
      rw [haccEq]
      change (if (!acc.1) = true then false else _) =
        (acc.1 && checkAfterChallengesTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single
          sys p lc.2.2 lc.1 lc.2.1 acc.2)
      cases hacc1 : acc.1 with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        unfold checkAfterChallengesTensorMultiArity
        have hmc := mainChallenges32_eq lc.2.2 p
        let ch := mainChallenges challenger3V6Single lc.2.2 p
        have hmc' : mainChallenges32 lc.2.2 (ofProof p) =
            { alpha := ofE ch.alpha, zeta := ofE ch.zeta, state := ch.state } := hmc
        rw [hmc']
        dsimp only
        have hmcCast : mainChallenges (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) challenger3V6Single lc.2.2 p = ch := rfl
        rw [hmcCast]
        have hfriE : (ofSystem sys).fri = sys.fri := rfl
        have hopE : (ofProof p).openingProof = ofFriProof p.openingProof := rfl
        have hactE : (ofProof p).active = p.active := rfl
        have hbo := openingClaims_bounds sys p ch.zeta hsys hsh
        have hocCast : openingClaims (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) sys p ch.zeta = openingClaims sys p ch.zeta := rfl
        have hzCast : zetaOk (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) p ch.zeta = zetaOk p ch.zeta := rfl
        have hcCast : constraintsOk (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) sys p lc.1 lc.2.1 acc.2 ch.alpha ch.zeta =
            constraintsOk sys p lc.1 lc.2.1 acc.2 ch.alpha ch.zeta := rfl
        have hvc : verifyClaimsFromTensorMultiArity32 ch.state sys.fri
            ((openingClaims sys p ch.zeta).map ofCommitmentOpening) (ofFriProof p.openingProof) =
            verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single ch.state sys.fri
              (openingClaims sys p ch.zeta) p.openingProof :=
          verifyClaimsFromTensorMultiArity32_eq ch.state sys.fri _ p.openingProof hbo.1 hbo.2 hsys.2.2.1
        rw [hfriE, hopE, hactE, hocCast, hzCast, hcCast,
          openingClaims32_eq sys p ch.zeta hsys, zetaOk32_eq, claimShape32_eq,
          tensorCapOk32_eq sys.fri _ hbo.1 hbo.2, hvc,
          activeIndices32_eq,
          constraintsOkLoop32_eq sys p lc.1 lc.2.1 acc.2 ch.alpha ch.zeta hsys _ 0 hkZip]
        rfl

/-! #### Key Wire Bounds & Top-Level `verifyEp1BalancedCompiled_eq` -/

private theorem uLEAux_lt :
    ∀ (n : Nat) (l : List UInt8) (v : Nat) (rest : List UInt8),
      Wire.uLEAux n l = some (v, rest) → v < 256 ^ n
  | 0, l, v, rest, h => by
    unfold Wire.uLEAux at h; injection h with h'; injection h' with hv _; subst hv; decide
  | n + 1, [], _, _, h => by unfold Wire.uLEAux at h; cases h
  | n + 1, b :: l, v, rest, h => by
    unfold Wire.uLEAux at h
    cases hr : Wire.uLEAux n l with
    | none => rw [hr] at h; cases h
    | some vr =>
      rcases vr with ⟨v0, r0⟩; rw [hr] at h; injection h with h'; injection h' with hv _
      have ih := uLEAux_lt n l v0 r0 hr
      have hb : b.toNat < 256 := b.toNat_lt
      rw [← hv, Nat.pow_succ]; omega

private theorem manyAux_size {α : Type} {d : Decoder α} :
    ∀ (n : Nat) (acc : Array α) (l : List UInt8) (arr : Array α) (rest : List UInt8),
      manyAux d n acc l = some (arr, rest) → arr.size = acc.size + n
  | 0, acc, _, arr, _, h => by
    unfold manyAux at h; injection h with h'; injection h' with ha _; subst ha; simp
  | n + 1, acc, l, arr, rest, h => by
    unfold manyAux at h
    cases hd : d l with
    | none => rw [hd] at h; cases h
    | some xr =>
      rcases xr with ⟨x, r1⟩; rw [hd] at h
      have ih := manyAux_size n (acc.push x) r1 arr rest h
      rw [Array.size_push] at ih; omega

private theorem keyCircuit_bounds (l : List UInt8) (c : KeyCircuit) (rest : List UInt8)
    (h : Wire.keyCircuit l = some (c, rest)) :
    CircuitSmall c.toCircuit := by
  unfold Wire.keyCircuit at h
  simp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h1 : Wire.u16 l with | none => rw [h1] at h; cases h | some p1 =>
  rcases p1 with ⟨mw, r1⟩; rw [h1] at h; dsimp only at h
  cases h2 : Wire.u16 r1 with | none => rw [h2] at h; cases h | some p2 =>
  rcases p2 with ⟨pw, r2⟩; rw [h2] at h; dsimp only at h
  cases h3 : Wire.u32 r2 with | none => rw [h3] at h; cases h | some p3 =>
  rcases p3 with ⟨ph, r3⟩; rw [h3] at h; dsimp only at h
  cases h4 : Wire.u16 r3 with | none => rw [h4] at h; cases h | some p4 =>
  rcases p4 with ⟨md, r4⟩; rw [h4] at h; dsimp only at h
  cases h5 : Wire.u8 r4 with | none => rw [h5] at h; cases h | some p5 =>
  rcases p5 with ⟨lgs, r5⟩; rw [h5] at h; dsimp only at h
  cases h6 : Wire.u16 r5 with | none => rw [h6] at h; cases h | some p6 =>
  rcases p6 with ⟨nc, r6⟩; rw [h6] at h; dsimp only at h
  cases h7 : Wire.u16 r6 with | none => rw [h7] at h; cases h | some p7 =>
  rcases p7 with ⟨lpl, r7⟩; rw [h7] at h; dsimp only at h
  cases h8 : many Wire.node nc r7 with | none => rw [h8] at h; cases h | some p8 =>
  rcases p8 with ⟨nds, r8⟩; rw [h8] at h; dsimp only at h
  cases h9 : Wire.u16 r8 with | none => rw [h9] at h; cases h | some p9 =>
  rcases p9 with ⟨zc, r9⟩; rw [h9] at h; dsimp only at h
  cases h10 : many Wire.u16 zc r9 with | none => rw [h10] at h; cases h | some p10 =>
  rcases p10 with ⟨zs, r10⟩; rw [h10] at h; dsimp only at h
  cases h11 : Wire.u16 r10 with | none => rw [h11] at h; cases h | some p11 =>
  rcases p11 with ⟨lc, r11⟩; rw [h11] at h; dsimp only at h
  cases h12 : many Wire.lookup lc r11 with | none => rw [h12] at h; cases h | some p12 =>
  rcases p12 with ⟨lks, r12⟩; rw [h12] at h; dsimp only at h
  injection h with h'; injection h' with hc _; subst hc
  have hmw : mw < 2 ^ 16 := uLEAux_lt 2 _ _ _ h1
  have hpw : pw < 2 ^ 16 := uLEAux_lt 2 _ _ _ h2
  have hph : ph < 2 ^ 32 := uLEAux_lt 4 _ _ _ h3
  have hmd : md < 2 ^ 16 := uLEAux_lt 2 _ _ _ h4
  have hlgs : lgs < 2 ^ 8 := uLEAux_lt 1 _ _ _ h5
  have hzc : zc < 2 ^ 16 := uLEAux_lt 2 _ _ _ h9
  have hlc : lc < 2 ^ 16 := uLEAux_lt 2 _ _ _ h11
  have hzs : zs.size = zc := by have := manyAux_size zc #[] r9 zs r10 h10; simpa using this
  have hlks : lks.size = lc := by have := manyAux_size lc #[] r11 lks r12 h12; simpa using this
  let kc : KeyCircuit := ⟨mw, pw, ph, md, lgs, lpl, ⟨nds, zs, lks⟩⟩
  have hgrp : kc.lookupGroups ≤ lc + 1 := by
    unfold kc KeyCircuit.lookupGroups
    dsimp only
    rw [hlks]
    have hdiv : (lc + max lgs 1 - 1) / max lgs 1 ≤ lc + 1 := by
      have hk1 : 1 ≤ max lgs 1 := Nat.le_max_right _ _
      have hmul : lc + max lgs 1 - 1 ≤ max lgs 1 * (lc + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have hlc' : lc ≤ max lgs 1 * lc := Nat.le_mul_of_pos_left lc (by omega)
        omega
      exact Nat.div_le_of_le_mul hmul
    omega
  refine ⟨hmw, hpw, hph, hmd, hlgs, ?_, ?_⟩
  · change kc.lookupGroups * 3 < 2 ^ 32; omega
  · change zs.size + kc.lookupGroups * 3 < 2 ^ 32; rw [hzs]; omega

theorem key_toSystem_spec {k : Key} {sys : System Goldilocks Digest}
    (h : k.toSystem = some sys) :
    k.params.stage1Pinning = false ∧
    k.params.capHeight = 0 ∧
    sys.circuits = k.circuits.map KeyCircuit.toCircuit ∧
    sys.fri = k.params.toFriParams ∧
    sys.maxLogDegree = unpinnedMaxLogLdeHeight - k.params.logBlowup := by
  unfold Key.toSystem Key.buildSystem at h
  by_cases hsp : k.params.stage1Pinning = true
  · simp [hsp] at h
  · have hspF : k.params.stage1Pinning = false := Bool.eq_false_iff.mpr hsp
    simp only [hspF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hch : (k.params.capHeight != 0) = true
    · simp [hch] at h
    · have hchF : (k.params.capHeight != 0) = false := Bool.eq_false_iff.mpr hch
      simp only [hchF, Bool.false_eq_true, ↓reduceIte] at h
      have hcap0 : k.params.capHeight = 0 := by
        cases hc0 : k.params.capHeight with
        | zero => rfl
        | succ _ => rw [hc0] at hchF; cases hchF
      cases hpc : k.preprocessedCommit with
      | none =>
        simp only [hpc, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨hspF, hcap0, rfl, rfl, rfl⟩
      | some cap =>
        simp only [hpc] at h
        cases htl : cap.toList with
        | nil => simp [htl] at h
        | cons d rest =>
          cases rest with
          | nil =>
            simp only [htl, Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨hspF, hcap0, rfl, rfl, rfl⟩
          | cons _ _ => simp [htl] at h

theorem key_run_systemSmall (bs : ByteArray) (k : Key) (sys : System Goldilocks Digest)
    (hk : Decoder.run Wire.key bs = some k)
    (hlb : 1 ≤ k.params.logBlowup)
    (hmla : k.params.maxLogArity < 2 ^ 64)
    (hsys : k.toSystem = some sys) :
    SystemSmall sys := by
  have hkb : k.circuits.size < 2 ^ 16 ∧ ∀ c ∈ k.circuits.toList, CircuitSmall c.toCircuit := by
    unfold Decoder.run Decoder.runList Wire.key at hk
    simp only [bind, Decoder.bind, Decoder.ensure, pure, Decoder.pure] at hk
    cases h1 : Wire.u16 bs.data.toList with | none => rw [h1] at hk; cases hk | some p1 =>
    rcases p1 with ⟨v1, r1⟩; rw [h1] at hk; dsimp only at hk
    by_cases e1 : (v1 == keyVersion) = true
    · simp only [e1, ↓reduceIte] at hk
      cases h2 : Wire.u16 r1 with | none => rw [h2] at hk; cases hk | some p2 =>
      rcases p2 with ⟨v2, r2⟩; rw [h2] at hk; dsimp only at hk
      by_cases e2 : (v2 == 3) = true
      · simp only [e2, ↓reduceIte] at hk
        cases h3 : Wire.u16 r2 with | none => rw [h3] at hk; cases hk | some p3 =>
        rcases p3 with ⟨v3, r3⟩; rw [h3] at hk; dsimp only at hk
        by_cases e3 : (v3 == 1) = true
        · simp only [e3, ↓reduceIte] at hk
          cases h4 : Wire.digest r3 with | none => rw [h4] at hk; cases hk | some p4 =>
          rcases p4 with ⟨_, r4⟩; rw [h4] at hk; dsimp only at hk
          cases h5 : Wire.keyParams r4 with | none => rw [h5] at hk; cases hk | some p5 =>
          rcases p5 with ⟨_, r5⟩; rw [h5] at hk; dsimp only at hk
          cases h6 : Wire.u16 r5 with | none => rw [h6] at hk; cases hk | some p6 =>
          rcases p6 with ⟨n, r6⟩; rw [h6] at hk; dsimp only at hk
          cases h7 : many Wire.keyCircuit n r6 with | none => rw [h7] at hk; cases hk | some p7 =>
          rcases p7 with ⟨cs, r7⟩; rw [h7] at hk; dsimp only at hk
          cases h8 : Wire.keyCommit r7 with | none => rw [h8] at hk; cases hk | some p8 =>
          rcases p8 with ⟨_, r8⟩; rw [h8] at hk; dsimp only at hk
          cases h9 : many Wire.prepIndex n r8 with | none => rw [h9] at hk; cases hk | some p9 =>
          rcases p9 with ⟨_, r9⟩; rw [h9] at hk; dsimp only at hk
          cases hr9 : r9 with
          | cons _ _ => rw [hr9] at hk; cases hk
          | nil =>
            rw [hr9] at hk; simp at hk; subst hk
            have hn : n < 2 ^ 16 := uLEAux_lt 2 _ _ _ h6
            have hsz : cs.size = n := by have := manyAux_size n #[] r6 cs r7 h7; simpa using this
            refine ⟨by dsimp only; omega,
              manyAux_prop (fun l c r hc => keyCircuit_bounds l c r hc) n #[] r6 cs r7 (by simp) h7⟩
        · simp [e3] at hk
      · simp [e2] at hk
    · simp [e1] at hk
  have ⟨_, _, hcircs, hfri, hmld⟩ := key_toSystem_spec hsys
  refine ⟨by rw [hcircs, Array.size_map]; exact hkb.1,
    by rw [hmld]; unfold unpinnedMaxLogLdeHeight; omega,
    by rw [hfri]; exact hmla, ?_⟩
  intro c hc
  rw [hcircs, Array.toList_map, List.mem_map] at hc
  rcases hc with ⟨kc, hkc, rfl⟩
  exact hkb.2 kc hkc

theorem keyParamsBeq_eq_true_iff (a b : KeyParams) :
    keyParamsBeq a b = true ↔ a = b := by
  cases a; cases b
  unfold keyParamsBeq
  simp only [Bool.and_eq_true, beq_iff_eq, KeyParams.mk.injEq]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

theorem allClaimsLenLe_eq (claims : Array (Array Goldilocks)) (maxLen : Nat) :
    allClaimsLenLe (claims.map (Array.map ofG)) maxLen 0 claims.size =
      claims.all (fun c => decide (c.size ≤ maxLen)) :=
  allArrayLoop_eq claims (fun c => decide (c.size ≤ maxLen))
    (allClaimsLenLe (claims.map (Array.map ofG)) maxLen)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold allClaimsLenLe
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
      by_cases hle : claims[i].size ≤ maxLen
      · simp [hle]
      · simp [hle])

theorem allZeroF32Loop_eq (xs : Array Goldilocks) :
    allZeroF32Loop (xs.map ofG) 0 xs.size = xs.all (· == 0) :=
  allArrayLoop_eq xs (· == 0) (allZeroF32Loop (xs.map ofG))
    (fun _ => rfl) (fun i rem hi => by
      have hiM : i < (xs.map ofG).size := by simpa using hi
      conv => lhs; unfold allZeroF32Loop
      simp only [hiM, ↓reduceDIte, Array.getElem_map, ← ofG_zero, F32.beq_ofG]
      cases (xs[i] == 0) <;> rfl)

theorem verifyCompactBalanced32_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactBalanced32 vkBytes claimsBytes compactBytes =
      Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced" vkBytes claimsBytes compactBytes := by
  unfold verifyCompactBalanced32 Ix.Cert.MultiStark.OuterCompact.outerAccepts
    Ix.Cert.MultiStark.OuterCompact.outerProfile Profile.verifyCompactSingleBytes decodeKey
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have ⟨hkey, hkeySmall⟩ := readKeyRaw32_eq vkBytes
  rw [hkey]
  cases hk : Decoder.run Wire.key vkBytes with
  | none => rfl
  | some k =>
    dsimp only [Option.map_some]
    have hkp : (ofKey k).params = k.params := rfl
    rw [hkp]
    cases hparB : keyParamsBeq k.params balancedKeyParams with
    | true =>
      have hpar : k.params = balancedKeyParams := (keyParamsBeq_eq_true_iff _ _).mp hparB
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsmall := hkeySmall k hk
      rw [keyCheck32_eq k hsmall]
      cases hkc : k.check with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [keyToSystem32_eq k]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          dsimp only [Option.map_some]
          have ⟨_, _, _, hfri, _⟩ := key_toSystem_spec hs
          rw [hpar] at hfri
          have hfriEq : sys.fri = FriParams.compact400KBBalanced := hfri
          simp only [hfriEq, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [decodeClaims32_eq, decodeCompactV6_32_eq k hsmall]
          cases hcl : Wire.decodeClaims claimsBytes with
          | none => rfl
          | some claims =>
            cases hp : Wire.decodeCompactV6 k.compactShape compactBytes with
            | none => rfl
            | some p =>
              dsimp only [Option.map_some]
              have hcpw : (ofProof p).openingProof.commitPowWitnesses =
                  p.openingProof.commitPowWitnesses.map ofG := rfl
              rw [hcpw]
              simp only [Array.size_map, allClaimsLenLe_eq, allZeroF32Loop_eq]
              unfold Profile.singleCheck Profile.preambleChecks Profile.powWitnessesCanonical
                Profile.verifySingle Profile.multiArity Profile.statementAdmitted
                Admissible.batchCoveredOk Admissible.preambleCoveredOk Wire.oneShardBatch
                Ix.Cert.MultiStark.OuterCompact.outerBounds FriParams.compact400KBBalanced
              simp only [← Array.all_toList, List.all_cons, List.all_nil, Bool.and_true,
                Bool.true_and, Bool.not_false, Bool.true_or, Bool.false_or, bne_self_eq_false]
              have hq28 : (28 != 0) = true := rfl
              have hma : decide (1 < 3) = true := rfl
              have h11 : decide (0 + 1 ≤ 1) = true := rfl
              have h00 : decide (0 ≤ 0) = true := rfl
              simp only [List.size_toArray, List.length_cons, List.length_nil, hq28, hma, h11, h00,
                Bool.true_or, Bool.and_true, Bool.true_and, ↓reduceIte]
              cases hcs1 : decide (claims.size ≤ 4) with
              | false => simp
              | true =>
                cases hcl64 : claims.toList.all (fun c => decide (c.size ≤ 64)) with
                | false => simp
                | true =>
                  simp only [Bool.true_and]
                  cases hcp : p.openingProof.commitPowWitnesses.toList.all (· == 0) with
                  | false => simp
                  | true =>
                    simp only [Bool.true_and]
                    have hsysSmall := key_run_systemSmall vkBytes k sys hk
                      (by rw [hpar]; decide) (by rw [hpar]; decide) hs
                    have hcsLt : claims.size < 2 ^ 64 := by
                      have := of_decide_eq_true hcs1; omega
                    have hclLt : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64 := by
                      intro cl hmem
                      rw [List.all_eq_true] at hcl64
                      have := of_decide_eq_true (hcl64 cl hmem); omega
                    rw [v6SingleInit32_eq]
                    exact verifyTensorMultiArity32_eq (v6SingleInit k) sys claims p hsysSmall hcsLt hclLt
    | false =>
      have hpar : k.params ≠ balancedKeyParams := fun heq => by
        have := (keyParamsBeq_eq_true_iff _ _).mpr heq; rw [hparB] at this; cases this
      simp only [Bool.not_false, ↓reduceIte]
      cases k.check with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          have hne : sys.fri ≠ FriParams.compact400KBBalanced := by
            intro heq
            apply hpar
            have ⟨hspF, hcap0, _, hfri, _⟩ := key_toSystem_spec hs
            rw [hfri] at heq
            cases hkp' : k.params with
            | mk lb ch lfp mla nq cpb qpb sp =>
              rw [hkp'] at hspF hcap0 heq
              dsimp only at hspF hcap0
              unfold KeyParams.toFriParams FriParams.compact400KBBalanced at heq
              injection heq with h1 h2 h3 h4 h5 h6
              subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
              subst hspF; subst hcap0; rfl
          dsimp only
          split
          · rfl
          · contradiction

end Proofs

/-- **Exact semantic equality theorem (Path 1A)**: `verifyEp1BalancedCompiled` accepts a framed
`(vkBytes, claimsBytes, compactBytes)` input if and only if the reference Lean specification
`verifyEp1BalancedSpec` (which delegates to `Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"`)
accepts the exact same input. -/
theorem verifyEp1BalancedCompiled_eq :
    ∀ bs : ByteArray, verifyEp1BalancedCompiled bs = verifyEp1BalancedSpec bs := by
  intro bs
  unfold verifyEp1BalancedCompiled verifyEp1BalancedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    exact verifyCompactBalanced32_eq vkBytes claimsBytes compactBytes

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_eq


end Ix.Cert.MultiStark.OuterCompiled
