import Ix.Cert.IxVMBridge.KeySem

set_option autoImplicit false

/-! # From the CertiFRI batch statement to the sharded Aiur statement

`Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase` gives, for an accepted batch, base-field
stage-1 tables `t q` (one per pair `q` of `shardPairs pre`) on which every zero of the key
vanishes, which agree with the stage-1 tuples `w` on the trace domain, whose fixed columns are
the fixed traces `T`, and whose lookup messages, together with the claims and messages of the
batch, are `Balanced` in the extension field `Fp3Model`.

Given the semantic link between the key and the lowered Aiur system (`KeyGraphSem`,
`FixedTableSem`), this file proves `LoweredSystemSatisfiedSharded` on the traces `shardTraces`
read off the tables:

* the AIR: the zeros of the key vanish on `tableRow`, so the lowered constraints vanish there;
  `tableRow` has the columns of `tableTrace` and trace-domain selectors that vanish on the same
  rows as the `0/1` selectors of `CircuitTrace.evalExpr`, and the lowered constraints are
  `SelectorGated`;
* the ledger: on the trace domain, the lookup messages of the key are a permutation of the
  images in `Fp3Model` of the lowered lookup messages of `tableTrace`; `Balanced` is invariant
  under permutation, so `trimmed_ledger_zero_of_balanced` gives the trimmed ledger of the
  base-field items, which is regrouped circuit by circuit;
* the fixed tables, from `FixedTableSem` and the fixed columns of the tables.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Aiur Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode)
open Aiur.Tiling.Grouped (allChips)
open Ix.Cert.MultiStark (Fp itemsLedger itemsLedger_append compiledCircuitItems
  itemsLedger_compiledCircuitItems trimmed_ledger_zero_of_balanced lowerFullSystem_wellStructured
  baseToFp)
open Polynomial

/-- The base field `Fp` inside `Fp3Model`. -/
local notation "ε" => Ix.Cert.MultiStark.K.embedHom

/-! ## Lists -/

section Lists

theorem getD_ofFn_zero {R : Type} [Zero R] {m : ℕ} (f : Fin m → R) (j : ℕ) :
    (Array.ofFn f).getD j 0 = if h : j < m then f ⟨j, h⟩ else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : j < m <;> simp [h]

theorem flatMap_append_perm {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g)
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((flatMap_append_perm f g xs).append_left (g x)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem zipIdx_flatMap_fst {α β : Type} (f : α → List β) :
    ∀ (l : List α) (n : ℕ), (l.zipIdx n).flatMap (fun e => f e.1) = l.flatMap f
  | [], _ => rfl
  | x :: xs, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, zipIdx_flatMap_fst f xs (n + 1)]

theorem flatMap_map_eq {α β γ : Type} (f : α → β) (g : β → List γ) :
    ∀ l : List α, (l.map f).flatMap g = l.flatMap fun a => g (f a)
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, flatMap_map_eq f g xs]

theorem flatMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → List γ) :
    ∀ l : List α, (l.flatMap f).flatMap g = l.flatMap fun a => (f a).flatMap g
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, flatMap_flatMap_eq f g xs]

theorem balanced_of_perm {K : Type} [Field K] [DecidableEq K] {l l' : List (K × List K)}
    (hp : l.Perm l') (h : Cryptix.CertiFRI.Stark.Model.Balanced l) :
    Cryptix.CertiFRI.Stark.Model.Balanced l' := by
  unfold Cryptix.CertiFRI.Stark.Model.Balanced at h ⊢
  intro p
  rw [← ((hp.filter _).map Prod.fst).sum_eq]
  exact h p

theorem itemsLedger_cons {G : Type} [Field G] (a : G × List G) (l : List (G × List G)) :
    itemsLedger (a :: l) = Finsupp.single a.2 a.1 + itemsLedger l := by
  simp [itemsLedger]

theorem itemsLedger_nil {G : Type} [Field G] : itemsLedger ([] : List (G × List G)) = 0 := by
  simp [itemsLedger]

theorem itemsLedger_flatMap {G Q : Type} [Field G] (f : Q → List (G × List G)) :
    ∀ l : List Q, itemsLedger (l.flatMap f) = (l.map fun q => itemsLedger (f q)).sum
  | [] => by simp [itemsLedger]
  | q :: l => by
    rw [List.flatMap_cons, itemsLedger_append, itemsLedger_flatMap f l, List.map_cons,
      List.sum_cons]

theorem sum_range_ite_eq {M : Type} [AddCommMonoid M] (a : ℕ) (x : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map fun ci => if (a == ci) = true then x ci else 0).sum =
      if a < n then x a else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite_eq a x n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, beq_iff_eq]
    by_cases h1 : a < n
    · simp [h1, show a < n + 1 by omega, show a ≠ n by omega]
    · by_cases h2 : a = n
      · subst h2
        simp
      · simp [h1, h2, show ¬ a < n + 1 by omega]

/-- Summing over a list of keyed items is summing, key by key below `n`, over the items with
that key, when the items with a key `≥ n` contribute zero. -/
theorem sum_regroup {Q M : Type} [AddCommMonoid M] (κ : Q → ℕ) (n : ℕ) (G : ℕ → Q → M) :
    ∀ l : List Q, (l.map fun q => if κ q < n then G (κ q) q else 0).sum =
      ((List.range n).map fun ci => ((l.filter fun q => κ q == ci).map (G ci)).sum).sum
  | [] => by simp
  | q :: l => by
    have hstep : ∀ ci, (((q :: l).filter fun q => κ q == ci).map (G ci)).sum =
        (if (κ q == ci) = true then G ci q else 0) +
          ((l.filter fun q => κ q == ci).map (G ci)).sum := by
      intro ci
      by_cases hc : κ q = ci
      · simp [hc]
      · simp [hc]
    rw [List.map_cons, List.sum_cons, sum_regroup κ n G l, List.map_congr_left fun ci _ => hstep ci,
      List.sum_map_add, sum_range_ite_eq (κ q) (fun ci => G ci q) n]

end Lists

/-! ## Field facts -/

section FieldFacts

theorem toModel_eq (x : Goldilocks) :
    GoldilocksExt3.starkModel.base.toModel x = ε (Goldilocks.toZMod x) := rfl

theorem map_toModel (l : List Goldilocks) :
    l.map GoldilocksExt3.starkModel.base.toModel = (l.map baseToFp).map ε := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ List.cons rfl ih

theorem two_pow_ne_zero_Fp (k : ℕ) : ((2 ^ k : ℕ) : Fp) ≠ 0 := by
  have h2 : (2 : Fp) ≠ 0 := by
    intro h
    apply Fp3Model.two_ne_zero
    have h' := congrArg ε h
    rwa [map_ofNat, map_zero] at h'
  push_cast
  exact pow_ne_zero _ h2

theorem trans_selector_zero_iff {L : Type} [Field L] {n : ℕ} {g : L} (hg : IsPrimitiveRoot g n)
    {r : ℕ} (hr : r < n) : g ^ r - g⁻¹ = 0 ↔ ¬ (r + 1 < n) := by
  have hgne : g ≠ 0 := hg.ne_zero (by omega)
  rw [sub_eq_zero]
  constructor
  · intro heq hlt
    have h1 : g ^ (r + 1) = 1 := by rw [pow_succ, heq, inv_mul_cancel₀ hgne]
    exact hg.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hlt h1
  · intro hnlt
    have heq : r + 1 = n := by omega
    have h1 : g ^ r * g = 1 := by rw [← pow_succ, heq, hg.pow_eq_one]
    exact eq_inv_of_mul_eq_one_left h1

end FieldFacts

/-! ## One table -/

section Table

theorem tableTrace_height (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) (k : ℕ)
    (tt : ℕ → ℕ → Goldilocks) : (tableTrace kc k tt).height = 2 ^ k := rfl

theorem tableTrace_mainRow_lt {kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks} {k : ℕ}
    {tt : ℕ → ℕ → Goldilocks} {r j : ℕ} (hj : j < kc.mainWidth) :
    (tableTrace kc k tt).mainRow r j = baseToFp (tt r (kc.preprocessedWidth + j)) :=
  ite_eq_left hj

theorem tableTrace_mainRow_ge {kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks} {k : ℕ}
    {tt : ℕ → ℕ → Goldilocks} {r j : ℕ} (hj : ¬ j < kc.mainWidth) :
    (tableTrace kc k tt).mainRow r j = 0 :=
  ite_eq_right hj

theorem tableTrace_prepRow_lt {kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks} {k : ℕ}
    {tt : ℕ → ℕ → Goldilocks} {r j : ℕ} (hj : j < kc.preprocessedWidth) :
    (tableTrace kc k tt).prepRow r j = baseToFp (tt r j) :=
  ite_eq_left hj

theorem tableTrace_prepRow_ge {kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks} {k : ℕ}
    {tt : ℕ → ℕ → Goldilocks} {r j : ℕ} (hj : ¬ j < kc.preprocessedWidth) :
    (tableTrace kc k tt).prepRow r j = 0 :=
  ite_eq_right hj

/-- On row `r < 2 ^ k`, the main, next-main and fixed values of `tableRow` are the columns of
`tableTrace`. -/
theorem tableRow_agree (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) (k : ℕ)
    (tt : ℕ → ℕ → Goldilocks) {r : ℕ} (hr : r < 2 ^ k) :
    (∀ j, ((tableRow kc Goldilocks.toZMod k tt r).main.getD j 0 : Fp) =
      (tableTrace kc k tt).mainRow r j) ∧
    (∀ j, ((tableRow kc Goldilocks.toZMod k tt r).mainNext.getD j 0 : Fp) =
      (tableTrace kc k tt).nextRow r j) ∧
    (∀ j, ((tableRow kc Goldilocks.toZMod k tt r).preprocessed.getD j 0 : Fp) =
      (tableTrace kc k tt).prepRow r j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · (simp only [tableRow, tableTrace, getD_ofFn_zero, dite_eq_ite]; rfl)
  · have hnext : (tableTrace kc k tt).nextRow r j =
        (tableTrace kc k tt).mainRow ((r + 1) % 2 ^ k) j := by
      unfold CircuitTrace.nextRow
      rw [tableTrace_height]
      by_cases h : r + 1 < 2 ^ k
      · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
      · have he : r + 1 = 2 ^ k := by omega
        rw [ite_eq_right h, he, Nat.mod_self]
    rw [hnext]
    (simp only [tableRow, tableTrace, getD_ofFn_zero, dite_eq_ite]; rfl)
  · (simp only [tableRow, tableTrace, getD_ofFn_zero, dite_eq_ite]; rfl)

/-- **The AIR on one table.** If every zero of the key circuit vanishes on every row of the table
`tt` of `2 ^ k` rows, every constraint of the lowered circuit holds on every row of its
`tableTrace`. -/
theorem tableTrace_airSatisfied
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {lowered : List (CompiledCircuit Fp)}
    (hsem : KeyGraphSem sys lowered) (hws : ∀ c ∈ lowered, c.WellStructured)
    {ci : ℕ} (hci : ci < lowered.length) {k : ℕ}
    (hk : k ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) (tt : ℕ → ℕ → Goldilocks)
    (hz : ∀ r < 2 ^ k, ∀ z ∈ (sys.circuits.getD ci default).graph.zeros,
      (sweep Goldilocks.toZMod (sys.circuits.getD ci default).graph.nodes
        (tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r)).getD z 0 = 0) :
    CircuitAirSatisfied (lowered[ci]'hci) (tableTrace (sys.circuits.getD ci default) k tt) := by
  intro r hr e he
  have hr' : r < 2 ^ k := hr
  have hg : IsPrimitiveRoot (baseToFp (Goldilocks.twoAdicGenerator k)) (2 ^ k) :=
    goldilocks_twoAdicGenerator_isPrimitiveRoot k hk
  have hgne : baseToFp (Goldilocks.twoAdicGenerator k) ≠ 0 :=
    hg.ne_zero (by positivity)
  obtain ⟨hm, hn, hp⟩ := tableRow_agree (sys.circuits.getD ci default) k tt hr'
  have h0 := hsem.constraints ci hci (R := Fp) (RingHom.id Fp)
    (tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r)
    (fun z hz' => hz r hr' z hz') e he
  have h0' := (loweredExprVal_eq (RingHom.id Fp)
    (tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r) e
    (⇑(RingHom.id Fp) ∘ (tableTrace (sys.circuits.getD ci default) k tt).mainRow r)
    (⇑(RingHom.id Fp) ∘ (tableTrace (sys.circuits.getD ci default) k tt).nextRow r)
    (⇑(RingHom.id Fp) ∘ (tableTrace (sys.circuits.getD ci default) k tt).prepRow r)
    hm hn hp).symm.trans h0
  have hsF : ((tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r).isFirstRow : Fp)
      = 0 ↔ r ≠ 0 := by
    show (if r = 0 then ((2 ^ k : ℕ) : Fp) else 0) = 0 ↔ r ≠ 0
    by_cases h : r = 0
    · rw [ite_eq_left h]
      exact ⟨fun h' => absurd h' (two_pow_ne_zero_Fp k), fun h' => absurd h h'⟩
    · rw [ite_eq_right h]
      exact ⟨fun _ => h, fun _ => rfl⟩
  have hsL : ((tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r).isLastRow : Fp)
      = 0 ↔ r + 1 ≠ 2 ^ k := by
    show (if r + 1 = 2 ^ k then ((2 ^ k : ℕ) : Fp) *
        baseToFp (Goldilocks.twoAdicGenerator k) else 0) = 0 ↔ r + 1 ≠ 2 ^ k
    by_cases h : r + 1 = 2 ^ k
    · rw [ite_eq_left h]
      exact ⟨fun h' => absurd h' (mul_ne_zero (two_pow_ne_zero_Fp k) hgne),
        fun h' => absurd h h'⟩
    · rw [ite_eq_right h]
      exact ⟨fun _ => h, fun _ => rfl⟩
  have hsT : ((tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r).isTransition :
      Fp) = 0 ↔ ¬ (r + 1 < 2 ^ k) := by
    show baseToFp (Goldilocks.twoAdicGenerator k) ^ r - baseToFp (Goldilocks.twoAdicGenerator k)⁻¹
      = 0 ↔ ¬ (r + 1 < 2 ^ k)
    have hinv : baseToFp (Goldilocks.twoAdicGenerator k)⁻¹ =
        (baseToFp (Goldilocks.twoAdicGenerator k))⁻¹ :=
      Goldilocks.toZMod_inv _
    rw [hinv]
    exact trans_selector_zero_iff hg hr'
  have hsg : e.SelectorGated := (hws _ (List.getElem_mem hci)).1 e he
  exact (hsg.eval_map_zero_iff (RingHom.id Fp)
    ((tableTrace (sys.circuits.getD ci default) k tt).mainRow r)
    ((tableTrace (sys.circuits.getD ci default) k tt).nextRow r)
    ((tableTrace (sys.circuits.getD ci default) k tt).prepRow r) hsF hsL hsT).mp h0'

/-- On row `r < 2 ^ k` of the trace domain, the stage-1 row of a tuple `s` that takes the values
of the table `tt` has, in `Fp3Model`, the columns of `tableTrace`. -/
theorem colsPlainRow_agree {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    (logDegrees : Array ℕ) (p : ℕ × ℕ)
    (hk : logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → Fp3Model[X]) (tt : ℕ → ℕ → Goldilocks)
    (hs : ∀ r < 2 ^ logDegrees.getD p.2 0, ∀ i : Fin (w1 (sys.circuits.getD p.1 default)),
      (s i).eval (GoldilocksExt3.starkModel.gen (logDegrees.getD p.2 0) ^ r) =
        GoldilocksExt3.starkModel.base.toModel (tt r i))
    {r : ℕ} (hr : r < 2 ^ logDegrees.getD p.2 0) :
    (∀ j, (colsPlainRow GoldilocksExt3.starkModel sys logDegrees p
        (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r).main.getD j 0 =
      ε ((tableTrace (sys.circuits.getD p.1 default) (logDegrees.getD p.2 0)
        tt).mainRow r j)) ∧
    (∀ j, (colsPlainRow GoldilocksExt3.starkModel sys logDegrees p
        (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r).mainNext.getD j 0 =
      ε ((tableTrace (sys.circuits.getD p.1 default) (logDegrees.getD p.2 0)
        tt).nextRow r j)) ∧
    (∀ j, (colsPlainRow GoldilocksExt3.starkModel sys logDegrees p
        (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r).preprocessed.getD j 0 =
      ε ((tableTrace (sys.circuits.getD p.1 default) (logDegrees.getD p.2 0)
        tt).prepRow r j)) := by
  set k := logDegrees.getD p.2 0 with hkdef
  have hg : IsPrimitiveRoot (GoldilocksExt3.starkModel.gen k) (2 ^ k) :=
    GoldilocksExt3.starkModel.generator k hk
  have hmainAt : ∀ r' < 2 ^ k, ∀ j,
      ((colsOfTuple (sys.circuits.getD p.1 default) 0 s).main j).eval
        (GoldilocksExt3.starkModel.gen k ^ r') =
        ε ((tableTrace (sys.circuits.getD p.1 default) k tt).mainRow r' j) := by
    intro r' hr' j
    simp only [colsOfTuple]
    by_cases hj : j < (sys.circuits.getD p.1 default).mainWidth
    · have hlt : (sys.circuits.getD p.1 default).preprocessedWidth + j <
          w1 (sys.circuits.getD p.1 default) := by unfold w1; omega
      rw [ite_eq_left hj, tupleAt, dite_eq_left hlt, tableTrace_mainRow_lt hj]
      exact hs r' hr' ⟨_, hlt⟩
    · rw [ite_eq_right hj, Polynomial.eval_zero, tableTrace_mainRow_ge hj, map_zero]
  have hpreAt : ∀ r' < 2 ^ k, ∀ j,
      ((colsOfTuple (sys.circuits.getD p.1 default) 0 s).pre j).eval
        (GoldilocksExt3.starkModel.gen k ^ r') =
        ε ((tableTrace (sys.circuits.getD p.1 default) k tt).prepRow r' j) := by
    intro r' hr' j
    simp only [colsOfTuple]
    by_cases hj : j < (sys.circuits.getD p.1 default).preprocessedWidth
    · have hlt : j < w1 (sys.circuits.getD p.1 default) := by unfold w1; omega
      rw [ite_eq_left hj, tupleAt, dite_eq_left hlt, tableTrace_prepRow_lt hj]
      exact hs r' hr' ⟨_, hlt⟩
    · rw [ite_eq_right hj, Polynomial.eval_zero, tableTrace_prepRow_ge hj, map_zero]
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [colsPlainRow, pointRow, getD_ofFn_zero, ← hkdef]
    by_cases hj : j < (sys.circuits.getD p.1 default).mainWidth
    · rw [dite_eq_left hj]
      exact hmainAt r hr j
    · rw [dite_eq_right hj]
      rw [tableTrace_mainRow_ge hj, map_zero]
  · simp only [colsPlainRow, pointRow, getD_ofFn_zero, ← hkdef]
    have hnext : (tableTrace (sys.circuits.getD p.1 default) k tt).nextRow r j =
        (tableTrace (sys.circuits.getD p.1 default) k tt).mainRow ((r + 1) % 2 ^ k) j := by
      unfold CircuitTrace.nextRow
      rw [tableTrace_height]
      by_cases h : r + 1 < 2 ^ k
      · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
      · have he : r + 1 = 2 ^ k := by omega
        rw [ite_eq_right h, he, Nat.mod_self]
    have hpt : GoldilocksExt3.starkModel.gen k ^ r * GoldilocksExt3.starkModel.gen k =
        GoldilocksExt3.starkModel.gen k ^ ((r + 1) % 2 ^ k) := by
      rw [← pow_succ]
      by_cases h : r + 1 < 2 ^ k
      · rw [Nat.mod_eq_of_lt h]
      · have he : r + 1 = 2 ^ k := by omega
        rw [he, Nat.mod_self, hg.pow_eq_one, pow_zero]
    rw [hnext]
    by_cases hj : j < (sys.circuits.getD p.1 default).mainWidth
    · rw [dite_eq_left hj, hpt]
      exact hmainAt _ (Nat.mod_lt _ (by positivity)) j
    · rw [dite_eq_right hj, tableTrace_mainRow_ge hj, map_zero]
  · simp only [colsPlainRow, pointRow, getD_ofFn_zero, ← hkdef]
    by_cases hj : j < (sys.circuits.getD p.1 default).preprocessedWidth
    · rw [dite_eq_left hj]
      exact hpreAt r hr j
    · rw [dite_eq_right hj, tableTrace_prepRow_ge hj, map_zero]

/-- **The lookup messages of one table.** For a circuit of the key whose lowered counterpart is
`lowered[p.1]`, the messages the key sends on the trace domain, read off a stage-1 tuple `s`
taking the values of the table `tt`, are a permutation of the images in `Fp3Model` of the
lowered lookup messages of `tableTrace`. -/
theorem stage1Items_perm
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {lowered : List (CompiledCircuit Fp)}
    (hsem : KeyGraphSem sys lowered) (hws : ∀ c ∈ lowered, c.WellStructured)
    (hdr : ShardHeader Goldilocks Digest) (p : ℕ × ℕ) (hci : p.1 < lowered.length)
    (hk : hdr.logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → Fp3Model[X]) (tt : ℕ → ℕ → Goldilocks)
    (hs : ∀ r < 2 ^ hdr.logDegrees.getD p.2 0, ∀ i : Fin (w1 (sys.circuits.getD p.1 default)),
      (s i).eval (GoldilocksExt3.starkModel.gen (hdr.logDegrees.getD p.2 0) ^ r) =
        GoldilocksExt3.starkModel.base.toModel (tt r i)) :
    (stage1Items GoldilocksExt3.starkModel sys hdr p s).Perm
      ((compiledCircuitItems (lowered[p.1]'hci)
        (tableTrace (sys.circuits.getD p.1 default) (hdr.logDegrees.getD p.2 0) tt)).map
        fun it => (ε it.1, it.2.map ε)) := by
  unfold stage1Items colsItems circuitItems compiledCircuitItems
  rw [List.map_flatMap]
  refine List.Perm.flatMap_left _ fun r hr => ?_
  have hr' : r < 2 ^ hdr.logDegrees.getD p.2 0 := List.mem_range.mp hr
  obtain ⟨hm, hn, hp⟩ := colsPlainRow_agree hdr.logDegrees p hk s tt hs hr'
  have hperm := hsem.lookups p.1 hci (R := Fp3Model) ε
    (colsPlainRow GoldilocksExt3.starkModel sys hdr.logDegrees p
      (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r)
  refine hperm.trans (List.Perm.of_eq ?_)
  have hval : ∀ e : AirExpr Fp, e.SelectorFree →
      loweredExprVal ε (colsPlainRow GoldilocksExt3.starkModel sys hdr.logDegrees p
        (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r) e =
        ε ((tableTrace (sys.circuits.getD p.1 default) (hdr.logDegrees.getD p.2 0) tt).evalExpr
          r e) := by
    intro e he
    rw [loweredExprVal_eq ε _ e
      (⇑ε ∘ (tableTrace (sys.circuits.getD p.1 default) (hdr.logDegrees.getD p.2 0) tt).mainRow r)
      (⇑ε ∘ (tableTrace (sys.circuits.getD p.1 default) (hdr.logDegrees.getD p.2 0) tt).nextRow r)
      (⇑ε ∘ (tableTrace (sys.circuits.getD p.1 default) (hdr.logDegrees.getD p.2 0) tt).prepRow r)
      hm hn hp]
    unfold CircuitTrace.evalExpr
    exact he.eval_map_eq ε _ _ _ _ _ _ _ _ _
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  obtain ⟨hmSF, hargsSF⟩ := (hws _ (List.getElem_mem hci)).2 l hl
  simp only [Function.comp_apply, Prod.mk.injEq]
  refine ⟨hval _ hmSF, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left fun a ha => hval a (hargsSF a ha)

end Table

/-! ## The batch -/

section Batch

theorem batchItemsJ_perm (pre : BatchPreamble Goldilocks Digest)
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    (w : Selection (K := Fp3Model) sys) :
    (batchItemsJ GoldilocksExt3.starkModel sys pre w).Perm
      ((pre.headers.toList.flatMap fun (h : ShardHeader Goldilocks Digest) =>
        claimItems GoldilocksExt3.starkModel h.claims) ++
        ((shardPairs pre).flatMap fun q =>
          stage1Items GoldilocksExt3.starkModel sys q.2.1 q.2.2 (w q.1 q.2.2)) ++
        msgItems GoldilocksExt3.starkModel pre) := by
  unfold batchItemsJ
  refine List.Perm.append_right _ ((flatMap_append_perm _ _ _).trans (List.Perm.of_eq ?_))
  congr 1
  · exact zipIdx_flatMap_fst (fun (h : ShardHeader Goldilocks Digest) =>
        claimItems GoldilocksExt3.starkModel h.claims) _ 0
  · unfold shardPairs
    rw [flatMap_flatMap_eq]
    apply List.flatMap_congr
    intro e _
    rw [flatMap_map_eq]

theorem claimItems_all (pre : BatchPreamble Goldilocks Digest) :
    (pre.headers.toList.flatMap fun (h : ShardHeader Goldilocks Digest) =>
        claimItems GoldilocksExt3.starkModel h.claims) =
      (batchClaimsFp pre).map fun c => ((1 : Fp3Model), c.map ε) := by
  unfold claimItems batchClaimsFp
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro h _
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact Prod.ext rfl (map_toModel _)

theorem msgItems_eq (pre : BatchPreamble Goldilocks Digest) :
    msgItems GoldilocksExt3.starkModel pre =
      (msgItemsFp pre).map fun it => (ε it.1, it.2.map ε) := by
  unfold msgItems msgItemsFp
  rw [List.map_map]
  apply List.map_congr_left
  intro m _
  exact Prod.ext rfl (map_toModel _)

end Batch

/-! ## The adapter -/

/-- **An accepted batch satisfies the sharded lowered Aiur system.** From the base-field batch
statement of CertiFRI, the semantic link between the key and the lowering (`KeyGraphSem`,
`FixedTableSem`), the trace heights and two-adicity checked by the verifier, a single claim
equal up to trailing zeros to the encoded root, and the chip and boundary side conditions, the
traces read off the stage-1 tables (`shardTraces`) satisfy `LoweredSystemSatisfiedSharded` with
the messages of the batch as boundary ledger. -/
theorem loweredSystemSatisfiedSharded_of_fieldPlainBase
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Aiur.Circuit.Message Fp)
    (hsem : KeyGraphSem sys (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout))
    (hfix : FixedTableSem sys T source callableId (lowerPlanFunctionsOrdered callableId plan).length
      (lowerFixedTables (F := Fp) fixedMaps logBlowup))
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
       2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {claim : List Fp} (hclaims : batchClaimsFp pre = [claim])
    (htrim : trimZeros claim = trimZeros (encode callableId root))
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp))
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B
      pre) :
    ∃ t, LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root (msgLedger pre)
      (shardTraces sys pre t (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout).length) := by
  obtain ⟨w, t, hW, hT⟩ := h
  obtain ⟨-, heval, hfixcol, hzeros⟩ := hT
  obtain ⟨-, -, -, -, hbal⟩ := hW
  refine ⟨t, ?_⟩
  set L := lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
    romLayout with hL
  have hws : ∀ c ∈ L, c.WellStructured :=
    lowerFullSystem_wellStructured callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout
  /- The AIR. -/
  have hairOk : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) L
      (shardTraces sys pre t L.length) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [shardTraces], fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, shardTraces, List.getElem_map, List.getElem_range]
    intro tr htr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    obtain ⟨hqmem, hqci⟩ := List.mem_filter.mp hq
    have hci : q.2.2.1 = i := by simpa using hqci
    subst hci
    exact tableTrace_airSatisfied hsem hws h1 (htwo q hqmem) (t q)
      (fun r hr z hz => hzeros q hqmem r hr z hz)
  /- The fixed tables. -/
  have hlen : L.length = (lowerPlanFunctionsOrdered callableId plan).length +
      (lowerFixedTables (F := Fp) fixedMaps logBlowup).length +
      (lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout).length := by
    rw [hL, lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree
      romLayout]
    simp [Nat.add_assoc]
  have hfixed : FixedTablesValidSharded source callableId
      (lowerFixedTables (F := Fp) fixedMaps logBlowup)
      (tblShardsOf callableId plan fixedMaps logBlowup (shardTraces sys pre t L.length)) := by
    unfold FixedTablesValidSharded tblShardsOf
    rw [List.forall₂_iff_get]
    refine ⟨by simp [shardTraces, hlen]; omega, fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop, shardTraces,
      List.getElem_map, List.getElem_range]
    intro tr htr hpos
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    obtain ⟨hqmem, hqci⟩ := List.mem_filter.mp hq
    have hci : q.2.2.1 = (lowerPlanFunctionsOrdered callableId plan).length + i := by
      simpa using hqci
    obtain ⟨hsome, hph, H⟩ := hfix i h1 hpos
    rw [← hci] at hsome hph H ⊢
    have hheight : 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
      (hheights q hqmem).resolve_left (by omega)
    refine H _ hheight (fun r hr => funext fun j => ?_)
    unfold fixedRowFp
    by_cases hj : j < (sys.circuits.getD q.2.2.1 default).preprocessedWidth
    · rw [tableTrace_prepRow_lt hj, ite_eq_left hj, hfixcol q hqmem hsome r hr j hj]
    · rw [tableTrace_prepRow_ge hj, ite_eq_right hj]
  /- The ledger. -/
  let tr : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → CircuitTrace Fp := fun q =>
    tableTrace (sys.circuits.getD q.2.2.1 default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q)
  let stageBase : List (Fp × List Fp) := (shardPairs pre).flatMap fun q =>
    if hq : q.2.2.1 < L.length then compiledCircuitItems (L[q.2.2.1]'hq) (tr q) else []
  let allBase : List (Fp × List Fp) := ((1 : Fp), claim) :: (stageBase ++ msgItemsFp pre)
  have hstagePerm : ((shardPairs pre).flatMap fun q =>
      stage1Items GoldilocksExt3.starkModel sys q.2.1 q.2.2 (w q.1 q.2.2)).Perm
      (stageBase.map fun it => (ε it.1, it.2.map ε)) := by
    simp only [stageBase, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun q hq => ?_
    by_cases hci : q.2.2.1 < L.length
    · rw [dite_eq_left hci]
      exact stage1Items_perm hsem hws q.2.1 q.2.2 hci (htwo q hq) (w q.1 q.2.2) (t q)
        (heval q hq)
    · rw [dite_eq_right hci, List.map_nil]
      have hsz : sys.circuits.size ≤ q.2.2.1 := by rw [hsem.size_eq]; omega
      have hdef : sys.circuits.getD q.2.2.1 default = default := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsz, Option.getD_none]
      have hlk : (sys.circuits.getD q.2.2.1 default).graph.lookups = #[] := by
        rw [hdef]; rfl
      unfold stage1Items colsItems circuitItems
      simp only [hlk]
      simp
  have hbalBase : Cryptix.CertiFRI.Stark.Model.Balanced
      (allBase.map fun it => (ε it.1, it.2.map ε)) := by
    refine balanced_of_perm ?_ hbal
    refine (batchItemsJ_perm pre w).trans ?_
    rw [claimItems_all, hclaims, msgItems_eq]
    simp only [allBase, List.map_cons, List.map_append, map_one, List.map_nil, List.cons_append,
      List.nil_append]
    exact List.Perm.cons _ (hstagePerm.append_right _)
  have htrim0 := trimmed_ledger_zero_of_balanced ε allBase hbalBase
  have hstageLedger : itemsLedger stageBase =
      (List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum := by
    let G : ℕ → ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → Ledger Fp := fun ci q =>
      if hci : ci < L.length then
        circuitLedger (L[ci]'hci)
          (tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q))
      else 0
    have h1 : itemsLedger stageBase =
        ((shardPairs pre).map fun q => if q.2.2.1 < L.length then G q.2.2.1 q else 0).sum := by
      simp only [stageBase, itemsLedger_flatMap]
      congr 1
      apply List.map_congr_left
      intro q _
      by_cases hci : q.2.2.1 < L.length
      · simp only [dite_eq_left hci, ite_eq_left hci, G]
        exact itemsLedger_compiledCircuitItems _ _
      · simp only [dite_eq_right hci, ite_eq_right hci, itemsLedger_nil]
    have h2 : (List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum =
        ((List.range L.length).map fun ci =>
          (((shardPairs pre).filter fun q => q.2.2.1 == ci).map (G ci)).sum).sum := by
      congr 1
      apply List.ext_getElem
      · simp [shardTraces]
      · intro i _ hi2
        have hi : i < L.length := by simpa using hi2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, shardTraces,
          shardedLedger, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        simp only [Function.comp_apply, G, dite_eq_left hi]
    rw [h1, h2]
    exact sum_regroup (fun q => q.2.2.1) L.length G (shardPairs pre)
  have hallLedger : itemsLedger allBase =
      Finsupp.single claim 1 + (itemsLedger stageBase + msgLedger pre) := by
    simp only [allBase, itemsLedger_cons, itemsLedger_append, msgLedger]
  refine ⟨hairOk, hfixed, henables, hboundary, ?_⟩
  rw [hallLedger, hstageLedger, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, htrim] at htrim0
  show Finsupp.mapDomain trimZeros
    ((List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum +
      Finsupp.single (encode callableId root) 1 + msgLedger pre) = 0
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  convert htrim0 using 1
  abel

/-- **Vectorized companion of `loweredSystemSatisfiedSharded_of_fieldPlainBase`**:
from CertiFRI's base-field batch statement, `KeyGraphSem` against `lowerVectorizedFullSystem`,
and `FixedTableSem`, the sharded stage-1 traces satisfy `LoweredVectorizedSystemSatisfiedSharded`. -/
theorem loweredVectorizedSystemSatisfiedSharded_of_fieldPlainBase
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Aiur.Circuit.Message Fp)
    (hsem : KeyGraphSem sys (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps
      romWidths logBlowup segmented extDegree romLayout))
    (hfix : FixedTableSem sys T source callableId
      (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
      (lowerFixedTables (F := Fp) fixedMaps logBlowup))
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
       2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {claim : List Fp} (hclaims : batchClaimsFp pre = [claim])
    (htrim : trimZeros claim = trimZeros (encode callableId root))
    (henables : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp))
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B
      pre) :
    ∃ t, LoweredVectorizedSystemSatisfiedSharded callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root (msgLedger pre)
      (shardTraces sys pre t (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps
        romWidths logBlowup segmented extDegree romLayout).length) := by
  obtain ⟨w, t, hW, hT⟩ := h
  obtain ⟨-, heval, hfixcol, hzeros⟩ := hT
  obtain ⟨-, -, -, -, hbal⟩ := hW
  refine ⟨t, ?_⟩
  set L := Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup
    segmented extDegree romLayout with hL
  have hws : ∀ c ∈ L, c.WellStructured :=
    Ix.Cert.MultiStark.lowerVectorizedFullSystem_wellStructured callableId vplan fixedMaps romWidths
      logBlowup segmented extDegree romLayout
  have hairOk : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) L
      (shardTraces sys pre t L.length) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [shardTraces], fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, shardTraces, List.getElem_map, List.getElem_range]
    intro tr htr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    obtain ⟨hqmem, hqci⟩ := List.mem_filter.mp hq
    have hci : q.2.2.1 = i := by simpa using hqci
    subst hci
    exact tableTrace_airSatisfied hsem hws h1 (htwo q hqmem) (t q)
      (fun r hr z hz => hzeros q hqmem r hr z hz)
  have hlen : L.length =
      (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length +
      (lowerFixedTables (F := Fp) fixedMaps logBlowup).length +
      (lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout).length := by
    rw [hL]
    unfold Vectorize.lowerVectorizedFullSystem
    simp [Nat.add_assoc]
  have hfixed : FixedTablesValidSharded source callableId
      (lowerFixedTables (F := Fp) fixedMaps logBlowup)
      (vecTblShardsOf callableId vplan fixedMaps logBlowup (shardTraces sys pre t L.length)) := by
    unfold FixedTablesValidSharded vecTblShardsOf
    rw [List.forall₂_iff_get]
    refine ⟨by simp [shardTraces, hlen]; omega, fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop, shardTraces,
      List.getElem_map, List.getElem_range]
    intro tr htr hpos
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    obtain ⟨hqmem, hqci⟩ := List.mem_filter.mp hq
    have hci : q.2.2.1 =
        (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length + i := by
      simpa using hqci
    obtain ⟨hsome, hph, H⟩ := hfix i h1 hpos
    rw [← hci] at hsome hph H ⊢
    have hheight : 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
      (hheights q hqmem).resolve_left (by omega)
    refine H _ hheight (fun r hr => funext fun j => ?_)
    unfold fixedRowFp
    by_cases hj : j < (sys.circuits.getD q.2.2.1 default).preprocessedWidth
    · rw [tableTrace_prepRow_lt hj, ite_eq_left hj, hfixcol q hqmem hsome r hr j hj]
    · rw [tableTrace_prepRow_ge hj, ite_eq_right hj]
  let tr : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → CircuitTrace Fp := fun q =>
    tableTrace (sys.circuits.getD q.2.2.1 default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q)
  let stageBase : List (Fp × List Fp) := (shardPairs pre).flatMap fun q =>
    if hq : q.2.2.1 < L.length then compiledCircuitItems (L[q.2.2.1]'hq) (tr q) else []
  let allBase : List (Fp × List Fp) := ((1 : Fp), claim) :: (stageBase ++ msgItemsFp pre)
  have hstagePerm : ((shardPairs pre).flatMap fun q =>
      stage1Items GoldilocksExt3.starkModel sys q.2.1 q.2.2 (w q.1 q.2.2)).Perm
      (stageBase.map fun it => (ε it.1, it.2.map ε)) := by
    simp only [stageBase, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun q hq => ?_
    by_cases hci : q.2.2.1 < L.length
    · rw [dite_eq_left hci]
      exact stage1Items_perm hsem hws q.2.1 q.2.2 hci (htwo q hq) (w q.1 q.2.2) (t q)
        (heval q hq)
    · rw [dite_eq_right hci, List.map_nil]
      have hsz : sys.circuits.size ≤ q.2.2.1 := by rw [hsem.size_eq]; omega
      have hdef : sys.circuits.getD q.2.2.1 default = default := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsz, Option.getD_none]
      have hlk : (sys.circuits.getD q.2.2.1 default).graph.lookups = #[] := by
        rw [hdef]; rfl
      unfold stage1Items colsItems circuitItems
      simp only [hlk]
      simp
  have hbalBase : Cryptix.CertiFRI.Stark.Model.Balanced
      (allBase.map fun it => (ε it.1, it.2.map ε)) := by
    refine balanced_of_perm ?_ hbal
    refine (batchItemsJ_perm pre w).trans ?_
    rw [claimItems_all, hclaims, msgItems_eq]
    simp only [allBase, List.map_cons, List.map_append, map_one, List.map_nil, List.cons_append,
      List.nil_append]
    exact List.Perm.cons _ (hstagePerm.append_right _)
  have htrim0 := trimmed_ledger_zero_of_balanced ε allBase hbalBase
  have hstageLedger : itemsLedger stageBase =
      (List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum := by
    let G : ℕ → ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → Ledger Fp := fun ci q =>
      if hci : ci < L.length then
        circuitLedger (L[ci]'hci)
          (tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q))
      else 0
    have h1 : itemsLedger stageBase =
        ((shardPairs pre).map fun q => if q.2.2.1 < L.length then G q.2.2.1 q else 0).sum := by
      simp only [stageBase, itemsLedger_flatMap]
      congr 1
      apply List.map_congr_left
      intro q _
      by_cases hci : q.2.2.1 < L.length
      · simp only [dite_eq_left hci, ite_eq_left hci, G]
        exact itemsLedger_compiledCircuitItems _ _
      · simp only [dite_eq_right hci, ite_eq_right hci, itemsLedger_nil]
    have h2 : (List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum =
        ((List.range L.length).map fun ci =>
          (((shardPairs pre).filter fun q => q.2.2.1 == ci).map (G ci)).sum).sum := by
      congr 1
      apply List.ext_getElem
      · simp [shardTraces]
      · intro i _ hi2
        have hi : i < L.length := by simpa using hi2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, shardTraces,
          shardedLedger, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        simp only [Function.comp_apply, G, dite_eq_left hi]
    rw [h1, h2]
    exact sum_regroup (fun q => q.2.2.1) L.length G (shardPairs pre)
  have hallLedger : itemsLedger allBase =
      Finsupp.single claim 1 + (itemsLedger stageBase + msgLedger pre) := by
    simp only [allBase, itemsLedger_cons, itemsLedger_append, msgLedger]
  refine ⟨hairOk, hfixed, henables, hboundary, ?_⟩
  rw [hallLedger, hstageLedger, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, htrim] at htrim0
  show Finsupp.mapDomain trimZeros
    ((List.zipWith shardedLedger L (shardTraces sys pre t L.length)).sum +
      Finsupp.single (encode callableId root) 1 + msgLedger pre) = 0
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  convert htrim0 using 1
  abel

end Ix.Cert.IxVMBridge
