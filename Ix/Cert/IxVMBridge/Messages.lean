import Ix.Cert.IxVMBridge.Defs
import Ix.Cert.MultiStark.PinnedVerifier

set_option autoImplicit false

/-! # The message policy as a `MEMSEG` boundary ledger

The message policy of Aiur batches (`Ix.Cert.MultiStark.Pinned.messagesOk`) accepts the batch
messages only as `MEMSEG` closure pairs `(-1, [16, w, a])`, `(+1, [16, w, b])` with `a < b`,
widths non-decreasing in message order and, for consecutive pairs of one width, `b ≤ a'`
(`Ix.Cert.MultiStark.closurePairsFrom`). This file reads that structure as the boundary ledger
of the Aiur `MEMSEG` ROM theorem:

* `msgLedger_eq_memsegPreambleLedger`: the ledger of accepted messages (`msgLedger`) is the
  preamble ledger `memsegPreambleLedger ws ivlsOf` of per-width interval lists, each sorted and
  disjoint in `[0, p)` (`DisjointIntervalsP`), for any duplicate-free list `ws` of widths
  containing the key's `MEMSEG` widths.
* `msgLedger_boundaryOk`: every message the ledger carries is on the `MEMSEG` channel.
* `checkClosurePairs_memseg`: every accepted message is `[16, w, x]`.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Aiur.MultiStarkBridge Aiur.MultiStarkSpec
open Aiur.Tiling (Ledger)
open Ix.Cert.MultiStark (Fp itemsLedger MEMSEG_CHANNEL closurePairStep closurePairsFrom
  checkClosurePairs closurePairStep_multiplicities)
open Ix.Cert.MultiStark.Pinned (messagesOk keyRomWidths)
open Cryptix.CertiFRI.P3.Wire (Key)

/-- The verifier-side message type the closure-pair checks run on. -/
local notation "IxMsg" => Ix.Cert.MultiStark.BatchMessage

/-! ## Closure pairs -/

/-- The natural value of argument `i` of message `k`, `0` when absent. -/
def argNat (ms : Array IxMsg) (k i : Nat) : Nat :=
  match ms[k]? with
  | some m =>
    match m.args[i]? with
    | some x => x.toNat
    | none => 0
  | none => 0

/-- The width `w` of closure pair `j` (its pull `[16, w, a]`). -/
def pairW (ms : Array IxMsg) (j : Nat) : Nat := argNat ms (2 * j) 1

/-- The start `a` of the interval of closure pair `j` (its pull `[16, w, a]`). -/
def pairA (ms : Array IxMsg) (j : Nat) : Nat := argNat ms (2 * j) 2

/-- The end `b` of the interval of closure pair `j` (its push `[16, w, b]`). -/
def pairB (ms : Array IxMsg) (j : Nat) : Nat := argNat ms (2 * j + 1) 2

/-- Pair `j` of `ms` is a closure pair: a pull `(-1, [16, w, a])` at message `2 j` and a push
`(+1, [16, w, b])` at message `2 j + 1`, with `a < b`. -/
def PairOk (ms : Array IxMsg) (j : Nat) : Prop :=
  ∃ pull push : IxMsg, ∃ c0 w0 a0 c1 w1 b1 : Goldilocks,
    ms[2 * j]? = some pull ∧ ms[2 * j + 1]? = some push ∧
    pull.args = #[c0, w0, a0] ∧ push.args = #[c1, w1, b1] ∧
    c0.toNat = MEMSEG_CHANNEL ∧ c1.toNat = MEMSEG_CHANNEL ∧ w1.toNat = w0.toNat ∧
    a0.toNat < b1.toNat ∧
    pull.multiplicity.add Goldilocks.one = Goldilocks.zero ∧ push.multiplicity = Goldilocks.one

theorem PairOk.pairW {ms : Array IxMsg} {j : Nat} {pull : IxMsg} {c0 w0 a0 : Goldilocks}
    (hpull : ms[2 * j]? = some pull) (hargs : pull.args = #[c0, w0, a0]) :
    pairW ms j = w0.toNat ∧ pairA ms j = a0.toNat := by
  simp [Ix.Cert.IxVMBridge.pairW, pairA, argNat, hpull, hargs]

theorem PairOk.pairB {ms : Array IxMsg} {j : Nat} {push : IxMsg} {c1 w1 b1 : Goldilocks}
    (hpush : ms[2 * j + 1]? = some push) (hargs : push.args = #[c1, w1, b1]) :
    pairB ms j = b1.toNat := by
  simp [Ix.Cert.IxVMBridge.pairB, argNat, hpush, hargs]

/-- An admissible closure pair is `[16, w, a]`, `[16, w, b]` with `a < b`, the step returns its
width and end, and after a pair of width `prevW` ending at `prevB` the width does not decrease
and, at equal widths, `prevB ≤ a`. -/
theorem closurePairStep_spec {pull push : IxMsg} {prevW prevB : Nat} {hasPrev : Bool}
    {w b : Nat} (h : closurePairStep pull push prevW prevB hasPrev = some (w, b)) :
    ∃ c0 w0 a0 c1 w1 b1 : Goldilocks,
      pull.args = #[c0, w0, a0] ∧ push.args = #[c1, w1, b1] ∧
      c0.toNat = MEMSEG_CHANNEL ∧ c1.toNat = MEMSEG_CHANNEL ∧ w1.toNat = w0.toNat ∧
      a0.toNat < b1.toNat ∧ w = w0.toNat ∧ b = b1.toNat ∧
      (hasPrev = true → prevW ≤ w0.toNat ∧ (prevW = w0.toNat → prevB ≤ a0.toNat)) := by
  obtain ⟨⟨pa⟩, pm⟩ := pull
  obtain ⟨⟨qa⟩, qm⟩ := push
  obtain ⟨g1, g2⟩ := closurePairStep_multiplicities h
  unfold closurePairStep at h
  simp only [g1, ne_eq, not_true_eq_false, ite_false] at h
  by_cases hs : pa.length = 3 ∧ qa.length = 3
  swap
  · have hc : (pa.length != 3 || qa.length != 3) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; omega
    have hsz : ∀ l : List Goldilocks, ({ toList := l } : Array Goldilocks).size = l.length :=
      fun _ => rfl
    simp only [hsz, hc, ↓reduceIte] at h
    simp at h
  obtain ⟨c0, w0, a0, rfl⟩ := List.length_eq_three.mp hs.1
  obtain ⟨c1, w1, b1, rfl⟩ := List.length_eq_three.mp hs.2
  refine ⟨c0, w0, a0, c1, w1, b1, rfl, rfl, ?_⟩
  by_cases t0 : c0.toNat = MEMSEG_CHANNEL
  swap; · simp [t0] at h
  by_cases t1 : c1.toNat = MEMSEG_CHANNEL
  swap; · simp [t1] at h
  by_cases tw : w1.toNat = w0.toNat
  swap; · simp [tw] at h
  by_cases tab : a0.toNat < b1.toNat
  swap; · simp [t0, t1, tw, tab] at h
  cases hasPrev with
  | false =>
    simp [t0, t1, tw, tab] at h
    obtain ⟨-, hw', hb'⟩ := h
    exact ⟨t0, t1, tw, tab, hw'.symm, hb'.symm, fun hc => nomatch hc⟩
  | true =>
    by_cases tp : w0.toNat < prevW
    · simp [tw, tp] at h
    by_cases tq : w0.toNat = prevW ∧ a0.toNat < prevB
    · simp [tw, tq] at h
    simp [tw, tab, tp] at h
    obtain ⟨-, -, himp, hw', hb'⟩ := h
    exact ⟨t0, t1, tw, tab, hw'.symm, hb'.symm, fun _ => ⟨by omega, fun e => himp e.symm⟩⟩

/-- The facts every accepted run of closure pairs gives about each of its pairs and each two
consecutive pairs. -/
theorem closurePairsFrom_spec {ms : Array IxMsg} :
    ∀ (r i prevW prevB : Nat) (hasPrev : Bool),
      closurePairsFrom ms r i prevW prevB hasPrev = true →
      ∀ j, i ≤ j → j < i + r →
        PairOk ms j ∧
        (j = i → hasPrev = true →
          prevW ≤ pairW ms j ∧ (prevW = pairW ms j → prevB ≤ pairA ms j)) ∧
        (j + 1 < i + r → pairW ms j ≤ pairW ms (j + 1) ∧
          (pairW ms j = pairW ms (j + 1) → pairB ms j ≤ pairA ms (j + 1))) := by
  intro r
  induction r with
  | zero => intro i _ _ _ _ j hij hj; exact absurd hj (by omega)
  | succ r ih =>
    intro i prevW prevB hasPrev h j hij hj
    simp only [closurePairsFrom] at h
    cases hpull : ms[2 * i]? with
    | none => simp [hpull] at h
    | some pull =>
      cases hpush : ms[2 * i + 1]? with
      | none => simp [hpull, hpush] at h
      | some push =>
        simp only [hpull, hpush] at h
        cases hstep : closurePairStep pull push prevW prevB hasPrev with
        | none => simp [hstep] at h
        | some x =>
          obtain ⟨w, b⟩ := x
          simp only [hstep] at h
          by_cases hji : j = i
          · subst hji
            obtain ⟨hm1, hm2⟩ := closurePairStep_multiplicities hstep
            obtain ⟨c0, w0, a0, c1, w1, b1, hpa, hqa, hc0, hc1, hw, hab, rfl, rfl, hprev⟩ :=
              closurePairStep_spec hstep
            obtain ⟨hW, hA⟩ := PairOk.pairW hpull hpa
            have hB := PairOk.pairB hpush hqa
            refine ⟨⟨pull, push, c0, w0, a0, c1, w1, b1, hpull, hpush, hpa, hqa, hc0, hc1, hw,
              hab, hm1, hm2⟩, ?_, ?_⟩
            · intro _ hp; rw [hW, hA]; exact hprev hp
            · intro hj1
              have := (ih (j + 1) w0.toNat b1.toNat true h (j + 1) le_rfl (by omega)).2.1
                rfl rfl
              rw [hW, hB]; exact this
          · obtain ⟨h1, -, h3⟩ := ih (i + 1) w b true h j (by omega) (by omega)
            exact ⟨h1, fun hji' => absurd hji' hji, fun hj1 => h3 (by omega)⟩

/-- Widths of accepted closure pairs do not decrease. -/
theorem pairW_mono {ms : Array IxMsg} {n : Nat}
    (hcons : ∀ j, j + 1 < n → pairW ms j ≤ pairW ms (j + 1) ∧
      (pairW ms j = pairW ms (j + 1) → pairB ms j ≤ pairA ms (j + 1))) :
    ∀ j d, j + d < n → pairW ms j ≤ pairW ms (j + d) := by
  intro j d
  induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := (hcons (j + d) (by omega)).1
    rw [← Nat.add_assoc]; omega

/-- Two accepted closure pairs `j < j'` of one width have disjoint intervals in order:
`b_j ≤ a_j'`. -/
theorem pairB_le_pairA {ms : Array IxMsg} {n : Nat}
    (hlt : ∀ j, j < n → pairA ms j < pairB ms j)
    (hcons : ∀ j, j + 1 < n → pairW ms j ≤ pairW ms (j + 1) ∧
      (pairW ms j = pairW ms (j + 1) → pairB ms j ≤ pairA ms (j + 1))) :
    ∀ j d, j + d + 1 < n → pairW ms j = pairW ms (j + d + 1) →
      pairB ms j ≤ pairA ms (j + d + 1) := by
  intro j d
  induction d with
  | zero => intro hn hw; exact (hcons j hn).2 hw
  | succ d ih =>
    intro hn hw
    have hm1 := pairW_mono hcons j (d + 1) (by omega)
    have hm2 := (hcons (j + d + 1) (by omega)).1
    have hw' : pairW ms j = pairW ms (j + d + 1) := by
      rw [show j + (d + 1) = j + d + 1 by omega] at hm1
      rw [show j + (d + 1) + 1 = j + d + 1 + 1 by omega] at hw
      omega
    have h1 := ih (by omega) hw'
    have h2 := hlt (j + d + 1) (by omega)
    have h3 := (hcons (j + d + 1) (by omega)).2 (by rw [← hw', hw]; congr 1)
    rw [show j + (d + 1) + 1 = j + d + 1 + 1 by omega]
    omega

/-- The intervals `[a, b)` of the accepted closure pairs of width `w` among the first `n`, in
message order. -/
def pairIvls (ms : Array IxMsg) (n w : Nat) : List (Nat × Nat) :=
  ((List.range n).filter fun j => decide (pairW ms j = w)).map fun j => (pairA ms j, pairB ms j)

/-- The accepted closure pairs of one width have sorted disjoint intervals in `[0, p)`. -/
theorem pairIvls_disjoint {ms : Array IxMsg} {n : Nat}
    (hok : ∀ j, j < n → PairOk ms j)
    (hcons : ∀ j, j + 1 < n → pairW ms j ≤ pairW ms (j + 1) ∧
      (pairW ms j = pairW ms (j + 1) → pairB ms j ≤ pairA ms (j + 1))) (w : Nat) :
    DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (pairIvls ms n w) := by
  have hab : ∀ j, j < n → pairA ms j < pairB ms j ∧
      pairB ms j < Aiur.Library.U32.Goldilocks.modulus := by
    intro j hj
    obtain ⟨pull, push, c0, w0, a0, c1, w1, b1, hpull, hpush, hpa, hqa, -, -, -, hlt, -, -⟩ :=
      hok j hj
    rw [(PairOk.pairW hpull hpa).2, PairOk.pairB hpush hqa]
    exact ⟨hlt, b1.toNat_lt_order⟩
  refine ⟨?_, ?_⟩
  · intro iv hiv
    simp only [pairIvls, List.mem_map, List.mem_filter, List.mem_range] at hiv
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hiv
    exact ⟨(hab j hj).1.le, (hab j hj).2⟩
  · intro i hi
    set l := (List.range n).filter fun j => decide (pairW ms j = w) with hl
    have hpw : l.Pairwise (· < ·) := (List.pairwise_lt_range).sublist List.filter_sublist
    have hlen : i + 1 < l.length := by simpa [pairIvls, ← hl] using hi
    have hlt := List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) hlen (by omega)
    have hm0 := List.mem_filter.mp (List.getElem_mem (l := l) (n := i) (by omega))
    have hm1 := List.mem_filter.mp (List.getElem_mem (l := l) (n := i + 1) hlen)
    simp only [List.mem_range, decide_eq_true_eq] at hm0 hm1
    simp only [pairIvls, ← hl, List.getElem_map]
    have key := pairB_le_pairA (fun j hj => (hab j hj).1) hcons l[i] (l[i + 1] - l[i] - 1)
      (by omega) (by rw [show l[i] + (l[i + 1] - l[i] - 1) + 1 = l[i + 1] by omega,
        hm0.2, hm1.2])
    rwa [show l[i] + (l[i + 1] - l[i] - 1) + 1 = l[i + 1] by omega] at key

/-- Every accepted run of closure pairs from pair `0` gives `PairOk` for each pair and the
order facts for consecutive pairs. -/
theorem checkClosurePairs_spec {ms : Array IxMsg} (h : checkClosurePairs ms = true) :
    ms.size = 2 * (ms.size / 2) ∧
    (∀ j, j < ms.size / 2 → PairOk ms j) ∧
    (∀ j, j + 1 < ms.size / 2 → pairW ms j ≤ pairW ms (j + 1) ∧
      (pairW ms j = pairW ms (j + 1) → pairB ms j ≤ pairA ms (j + 1))) := by
  unfold checkClosurePairs at h
  split at h
  · cases h
  · rename_i hbad
    have heven : ms.size % 2 = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or] at hbad
      omega
    have hall := closurePairsFrom_spec (ms.size / 2) 0 0 0 false h
    refine ⟨by omega, fun j hj => (hall j (Nat.zero_le _) (by omega)).1,
      fun j hj => (hall j (Nat.zero_le _) (by omega)).2.2 (by omega)⟩

/-- **Every accepted message is a `MEMSEG` message** `[16, w, x]`: three arguments, the first
the `MEMSEG` channel. -/
theorem checkClosurePairs_memseg {ms : Array IxMsg} (h : checkClosurePairs ms = true) :
    ∀ k (hk : k < ms.size), ms[k].args.size = 3 ∧
      (ms[k].args[0]?.map Goldilocks.toNat) = some MEMSEG_CHANNEL := by
  intro k hk
  obtain ⟨hsize, hok, -⟩ := checkClosurePairs_spec h
  obtain ⟨pull, push, c0, w0, a0, c1, w1, b1, hpull, hpush, hpa, hqa, hc0, hc1, -⟩ :=
    hok (k / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · rw [show 2 * (k / 2) = k by omega, Array.getElem?_eq_getElem hk] at hpull
    cases hpull
    simp [hpa, hc0]
  · rw [show 2 * (k / 2) + 1 = k by omega, Array.getElem?_eq_getElem hk] at hpush
    cases hpush
    simp [hqa, hc1]

/-! ## Ledgers -/

/-- A list sum as a sum over positions. -/
theorem list_map_sum_eq_sum_range {α M : Type*} [AddCommMonoid M] (φ : α → M) :
    ∀ L : List α, (L.map φ).sum = ∑ k ∈ Finset.range L.length, (L[k]?.map φ).getD 0
  | [] => by simp
  | x :: L => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
      list_map_sum_eq_sum_range φ L, add_comm]
    simp

/-- A sum over the first `2 n` positions as a sum over pairs of positions. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (ψ : Nat → M) :
    ∀ n, ∑ k ∈ Finset.range (2 * n), ψ k = ∑ j ∈ Finset.range n, (ψ (2 * j) + ψ (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul ψ n, Finset.sum_range_succ, add_assoc]

/-- A list sum over a filter of `List.range n` as a finset sum. -/
theorem sum_filter_range_list {M : Type*} [AddCommMonoid M] (p : Nat → Prop) [DecidablePred p]
    (f : Nat → M) (n : Nat) :
    (((List.range n).filter fun j => decide (p j)).map f).sum =
      ∑ j ∈ Finset.range n with p j, f j := by
  rw [Finset.sum_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases hp : p n <;> simp [hp]

theorem toZMod_eq_natCast (x : Goldilocks) :
    (Goldilocks.toZMod x : Fp) = ((x.toNat : Nat) : Fp) := rfl

/-- The ledger of one accepted closure pair `j`: `+1` at its push `[16, w, b]`, `-1` at its
pull `[16, w, a]`. -/
noncomputable def pairLedger (ms : Array IxMsg) (j : Nat) : Ledger Fp :=
  Finsupp.single [(memsegTag : Fp), (pairW ms j : Fp), (pairB ms j : Fp)] 1 +
    Finsupp.single [(memsegTag : Fp), (pairW ms j : Fp), (pairA ms j : Fp)] (-1)

/-- The ledger contribution of one message. -/
noncomputable def msgSingle (m : IxMsg) : Ledger Fp :=
  Finsupp.single (m.args.toList.map Goldilocks.toZMod) (Goldilocks.toZMod m.multiplicity)

theorem msgSingle_pair {ms : Array IxMsg} {j : Nat} (h : PairOk ms j) :
    (ms[2 * j]?.map msgSingle).getD 0 + (ms[2 * j + 1]?.map msgSingle).getD 0 =
      pairLedger ms j := by
  obtain ⟨pull, push, c0, w0, a0, c1, w1, b1, hpull, hpush, hpa, hqa, hc0, hc1, hw, -, hm1,
    hm2⟩ := h
  obtain ⟨hW, hA⟩ := PairOk.pairW hpull hpa
  have hB := PairOk.pairB hpush hqa
  have hpm : (Goldilocks.toZMod pull.multiplicity : Fp) = -1 := by
    have := congrArg Goldilocks.toZMod hm1
    change Goldilocks.toZMod (pull.multiplicity + 1) = Goldilocks.toZMod 0 at this
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, Goldilocks.toZMod_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hqm : (Goldilocks.toZMod push.multiplicity : Fp) = 1 := by
    rw [hm2]; exact Goldilocks.toZMod_one
  have htag : ∀ c : Goldilocks, c.toNat = MEMSEG_CHANNEL →
      (Goldilocks.toZMod c : Fp) = (memsegTag : Fp) := by
    intro c hc; rw [toZMod_eq_natCast, hc]; rfl
  simp only [hpull, hpush, Option.map_some, Option.getD_some, msgSingle, hpa, hqa,
    pairLedger, hW, hA, hB]
  have e1 : (List.map Goldilocks.toZMod [c0, w0, a0] : List Fp) =
      [(memsegTag : Fp), ((w0.toNat : Nat) : Fp), ((a0.toNat : Nat) : Fp)] :=
    congrArg₂ List.cons (htag c0 hc0) rfl
  have e2 : (List.map Goldilocks.toZMod [c1, w1, b1] : List Fp) =
      [(memsegTag : Fp), ((w0.toNat : Nat) : Fp), ((b1.toNat : Nat) : Fp)] :=
    congrArg₂ List.cons (htag c1 hc1)
      (congrArg₂ List.cons ((toZMod_eq_natCast w1).trans (congrArg _ hw)) rfl)
  rw [hpm, hqm, e1, e2]
  exact add_comm _ _

/-- The verifier-side view of the batch messages the message policy checks. -/
def ixMsgs (pre : BatchPreamble Goldilocks Digest) : Array IxMsg :=
  pre.messages.map fun m => { args := m.args, multiplicity := m.multiplicity }

theorem msgLedger_eq_sum (pre : BatchPreamble Goldilocks Digest) :
    msgLedger pre =
      ∑ k ∈ Finset.range (ixMsgs pre).size, ((ixMsgs pre)[k]?.map msgSingle).getD 0 := by
  have h : msgLedger pre = ((ixMsgs pre).toList.map msgSingle).sum := by
    simp [msgLedger, itemsLedger, msgItemsFp, ixMsgs, msgSingle, List.map_map,
      Function.comp_def]
  rw [h, list_map_sum_eq_sum_range, Array.length_toList]
  simp only [Array.getElem?_toList]

/-- **The message policy gives the `MEMSEG` preamble ledger**: the ledger of the messages of a
batch the message policy accepts is `memsegPreambleLedger ws ivlsOf` for interval lists
`ivlsOf w`, each sorted and disjoint in `[0, p)`, for every duplicate-free list `ws` of widths
containing the key's `MEMSEG` widths. -/
theorem msgLedger_eq_memsegPreambleLedger {k : Key} {pre : BatchPreamble Goldilocks Digest}
    (h : messagesOk k pre.headers.size pre.messages = true)
    {ws : List Nat} (hnd : ws.Nodup) (hws : ∀ w ∈ (keyRomWidths k).toList, w ∈ ws) :
    ∃ ivlsOf : Nat → List (Nat × Nat),
      msgLedger pre = memsegPreambleLedger (G := Fp) ws ivlsOf ∧
      ∀ w, DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w) := by
  simp only [messagesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hcp, -⟩, hall⟩ := h
  change checkClosurePairs (ixMsgs pre) = true at hcp
  obtain ⟨hsize, hok, hcons⟩ := checkClosurePairs_spec hcp
  have hsz : (ixMsgs pre).size = pre.messages.size := by simp [ixMsgs]
  refine ⟨pairIvls (ixMsgs pre) ((ixMsgs pre).size / 2), ?_, pairIvls_disjoint hok hcons⟩
  have hW : ∀ j ∈ Finset.range ((ixMsgs pre).size / 2),
      pairW (ixMsgs pre) j ∈ ws.toFinset := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨pull, push, c0, w0, a0, -, -, -, hpull, -, hpa, -⟩ := hok j hj
    rw [(PairOk.pairW hpull hpa).1, List.mem_toFinset]
    have hc := hall j (by rw [← hsz]; exact hj)
    simp only [ixMsgs, Array.getElem?_map, Option.map_eq_some_iff] at hpull
    obtain ⟨m, hm, rfl⟩ := hpull
    simp only at hpa
    simp only [hm, Option.bind_some, hpa] at hc
    exact hws _ (by simpa using hc)
  calc msgLedger pre
      = ∑ k ∈ Finset.range (ixMsgs pre).size, ((ixMsgs pre)[k]?.map msgSingle).getD 0 :=
        msgLedger_eq_sum pre
    _ = ∑ j ∈ Finset.range ((ixMsgs pre).size / 2), pairLedger (ixMsgs pre) j := by
        conv_lhs => rw [hsize]
        rw [sum_range_two_mul]
        exact Finset.sum_congr rfl fun j hj => msgSingle_pair (hok j (Finset.mem_range.mp hj))
    _ = ∑ w ∈ ws.toFinset, ∑ j ∈ Finset.range ((ixMsgs pre).size / 2) with
          pairW (ixMsgs pre) j = w, pairLedger (ixMsgs pre) j :=
        (Finset.sum_fiberwise_of_maps_to hW _).symm
    _ = memsegPreambleLedger ws (pairIvls (ixMsgs pre) ((ixMsgs pre).size / 2)) := by
        rw [memsegPreambleLedger, ← List.sum_toFinset _ hnd]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [pairIvls, List.map_map, ← sum_filter_range_list]
        congr 1
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_filter, decide_eq_true_eq] at hj
        simp [pairLedger, hj.2]

/-- **The messages the policy accepts are on the `MEMSEG` channel**: every message the ledger
of the batch carries starts with the `MEMSEG` tag. -/
theorem msgLedger_boundaryOk {k : Key} {pre : BatchPreamble Goldilocks Digest}
    (h : messagesOk k pre.headers.size pre.messages = true) :
    ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp) := by
  obtain ⟨ivlsOf, hEq, -⟩ := msgLedger_eq_memsegPreambleLedger h
    (List.nodup_dedup (keyRomWidths k).toList) (fun w hw => List.mem_dedup.mpr hw)
  rw [hEq]
  exact memsegPreambleLedger_head _ _

end Ix.Cert.IxVMBridge
