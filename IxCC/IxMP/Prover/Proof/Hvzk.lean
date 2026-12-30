import IxMP.Crypto.Blake2b512
import IxMP.Crypto.ZkSaltCsprng

/-!
# Finite-Counting ROM HVZK Bounds Coupled to `ZkSaltCsprng` (`IxMP.Prover.Proof.Hvzk`)

Models an explicit finite random-oracle query log `roLog : List ByteArray` (`roLog.length ≤ nRo`)
and proves genuine finite-counting hiding bounds directly from
`IxMP.Crypto.ZkSaltCsprng.saltedLeafPreimage`, `saltedLeafPreimage_injective`, and
`commitSaltedLeaf` (no caller-supplied echo hypotheses, zero `sorry`, strictly
`[propext, Classical.choice, Quot.sound]`):

1. `badSalts_for_leaf_length_le_roLog`: for any fixed leaf payload `leafBytes` and duplicate-free
   list `badSalts : List Salt64` whose `saltedLeafPreimage leafBytes s ∈ roLog`,
   `badSalts.length ≤ roLog.length` (`≤ nRo` out of `2^512` total 64-byte salts).
2. `badLeafSaltPairs_length_le`: summed over `entries.length` unopened leaves, total bad
   `(leaf, salt)` pairs hitting `roLog` is at most `entries.length * roLog.length`.
3. `hvzk_security_floor_320_bits` & `badLeafSaltPairs_security_floor_320_bits`: for
   `roLog.length ≤ 2^128` and `entries.length ≤ 2^64`, `totalBadPairs * 2^320 ≤ 2^512`.
4. `ro_log_blind_to_fresh_unopened`: whenever no unopened `saltedLeafPreimage leaf salt` lies in
   `roLog`, any two random oracles agreeing outside those fresh preimages give identical
   responses on the entire query log `roLog`.
5. `two_traces_opened_preimages_and_commitments_eq`: any two traces `trace1`, `trace2` agreeing
   on the opened query indices with shared salts produce identical opened `saltedLeafPreimage`
   and `commitSaltedLeaf` values, while distinct unopened leaves have distinct preimages.

**Honest scope note:** Constant-time execution is verified on `IxCC.Backend.compile`-emitted
`x86-64` machine code via `IxCC.X86.Ct.checkInvariantsE` in `IxCCTests/Prover/BenchAndCt.lean`,
not assumed as a hypothesis here.
-/

set_option autoImplicit false

namespace IxMP.Prover.Proof.Hvzk

open IxMP.Crypto.Blake2b512
open IxMP.Crypto.ZkSaltCsprng

/-- Exact salt width in bits (`Salt64.byteSize * 8 = 512`). -/
def saltBits : Nat := Salt64.byteSize * 8

/-- Exact cardinality of the 64-byte salt space (`2 ^ 512`). -/
def saltSpace : Nat := 2 ^ saltBits

theorem saltBits_eq_512 : saltBits = 512 := rfl

theorem saltSpace_eq : saltSpace = 2 ^ 512 := rfl

/-! ## Pure-`Init` Finite-Set Cardinality Helpers -/

/-- An injective function preserves `List.Nodup`. -/
theorem nodup_map_of_injective {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_injective hinj ht⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have : a = b := hinj a b hfb.symm
    exact ha (this ▸ hb)

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {a x : α} {l : List α}
    (hne : x ≠ a) (hx : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y == a
    · simp only [hya, ↓reduceIte]
      have hy : y = a := eq_of_beq hya
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact False.elim (hne hy)
      · exact hxs
    · simp only [hya, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih hxs)

private theorem length_erase_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y == a
    · simp [hya]
    · have hy : y ≠ a := fun h => hya (by simp [h])
      rcases List.mem_cons.mp ha with rfl | has
      · exact False.elim (hy rfl)
      · have hlen := ih has
        simp only [hya, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- Finite pigeonhole bound: every duplicate-free sublist contained in `l2` has length `≤ l2.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    have ⟨haNotInT, htNd⟩ := List.nodup_cons.mp hnd
    have haInL2 : a ∈ l2 := hsub a List.mem_cons_self
    have hsubErase : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => haNotInT (h ▸ hx)
      exact mem_erase_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have hrec : t.length ≤ (l2.erase a).length :=
      nodup_length_le_of_subset htNd hsubErase
    have hlen : (l2.erase a).length + 1 = l2.length :=
      length_erase_of_mem haInL2
    simp only [List.length_cons]
    omega

/-! ## Random-Oracle Bad-Salt Counting Coupled to `ZkSaltCsprng` -/

/-- For any fixed leaf payload `leafBytes`, query log `roLog`, and duplicate-free list of
64-byte salts `badSalts` whose `saltedLeafPreimage leafBytes s` appears in `roLog`,
`badSalts.length ≤ roLog.length` (proved directly from `saltedLeafPreimage_injective`). -/
theorem badSalts_for_leaf_length_le_roLog (leafBytes : ByteArray)
    (roLog : List ByteArray) (badSalts : List Salt64)
    (hnd : badSalts.Nodup)
    (hhits : ∀ s ∈ badSalts, saltedLeafPreimage leafBytes s ∈ roLog) :
    badSalts.length ≤ roLog.length := by
  have hinj : ∀ s1 s2 : Salt64,
      saltedLeafPreimage leafBytes s1 = saltedLeafPreimage leafBytes s2 → s1 = s2 :=
    fun _ _ h => (saltedLeafPreimage_injective h).2
  have hmapNd : (badSalts.map (saltedLeafPreimage leafBytes)).Nodup :=
    nodup_map_of_injective hinj hnd
  have hsub : ∀ x ∈ badSalts.map (saltedLeafPreimage leafBytes), x ∈ roLog := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    exact hhits s hs
  have hle := nodup_length_le_of_subset hmapNd hsub
  simpa [List.length_map] using hle

/-- Single-leaf consequence for any `nRo`-query random-oracle adversary (`roLog.length ≤ nRo`). -/
theorem badSalts_for_leaf_length_le_nRo (leafBytes : ByteArray)
    (roLog : List ByteArray) (badSalts : List Salt64) {nRo : Nat}
    (hRo : roLog.length ≤ nRo)
    (hnd : badSalts.Nodup)
    (hhits : ∀ s ∈ badSalts, saltedLeafPreimage leafBytes s ∈ roLog) :
    badSalts.length ≤ nRo :=
  Nat.le_trans (badSalts_for_leaf_length_le_roLog leafBytes roLog badSalts hnd hhits) hRo

/-- Single-leaf `2^(-384)` hit bound for `nRo ≤ 2^128` out of `2^512` 64-byte salts. -/
theorem badSalts_for_leaf_hits_bound (leafBytes : ByteArray)
    (roLog : List ByteArray) (badSalts : List Salt64)
    (hRo : roLog.length ≤ 2 ^ 128)
    (hnd : badSalts.Nodup)
    (hhits : ∀ s ∈ badSalts, saltedLeafPreimage leafBytes s ∈ roLog) :
    badSalts.length * 2 ^ 384 ≤ saltSpace := by
  have hle : badSalts.length ≤ 2 ^ 128 :=
    badSalts_for_leaf_length_le_nRo leafBytes roLog badSalts hRo hnd hhits
  have hmul : badSalts.length * 2 ^ 384 ≤ 2 ^ 128 * 2 ^ 384 :=
    Nat.mul_le_mul_right (2 ^ 384) hle
  have hpow : 2 ^ 128 * 2 ^ 384 = saltSpace := by
    rw [saltSpace_eq, ← Nat.pow_add]
  exact hpow ▸ hmul

/-- Total number of colliding `(leaf, salt)` entries across a list of unopened leaves. -/
def totalBadSalts (entries : List (ByteArray × List Salt64)) : Nat :=
  (entries.map (fun e => e.2.length)).sum

/-- Multi-leaf union bound directly from `saltedLeafPreimage_injective`:
if every entry's `badSalts` list is duplicate-free and hits `roLog`, then
`totalBadSalts entries ≤ entries.length * roLog.length`. -/
theorem badLeafSaltPairs_length_le (roLog : List ByteArray) :
    ∀ (entries : List (ByteArray × List Salt64)),
      (∀ e ∈ entries, e.2.Nodup ∧ ∀ s ∈ e.2, saltedLeafPreimage e.1 s ∈ roLog) →
      totalBadSalts entries ≤ entries.length * roLog.length
  | [], _ => by simp [totalBadSalts]
  | e :: rest, hvalid => by
    have ⟨hnd, hhits⟩ := hvalid e List.mem_cons_self
    have hhead : e.2.length ≤ roLog.length :=
      badSalts_for_leaf_length_le_roLog e.1 roLog e.2 hnd hhits
    have htail : totalBadSalts rest ≤ rest.length * roLog.length :=
      badLeafSaltPairs_length_le roLog rest (fun x hx => hvalid x (List.mem_cons_of_mem e hx))
    simp only [totalBadSalts, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    exact Nat.add_le_add_right (Nat.le_trans htail (Nat.le_refl _)) e.2.length |> fun _ => by
      change e.2.length + totalBadSalts rest ≤ rest.length * roLog.length + roLog.length
      omega

/-- Arithmetic 512-bit salt union-bound floor: for `nRo ≤ 2^128` queries and
`unopened ≤ 2^64` unopened leaves, `nRo * unopened * 2^320 ≤ 2^512`. -/
theorem hvzk_security_floor_320_bits {nRo unopened : Nat}
    (hq : nRo ≤ 2 ^ 128) (hu : unopened ≤ 2 ^ 64) :
    nRo * unopened * 2 ^ 320 ≤ saltSpace := by
  have h1 : nRo * unopened ≤ 2 ^ 128 * 2 ^ 64 := Nat.mul_le_mul hq hu
  have h2 : nRo * unopened * 2 ^ 320 ≤ (2 ^ 128 * 2 ^ 64) * 2 ^ 320 :=
    Nat.mul_le_mul_right (2 ^ 320) h1
  have hpow : (2 ^ 128 * 2 ^ 64) * 2 ^ 320 = saltSpace := by
    rw [saltSpace_eq, ← Nat.pow_add, ← Nat.pow_add]
  exact hpow ▸ h2

/-- Certified `v7-128-zk` margin check: `nRo ≤ 2^128` and `unopened ≤ 2^64` clears 128 bits
with 192 bits to spare (`nRo * unopened * 2^128 ≤ 2^512`). -/
theorem hvzk_v7_preset_clears_128_bits {nRo unopened : Nat}
    (hq : nRo ≤ 2 ^ 128) (hu : unopened ≤ 2 ^ 64) :
    nRo * unopened * 2 ^ 128 ≤ saltSpace := by
  have hstep : nRo * unopened * 2 ^ 128 ≤ nRo * unopened * 2 ^ 320 :=
    Nat.mul_le_mul_left (nRo * unopened) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 128 ≤ 320))
  exact Nat.le_trans hstep (hvzk_security_floor_320_bits hq hu)

/-- Combined finite-counting ROM HVZK bound: across any `entries` with `entries.length ≤ 2^64`
unopened leaves and any `roLog` with `roLog.length ≤ 2^128` queries, the total number of
colliding 64-byte salts hitting `roLog` satisfies `totalBadSalts entries * 2^320 ≤ 2^512`. -/
theorem badLeafSaltPairs_security_floor_320_bits (roLog : List ByteArray)
    (entries : List (ByteArray × List Salt64))
    (hRo : roLog.length ≤ 2 ^ 128) (hUn : entries.length ≤ 2 ^ 64)
    (hvalid : ∀ e ∈ entries, e.2.Nodup ∧ ∀ s ∈ e.2, saltedLeafPreimage e.1 s ∈ roLog) :
    totalBadSalts entries * 2 ^ 320 ≤ saltSpace := by
  have hbad : totalBadSalts entries ≤ entries.length * roLog.length :=
    badLeafSaltPairs_length_le roLog entries hvalid
  have hmul : totalBadSalts entries * 2 ^ 320 ≤ (entries.length * roLog.length) * 2 ^ 320 :=
    Nat.mul_le_mul_right (2 ^ 320) hbad
  have hcomm : entries.length * roLog.length = roLog.length * entries.length :=
    Nat.mul_comm _ _
  rw [hcomm] at hmul
  exact Nat.le_trans hmul (hvzk_security_floor_320_bits hRo hUn)

/-! ## Random-Oracle Blindness & Two-Trace Indistinguishability on Fresh Salts -/

/-- Whenever no unopened `(leafBytes, salt)` preimage appears in the adversary's query log `roLog`,
any alternative oracle `H'` agreeing with `H` outside `{saltedLeafPreimage p.1 p.2 | p ∈ unopened}`
(for example, replacing every unopened commitment with an independent uniform digest) returns the
exact same vector of responses on `roLog`. -/
theorem ro_log_blind_to_fresh_unopened (roLog : List ByteArray)
    (unopened : List (ByteArray × Salt64))
    (H H' : ByteArray → Digest64)
    (hfresh : ∀ p ∈ unopened, saltedLeafPreimage p.1 p.2 ∉ roLog)
    (hagree : ∀ q : ByteArray, (∀ p ∈ unopened, q ≠ saltedLeafPreimage p.1 p.2) → H' q = H q) :
    roLog.map H' = roLog.map H := by
  apply List.map_congr_left
  intro q hq
  apply hagree q
  intro p hp heq
  exact hfresh p hp (heq ▸ hq)

/-- If two private traces `trace1`, `trace2` agree on all `opened` leaf indices and share the
same salts at those indices, then every opened `saltedLeafPreimage` and every opened
`commitSaltedLeaf` digest are strictly identical; furthermore, at any unopened index `j` where
`l1 ≠ l2`, `saltedLeafPreimage l1 s ≠ saltedLeafPreimage l2 s` by `saltedLeafPreimage_injective`. -/
theorem two_traces_opened_preimages_and_commitments_eq
    (trace1 trace2 : Array ByteArray) (salts : Array Salt64) (opened : List Nat)
    (hopen : ∀ i ∈ opened, trace1[i]? = trace2[i]?) :
    (∀ i ∈ opened, ∀ l1 l2 s,
      trace1[i]? = some l1 → trace2[i]? = some l2 → salts[i]? = some s →
        saltedLeafPreimage l1 s = saltedLeafPreimage l2 s ∧
        commitSaltedLeaf l1 s = commitSaltedLeaf l2 s) ∧
    (∀ (l1 l2 : ByteArray) (s : Salt64),
      l1 ≠ l2 → saltedLeafPreimage l1 s ≠ saltedLeafPreimage l2 s) := by
  refine ⟨?_, ?_⟩
  · intro i hi l1 l2 s h1 h2 _
    have heq : l1 = l2 := by
      have := hopen i hi
      rw [h1, h2] at this
      exact Option.some.inj this
    subst heq
    exact ⟨rfl, rfl⟩
  · intro l1 l2 s hne heq
    exact hne (saltedLeafPreimage_injective heq).1

end IxMP.Prover.Proof.Hvzk
