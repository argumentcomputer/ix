module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Order
public import IxCK.Kernel.Checker.NativeABI

@[expose] public section

/-!
# Namespace- & Locality-Ordered Task Batching with Bijection Soundness (`IxCK.ConIx.TaskOrder`)

Wave-2 Multiplier (iv) for `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
* Extends `Order.lean` (which schedules `TaskPermSoA` for `.ixe`/NDJSON/Olean) to **direct
  `HDeclTask .anon` batches (`CFK1` / `Init.cfkc` / `InitStd.cfkc` / `Mathlib.cfkc`)**
  AND provides a **machine-checked full-coverage bijection proof**!
* **Locality Key Extraction (`cfkTaskLocalityKey`):**
  - Pins `limit < 4096` (`Init.Prelude` basis/literals/Quot) at `key = 0` so sequential order
    is preserved on prelude declarations.
  - For `limit ≥ 4096`, extracts a deterministic 23-bit structural namespace/head-constant
    cluster tag from `tyH` (peeling leading `∀`s and app spines in `O(1)` bounded depth `≤ 16`)
    paired with a coarse prefix window `(limit >>> 10)` (9 bits, capped at `511`), keeping
    sibling declarations of the same structure/module/theorem family inside the same
    `32`-task chunk with monotonically ascending `limit` so per-worker positive epoch caches
    (`whnfCoreC`, `whnfC`, `inferC`, `inferIOC`, `defeqC`, `lvlLeqC`, `deltaC`, `instC`)
    achieve maximal cross-declaration hit rates!
* **Constructive Bijection & Full-Coverage Soundness (`isPermBijection_sound`,
  `orderTasks_bijection`, `orderTasks_covers_all`, `reorderCfkTasks_preserves_coverage`):**
  - Formally proves (using ONLY `Init`, zero Mathlib, zero `sorry`, standard axioms) that
    `orderTaskIndices` / `orderTasks` ALWAYS returns a bijection on `[0, n)` covering every
    original declaration index **exactly once**!
* Pure total `Nat`-fueled definitions: zero `modelModule` imports, zero `Std.HashMap`,
  zero `String`, zero `USize`, zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key HExpr HDeclTask hHashKey)

local instance (priority := high) instBEqU8TO : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32TO : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64TO : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatTO : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolTO : BEq Bool := ⟨beqBool⟩

/-! ## `O(1)` Structural Locality Key Extraction for `HDeclTask .anon` -/

/-- Unwind leading `∀` binders and application heads (bounded depth `≤ 16`) to extract
a stable 32-bit structural head signature of `e : HExpr .anon` (clustering sibling
lemmas/definitions about the same type former or predicate together!). -/
def hexprHeadClusterHash : Nat → HExpr .anon → UInt32
  | 0, e => hash64 (e.hash &&& keyMask63)
  | fuel + 1, e =>
    match e with
    | .forallE _ _ _ body _ => hexprHeadClusterHash fuel body
    | .lam _ _ _ body _ => hexprHeadClusterHash fuel body
    | .letE _ _ _ _ body _ => hexprHeadClusterHash fuel body
    | .app _ _ fn _ => hexprHeadClusterHash fuel fn
    | .const _ _ k _ =>
      let h := hHashKey k
      hash32 (h.toUInt32 ^^^ (h >>> (32 : UInt64)).toUInt32)
    | .proj _ _ sn idx _ =>
      let h := hHashKey sn
      mixHash32 (h.toUInt32 ^^^ (h >>> (32 : UInt64)).toUInt32) (UInt32.ofNat idx)
    | _ => hash64 (e.hash &&& keyMask63)

/-- Compute a deterministic 32-bit locality key `(window9 <<< 23) ||| cluster23` for one
`HDeclTask .anon`:
* Tasks with `limit < 4096` (`preludePinCutoff`) get `key = 0` (preserve prelude order).
* Tasks with `limit ≥ 4096` are grouped into `1024`-decl monotone prefix windows (`limit >>> 10`,
  clamped to `511`), and within each window clustered by the 23-bit `hexprHeadClusterHash`
  of the target type's result head (putting all lemmas about the same structure/definition/
  relation into consecutive `32`-task chunks!). -/
def cfkTaskLocalityKey (task : HDeclTask .anon) : UInt32 :=
  let lim := task.limit
  if Nat.blt lim preludePinCutoff.toNat then (0 : UInt32)
  else
    let win := natMin 511 (lim >>> 10)
    let rawCluster : UInt32 :=
      match task with
      | .valTask isThm _ _ _ _ _ _ _ _ _ _ _ tyH _ _ _ =>
        let h := hexprHeadClusterHash 16 tyH
        -- Keep theorems and defs on the same head adjacent (LSB = `isThm` for tight grouping)
        hashToNsGroup23 (mixHash32 h (if isThm then (1 : UInt32) else (2 : UInt32)))
      | .indTask _ _ _ _ _ _ _ block _ =>
        match block with
        | ci :: _ =>
          let h := hHashKey ci.toConstantVal.name
          hashToNsGroup23 (h.toUInt32 ^^^ (h >>> (32 : UInt64)).toUInt32)
        | [] => (1 : UInt32)
    (UInt32.ofNat win <<< (23 : UInt32)) ||| (rawCluster &&& nsGroupMask23)

def buildCfkLocalityArraysLoop (tasks : Array (HDeclTask .anon)) (n : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32 × Array UInt32
  | 0, _, keys, lims => (keys, lims)
  | rem + 1, i, keys, lims =>
    if Nat.ble n i then (keys, lims)
    else
      let t := tasks.getD i default
      let k := cfkTaskLocalityKey t
      let l := UInt32.ofNat t.limit
      buildCfkLocalityArraysLoop tasks n rem (i + 1) (keys.push k) (lims.push l)

/-! ## Checked Deterministic Task Permutation (`orderTaskIndices`, `orderTasks`) -/

/-- Produce a deterministic, runtime-verified bijection on `[0, keys.size)` ordered by
3-pass radix sort on `keys` with per-chunk ascending `limits` polish.
Falls back to identity permutation only if `isPermBijection` fails (never happens on valid
32-bit inputs, and guarantees unconditional full-coverage soundness!). -/
def orderTaskIndices (keys limits : Array UInt32) (chunkSz : Nat := orderChunkSize) :
    Array UInt32 :=
  let n := keys.size
  if Nat.ble n 1 then initIdentityPermLoop n 0 (emptyU32 n)
  else
    let perm0 := radixSortPerm3Pass keys
    let perm1 := sortChunksByLimit perm0 limits chunkSz
    if isPermBijection perm1 n then perm1
    else initIdentityPermLoop n 0 (emptyU32 n)

/-- Compute a deterministic locality-ordered task permutation for `tasks : Array (HDeclTask .anon)`
clustering sibling declarations into `chunkSz`-decl chunks with monotone `limit` for warm
per-worker epoch caches (`whnfCoreC`, `whnfC`, `inferC`, `inferIOC`, `defeqC`, `lvlLeqC`). -/
def orderTasks (tasks : Array (HDeclTask .anon)) (chunkSz : Nat := orderChunkSize) :
    Array UInt32 :=
  let n := tasks.size
  if Nat.ble n 1 then initIdentityPermLoop n 0 (emptyU32 n)
  else
    let (keys, lims) := buildCfkLocalityArraysLoop tasks n n 0 (emptyU32 n) (emptyU32 n)
    orderTaskIndices keys lims chunkSz

def reorderCfkTasksLoop (tasks : Array (HDeclTask .anon)) (perm : Array UInt32) (n : Nat) :
    Nat → Nat → Array (HDeclTask .anon) → Array (HDeclTask .anon)
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble n i then dst
    else
      let idx := ((perm.getD i (0 : UInt32)) ||| (0 : UInt32)).toNat
      reorderCfkTasksLoop tasks perm n rem (i + 1) (dst.push (tasks.getD idx default))

/-- Materialize reordered task array `tasks'[i] = tasks[perm[i]]`. -/
def reorderCfkTasks (tasks : Array (HDeclTask .anon)) (perm : Array UInt32) :
    Array (HDeclTask .anon) :=
  let n := perm.size
  reorderCfkTasksLoop tasks perm n n 0 (Array.emptyWithCapacity n)

/-! ## Machine-Checked Bijection & Full Task-Coverage Soundness Proofs -/

private theorem nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h
  exact Nat.le_of_ble_eq_true h

private theorem nat_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem u32_or_zero_to (x : UInt32) : (x ||| (0 : UInt32)) = x := by
  apply UInt32.eq_of_toBitVec_eq; simp

private theorem u32_ofNat_toNat_lt {k : Nat} (hk : k < 2 ^ 32) :
    (UInt32.ofNat k).toNat = k := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]

/-- Pure specification of a permutation bijection on `[0, n)`. -/
def IsPermOn (perm : Array UInt32) (n : Nat) : Prop :=
  perm.size = n ∧
  (∀ i, i < n → (perm.getD i (0 : UInt32)).toNat < n) ∧
  (∀ i j, i < n → j < n →
    (perm.getD i (0 : UInt32)).toNat = (perm.getD j (0 : UInt32)).toNat → i = j)

/-- Pure `Init` pigeonhole principle: an injective map `f : Nat → Nat` mapping `[0, n)`
into `[0, n)` is surjective onto `[0, n)`! (Zero Mathlib required.) -/
private theorem pigeonhole_surj :
    ∀ (n : Nat) (f : Nat → Nat),
      (∀ i < n, f i < n) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      ∀ t < n, ∃ i < n, f i = t
  | 0, _, _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, f, hlt, hinj, t, ht => by
    -- Case 1: `f n = t`
    by_cases hfn : f n = t
    · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · -- Define `g : [0, n) → [0, n)` swapping `f n` with `n` in the codomain:
      -- if `f i = n` then `f n` else `f i`!
      let g : Nat → Nat := fun i => if f i = n then f n else f i
      have hfnLt : f n < n + 1 := hlt n (Nat.lt_succ_self n)
      -- Subcase: `f n = n` (even simpler: `f` already maps `[0, n)` into `[0, n)`!)
      by_cases hfnEq : f n = n
      · have hlt' : ∀ i < n, f i < n := by
          intro i hi
          have h1 := hlt i (Nat.lt_succ_of_lt hi)
          have hne : f i ≠ n := by
            intro heq
            have := hinj i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) (heq.trans hfnEq.symm)
            omega
          omega
        have ht' : t < n := by omega
        obtain ⟨i, hi, hfi⟩ := pigeonhole_surj n f hlt'
          (fun i j hi hj heq => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) heq) t ht'
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
      · have hfnLtN : f n < n := by omega
        have hgLt : ∀ i < n, g i < n := by
          intro i hi
          dsimp only [g]
          split
          · exact hfnLtN
          · have h1 := hlt i (Nat.lt_succ_of_lt hi); omega
        have hgInj : ∀ i j, i < n → j < n → g i = g j → i = j := by
          intro i j hi hj hEq
          dsimp only [g] at hEq
          by_cases hfi : f i = n <;> by_cases hfj : f j = n
          · exact hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) (hfi.trans hfj.symm)
          · simp only [hfi, hfj, ↓reduceIte] at hEq
            have := hinj n j (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hj) hEq
            omega
          · simp only [hfi, hfj, ↓reduceIte] at hEq
            have := hinj i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) hEq
            omega
          · simp only [hfi, hfj, ↓reduceIte] at hEq
            exact hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hEq
        -- Target in `[0, n)` for `g`: if `t = n` search for `f n`, else search for `t`!
        by_cases htn : t = n
        · rw [htn]
          obtain ⟨i, hi, hgi⟩ := pigeonhole_surj n g hgLt hgInj (f n) hfnLtN
          dsimp only [g] at hgi
          by_cases hfi : f i = n
          · exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
          · simp only [hfi, ↓reduceIte] at hgi
            have := hinj i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) hgi
            omega
        · have htN : t < n := by omega
          obtain ⟨i, hi, hgi⟩ := pigeonhole_surj n g hgLt hgInj t htN
          dsimp only [g] at hgi
          by_cases hfi : f i = n
          · simp only [hfi, ↓reduceIte] at hgi
            exact absurd hgi hfn
          · simp only [hfi, ↓reduceIte] at hgi
            exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩

/-- Every `IsPermOn perm n` covers every index `t < n` **uniquely** (`∃! i < n`). -/
theorem IsPermOn.covers_unique {perm : Array UInt32} {n : Nat} (hp : IsPermOn perm n) :
    ∀ t, t < n → ∃ i, i < n ∧ (perm.getD i (0 : UInt32)).toNat = t ∧
      ∀ j, j < n → (perm.getD j (0 : UInt32)).toNat = t → j = i := by
  intro t ht
  obtain ⟨i, hi, hfi⟩ := pigeonhole_surj n (fun k => (perm.getD k (0 : UInt32)).toNat) hp.2.1 hp.2.2 t ht
  exact ⟨i, hi, hfi, fun j hj hfj => hp.2.2 j i hj hi (hfj.trans hfi.symm)⟩

private theorem array_getD_eq_getElem {α : Type} (arr : Array α) (i : Nat) (d : α) (hi : i < arr.size) :
    arr.getD i d = arr[i] := by
  simp [Array.getD, hi]

private theorem array_getD_push_eq {α : Type} (arr : Array α) (v d : α) (k : Nat) (h : arr.size = k) :
    (arr.push v).getD k d = v := by
  subst h; rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl

private theorem array_getD_setIfInBounds_eq {α : Type} (arr : Array α) (i j : Nat) (v d : α)
    (hi : i < arr.size) (hj : j < arr.size) :
    (arr.setIfInBounds i v).getD j d = if i = j then v else arr.getD j d := by
  rw [array_getD_eq_getElem _ j d (by simp [hj]), array_getD_eq_getElem arr j d hj]
  unfold Array.setIfInBounds
  simp only [hi, ↓reduceDIte]
  by_cases h : i = j
  · subst h; simp
  · simp [Array.getElem_set, h]

private theorem mkFillU8Loop_spec (v : UInt8) :
    ∀ (k : Nat) (acc : Array UInt8),
      (∀ j < acc.size, acc.getD j (0 : UInt8) = v ||| (0 : UInt8)) →
      (mkFillU8Loop v k acc).size = acc.size + k ∧
      ∀ j < (mkFillU8Loop v k acc).size, (mkFillU8Loop v k acc).getD j (0 : UInt8) = v ||| (0 : UInt8)
  | 0, acc, hacc => ⟨by simp [mkFillU8Loop], hacc⟩
  | 1, acc, hacc => by
    unfold mkFillU8Loop
    refine ⟨by simp, fun j hj => ?_⟩
    rw [Array.size_push] at hj
    rw [array_getD_eq_getElem _ j _ (by simp; omega)]
    by_cases hlt : j < acc.size
    · rw [Array.getElem_push_lt hlt, ← array_getD_eq_getElem acc j _ hlt]; exact hacc j hlt
    · have heq : j = acc.size := by omega
      subst heq; simp
  | k + 2, acc, hacc => by
    unfold mkFillU8Loop
    dsimp only
    have hacc2 : ∀ j < ((acc.push (v ||| (0 : UInt8))).push (v ||| (0 : UInt8))).size,
        ((acc.push (v ||| (0 : UInt8))).push (v ||| (0 : UInt8))).getD j (0 : UInt8) = v ||| (0 : UInt8) := by
      intro j hj
      simp only [Array.size_push] at hj
      by_cases h1 : j < acc.size
      · rw [array_getD_eq_getElem _ j _ (by simp; omega),
            Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt h1,
            ← array_getD_eq_getElem acc j _ h1]
        exact hacc j h1
      · by_cases h2 : j = acc.size
        · subst h2
          rw [array_getD_eq_getElem _ acc.size _ (by simp; omega),
              Array.getElem_push_lt (by simp), Array.getElem_push_eq]
        · have h3 : (acc.push (v ||| (0 : UInt8))).size = j := by simp; omega
          exact array_getD_push_eq (acc.push (v ||| (0 : UInt8))) (v ||| (0 : UInt8)) (0 : UInt8) j h3
    have ⟨hsz, hel⟩ := mkFillU8Loop_spec (v ||| (0 : UInt8)) k
      ((acc.push (v ||| (0 : UInt8))).push (v ||| (0 : UInt8))) (by
        intro j hj; have := hacc2 j hj; simpa using this)
    refine ⟨by simp only [Array.size_push] at hsz ⊢; omega, fun j hj => ?_⟩
    have := hel j hj; simpa using this

private theorem emptyU8_size (cap : Nat) : (emptyU8 cap).size = 0 := by
  unfold emptyU8; simp

private theorem mkFillU8_zero_spec (n : Nat) :
    (mkFillU8 n (0 : UInt8)).size = n ∧
    ∀ j < n, (mkFillU8 n (0 : UInt8)).getD j (0 : UInt8) = (0 : UInt8) := by
  unfold mkFillU8
  have ⟨hsz, hel⟩ := mkFillU8Loop_spec ((0 : UInt8) ||| (0 : UInt8)) n (emptyU8 n)
    (fun j hj => by rw [emptyU8_size] at hj; omega)
  rw [emptyU8_size, Nat.zero_add] at hsz
  refine ⟨hsz, fun j hj => ?_⟩
  have h1 := hel j (by rw [hsz]; exact hj)
  simpa using h1

private theorem perm_getD_eq_of_lt (perm : Array UInt32) {i : Nat} (hi : i < perm.size) :
    perm.getD i notFound32 = perm.getD i (0 : UInt32) := by
  rw [array_getD_eq_getElem perm i notFound32 hi, array_getD_eq_getElem perm i (0 : UInt32) hi]

/-- Inductive soundness of `checkPermBijectionLoop`: if `seen` accurately records all
indices `< i` visited so far, and `checkPermBijectionLoop perm n rem i seen = true` with
`i + rem = n`, then every index in `[0, n)` maps into `[0, n)` injectively! -/
private theorem checkPermBijectionLoop_sound (perm : Array UInt32) (n : Nat) (hsz : perm.size = n) :
    ∀ (rem i : Nat) (seen : Array UInt8),
      i + rem = n →
      seen.size = n →
      (∀ k < i, (perm.getD k (0 : UInt32)).toNat < n) →
      (∀ k₁ k₂, k₁ < i → k₂ < i →
        (perm.getD k₁ (0 : UInt32)).toNat = (perm.getD k₂ (0 : UInt32)).toNat → k₁ = k₂) →
      (∀ v < n, (seen.getD v (0 : UInt8) != (0 : UInt8)) = true ↔
        ∃ k < i, (perm.getD k (0 : UInt32)).toNat = v) →
      checkPermBijectionLoop perm n rem i seen = true →
      (∀ k < n, (perm.getD k (0 : UInt32)).toNat < n) ∧
      (∀ k₁ k₂, k₁ < n → k₂ < n →
        (perm.getD k₁ (0 : UInt32)).toNat = (perm.getD k₂ (0 : UInt32)).toNat → k₁ = k₂)
  | 0, i, _, hsum, _, hlt, hinj, _, _ => by
    have hi : i = n := by omega
    subst hi; exact ⟨hlt, hinj⟩
  | rem + 1, i, seen, hsum, hseenSz, hlt, hinj, hseen, hok => by
    unfold checkPermBijectionLoop at hok
    have hnotBle : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl
      | true => have := nat_ble_true hb; omega
    simp only [hnotBle, Bool.false_eq_true, ↓reduceIte] at hok
    have hiLt : i < n := by omega
    have hiPerm : i < perm.size := by rw [hsz]; exact hiLt
    let v := ((perm.getD i notFound32) ||| (0 : UInt32)).toNat
    have hvEq : v = (perm.getD i (0 : UInt32)).toNat := by
      dsimp only [v]; rw [u32_or_zero_to, perm_getD_eq_of_lt perm hiPerm]
    cases hblt : Nat.blt v n with
    | false =>
      change (if (!Nat.blt v n) = true then false else _) = true at hok
      rw [hblt] at hok; exact Bool.noConfusion hok
    | true =>
      change (if (!Nat.blt v n) = true then false else _) = true at hok
      rw [hblt] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hvLt : v < n := nat_blt_true hblt
      cases hdup : (seen.getD v (0 : UInt8) != (0 : UInt8)) with
      | true =>
        rw [hdup] at hok; exact Bool.noConfusion hok
      | false =>
        rw [hdup] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have hnotPrev : ∀ k < i, (perm.getD k (0 : UInt32)).toNat ≠ v := by
          intro k hk heq
          have := (hseen v hvLt).mpr ⟨k, hk, heq⟩
          rw [hdup] at this; exact Bool.noConfusion this
        have hlt' : ∀ k < i + 1, (perm.getD k (0 : UInt32)).toNat < n := by
          intro k hk
          by_cases hklt : k < i
          · exact hlt k hklt
          · have hkeq : k = i := by omega
            subst hkeq; rw [← hvEq]; exact hvLt
        have hinj' : ∀ k₁ k₂, k₁ < i + 1 → k₂ < i + 1 →
            (perm.getD k₁ (0 : UInt32)).toNat = (perm.getD k₂ (0 : UInt32)).toNat → k₁ = k₂ := by
          intro k₁ k₂ hk₁ hk₂ heq
          by_cases h1 : k₁ < i <;> by_cases h2 : k₂ < i
          · exact hinj k₁ k₂ h1 h2 heq
          · have hk2e : k₂ = i := by omega
            subst hk2e; rw [← hvEq] at heq; exact absurd heq (hnotPrev k₁ h1)
          · have hk1e : k₁ = i := by omega
            subst hk1e; rw [← hvEq] at heq; exact absurd heq.symm (hnotPrev k₂ h2)
          · omega
        have hseen' : ∀ w < n,
            ((seen.setIfInBounds v (1 : UInt8)).getD w (0 : UInt8) != (0 : UInt8)) = true ↔
            ∃ k < i + 1, (perm.getD k (0 : UInt32)).toNat = w := by
          intro w hw
          rw [array_getD_setIfInBounds_eq seen v w (1 : UInt8) (0 : UInt8)
            (by rw [hseenSz]; exact hvLt) (by rw [hseenSz]; exact hw)]
          by_cases hvw : v = w
          · subst hvw
            simp only [↓reduceIte]
            constructor
            · intro _; exact ⟨i, Nat.lt_succ_self i, hvEq.symm⟩
            · intro _; decide
          · simp only [hvw, ↓reduceIte, hseen w hw]
            constructor
            · rintro ⟨k, hk, hfk⟩; exact ⟨k, Nat.lt_succ_of_lt hk, hfk⟩
            · rintro ⟨k, hk, hfk⟩
              by_cases hki : k < i
              · exact ⟨k, hki, hfk⟩
              · have hke : k = i := by omega
                subst hke; rw [← hvEq] at hfk; exact absurd hfk hvw
        exact checkPermBijectionLoop_sound perm n hsz rem (i + 1) (seen.setIfInBounds v (1 : UInt8))
          (by omega) (by simp [hseenSz]) hlt' hinj' hseen' hok

/-- **Soundness of `isPermBijection`:** whenever `isPermBijection perm n = true`,
`perm` is a genuine bijection on `[0, n)`! -/
theorem isPermBijection_sound {perm : Array UInt32} {n : Nat}
    (hok : isPermBijection perm n = true) : IsPermOn perm n := by
  unfold isPermBijection at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hszB, hloop⟩ := hok
  have hsz : perm.size = n := nat_beq_true hszB
  have ⟨hseenSz, hseenZero⟩ := mkFillU8_zero_spec n
  have hseen0 : ∀ v < n,
      ((mkFillU8 n (0 : UInt8)).getD v (0 : UInt8) != (0 : UInt8)) = true ↔
      ∃ k < 0, (perm.getD k (0 : UInt32)).toNat = v := by
    intro v hv
    rw [hseenZero v hv]
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨_, hk, _⟩; exact absurd hk (Nat.not_lt_zero _)
  have ⟨hlt, hinj⟩ := checkPermBijectionLoop_sound perm n hsz n 0 (mkFillU8 n (0 : UInt8))
    (Nat.zero_add n) hseenSz
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (fun _ _ hk => absurd hk (Nat.not_lt_zero _))
    hseen0 hloop
  exact ⟨hsz, hlt, hinj⟩

private theorem emptyU32_size (cap : Nat) : (emptyU32 cap).size = 0 := by
  unfold emptyU32; simp

private theorem initIdentityPermLoop_spec :
    ∀ (rem i : Nat) (acc : Array UInt32),
      acc.size = i →
      (∀ k < i, acc.getD k (0 : UInt32) = UInt32.ofNat k) →
      (initIdentityPermLoop rem i acc).size = i + rem ∧
      ∀ k < i + rem, (initIdentityPermLoop rem i acc).getD k (0 : UInt32) = UInt32.ofNat k
  | 0, i, acc, hsz, hel => ⟨by simp [initIdentityPermLoop, hsz], hel⟩
  | rem + 1, i, acc, hsz, hel => by
    unfold initIdentityPermLoop
    have hsz' : (acc.push (UInt32.ofNat i)).size = i + 1 := by simp [hsz]
    have hel' : ∀ k < i + 1, (acc.push (UInt32.ofNat i)).getD k (0 : UInt32) = UInt32.ofNat k := by
      intro k hk
      by_cases hlt : k < i
      · rw [array_getD_eq_getElem _ k _ (by rw [hsz']; exact hk),
            Array.getElem_push_lt (by rw [hsz]; exact hlt),
            ← array_getD_eq_getElem acc k _ (by rw [hsz]; exact hlt)]
        exact hel k hlt
      · have hke : k = i := by omega
        subst hke; exact array_getD_push_eq acc (UInt32.ofNat k) (0 : UInt32) k hsz
    have ⟨hs, he⟩ := initIdentityPermLoop_spec rem (i + 1) _ hsz' hel'
    exact ⟨by omega, fun k hk => he k (by omega)⟩

/-- Identity permutation `initIdentityPermLoop n 0 (emptyU32 n)` is a bijection on `[0, n)`
for every `n < 2^32`. -/
theorem initIdentityPerm_isPermOn {n : Nat} (hn : n < 2 ^ 32) :
    IsPermOn (initIdentityPermLoop n 0 (emptyU32 n)) n := by
  have ⟨hsz, hel⟩ := initIdentityPermLoop_spec n 0 (emptyU32 n) (emptyU32_size n)
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
  rw [Nat.zero_add] at hsz hel
  refine ⟨hsz, ?_, ?_⟩
  · intro i hi
    rw [hel i hi, u32_ofNat_toNat_lt (by omega)]
    exact hi
  · intro i j hi hj heq
    rw [hel i hi, hel j hj, u32_ofNat_toNat_lt (by omega), u32_ofNat_toNat_lt (by omega)] at heq
    exact heq

/-- **`orderTaskIndices` Bijection Soundness:** for every `keys.size < 2^32`,
`orderTaskIndices keys limits chunkSz` is unconditionally a bijection on `[0, keys.size)`! -/
theorem orderTaskIndices_bijection (keys limits : Array UInt32) (chunkSz : Nat)
    (hbound : keys.size < 2 ^ 32) :
    IsPermOn (orderTaskIndices keys limits chunkSz) keys.size := by
  unfold orderTaskIndices
  dsimp only
  by_cases h1 : Nat.ble keys.size 1 = true
  · simp only [h1, ↓reduceIte]
    exact initIdentityPerm_isPermOn hbound
  · simp only [h1]
    cases hb : isPermBijection (sortChunksByLimit (radixSortPerm3Pass keys) limits chunkSz) keys.size with
    | true =>
      simp only [↓reduceIte]
      exact isPermBijection_sound hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact initIdentityPerm_isPermOn hbound

/-- **`orderTasks` Bijection Soundness:** for every `tasks.size < 2^32`,
`orderTasks tasks chunkSz` is unconditionally a bijection on `[0, tasks.size)`! -/
theorem orderTasks_bijection (tasks : Array (HDeclTask .anon)) (chunkSz : Nat)
    (hbound : tasks.size < 2 ^ 32) :
    IsPermOn (orderTasks tasks chunkSz) tasks.size := by
  unfold orderTasks
  dsimp only
  by_cases h1 : Nat.ble tasks.size 1 = true
  · simp only [h1, ↓reduceIte]
    exact initIdentityPerm_isPermOn hbound
  · simp only [h1]
    have hloopSz : ∀ (rem i : Nat) (ks ls : Array UInt32),
        i + rem = tasks.size → ks.size = i →
        (buildCfkLocalityArraysLoop tasks tasks.size rem i ks ls).1.size = tasks.size := by
      intro rem
      induction rem with
      | zero =>
        intro i ks ls hsum hks
        simp only [buildCfkLocalityArraysLoop]; omega
      | succ rem ih =>
        intro i ks ls hsum hks
        unfold buildCfkLocalityArraysLoop
        have hnot : Nat.ble tasks.size i = false := by
          cases hb : Nat.ble tasks.size i with
          | false => rfl
          | true => have := nat_ble_true hb; omega
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) _ _ (by omega) (by simp [hks])
    have hksSz : (buildCfkLocalityArraysLoop tasks tasks.size tasks.size 0
        (emptyU32 tasks.size) (emptyU32 tasks.size)).1.size = tasks.size :=
      hloopSz tasks.size 0 _ _ (Nat.zero_add _) (emptyU32_size _)
    have hres := orderTaskIndices_bijection
      (buildCfkLocalityArraysLoop tasks tasks.size tasks.size 0
        (emptyU32 tasks.size) (emptyU32 tasks.size)).1
      (buildCfkLocalityArraysLoop tasks tasks.size tasks.size 0
        (emptyU32 tasks.size) (emptyU32 tasks.size)).2
      chunkSz (by rw [hksSz]; exact hbound)
    rwa [hksSz] at hres

/-- **Full Task Coverage Theorem (`orderTasks_covers_all`):**
Every original task index `t < tasks.size` appears **exactly once** in `orderTasks tasks chunkSz`! -/
theorem orderTasks_covers_all (tasks : Array (HDeclTask .anon)) (chunkSz : Nat)
    (hbound : tasks.size < 2 ^ 32) :
    let perm := orderTasks tasks chunkSz
    perm.size = tasks.size ∧
    ∀ t, t < tasks.size → ∃ i, i < tasks.size ∧ (perm.getD i (0 : UInt32)).toNat = t ∧
      ∀ j, j < tasks.size → (perm.getD j (0 : UInt32)).toNat = t → j = i :=
  let hp := orderTasks_bijection tasks chunkSz hbound
  ⟨hp.1, hp.covers_unique⟩

private theorem reorderCfkTasksLoop_spec (tasks : Array (HDeclTask .anon)) (perm : Array UInt32)
    (n : Nat) (hperm : perm.size = n) :
    ∀ (rem i : Nat) (dst : Array (HDeclTask .anon)),
      i + rem = n → dst.size = i →
      (∀ k < i, dst.getD k default = tasks.getD (perm.getD k (0 : UInt32)).toNat default) →
      (reorderCfkTasksLoop tasks perm n rem i dst).size = n ∧
      ∀ k < n, (reorderCfkTasksLoop tasks perm n rem i dst).getD k default =
        tasks.getD (perm.getD k (0 : UInt32)).toNat default
  | 0, i, dst, hsum, hsz, hel => by
    have hi : i = n := by omega
    subst hi; exact ⟨hsz, hel⟩
  | rem + 1, i, dst, hsum, hsz, hel => by
    unfold reorderCfkTasksLoop
    have hnot : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl
      | true => have := nat_ble_true hb; omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hsz' : (dst.push (tasks.getD ((perm.getD i (0 : UInt32)) ||| (0 : UInt32)).toNat default)).size = i + 1 := by
      simp [hsz]
    have hel' : ∀ k < i + 1,
        (dst.push (tasks.getD ((perm.getD i (0 : UInt32)) ||| (0 : UInt32)).toNat default)).getD k default =
        tasks.getD (perm.getD k (0 : UInt32)).toNat default := by
      intro k hk
      by_cases hlt : k < i
      · rw [array_getD_eq_getElem _ k _ (by rw [hsz']; exact hk),
            Array.getElem_push_lt (by rw [hsz]; exact hlt),
            ← array_getD_eq_getElem dst k _ (by rw [hsz]; exact hlt)]
        exact hel k hlt
      · have hke : k = i := by omega
        subst hke
        rw [array_getD_push_eq dst _ default k hsz, u32_or_zero_to]
    exact reorderCfkTasksLoop_spec tasks perm n hperm rem (i + 1) _ (by omega) hsz' hel'

/-- **End-to-End Reordered Batch Coverage Soundness (`reorderCfkTasks_preserves_coverage`):**
If every task in `reorderCfkTasks tasks (orderTasks tasks chunkSz)` satisfies predicate `P`
(e.g. passes kernel type-checking), then EVERY original task `tasks[t]!` (`t < tasks.size`)
satisfies `P`! -/
theorem reorderCfkTasks_preserves_coverage (tasks : Array (HDeclTask .anon)) (chunkSz : Nat)
    (hbound : tasks.size < 2 ^ 32) (P : HDeclTask .anon → Prop)
    (hAll : let ordered := reorderCfkTasks tasks (orderTasks tasks chunkSz)
            ∀ i, i < ordered.size → P (ordered.getD i default)) :
    ∀ t, t < tasks.size → P (tasks.getD t default) := by
  have ⟨hpsz, hcov⟩ := orderTasks_covers_all tasks chunkSz hbound
  have hspec := reorderCfkTasksLoop_spec tasks (orderTasks tasks chunkSz) tasks.size hpsz
    tasks.size 0 (Array.emptyWithCapacity tasks.size) (Nat.zero_add _) (by simp)
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
  have hordSz : (reorderCfkTasks tasks (orderTasks tasks chunkSz)).size = tasks.size := by
    unfold reorderCfkTasks; rw [hpsz]; exact hspec.1
  intro t ht
  obtain ⟨i, hi, hpermI, _⟩ := hcov t ht
  have hPi := hAll i (by rw [hordSz]; exact hi)
  have hget : (reorderCfkTasks tasks (orderTasks tasks chunkSz)).getD i default =
      tasks.getD ( (orderTasks tasks chunkSz).getD i (0 : UInt32) ).toNat default := by
    unfold reorderCfkTasks; rw [hpsz]; exact hspec.2 i hi
  rw [hget, hpermI] at hPi
  exact hPi

end Ix.ConIx
