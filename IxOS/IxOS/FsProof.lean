import IxOS.FsCore
import IxOS.FsServer

/-!
# Formal Soundness & Confinement Proofs for `IxOS.FsCore` & `IxOS.FsServer` (`IxOS.FsProof`)

Machine-checked soundness, full 64-bit comparison, path confinement (including strict child
mutation confinement), monotonic capability attenuation, bounded `PF_R` page-cache integrity,
pure-Ix in-memory VFS (multi-chunk storage, sparse-offset DoS rejection, POSIX `O_TRUNC`
without `O_CREAT`, capped `readdir`, `maxPathLen`-checked directory rename), and host-mount
`IxOS.FsServer` dispatch theorems proved **directly about the executed functions**, using
exclusively Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `native_decide`, zero `bv_decide`, zero custom axioms):

1. **Full 64-Bit Comparison & Path Confinement (`u64LtFull`, `isValidRelBytes`,
   `resolveUnderPrefixBytes`, `resolveChildUnderPrefixBytes`, `resolveChildUnderPrefix`)**:
   Exact unsigned 64-bit `<` across the full `[0, 2^64)` range (including `≥ 2^63`); rejects
   empty paths, leading/trailing `'/'`, `"//"`, `".."`, control bytes (`< 0x20`, including NUL),
   `'\\'`, and non-ASCII bytes (`>= 128`); confines all resolved paths beneath any non-empty
   capability prefix; `resolveChildUnderPrefixBytes` additionally rejects `""` and `"."` and
   strictly extends `prefix ++ "/"` so attenuated subdir caps cannot mutate or unlink `"."`.
2. **Capability Mount Table & Monotonic Attenuation (`MountCap`, `canMutate`,
   `canQuit`, `mintAttenuatedCap`)**:
   Read-only capabilities cannot mutate and cannot mint writable children;
   non-root capabilities cannot quit; minted children are never root.
3. **Bounded Zero-Copy `PF_R` Page Cache (`lookupCache`, `insertCache`,
   `invalidatePath`, `invalidateAll`)**:
   Exact path invalidation clears all matching entries while preserving all
   other paths; full flush clears all entries; insertion respects `maxCap` and
   makes the inserted entry immediately retrievable whenever `maxCap ≠ 0`.
4. **Pure-Ix In-Memory VFS (`MemFsTree`, `memFsDispatch`, `memWrite`, `memRead`, `memReaddir`,
   `memRename`, `sortDirEntries`)**:
   Read-only capabilities preserve the tree across all requests and refuse all mutating
   requests with `errAcces`; mutating ops on `"."` / `""` fail closed with `errAcces` even for
   attenuated RW subdir caps; sparse-offset writes beyond `maxMemFileBytes` fail closed with
   `errNoMem` without mutating the tree; `openTrunc` without `openCreate` on missing files
   fails closed with `errNoEnt`; single-chunk atomic and multi-chunk (`> 4,093` B) write/read
   roundtrip byte-for-byte; `formatDirEntries` is capped at `≤ maxChunkBytes`; `sortDirEntries`
   produces lexicographically sorted listings (`DirSorted`), with concrete non-vacuity checks.
5. **Host-Mount Linux FS Server (`IxOS.FsServer.linuxDispatchReq`)**:
   Mutating ops on `"."` / `""` fail closed with `errAcces` without issuing host syscalls;
   `FsReq.rename` flushes the entire `PF_R` page cache (`invalidateAll`) so renamed directory
   descendants are never left stale.
-/

set_option autoImplicit false

namespace IxOS.FsProof

open IxOS.Fs IxOS.Abi IxOS.FsAbi IxOS.FsCore IxOS.FsServer

/-! ## 0. Shared Primitives (`u64Lt`, `u64LtFull`, `takeU64`, `dropU64`, `listLenU64`) -/

private theorem u64Lt_iff_same_hi {a b : UInt64}
    (hsame : a.toNat / 2 ^ 63 = b.toNat / 2 ^ 63) :
    u64Lt a b = true ↔ a.toNat < b.toNat := by
  have ha64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb64 : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  unfold u64Lt
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hshr, hne⟩
    have hneq : a ≠ b := fun h => by rw [(u64Eq_iff a b).mpr h] at hne; cases hne
    have hnatNeq : a.toNat ≠ b.toNat := fun h => hneq (UInt64.toNat_inj.mp h)
    rcases Nat.lt_or_gt_of_ne hnatNeq with hlt | hgt
    · exact hlt
    · exfalso
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hshr0 : ((b - a) >>> (63 : UInt64)) = 0 := (u64Eq_iff _ 0).mp hshr
      have hshrNat : ((b - a) >>> (63 : UInt64)).toNat = 0 := by rw [hshr0]; rfl
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow, hsub] at hshrNat
      omega
  · intro hlt
    constructor
    · apply (u64Eq_iff _ 0).mpr
      apply UInt64.toNat_inj.mp
      have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow, hsub]
      change (b.toNat - a.toNat) / 2 ^ 63 = 0
      omega
    · cases heq : u64Eq a b with
      | false => rfl
      | true =>
        have hab : a = b := (u64Eq_iff a b).mp heq
        subst hab
        omega

theorem u64Lt_iff_lt {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = true ↔ a.toNat < b.toNat :=
  u64Lt_iff_same_hi (by omega)

theorem u64Lt_eq_false_iff_le {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = false ↔ b.toNat ≤ a.toNat := by
  cases h : u64Lt a b with
  | true =>
    have hlt := (u64Lt_iff_lt ha hb).mp h
    simp [Nat.not_le_of_gt hlt]
  | false =>
    constructor
    · intro _
      by_cases hlt : a.toNat < b.toNat
      · exfalso
        have ht := (u64Lt_iff_lt ha hb).mpr hlt
        rw [h] at ht
        cases ht
      · omega
    · intro _; rfl

/-- Full 64-bit unsigned strict comparison theorem (exact for all `a, b : UInt64`, including
values `≥ 2^63`). -/
theorem u64LtFull_iff (a b : UInt64) :
    u64LtFull a b = true ↔ a.toNat < b.toNat := by
  have ha64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb64 : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have haHi : (a >>> (63 : UInt64)).toNat = a.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
  have hbHi : (b >>> (63 : UInt64)).toNat = b.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
  unfold u64LtFull
  dsimp only
  cases hhi : u64Eq (a >>> (63 : UInt64)) (b >>> (63 : UInt64)) with
  | true =>
    simp only [↓reduceIte]
    have heq : a >>> (63 : UInt64) = b >>> (63 : UInt64) := (u64Eq_iff _ _).mp hhi
    have hsame : a.toNat / 2 ^ 63 = b.toNat / 2 ^ 63 := by
      rw [← haHi, ← hbHi, heq]
    exact u64Lt_iff_same_hi hsame
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : a.toNat / 2 ^ 63 ≠ b.toNat / 2 ^ 63 := by
      intro hsame
      have heq : a >>> (63 : UInt64) = b >>> (63 : UInt64) :=
        UInt64.toNat_inj.mp (by rw [haHi, hbHi, hsame])
      rw [(u64Eq_iff _ _).mpr heq] at hhi
      cases hhi
    rw [u64Eq_iff]
    constructor
    · intro ha0
      have h0 : a.toNat / 2 ^ 63 = 0 := by rw [← haHi, ha0]; rfl
      omega
    · intro hlt
      apply UInt64.toNat_inj.mp
      rw [haHi]
      change a.toNat / 2 ^ 63 = 0
      omega

/-- Exact negation of `u64LtFull` across all 64-bit unsigned words. -/
theorem u64LtFull_eq_false_iff (a b : UInt64) :
    u64LtFull a b = false ↔ b.toNat ≤ a.toNat := by
  cases h : u64LtFull a b with
  | true =>
    have hlt := (u64LtFull_iff a b).mp h
    simp [Nat.not_le_of_gt hlt]
  | false =>
    constructor
    · intro _
      by_cases hlt : a.toNat < b.toNat
      · exfalso
        have ht := (u64LtFull_iff a b).mpr hlt
        rw [h] at ht
        cases ht
      · omega
    · intro _; rfl

/-- Concrete non-vacuity check: `u64LtFull` compares `≥ 2^63` words without sign wraparound. -/
theorem u64LtFull_high_bit_witness :
    u64LtFull maxChunkBytes 0x8000000000000000 = true ∧
    u64LtFull 0x8000000000000000 maxChunkBytes = false ∧
    u64LtFull 0x8000000000000000 0xFFFFFFFFFFFFFFFF = true ∧
    u64LtFull 0xFFFFFFFFFFFFFFFF 0x8000000000000000 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem u8_toUInt64_lt (b : UInt8) : b.toUInt64.toNat < 2 ^ 63 := by
  have h1 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h2 : b.toNat < 256 := b.toBitVec.isLt
  omega

private theorem u64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  change n % 2 ^ 64 = n
  exact Nat.mod_eq_of_lt h

private theorem u64_toNat_pos_of_ne_zero {n : UInt64} (h : n ≠ 0) : 0 < n.toNat := by
  rcases Nat.eq_zero_or_pos n.toNat with hz | hpos
  · exact absurd (UInt64.toNat_inj.mp hz) h
  · exact hpos

private theorem u64_sub_one_toNat {n : UInt64} (h : n ≠ 0) :
    (n - 1).toNat = n.toNat - 1 := by
  have hpos : 0 < n.toNat := u64_toNat_pos_of_ne_zero h
  have hle : (1 : UInt64) ≤ n := UInt64.le_iff_toNat_le.mpr hpos
  rw [UInt64.toNat_sub_of_le n 1 hle]
  rfl

private theorem takeU64Rev_eq {α : Type} (n : UInt64) (acc xs : List α) :
    takeU64Rev n acc xs = (xs.take n.toNat).reverse ++ acc := by
  induction xs generalizing n acc with
  | nil => simp [takeU64Rev]
  | cons x rest ih =>
    unfold takeU64Rev
    cases hz : u64Eq n 0 with
    | true =>
      have hn0 : n = 0 := (u64Eq_iff n 0).mp hz
      subst hn0
      simp
    | false =>
      have hne : n ≠ 0 := fun h => by rw [(u64Eq_iff n 0).mpr h] at hz; cases hz
      have hpos : 0 < n.toNat := u64_toNat_pos_of_ne_zero hne
      have hsub : (n - 1).toNat = n.toNat - 1 := u64_sub_one_toNat hne
      have htake : (x :: rest).take n.toNat = x :: rest.take (n.toNat - 1) := by
        cases hnt : n.toNat with
        | zero => omega
        | succ k => simp [List.take_succ_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, ih (n - 1) (x :: acc), hsub, htake,
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem takeU64_eq {α : Type} (n : UInt64) (xs : List α) :
    takeU64 n xs = xs.take n.toNat := by
  simp [takeU64, revAcc_eq, takeU64Rev_eq]

theorem dropU64_eq {α : Type} (n : UInt64) (xs : List α) :
    dropU64 n xs = xs.drop n.toNat := by
  induction xs generalizing n with
  | nil => simp [dropU64]
  | cons x rest ih =>
    unfold dropU64
    cases hz : u64Eq n 0 with
    | true =>
      have hn0 : n = 0 := (u64Eq_iff n 0).mp hz
      subst hn0
      simp
    | false =>
      have hne : n ≠ 0 := fun h => by rw [(u64Eq_iff n 0).mpr h] at hz; cases hz
      have hpos : 0 < n.toNat := u64_toNat_pos_of_ne_zero hne
      have hsub : (n - 1).toNat = n.toNat - 1 := u64_sub_one_toNat hne
      have hdrop : (x :: rest).drop n.toNat = rest.drop (n.toNat - 1) := by
        cases hnt : n.toNat with
        | zero => omega
        | succ k => simp [List.drop_succ_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, ih (n - 1), hsub, hdrop]

private theorem u64_add_one_add (acc : UInt64) (k : Nat) :
    (acc + 1) + UInt64.ofNat k = acc + UInt64.ofNat (k + 1) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
  change ((acc.toNat + 1) % 2 ^ 64 + k % 2 ^ 64) % 2 ^ 64 =
    (acc.toNat + (k + 1) % 2 ^ 64) % 2 ^ 64
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod acc.toNat ((k + 1) % 2 ^ 64), Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

private theorem listLenU64Go_eq {α : Type} (acc : UInt64) (xs : List α) :
    listLenU64Go acc xs = acc + UInt64.ofNat xs.length := by
  induction xs generalizing acc with
  | nil => simp [listLenU64Go]
  | cons _ rest ih =>
    simp only [listLenU64Go, List.length_cons, ih, u64_add_one_add]

theorem listLenU64_eq {α : Type} (xs : List α) :
    listLenU64 xs = UInt64.ofNat xs.length := by
  simp [listLenU64, listLenU64Go_eq]

private theorem byteArrayLenU64_go_eq (acc : UInt64) (xs : List UInt8) :
    byteArrayLenU64.go acc xs = acc + UInt64.ofNat xs.length := by
  induction xs generalizing acc with
  | nil => simp [byteArrayLenU64.go]
  | cons _ rest ih =>
    simp only [byteArrayLenU64.go, List.length_cons, ih, u64_add_one_add]

theorem byteArrayLenU64_eq (bs : ByteArray) :
    byteArrayLenU64 bs = UInt64.ofNat bs.size := by
  unfold byteArrayLenU64
  rw [byteArrayLenU64_go_eq, UInt64.zero_add]
  congr 1

/-! ## 1. Path Confinement & Validation Theorems -/

theorem isValidRelBytes_nonempty : isValidRelBytes [] = false := rfl

theorem isValidRelBytes_no_leading_slash (rest : List UInt8) :
    isValidRelBytes (47 :: rest) = false := by
  unfold isValidRelBytes isValidRelBytesGo
  have h1 : u64Lt 0 250 = true := by decide
  have h2 : isAllowedPathByte 47 = true := by decide
  have h3 : u8Eq 47 47 = true := by decide
  simp [h1, h2, h3, checkCompBytes]

private theorem isValidRelBytesGo_all_allowed (len : UInt64) (compRev rel : List UInt8)
    (h : isValidRelBytesGo len compRev rel = true) :
    ∀ b ∈ rel, isAllowedPathByte b = true := by
  induction rel generalizing len compRev with
  | nil => intro b hb; cases hb
  | cons a rest ih =>
    unfold isValidRelBytesGo at h
    cases hlen : u64Lt len 250 with
    | false => simp [hlen] at h
    | true =>
      cases hall : isAllowedPathByte a with
      | false => simp [hlen, hall] at h
      | true =>
        simp only [hlen, hall, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
        intro b hb
        cases hb with
        | head => exact hall
        | tail _ hmem =>
          cases hsl : u8Eq a 47 with
          | true =>
            simp only [hsl, ↓reduceIte] at h
            cases hc : checkCompBytes compRev with
            | false => simp [hc] at h
            | true =>
              simp only [hc, ↓reduceIte] at h
              exact ih (len + 1) [] h b hmem
          | false =>
            simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
            exact ih (len + 1) (a :: compRev) h b hmem

theorem isValidRelBytes_all_allowed (rel : List UInt8)
    (h : isValidRelBytes rel = true) :
    ∀ b ∈ rel, isAllowedPathByte b = true :=
  isValidRelBytesGo_all_allowed 0 [] rel h

theorem isValidRelBytes_no_nul_or_backslash (rel : List UInt8)
    (h : isValidRelBytes rel = true) :
    ∀ b ∈ rel, b ≠ 0 ∧ b ≠ 0x5C ∧ b.toNat ≥ 0x20 ∧ b.toNat < 128 := by
  intro b hb
  have hall := isValidRelBytes_all_allowed rel h b hb
  unfold isAllowedPathByte at hall
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
  rcases hall with ⟨⟨hge20, hne5c⟩, hlt128⟩
  have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have hge : 0x20 ≤ b.toNat := by
    have := (u64Lt_eq_false_iff_le (u8_toUInt64_lt b) (by decide)).mp hge20
    rw [h64] at this
    exact this
  have hlt : b.toNat < 128 := by
    have := (u64Lt_iff_lt (u8_toUInt64_lt b) (by decide)).mp hlt128
    rw [h64] at this
    exact this
  have hneBs : b ≠ 0x5C := fun heq => by
    rw [(u8Eq_iff b 0x5C).mpr heq] at hne5c; cases hne5c
  have hne0 : b ≠ 0 := fun heq => by
    subst heq; simp at hge
  exact ⟨hne0, hneBs, hge, hlt⟩

private theorem isValidRelBytesGo_append (len : UInt64) (compRev pre suf : List UInt8)
    (h : isValidRelBytesGo len compRev (pre ++ suf) = true) :
    ∃ len' compRev', isValidRelBytesGo len' compRev' suf = true := by
  induction pre generalizing len compRev with
  | nil => exact ⟨len, compRev, h⟩
  | cons a rest ih =>
    simp only [List.cons_append] at h
    unfold isValidRelBytesGo at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact ih (len + 1) [] h
        · cases h
      · exact ih (len + 1) (a :: compRev) h

private theorem isValidRelBytesGo_slash (len : UInt64) (compRev tail : List UInt8)
    (h : isValidRelBytesGo len compRev (47 :: tail) = true) :
    isValidRelBytesGo (len + 1) [] tail = true := by
  unfold isValidRelBytesGo at h
  split at h
  · cases h
  · split at h
    · split at h
      · exact h
      · cases h
    · rename_i hne
      have h47 : u8Eq 47 47 = true := by decide
      exact absurd h47 hne

private theorem isValidRelBytesGo_nil_slash (len : UInt64) (suf : List UInt8) :
    isValidRelBytesGo len [] (47 :: suf) = false := by
  unfold isValidRelBytesGo
  split
  · rfl
  · split
    · rfl
    · rename_i hne
      have h47 : u8Eq 47 47 = true := by decide
      exact absurd h47 hne

private theorem isValidRelBytesGo_nil_dotdot (len : UInt64) :
    isValidRelBytesGo len [] [46, 46] = false := by
  have h46n47 : u8Eq 46 47 = false := by decide
  unfold isValidRelBytesGo
  split
  · rfl
  · simp only [h46n47, Bool.false_eq_true, ↓reduceIte]
    unfold isValidRelBytesGo
    split
    · rfl
    · simp only [h46n47, Bool.false_eq_true, ↓reduceIte]
      unfold isValidRelBytesGo
      decide

private theorem isValidRelBytesGo_nil_dotdot_slash (len : UInt64) (suf : List UInt8) :
    isValidRelBytesGo len [] (46 :: 46 :: 47 :: suf) = false := by
  have h46n47 : u8Eq 46 47 = false := by decide
  unfold isValidRelBytesGo
  split
  · rfl
  · simp only [h46n47, Bool.false_eq_true, ↓reduceIte]
    unfold isValidRelBytesGo
    split
    · rfl
    · simp only [h46n47, Bool.false_eq_true, ↓reduceIte]
      unfold isValidRelBytesGo
      split
      · rfl
      · split
        · rfl
        · rename_i hne
          have h47 : u8Eq 47 47 = true := by decide
          exact absurd h47 hne

theorem isValidRelBytes_no_double_slash (rel : List UInt8)
    (h : isValidRelBytes rel = true) :
    ¬ (∃ pre suf, rel = pre ++ 47 :: 47 :: suf) := by
  rintro ⟨pre, suf, rfl⟩
  obtain ⟨len', compRev', h1⟩ := isValidRelBytesGo_append 0 [] pre (47 :: 47 :: suf) h
  have h2 := isValidRelBytesGo_slash len' compRev' (47 :: suf) h1
  rw [isValidRelBytesGo_nil_slash] at h2
  cases h2

theorem isValidRelBytes_no_trailing_slash (pre : List UInt8) :
    isValidRelBytes (pre ++ [47]) = false := by
  cases h : isValidRelBytes (pre ++ [47]) with
  | false => rfl
  | true =>
    obtain ⟨len', compRev', h1⟩ := isValidRelBytesGo_append 0 [] pre [47] h
    have h2 := isValidRelBytesGo_slash len' compRev' [] h1
    simp [isValidRelBytesGo, checkCompBytes] at h2

theorem isValidRelBytes_no_dotdot (rel : List UInt8)
    (h : isValidRelBytes rel = true) :
    rel ≠ [46, 46] ∧
    ¬ (∃ suf, rel = 46 :: 46 :: 47 :: suf) ∧
    ¬ (∃ pre, rel = pre ++ [47, 46, 46]) ∧
    ¬ (∃ pre suf, rel = pre ++ [47, 46, 46, 47] ++ suf) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    subst heq
    unfold isValidRelBytes at h
    rw [isValidRelBytesGo_nil_dotdot] at h
    cases h
  · rintro ⟨suf, rfl⟩
    unfold isValidRelBytes at h
    rw [isValidRelBytesGo_nil_dotdot_slash] at h
    cases h
  · rintro ⟨pre, rfl⟩
    obtain ⟨len', compRev', h1⟩ := isValidRelBytesGo_append 0 [] pre [47, 46, 46] h
    have h2 := isValidRelBytesGo_slash len' compRev' [46, 46] h1
    rw [isValidRelBytesGo_nil_dotdot] at h2
    cases h2
  · rintro ⟨pre, suf, rfl⟩
    rw [List.append_assoc] at h
    obtain ⟨len', compRev', h1⟩ :=
      isValidRelBytesGo_append 0 [] pre (47 :: 46 :: 46 :: 47 :: suf) h
    have h2 := isValidRelBytesGo_slash len' compRev' (46 :: 46 :: 47 :: suf) h1
    rw [isValidRelBytesGo_nil_dotdot_slash] at h2
    cases h2

theorem resolveUnderPrefixBytes_prefix_confined (prefixBytes relBytes out : List UInt8)
    (hne : prefixBytes ≠ [])
    (hres : resolveUnderPrefixBytes prefixBytes relBytes = some out) :
    out = prefixBytes ∨ (∃ r, out = prefixBytes ++ (47 :: r) ∧ isValidRelBytes r = true) := by
  cases prefixBytes with
  | nil => exact absurd rfl hne
  | cons p ps =>
    unfold resolveUnderPrefixBytes at hres
    cases hed : isEmptyOrDotBytes relBytes with
    | true =>
      simp only [hed, ↓reduceIte] at hres
      split at hres
      · cases hres; exact Or.inl rfl
      · cases hres
    | false =>
      simp only [hed, Bool.false_eq_true, ↓reduceIte] at hres
      cases hv : isValidRelBytes relBytes with
      | false => simp [hv] at hres
      | true =>
        simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        split at hres
        · cases hres
          exact Or.inr ⟨relBytes, listApp_eq (p :: ps) (47 :: relBytes), hv⟩
        · cases hres

private theorem resolveUnderPrefix_none_of_invalid (prefixStr relStr : String)
    (hne : isEmptyOrDotBytes (bytesOfStr relStr) = false)
    (hinv : isValidRelBytes (bytesOfStr relStr) = false) :
    resolveUnderPrefix prefixStr relStr = none := by
  unfold resolveUnderPrefix resolveUnderPrefixBytes
  rw [hne, hinv]
  rfl

theorem resolveUnderPrefix_rejects_traversal (prefixStr : String) :
    resolveUnderPrefix prefixStr "../secret.txt" = none ∧
    resolveUnderPrefix prefixStr "../../bob/secret.txt" = none ∧
    resolveUnderPrefix prefixStr "/etc/hostname" = none ∧
    resolveUnderPrefix prefixStr "a/../b" = none ∧
    resolveUnderPrefix prefixStr "a//b" = none ∧
    resolveUnderPrefix prefixStr "a/" = none ∧
    resolveUnderPrefix prefixStr "a\\b" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact resolveUnderPrefix_none_of_invalid prefixStr "../secret.txt" (by decide) (by decide)
  · exact resolveUnderPrefix_none_of_invalid prefixStr "../../bob/secret.txt"
      (by decide) (by decide)
  · exact resolveUnderPrefix_none_of_invalid prefixStr "/etc/hostname" (by decide) (by decide)
  · exact resolveUnderPrefix_none_of_invalid prefixStr "a/../b" (by decide) (by decide)
  · exact resolveUnderPrefix_none_of_invalid prefixStr "a//b" (by decide) (by decide)
  · exact resolveUnderPrefix_none_of_invalid prefixStr "a/" (by decide) (by decide)
  · exact resolveUnderPrefix_none_of_invalid prefixStr "a\\b" (by decide) (by decide)

theorem isValidRelBytes_rejects_dot : isValidRelBytes [46] = false := rfl

/-- `resolveChildUnderPrefixBytes` unconditionally rejects empty `[]` and `"."` (`[46]`) for
every capability prefix, closing subdir `DirCap` self-mutation/unlink escapes. -/
theorem resolveChildUnderPrefixBytes_rejects_dot (prefixBytes : List UInt8) :
    resolveChildUnderPrefixBytes prefixBytes [] = none ∧
    resolveChildUnderPrefixBytes prefixBytes [46] = none :=
  ⟨rfl, rfl⟩

/-- String-level rejection of `""` and `"."` by `resolveChildUnderPrefix` for every prefix. -/
theorem resolveChildUnderPrefix_rejects_dot (prefixStr : String) :
    resolveChildUnderPrefix prefixStr "" = none ∧
    resolveChildUnderPrefix prefixStr "." = none := by
  have hempty : bytesOfStr "" = [] := by decide
  have hdot : bytesOfStr "." = [46] := by decide
  constructor <;> unfold resolveChildUnderPrefix
  · rw [hempty, (resolveChildUnderPrefixBytes_rejects_dot _).1]
  · rw [hdot, (resolveChildUnderPrefixBytes_rejects_dot _).2]

/-- For every non-empty capability prefix `prefixBytes`, any path accepted by
`resolveChildUnderPrefixBytes` strictly extends `prefixBytes ++ "/"` with a validated relative
path and is strictly distinct from `prefixBytes` itself. -/
theorem resolveChildUnderPrefixBytes_strict_descendant (prefixBytes relBytes out : List UInt8)
    (hne : prefixBytes ≠ [])
    (hres : resolveChildUnderPrefixBytes prefixBytes relBytes = some out) :
    ∃ r, out = prefixBytes ++ (47 :: r) ∧ isValidRelBytes r = true ∧ out ≠ prefixBytes := by
  cases prefixBytes with
  | nil => exact absurd rfl hne
  | cons p ps =>
    unfold resolveChildUnderPrefixBytes at hres
    cases hv : isValidRelBytes relBytes with
    | false => simp [hv] at hres
    | true =>
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      split at hres
      · cases hres
        have hEq : listApp (p :: ps) (47 :: relBytes) = (p :: ps) ++ (47 :: relBytes) :=
          listApp_eq (p :: ps) (47 :: relBytes)
        refine ⟨relBytes, hEq, hv, ?_⟩
        intro hsame
        rw [hEq] at hsame
        have hlen := congrArg List.length hsame
        simp only [List.length_append, List.length_cons] at hlen
        omega
      · cases hres

/-- `resolveChildUnderPrefix` rejects `""`, `"."`, and all canonical traversal/escape strings
for every capability prefix. -/
theorem resolveChildUnderPrefix_rejects_traversal (prefixStr : String) :
    resolveChildUnderPrefix prefixStr "" = none ∧
    resolveChildUnderPrefix prefixStr "." = none ∧
    resolveChildUnderPrefix prefixStr ".." = none ∧
    resolveChildUnderPrefix prefixStr "../secret.txt" = none ∧
    resolveChildUnderPrefix prefixStr "/etc/hostname" = none ∧
    resolveChildUnderPrefix prefixStr "a/../b" = none ∧
    resolveChildUnderPrefix prefixStr "a//b" = none ∧
    resolveChildUnderPrefix prefixStr "a/" = none ∧
    resolveChildUnderPrefix prefixStr "a\\b" = none := by
  have hof : ∀ relStr, isValidRelBytes (bytesOfStr relStr) = false →
      resolveChildUnderPrefix prefixStr relStr = none := by
    intro relStr hinv
    unfold resolveChildUnderPrefix resolveChildUnderPrefixBytes
    rw [hinv]
    rfl
  exact ⟨(resolveChildUnderPrefix_rejects_dot prefixStr).1,
         (resolveChildUnderPrefix_rejects_dot prefixStr).2,
         hof ".." (by decide),
         hof "../secret.txt" (by decide),
         hof "/etc/hostname" (by decide),
         hof "a/../b" (by decide),
         hof "a//b" (by decide),
         hof "a/" (by decide),
         hof "a\\b" (by decide)⟩

/-! ## 2. Capability Mount Table & Monotonic Attenuation Theorems -/

theorem ro_cap_cannot_mutate (cap : MountCap) (hro : cap.writable = false) :
    canMutate cap = false := hro

theorem non_root_cannot_quit (cap : MountCap) (hnon : cap.isRoot = false) :
    canQuit cap = false := hnon

theorem mintAttenuatedCap_monotonic_ro (caps : List MountCap) (parent : MountCap)
    (rel : String) (subReq subResp : UInt64) (hro : parent.writable = false) :
    mintAttenuatedCap caps parent rel true subReq subResp = Except.error errAcces := by
  simp [mintAttenuatedCap, hro]

theorem mintAttenuatedCap_ro_child_ro (caps : List MountCap) (parent : MountCap)
    (rel : String) (wantW : Bool) (subReq subResp : UInt64) (child : MountCap)
    (hro : parent.writable = false)
    (hok : mintAttenuatedCap caps parent rel wantW subReq subResp = Except.ok child) :
    child.writable = false := by
  cases wantW with
  | true =>
    rw [mintAttenuatedCap_monotonic_ro caps parent rel subReq subResp hro] at hok
    cases hok
  | false =>
    unfold mintAttenuatedCap at hok
    simp only [hro, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · cases hok
    · cases hres : resolveUnderPrefix parent.prefix rel with
      | none => rw [hres] at hok; cases hok
      | some hpath =>
        rw [hres] at hok
        cases hok
        rfl

theorem mintAttenuatedCap_never_root (caps : List MountCap) (parent : MountCap)
    (rel : String) (wantW : Bool) (subReq subResp : UInt64) (child : MountCap)
    (hok : mintAttenuatedCap caps parent rel wantW subReq subResp = Except.ok child) :
    child.isRoot = false := by
  unfold mintAttenuatedCap at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hres : resolveUnderPrefix parent.prefix rel with
      | none => rw [hres] at hok; cases hok
      | some hpath =>
        rw [hres] at hok
        cases hok
        rfl

theorem mintAttenuatedCap_preserves_ro_or_attenuates (caps : List MountCap) (parent : MountCap)
    (rel : String) (wantW : Bool) (subReq subResp : UInt64) (child : MountCap)
    (hok : mintAttenuatedCap caps parent rel wantW subReq subResp = Except.ok child) :
    child.writable = true → parent.writable = true := by
  intro hcw
  cases hpw : parent.writable with
  | true => rfl
  | false =>
    have hcf := mintAttenuatedCap_ro_child_ro caps parent rel wantW subReq subResp child hpw hok
    rw [hcf] at hcw
    cases hcw

/-! ## 3. Zero-Copy `PF_R` Page Cache Theorems -/

theorem invalidatePath_clears_all (cache : List PageCacheEntry) (p : String)
    (off reqLen sz mtime : UInt64) :
    lookupCache (invalidatePath cache p) p off reqLen sz mtime = none := by
  induction cache with
  | nil => rfl
  | cons e rest ih =>
    unfold invalidatePath
    cases hs : strEq e.hostPath p with
    | true =>
      simp only [↓reduceIte]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lookupCache, entryMatches, hs, Bool.and_false]
      exact ih

theorem invalidatePath_preserves_other (cache : List PageCacheEntry) (p p' : String)
    (off reqLen sz mtime : UInt64) (hne : p' ≠ p) :
    lookupCache (invalidatePath cache p) p' off reqLen sz mtime =
      lookupCache cache p' off reqLen sz mtime := by
  induction cache with
  | nil => rfl
  | cons e rest ih =>
    unfold invalidatePath
    cases hs : strEq e.hostPath p with
    | true =>
      have hep : e.hostPath = p := (strEq_iff e.hostPath p).mp hs
      have hne' : strEq e.hostPath p' = false := by
        cases hsp' : strEq e.hostPath p' with
        | false => rfl
        | true =>
          have hep' := (strEq_iff e.hostPath p').mp hsp'
          exact absurd (hep'.symm.trans hep) hne
      simp only [↓reduceIte]
      rw [show lookupCache (e :: rest) p' off reqLen sz mtime =
          if entryMatches e p' off reqLen sz mtime then some e.resp
          else lookupCache rest p' off reqLen sz mtime from rfl]
      simp only [entryMatches, hne', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show lookupCache (e :: invalidatePath rest p) p' off reqLen sz mtime =
          if entryMatches e p' off reqLen sz mtime then some e.resp
          else lookupCache (invalidatePath rest p) p' off reqLen sz mtime from rfl]
      rw [show lookupCache (e :: rest) p' off reqLen sz mtime =
          if entryMatches e p' off reqLen sz mtime then some e.resp
          else lookupCache rest p' off reqLen sz mtime from rfl]
      cases entryMatches e p' off reqLen sz mtime with
      | true => rfl
      | false => exact ih

theorem invalidateAll_clears (cache : List PageCacheEntry) (p : String)
    (off reqLen sz mtime : UInt64) :
    lookupCache (invalidateAll cache) p off reqLen sz mtime = none := rfl

theorem insertCache_bounded (maxCap : UInt64) (cache : List PageCacheEntry)
    (entry : PageCacheEntry) :
    (insertCache maxCap cache entry).length ≤ maxCap.toNat := by
  unfold insertCache
  rw [takeU64_eq]
  exact List.length_take_le maxCap.toNat (entry :: cache)

theorem lookupCache_after_insert (maxCap : UInt64) (cache : List PageCacheEntry)
    (e : PageCacheEntry) (hcap : maxCap ≠ 0) :
    lookupCache (insertCache maxCap cache e) e.hostPath e.offset e.reqLen e.fileSize e.mtime =
      some e.resp := by
  unfold insertCache
  rw [takeU64_eq]
  have hpos : 0 < maxCap.toNat := u64_toNat_pos_of_ne_zero hcap
  cases hnt : maxCap.toNat with
  | zero => omega
  | succ k =>
    simp only [List.take_succ_cons, lookupCache, entryMatches,
      (u64Eq_iff e.offset e.offset).mpr rfl,
      (u64Eq_iff e.reqLen e.reqLen).mpr rfl,
      (u64Eq_iff e.fileSize e.fileSize).mpr rfl,
      (u64Eq_iff e.mtime e.mtime).mpr rfl,
      (strEq_iff e.hostPath e.hostPath).mpr rfl,
      Bool.and_self, ↓reduceIte]

/-! ## 4. Pure-Ix In-Memory VFS (`MemFsTree`, `memFsDispatch`, `sortDirEntries`) Theorems -/

theorem memFsDispatch_ro_preserves_tree (tree : MemFsTree) (cap : MountCap) (req : FsReq)
    (hro : cap.writable = false) :
    (memFsDispatch tree cap req).1 = tree := by
  cases req with
  | stat p => simp only [memFsDispatch]; cases resolveUnderPrefix cap.prefix p <;> rfl
  | read p off len => simp only [memFsDispatch]; cases resolveUnderPrefix cap.prefix p <;> rfl
  | write p off fl d => simp [memFsDispatch, canMutate, hro]
  | readdir p => simp only [memFsDispatch]; cases resolveUnderPrefix cap.prefix p <;> rfl
  | mkdir p => simp [memFsDispatch, canMutate, hro]
  | unlink p isDir => simp [memFsDispatch, canMutate, hro]
  | rename p1 p2 => simp [memFsDispatch, canMutate, hro]
  | mintSubdir p w => rfl
  | quit code => simp only [memFsDispatch]; cases canQuit cap <;> rfl

theorem memFsDispatch_ro_refuses_mutations (tree : MemFsTree) (cap : MountCap)
    (hro : cap.writable = false) :
    (∀ p off fl d, memFsDispatch tree cap (FsReq.write p off fl d) = (tree, FsResp.err errAcces)) ∧
    (∀ p, memFsDispatch tree cap (FsReq.mkdir p) = (tree, FsResp.err errAcces)) ∧
    (∀ p isDir, memFsDispatch tree cap (FsReq.unlink p isDir) = (tree, FsResp.err errAcces)) ∧
    (∀ p1 p2, memFsDispatch tree cap (FsReq.rename p1 p2) = (tree, FsResp.err errAcces)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [memFsDispatch, canMutate, hro]

/-- Read-only `MountCap` unconditionally rejects every mutating request (`write`, `mkdir`,
`unlink`, `rename`) with `errAcces`, leaving `tree` untouched. -/
theorem memFsDispatch_ro_rejects_mutations (tree : MemFsTree) (cap : MountCap)
    (hro : cap.writable = false) :
    (∀ p off fl d, memFsDispatch tree cap (FsReq.write p off fl d) = (tree, FsResp.err errAcces)) ∧
    (∀ p, memFsDispatch tree cap (FsReq.mkdir p) = (tree, FsResp.err errAcces)) ∧
    (∀ p isDir, memFsDispatch tree cap (FsReq.unlink p isDir) = (tree, FsResp.err errAcces)) ∧
    (∀ p1 p2, memFsDispatch tree cap (FsReq.rename p1 p2) = (tree, FsResp.err errAcces)) :=
  memFsDispatch_ro_refuses_mutations tree cap hro

/-- Every mutating `FsReq` targeting `"."` or `""` (`write`, `mkdir`, `unlink`, and `rename`
in either source or destination position) fails closed with `errAcces` and leaves `tree`
unchanged for EVERY `MountCap` — including an attenuated writable subdirectory `MountCap`. -/
theorem memFsDispatch_mutating_dot_rejected (tree : MemFsTree) (cap : MountCap) :
    (∀ off fl d,
      memFsDispatch tree cap (FsReq.write "." off fl d) = (tree, FsResp.err errAcces) ∧
      memFsDispatch tree cap (FsReq.write "" off fl d) = (tree, FsResp.err errAcces)) ∧
    (memFsDispatch tree cap (FsReq.mkdir ".") = (tree, FsResp.err errAcces) ∧
     memFsDispatch tree cap (FsReq.mkdir "") = (tree, FsResp.err errAcces)) ∧
    (∀ isDir,
      memFsDispatch tree cap (FsReq.unlink "." isDir) = (tree, FsResp.err errAcces) ∧
      memFsDispatch tree cap (FsReq.unlink "" isDir) = (tree, FsResp.err errAcces)) ∧
    (∀ other,
      memFsDispatch tree cap (FsReq.rename "." other) = (tree, FsResp.err errAcces) ∧
      memFsDispatch tree cap (FsReq.rename "" other) = (tree, FsResp.err errAcces) ∧
      memFsDispatch tree cap (FsReq.rename other ".") = (tree, FsResp.err errAcces) ∧
      memFsDispatch tree cap (FsReq.rename other "") = (tree, FsResp.err errAcces)) := by
  have hdot := (resolveChildUnderPrefix_rejects_dot cap.prefix).2
  have hemp := (resolveChildUnderPrefix_rejects_dot cap.prefix).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off fl d
    constructor
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hdot]
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hemp]
  · constructor
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hdot]
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hemp]
  · intro isDir
    constructor
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hdot]
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hemp]
  · intro other
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hdot]
    · simp only [memFsDispatch]; cases canMutate cap <;> simp [hemp]
    · simp only [memFsDispatch]; cases canMutate cap
      · rfl
      · cases resolveChildUnderPrefix cap.prefix other <;> simp [hdot]
    · simp only [memFsDispatch]; cases canMutate cap
      · rfl
      · cases resolveChildUnderPrefix cap.prefix other <;> simp [hemp]

/-- Concrete non-vacuity witness: an attenuated writable subdirectory `MountCap` scoped to
`"alice"` is rejected with `errAcces` when attempting `unlink "." 1` or `write "."`, leaving
`"alice"` intact in the parent tree. -/
theorem memFsDispatch_mutating_dot_rejected_witness :
    let tree := (memMkdir emptyMemTree "alice").1
    let subRwCap : MountCap :=
      { reqCid := 2, respCid := 3, writable := true, isRoot := false, «prefix» := "alice" }
    memFsDispatch tree subRwCap (FsReq.unlink "." 1) = (tree, FsResp.err errAcces) ∧
    memFsDispatch tree subRwCap (FsReq.write "." 0 openAtomic "pwn".toByteArray) =
      (tree, FsResp.err errAcces) ∧
    memFsDispatch tree subRwCap (FsReq.rename "." "bob") = (tree, FsResp.err errAcces) := by
  dsimp only
  have h := memFsDispatch_mutating_dot_rejected (memMkdir emptyMemTree "alice").1
    { reqCid := 2, respCid := 3, writable := true, isRoot := false, «prefix» := "alice" }
  exact ⟨(h.2.2.1 1).1, (h.1 0 openAtomic "pwn".toByteArray).1, (h.2.2.2 "bob").1⟩

/-- Oversized/sparse-offset writes exceeding `maxMemFileBytes` (256 KiB) fail closed with
`errNoMem` before allocating any bytes and leave `tree` completely unchanged (including for
offsets `≥ 2^63`). -/
theorem memFs_write_sparse_offset_rejected (tree : MemFsTree) (hostPath : String)
    (offset flags : UInt64) (data : ByteArray)
    (hover : maxMemFileBytes.toNat < offset.toNat) :
    memWrite tree hostPath offset flags data = (tree, FsResp.err errNoMem) := by
  have hlt : u64LtFull maxMemFileBytes offset = true := (u64LtFull_iff _ _).mpr hover
  unfold memWrite
  simp [hlt]

/-- Concrete non-vacuity witness rejecting both `maxMemFileBytes + 1` and `2^63` offsets. -/
theorem memFs_write_sparse_offset_rejected_witness :
    memWrite emptyMemTree "sparse.bin" 262145 openCreateTrunc "x".toByteArray =
      (emptyMemTree, FsResp.err errNoMem) ∧
    memWrite emptyMemTree "sparse.bin" 0x8000000000000000 openCreateTrunc "x".toByteArray =
      (emptyMemTree, FsResp.err errNoMem) :=
  ⟨memFs_write_sparse_offset_rejected emptyMemTree "sparse.bin" 262145 openCreateTrunc
      "x".toByteArray (by decide),
   memFs_write_sparse_offset_rejected emptyMemTree "sparse.bin" 0x8000000000000000 openCreateTrunc
      "x".toByteArray (by decide)⟩

/-- POSIX `O_TRUNC` without `O_CREAT` fails closed with `errNoEnt` when the target file does
not exist, leaving `tree` unchanged (matching `tender.c`). -/
theorem memFs_write_trunc_without_create_rejected (tree : MemFsTree) (hostPath : String)
    (offset : UInt64) (data : ByteArray)
    (hneDot : hostPath ≠ ".")
    (hpar : checkParentDir tree hostPath = none)
    (hmiss : findMemEntry tree.entries hostPath = none)
    (hoff : offset.toNat ≤ maxMemFileBytes.toNat)
    (hsz : data.size ≤ maxMemFileBytes.toNat)
    (hsum : offset.toNat + data.size ≤ maxMemFileBytes.toNat) :
    memWrite tree hostPath offset openTrunc data = (tree, FsResp.err errNoEnt) := by
  have hwr : byteArrayLenU64 data = UInt64.ofNat data.size := byteArrayLenU64_eq data
  have hmax : maxMemFileBytes.toNat = 262144 := by decide
  have hwrNat : (byteArrayLenU64 data).toNat = data.size := by
    rw [hwr]; exact u64_toNat_ofNat_lt (by omega)
  have hsumNat : (offset + byteArrayLenU64 data).toNat = offset.toNat + data.size := by
    rw [UInt64.toNat_add, hwrNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : u64LtFull maxMemFileBytes offset = false := (u64LtFull_eq_false_iff _ _).mpr hoff
  have h2 : u64LtFull maxMemFileBytes (byteArrayLenU64 data) = false :=
    (u64LtFull_eq_false_iff _ _).mpr (by omega)
  have h3 : u64LtFull maxMemFileBytes (offset + byteArrayLenU64 data) = false :=
    (u64LtFull_eq_false_iff _ _).mpr (by omega)
  have hnotDot : strEq hostPath "." = false := by
    cases hs : strEq hostPath "." with
    | false => rfl
    | true => exact absurd ((strEq_iff hostPath ".").mp hs) hneDot
  have hNotAtomic : (!u64Eq (openTrunc &&& openAtomic) 0) = false := by decide
  have hNotCreate : (!u64Eq (openTrunc &&& openCreate) 0) = false := by decide
  unfold memWrite
  simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnotDot, hpar, hmiss,
    hNotAtomic, hNotCreate]

theorem memFs_write_trunc_without_create_witness :
    memWrite emptyMemTree "ghost.txt" 0 openTrunc "abc".toByteArray =
      (emptyMemTree, FsResp.err errNoEnt) :=
  rfl

theorem memFsDispatch_non_root_refuses_quit (tree : MemFsTree) (cap : MountCap) (code : UInt64)
    (hnon : cap.isRoot = false) :
    memFsDispatch tree cap (FsReq.quit code) = (tree, FsResp.err errAcces) := by
  simp [memFsDispatch, canQuit, hnon]

private theorem containsByte_eq_false_iff (target : UInt8) (bs : List UInt8) :
    containsByte target bs = false ↔ ∀ b ∈ bs, b ≠ target := by
  induction bs with
  | nil => simp [containsByte]
  | cons b rest ih =>
    unfold containsByte
    cases heq : u8Eq b target with
    | true =>
      have hbt : b = target := (u8Eq_iff b target).mp heq
      simp only [↓reduceIte, Bool.true_eq_false, false_iff]
      intro h
      exact h b (List.mem_cons_self ..) hbt
    | false =>
      have hne : b ≠ target := fun h => by rw [(u8Eq_iff b target).mpr h] at heq; cases heq
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h x hx
        cases hx with
        | head => exact hne
        | tail _ hm => exact h x hm
      · intro h x hx
        exact h x (List.mem_cons_of_mem b hx)

private theorem splitLastSlashRev_none_of_no_slash (childAcc bs : List UInt8)
    (h : ∀ b ∈ bs, b ≠ 47) :
    splitLastSlashRev childAcc bs = none := by
  induction bs generalizing childAcc with
  | nil => rfl
  | cons b rest ih =>
    unfold splitLastSlashRev
    have hne : b ≠ 47 := h b (List.mem_cons_self ..)
    have hfalse : u8Eq b 47 = false := by
      cases hu : u8Eq b 47 with
      | false => rfl
      | true => exact absurd ((u8Eq_iff b 47).mp hu) hne
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact ih (b :: childAcc) (fun x hx => h x (List.mem_cons_of_mem b hx))

private theorem checkParentDir_single_component (tree : MemFsTree) (name : String)
    (hnoSlash : containsByte 47 (bytesOfStr name) = false) :
    checkParentDir tree name = none := by
  have hmem : ∀ b ∈ bytesOfStr name, b ≠ 47 :=
    (containsByte_eq_false_iff 47 (bytesOfStr name)).mp hnoSlash
  have hrev : ∀ b ∈ (bytesOfStr name).reverse, b ≠ 47 := by
    intro b hb
    exact hmem b (List.mem_reverse.mp hb)
  have hsplit : splitLastSlashRev [] (listRev (bytesOfStr name)) = none := by
    rw [listRev_eq]
    exact splitLastSlashRev_none_of_no_slash [] (bytesOfStr name).reverse hrev
  unfold checkParentDir splitParentChild
  rw [hsplit]
  have hdot : strEq "." "." = true := (strEq_iff "." ".").mpr rfl
  simp [hdot]

private theorem byteArrayOfList_listOfByteArray (data : ByteArray) :
    byteArrayOfList (listOfByteArray data) = data := by
  unfold byteArrayOfList listOfByteArray
  apply ByteArray.ext
  exact Array.toArray_toList

theorem memFs_write_atomic_read_roundtrip (name : String) (data : ByteArray)
    (hneDot : name ≠ ".")
    (hnoSlash : containsByte 47 (bytesOfStr name) = false)
    (hsize : data.size ≤ maxChunkBytes.toNat) :
    let res := memWrite emptyMemTree name 0 openAtomic data
    res.2 = FsResp.okWrite (UInt64.ofNat data.size) ∧
    memRead res.1 name 0 maxChunkBytes =
      FsResp.okBytes (UInt64.ofNat data.size) emptyMemTree.nextTick data := by
  have hmc : maxChunkBytes.toNat = 4093 := by decide
  have hmm : maxMemFileBytes.toNat = 262144 := by decide
  have hnotDot : strEq name "." = false := by
    cases hs : strEq name "." with
    | false => rfl
    | true => exact absurd ((strEq_iff name ".").mp hs) hneDot
  have hpar : checkParentDir emptyMemTree name = none :=
    checkParentDir_single_component emptyMemTree name hnoSlash
  have hflag : (!u64Eq (openAtomic &&& openAtomic) 0) = true := by decide
  have hwr : byteArrayLenU64 data = UInt64.ofNat data.size := byteArrayLenU64_eq data
  have hwrNat : (byteArrayLenU64 data).toNat = data.size := by
    rw [hwr]; exact u64_toNat_ofNat_lt (by omega)
  have h0off : u64LtFull maxMemFileBytes 0 = false := by decide
  have hwrOk : u64LtFull maxMemFileBytes (byteArrayLenU64 data) = false :=
    (u64LtFull_eq_false_iff _ _).mpr (by omega)
  have hsumOk : u64LtFull maxMemFileBytes (0 + byteArrayLenU64 data) = false := by
    rw [UInt64.zero_add]; exact hwrOk
  have hwrite : memWrite emptyMemTree name 0 openAtomic data =
      ({ nextTick := emptyMemTree.nextTick + 1
         entries := [{ path := name, node := MemNode.file emptyMemTree.nextTick (chunksOfByteArray data) }] },
       FsResp.okWrite (byteArrayLenU64 data)) := by
    unfold memWrite
    rw [hpar]
    simp only [h0off, hwrOk, hsumOk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnotDot,
      emptyMemTree, findMemEntry, hflag, upsertMemEntry, removeMemEntry]
  rw [hwrite]
  dsimp only
  constructor
  · exact congrArg FsResp.okWrite hwr
  · unfold memRead
    have hself : strEq name name = true := (strEq_iff name name).mpr rfl
    have hwant : (u64Eq maxChunkBytes 0 || u64LtFull maxChunkBytes maxChunkBytes) = false := by
      decide
    simp only [hnotDot, Bool.false_eq_true, ↓reduceIte, findMemEntry, hself, hwant]
    rcases Nat.eq_zero_or_pos data.size with hzero | hpos
    · have hlen0 : byteArrayLenU64 data = 0 := by rw [hwr, hzero]; rfl
      have hchunks : chunksOfByteArray data = [] := by
        unfold chunksOfByteArray
        simp [hlen0, (u64Eq_iff 0 0).mpr rfl]
      have hdataEmpty : data = byteArrayOfList [] := by
        unfold byteArrayOfList
        apply ByteArray.ext
        apply Array.ext'
        have hl : data.data.toList.length = 0 := by rw [Array.length_toList]; exact hzero
        exact List.eq_nil_of_length_eq_zero hl
      rw [hchunks]
      simp only [chunksTotalSize, chunksTotalSizeGo, readChunks]
      rw [hzero, ← hdataEmpty]
      rfl
    · have hne0 : u64Eq (byteArrayLenU64 data) 0 = false := by
        cases h : u64Eq (byteArrayLenU64 data) 0 with
        | false => rfl
        | true =>
          have hz := congrArg UInt64.toNat ((u64Eq_iff _ _).mp h)
          rw [hwrNat] at hz
          change data.size = 0 at hz
          omega
      have hleMc : u64LtFull maxChunkBytes (byteArrayLenU64 data) = false :=
        (u64LtFull_eq_false_iff _ _).mpr (by omega)
      have hchunks : chunksOfByteArray data = [data] := by
        unfold chunksOfByteArray
        simp [hne0, hleMc]
      have htot : chunksTotalSize [data] = UInt64.ofNat data.size := by
        simp [chunksTotalSize, chunksTotalSizeGo, hwr]
      have h0lt : u64LtFull 0 (byteArrayLenU64 data) = true :=
        (u64LtFull_iff _ _).mpr (by rw [hwrNat]; exact hpos)
      have hmcNe0 : u64Eq maxChunkBytes 0 = false := by decide
      have hread : readChunks 0 maxChunkBytes [data] = listOfByteArray data := by
        unfold readChunks
        simp only [hmcNe0, Bool.false_eq_true, ↓reduceIte, h0lt, Bool.not_true, dropU64_eq]
        have hdrop : (listOfByteArray data).drop (0 : UInt64).toNat = listOfByteArray data := by
          simp
        rw [hdrop, UInt64.sub_zero]
        cases hcmp : u64LtFull (byteArrayLenU64 data) maxChunkBytes with
        | true => rfl
        | false =>
          simp only [Bool.not_false, ↓reduceIte, takeU64_eq]
          have hlen : (listOfByteArray data).length = data.size := Array.length_toList
          exact List.take_of_length_le (by rw [hlen]; exact hsize)
      rw [hchunks, htot, hread, byteArrayOfList_listOfByteArray]

/-- **Multi-chunk (`> 4,093` B) write/read roundtrip theorem:** writing a full first chunk `c0`
(`4,093` B) with `openCreateTrunc` and a second chunk `c1` (`1..4,093` B) at offset `4093`
stores both chunks in `MemFsTree` without overflowing a single `--ixos` cell, reports exact
combined size via `memStat`, and reads back exact bytes `c0` at offset `0` and `c1` at
offset `4093`. -/
theorem memFs_multichunk_write_read_roundtrip (name : String) (c0 c1 : ByteArray)
    (hneDot : name ≠ ".")
    (hnoSlash : containsByte 47 (bytesOfStr name) = false)
    (hc0 : c0.size = maxChunkBytes.toNat)
    (hc1Pos : 0 < c1.size)
    (hc1Le : c1.size ≤ maxChunkBytes.toNat) :
    let r0 := memWrite emptyMemTree name 0 openCreateTrunc c0
    let r1 := memWrite r0.1 name maxChunkBytes 0 c1
    r0.2 = FsResp.okWrite maxChunkBytes ∧
    r1.2 = FsResp.okWrite (UInt64.ofNat c1.size) ∧
    memStat r1.1 name =
      FsResp.okStat kindFile (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) ∧
    memRead r1.1 name 0 maxChunkBytes =
      FsResp.okBytes (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) c0 ∧
    memRead r1.1 name maxChunkBytes maxChunkBytes =
      FsResp.okBytes (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) c1 := by
  have hmc : maxChunkBytes.toNat = 4093 := by decide
  have hmm : maxMemFileBytes.toNat = 262144 := by decide
  have hnotDot : strEq name "." = false := by
    cases hs : strEq name "." with
    | false => rfl
    | true => exact absurd ((strEq_iff name ".").mp hs) hneDot
  have hself : strEq name name = true := (strEq_iff name name).mpr rfl
  have hpar0 : checkParentDir emptyMemTree name = none :=
    checkParentDir_single_component emptyMemTree name hnoSlash
  have hc0Len : byteArrayLenU64 c0 = maxChunkBytes := by
    rw [byteArrayLenU64_eq, hc0]
    exact UInt64.ofNat_toNat
  have hc1Len : byteArrayLenU64 c1 = UInt64.ofNat c1.size := byteArrayLenU64_eq c1
  have hc1Nat : (byteArrayLenU64 c1).toNat = c1.size := by
    rw [hc1Len]; exact u64_toNat_ofNat_lt (by omega)
  have hc0Chunks : chunksOfByteArray c0 = [c0] := by
    unfold chunksOfByteArray
    rw [hc0Len]
    have h1 : u64Eq maxChunkBytes 0 = false := by decide
    have h2 : u64LtFull maxChunkBytes maxChunkBytes = false := by decide
    simp [h1, h2]
  have hc1Ne0 : u64Eq (byteArrayLenU64 c1) 0 = false := by
    cases h : u64Eq (byteArrayLenU64 c1) 0 with
    | false => rfl
    | true =>
      have hz := congrArg UInt64.toNat ((u64Eq_iff _ _).mp h)
      rw [hc1Nat] at hz
      change c1.size = 0 at hz
      omega
  have hc1LeMc : u64LtFull maxChunkBytes (byteArrayLenU64 c1) = false :=
    (u64LtFull_eq_false_iff _ _).mpr (by omega)
  have hc1Chunks : chunksOfByteArray c1 = [c1] := by
    unfold chunksOfByteArray
    simp [hc1Ne0, hc1LeMc]
  have hr0 : memWrite emptyMemTree name 0 openCreateTrunc c0 =
      ({ nextTick := emptyMemTree.nextTick + 1
         entries := [{ path := name, node := MemNode.file emptyMemTree.nextTick [c0] }] },
       FsResp.okWrite maxChunkBytes) := by
    unfold memWrite
    have hg1 : u64LtFull maxMemFileBytes 0 = false := by decide
    have hg2 : u64LtFull maxMemFileBytes maxChunkBytes = false := by decide
    have hg3 : u64LtFull maxMemFileBytes (0 + maxChunkBytes) = false := by decide
    have hna : (!u64Eq (openCreateTrunc &&& openAtomic) 0) = false := by decide
    have hcr : (!u64Eq (openCreateTrunc &&& openCreate) 0) = true := by decide
    have hsp : spliceChunks [] c0 0 = [c0] := by
      unfold spliceChunks
      simp only [chunksTotalSize, chunksTotalSizeGo, hc0Chunks]
      have hlt : u64LtFull 0 0 = false := by decide
      have heq : u64Eq 0 0 = true := by decide
      simp [hlt, heq, appendChunks, revAcc]
    rw [hc0Len, hpar0]
    simp only [hg1, hg2, hg3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnotDot,
      emptyMemTree, findMemEntry, hna, hcr, hsp, upsertMemEntry, removeMemEntry]
  rw [hr0]
  dsimp only
  let t1 : MemFsTree :=
    { nextTick := emptyMemTree.nextTick + 1
      entries := [{ path := name, node := MemNode.file emptyMemTree.nextTick [c0] }] }
  have hpar1 : checkParentDir t1 name = none :=
    checkParentDir_single_component t1 name hnoSlash
  have hsumNat : (maxChunkBytes + byteArrayLenU64 c1).toNat = 4093 + c1.size := by
    rw [UInt64.toNat_add, hmc, hc1Nat, Nat.mod_eq_of_lt (by omega)]
  have hsp1 : spliceChunks [c0] c1 maxChunkBytes = [c0, c1] := by
    unfold spliceChunks
    have htot0 : chunksTotalSize [c0] = maxChunkBytes := by
      simp [chunksTotalSize, chunksTotalSizeGo, hc0Len]
    rw [htot0, hc1Chunks]
    have hlt : u64LtFull maxChunkBytes maxChunkBytes = false := by decide
    have heq : u64Eq maxChunkBytes maxChunkBytes = true := by decide
    simp only [hlt, Bool.false_eq_true, ↓reduceIte, heq]
    unfold appendChunks
    simp only [revAcc, hc0Len]
    have hgt : u64LtFull maxChunkBytes (maxChunkBytes + byteArrayLenU64 c1) = true :=
      (u64LtFull_iff _ _).mpr (by rw [hsumNat, hmc]; omega)
    simp [hgt, appRev]
  have hr1 : memWrite t1 name maxChunkBytes 0 c1 =
      ({ nextTick := emptyMemTree.nextTick + 1 + 1
         entries := [{ path := name, node := MemNode.file (emptyMemTree.nextTick + 1) [c0, c1] }] },
       FsResp.okWrite (UInt64.ofNat c1.size)) := by
    unfold memWrite
    have hg1 : u64LtFull maxMemFileBytes maxChunkBytes = false := by decide
    have hg2 : u64LtFull maxMemFileBytes (byteArrayLenU64 c1) = false :=
      (u64LtFull_eq_false_iff _ _).mpr (by omega)
    have hg3 : u64LtFull maxMemFileBytes (maxChunkBytes + byteArrayLenU64 c1) = false :=
      (u64LtFull_eq_false_iff _ _).mpr (by rw [hsumNat, hmm]; omega)
    have hna : (!u64Eq ((0 : UInt64) &&& openAtomic) 0) = false := by decide
    have hnt : (!u64Eq ((0 : UInt64) &&& openTrunc) 0) = false := by decide
    rw [hpar1]
    simp only [hg1, hg2, hg3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnotDot,
      t1, findMemEntry, hself, hna, hnt, hsp1, upsertMemEntry, removeMemEntry]
    rw [hc1Len]
  change FsResp.okWrite maxChunkBytes = FsResp.okWrite maxChunkBytes ∧
    (memWrite t1 name maxChunkBytes 0 c1).2 = FsResp.okWrite (UInt64.ofNat c1.size) ∧
    memStat (memWrite t1 name maxChunkBytes 0 c1).1 name =
      FsResp.okStat kindFile (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) ∧
    memRead (memWrite t1 name maxChunkBytes 0 c1).1 name 0 maxChunkBytes =
      FsResp.okBytes (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) c0 ∧
    memRead (memWrite t1 name maxChunkBytes 0 c1).1 name maxChunkBytes maxChunkBytes =
      FsResp.okBytes (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) c1
  rw [hr1]
  dsimp only
  have htot01 : chunksTotalSize [c0, c1] = maxChunkBytes + UInt64.ofNat c1.size := by
    simp [chunksTotalSize, chunksTotalSizeGo, hc0Len, hc1Len]
  have hwant : (u64Eq maxChunkBytes 0 || u64LtFull maxChunkBytes maxChunkBytes) = false := by
    decide
  have hmcNe0 : u64Eq maxChunkBytes 0 = false := by decide
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold memStat
    simp [hnotDot, findMemEntry, hself, htot01]
  · unfold memRead
    simp only [hnotDot, Bool.false_eq_true, ↓reduceIte, findMemEntry, hself, hwant, htot01]
    have hread0 : readChunks 0 maxChunkBytes [c0, c1] = listOfByteArray c0 := by
      unfold readChunks
      have h0lt : u64LtFull 0 maxChunkBytes = true := by decide
      have hmcLt : u64LtFull (maxChunkBytes - 0) maxChunkBytes = false := by decide
      simp only [hmcNe0, Bool.false_eq_true, ↓reduceIte, hc0Len, h0lt, Bool.not_true,
        hmcLt, Bool.not_false, dropU64_eq, takeU64_eq]
      have hdrop : (listOfByteArray c0).drop (0 : UInt64).toNat = listOfByteArray c0 := by simp
      have hlen : (listOfByteArray c0).length = c0.size := Array.length_toList
      rw [hdrop]
      exact List.take_of_length_le (by rw [hlen, hc0]; exact Nat.le_refl _)
    rw [hread0, byteArrayOfList_listOfByteArray]
  · unfold memRead
    simp only [hnotDot, Bool.false_eq_true, ↓reduceIte, findMemEntry, hself, hwant, htot01]
    have hread1 : readChunks maxChunkBytes maxChunkBytes [c0, c1] = listOfByteArray c1 := by
      unfold readChunks
      have hmcLt : u64LtFull maxChunkBytes maxChunkBytes = false := by decide
      simp only [hmcNe0, Bool.false_eq_true, ↓reduceIte, hc0Len, hmcLt, Bool.not_false,
        UInt64.sub_self]
      unfold readChunks
      have h0lt : u64LtFull 0 (byteArrayLenU64 c1) = true :=
        (u64LtFull_iff _ _).mpr (by rw [hc1Nat]; exact hc1Pos)
      simp only [hmcNe0, Bool.false_eq_true, ↓reduceIte, h0lt, Bool.not_true, dropU64_eq,
        UInt64.sub_zero]
      have hdrop : (listOfByteArray c1).drop (0 : UInt64).toNat = listOfByteArray c1 := by simp
      rw [hdrop]
      cases u64LtFull (byteArrayLenU64 c1) maxChunkBytes with
      | true => rfl
      | false =>
        simp only [Bool.not_false, ↓reduceIte, takeU64_eq]
        have hlen : (listOfByteArray c1).length = c1.size := Array.length_toList
        exact List.take_of_length_le (by rw [hlen]; exact hc1Le)
    rw [hread1, byteArrayOfList_listOfByteArray]

/-- Concrete non-vacuity witness for `memFs_multichunk_write_read_roundtrip` writing a 4,193-byte
file across two chunks (`4,093 B` + `100 B`) and reading back both chunks losslessly. -/
theorem memFs_multichunk_write_read_roundtrip_witness :
    let c0 := ByteArray.mk (Array.replicate 4093 (65 : UInt8))
    let c1 := ByteArray.mk (Array.replicate 100 (66 : UInt8))
    let r0 := memWrite emptyMemTree "big.bin" 0 openCreateTrunc c0
    let r1 := memWrite r0.1 "big.bin" maxChunkBytes 0 c1
    r0.2 = FsResp.okWrite maxChunkBytes ∧
    r1.2 = FsResp.okWrite (UInt64.ofNat c1.size) ∧
    memStat r1.1 "big.bin" =
      FsResp.okStat kindFile (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) ∧
    memRead r1.1 "big.bin" 0 maxChunkBytes =
      FsResp.okBytes (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) c0 ∧
    memRead r1.1 "big.bin" maxChunkBytes maxChunkBytes =
      FsResp.okBytes (maxChunkBytes + UInt64.ofNat c1.size) (emptyMemTree.nextTick + 1) c1 :=
  memFs_multichunk_write_read_roundtrip "big.bin"
    (ByteArray.mk (Array.replicate 4093 (65 : UInt8)))
    (ByteArray.mk (Array.replicate 100 (66 : UInt8)))
    (by decide) (by decide) (by simp [ByteArray.size, maxChunkBytes])
    (by simp [ByteArray.size]) (by simp [ByteArray.size, maxChunkBytes])

private theorem formatDirEntriesCappedRev_len_le (maxBytes used : UInt64) (acc : List UInt8)
    (items : List DirListingItem)
    (hmax : maxBytes.toNat < 2 ^ 63)
    (hacc : acc.length = used.toNat)
    (hle : used.toNat ≤ maxBytes.toNat)
    (hlines : ∀ item ∈ items, (formatDirEntry item).length < 2 ^ 63) :
    (formatDirEntriesCappedRev maxBytes used acc items).length ≤ maxBytes.toNat := by
  induction items generalizing used acc with
  | nil =>
    simp [formatDirEntriesCappedRev, revAcc_eq, hacc, hle]
  | cons item rest ih =>
    unfold formatDirEntriesCappedRev
    dsimp only
    have hlineLt : (formatDirEntry item).length < 2 ^ 63 := hlines item (List.mem_cons_self ..)
    have hlineU : (listLenU64 (formatDirEntry item)).toNat = (formatDirEntry item).length := by
      rw [listLenU64_eq]; exact u64_toNat_ofNat_lt (by omega)
    cases h1 : u64LtFull maxBytes (listLenU64 (formatDirEntry item)) with
    | true =>
      simp [revAcc_eq, hacc, hle]
    | false =>
      have hlineLe : (formatDirEntry item).length ≤ maxBytes.toNat := by
        have := (u64LtFull_eq_false_iff _ _).mp h1
        rw [hlineU] at this
        exact this
      cases h2 : u64LtFull maxBytes (used + listLenU64 (formatDirEntry item)) with
      | true =>
        simp [revAcc_eq, hacc, hle]
      | false =>
        have hsumNat : (used + listLenU64 (formatDirEntry item)).toNat =
            used.toNat + (formatDirEntry item).length := by
          rw [UInt64.toNat_add, hlineU, Nat.mod_eq_of_lt (by omega)]
        have hsumLe : (used + listLenU64 (formatDirEntry item)).toNat ≤ maxBytes.toNat :=
          (u64LtFull_eq_false_iff _ _).mp h2
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        apply ih (used + listLenU64 (formatDirEntry item)) (revAcc acc (formatDirEntry item))
        · rw [revAcc_eq, List.length_append, List.length_reverse, hacc, hsumNat]
          omega
        · exact hsumLe
        · intro x hx
          exact hlines x (List.mem_cons_of_mem item hx)

/-- `formatDirEntries` always produces a byte buffer of length `≤ maxChunkBytes` (4,093 B),
preventing single-slab `ByteArray` overflow on large directories under `--ixos`. -/
theorem formatDirEntries_len_le (items : List DirListingItem)
    (hlines : ∀ item ∈ items, (formatDirEntry item).length < 2 ^ 63) :
    (formatDirEntries items).length ≤ maxChunkBytes.toNat :=
  formatDirEntriesCappedRev_len_le maxChunkBytes 0 [] items (by decide) rfl (by decide) hlines

private theorem renameDirExceedsMaxLen_of_mem (oldBytes : List UInt8) (newLen : UInt64)
    (entries : List MemEntry) (e : MemEntry) (suffix : List UInt8)
    (hmem : e ∈ entries)
    (hpre : stripPrefixBytes oldBytes (bytesOfStr e.path) = some (47 :: suffix))
    (hsuf : suffix.length < 2 ^ 63)
    (hnew : newLen.toNat ≤ maxPathLen.toNat)
    (hover : maxPathLen.toNat < newLen.toNat + 1 + suffix.length) :
    renameDirExceedsMaxLen oldBytes newLen entries = true := by
  have hmpl : maxPathLen.toNat = 255 := by decide
  induction entries with
  | nil => cases hmem
  | cons x rest ih =>
    unfold renameDirExceedsMaxLen
    cases hmem with
    | head =>
      dsimp only
      rw [hpre]
      have h47 : u8Eq 47 47 = true := by decide
      simp only [h47, ↓reduceIte]
      have hsufNat : (listLenU64 suffix).toNat = suffix.length := by
        rw [listLenU64_eq]; exact u64_toNat_ofNat_lt (by omega)
      cases h1 : u64LtFull maxPathLen (listLenU64 suffix) with
      | true => simp
      | false =>
        have hsufLe : suffix.length ≤ maxPathLen.toNat := by
          have := (u64LtFull_eq_false_iff _ _).mp h1
          rw [hsufNat] at this
          exact this
        have hsumNat : (newLen + 1 + listLenU64 suffix).toNat = newLen.toNat + 1 + suffix.length := by
          have h1n : (1 : UInt64).toNat = 1 := by decide
          rw [UInt64.toNat_add, UInt64.toNat_add, h1n, hsufNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : u64LtFull maxPathLen (newLen + 1 + listLenU64 suffix) = true :=
          (u64LtFull_iff _ _).mpr (by rw [hsumNat]; exact hover)
        simp [h2]
    | tail _ hm =>
      dsimp only
      simp only [ih hm, ite_self]

/-- Directory rename fails closed with `errNameTooLong` (`36`) and leaves `tree` unchanged
whenever any rewritten descendant path `newPath ++ "/" ++ suffix` would exceed `maxPathLen`
(255 bytes). -/
theorem memRename_descendant_too_long_rejected (tree : MemFsTree) (oldPath newPath : String)
    (mtime : UInt64) (e : MemEntry) (suffix : List UInt8)
    (holdNeDot : oldPath ≠ ".")
    (hnewNeDot : newPath ≠ ".")
    (hsrc : findMemEntry tree.entries oldPath = some (MemNode.dir mtime))
    (hne : oldPath ≠ newPath)
    (hnotSub : isStrictSubpathOf oldPath newPath = false)
    (hnewLen : (bytesOfStr newPath).length ≤ maxPathLen.toNat)
    (hpar : checkParentDir tree newPath = none)
    (hmem : e ∈ tree.entries)
    (hpre : stripPrefixBytes (bytesOfStr oldPath) (bytesOfStr e.path) = some (47 :: suffix))
    (hsuf : suffix.length < 2 ^ 63)
    (hover : maxPathLen.toNat < (bytesOfStr newPath).length + 1 + suffix.length) :
    memRename tree oldPath newPath = (tree, FsResp.err errNameTooLong) := by
  have hmpl : maxPathLen.toNat = 255 := by decide
  have h1 : strEq oldPath "." = false := by
    cases h : strEq oldPath "." with
    | false => rfl
    | true => exact absurd ((strEq_iff _ _).mp h) holdNeDot
  have h2 : strEq newPath "." = false := by
    cases h : strEq newPath "." with
    | false => rfl
    | true => exact absurd ((strEq_iff _ _).mp h) hnewNeDot
  have h3 : strEq oldPath newPath = false := by
    cases h : strEq oldPath newPath with
    | false => rfl
    | true => exact absurd ((strEq_iff _ _).mp h) hne
  have hnewNat : (listLenU64 (bytesOfStr newPath)).toNat = (bytesOfStr newPath).length := by
    rw [listLenU64_eq]; exact u64_toNat_ofNat_lt (by omega)
  have hlenOk : u64LtFull maxPathLen (listLenU64 (bytesOfStr newPath)) = false := by
    apply (u64LtFull_eq_false_iff _ _).mpr
    rw [hnewNat]
    exact hnewLen
  have htooLong : renameDirExceedsMaxLen (bytesOfStr oldPath) (listLenU64 (bytesOfStr newPath))
      tree.entries = true :=
    renameDirExceedsMaxLen_of_mem (bytesOfStr oldPath) (listLenU64 (bytesOfStr newPath))
      tree.entries e suffix hmem hpre hsuf (by rw [hnewNat]; exact hnewLen) (by rw [hnewNat]; exact hover)
  unfold memRename
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsrc, h3, hnotSub, hlenOk,
    hpar, htooLong]

/-- Concrete non-vacuity witness: renaming directory `"a"` containing a 130-byte child to a
130-byte directory name (rewritten descendant length 261 > `maxPathLen = 255`) fails closed
with `errNameTooLong` (`36`) and leaves the tree unchanged. -/
theorem memRename_descendant_too_long_rejected_witness :
    let sufBytes : List UInt8 := List.replicate 130 (120 : UInt8)
    let dstBytes : List UInt8 := List.replicate 130 (121 : UInt8)
    let childPath : String := strOfBytes (97 :: 47 :: sufBytes)
    let dstDir : String := strOfBytes dstBytes
    let t : MemFsTree :=
      { nextTick := 4
        entries :=
          [ { path := "a", node := MemNode.dir 2 }
          , { path := childPath, node := MemNode.file 3 [] } ] }
    memRename t "a" dstDir = (t, FsResp.err errNameTooLong) := by
  let sufBytes : List UInt8 := List.replicate 130 (120 : UInt8)
  let dstBytes : List UInt8 := List.replicate 130 (121 : UInt8)
  let childPath : String := strOfBytes (97 :: 47 :: sufBytes)
  let dstDir : String := strOfBytes dstBytes
  let childEntry : MemEntry := { path := childPath, node := MemNode.file 3 [] }
  let t : MemFsTree :=
    { nextTick := 4
      entries := [{ path := "a", node := MemNode.dir 2 }, childEntry] }
  have hchildBytes : bytesOfStr childPath = 97 :: 47 :: sufBytes := by
    apply bytesOfStr_strOfBytes_ascii
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb1
    · decide
    · rcases List.mem_cons.mp hb1 with rfl | hb2
      · decide
      · rw [(List.mem_replicate.mp hb2).2]; decide
  have hdstBytes : bytesOfStr dstDir = dstBytes := by
    apply bytesOfStr_strOfBytes_ascii
    intro b hb
    rw [(List.mem_replicate.mp hb).2]; decide
  have haBytes : bytesOfStr "a" = [97] := by decide
  have hdotBytes : bytesOfStr "." = [46] := by decide
  have hdstNeDot : dstDir ≠ "." := by
    intro heq
    have h := congrArg bytesOfStr heq
    rw [hdstBytes, hdotBytes] at h
    have hl := congrArg List.length h
    simp [dstBytes] at hl
  have haNeDst : "a" ≠ dstDir := by
    intro heq
    have h := congrArg bytesOfStr heq
    rw [haBytes, hdstBytes] at h
    have hl := congrArg List.length h
    simp [dstBytes] at hl
  have hnotSub : isStrictSubpathOf "a" dstDir = false := by
    unfold isStrictSubpathOf
    rw [haBytes, hdstBytes]
    have hcons : dstBytes = 121 :: List.replicate 129 (121 : UInt8) := rfl
    rw [hcons]
    have hne : u8Eq 97 121 = false := by decide
    simp [stripPrefixBytes, hne]
  have hnoSlash : containsByte 47 (bytesOfStr dstDir) = false := by
    rw [hdstBytes, containsByte_eq_false_iff]
    intro b hb
    rw [(List.mem_replicate.mp hb).2]
    decide
  have hpre : stripPrefixBytes (bytesOfStr "a") (bytesOfStr childEntry.path) =
      some (47 :: sufBytes) := by
    change stripPrefixBytes (bytesOfStr "a") (bytesOfStr childPath) = some (47 :: sufBytes)
    rw [haBytes, hchildBytes]
    rfl
  exact memRename_descendant_too_long_rejected t "a" dstDir 2 childEntry sufBytes
    (by decide) hdstNeDot rfl haNeDst hnotSub
    (by rw [hdstBytes]; simp [dstBytes, maxPathLen])
    (checkParentDir_single_component t dstDir hnoSlash)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    hpre
    (by simp [sufBytes])
    (by rw [hdstBytes]; simp [dstBytes, sufBytes, maxPathLen])

/-! ### Concrete Non-Vacuity Checks for `MemFsTree` -/

theorem memFs_initialMockTree_reads_hello :
    memRead initialMockTree "hello.txt" 0 maxChunkBytes =
      FsResp.okBytes 21 1 "from-overlay-mock-fs!".toByteArray :=
  rfl

theorem memFs_mkdir_stat_kindDir :
    (memMkdir emptyMemTree "docs").2 = FsResp.okUnit 0 ∧
    memStat (memMkdir emptyMemTree "docs").1 "docs" = FsResp.okStat kindDir 0 2 :=
  ⟨rfl, rfl⟩

theorem memFs_unlink_removes_file :
    (memUnlink initialMockTree "hello.txt" 0).2 = FsResp.okUnit 0 ∧
    memStat (memUnlink initialMockTree "hello.txt" 0).1 "hello.txt" = FsResp.err errNoEnt :=
  ⟨rfl, rfl⟩

theorem memFs_write_atomic_read_roundtrip_witness :
    let data := "hello-ixos".toByteArray
    let res := memWrite emptyMemTree "note.txt" 0 openAtomic data
    res.2 = FsResp.okWrite (UInt64.ofNat data.size) ∧
    memRead res.1 "note.txt" 0 maxChunkBytes =
      FsResp.okBytes (UInt64.ofNat data.size) emptyMemTree.nextTick data :=
  memFs_write_atomic_read_roundtrip "note.txt" "hello-ixos".toByteArray
    (by decide) (by decide) (by decide)

/-! ### Deterministic Directory Sorting (`sortDirEntries_sorted`) -/

/-- Lexicographic non-decreasing order on directory listing entries via `bytesLt`. -/
def DirSorted (xs : List DirListingItem) : Prop :=
  List.Pairwise (fun a b => bytesLt b.nameBytes a.nameBytes = false) xs

private theorem bytesLt_asymm (xs ys : List UInt8) (h : bytesLt xs ys = true) :
    bytesLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases h
    | cons _ _ => rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      unfold bytesLt at h ⊢
      cases hab : u8Eq a b with
      | true =>
        have heq : a = b := (u8Eq_iff a b).mp hab
        subst heq
        simp only [hab, ↓reduceIte] at h ⊢
        exact ih ys h
      | false =>
        have hba : u8Eq b a = false := by
          cases h' : u8Eq b a with
          | false => rfl
          | true =>
            rw [(u8Eq_iff a b).mpr ((u8Eq_iff b a).mp h').symm] at hab
            cases hab
        simp only [hab, hba, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hlt := (u64Lt_iff_lt (u8_toUInt64_lt a) (u8_toUInt64_lt b)).mp h
        exact (u64Lt_eq_false_iff_le (u8_toUInt64_lt b) (u8_toUInt64_lt a)).mpr (Nat.le_of_lt hlt)

private theorem bytesLt_trans (xs ys zs : List UInt8)
    (h1 : bytesLt xs ys = true) (h2 : bytesLt ys zs = true) :
    bytesLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases h1
    | cons _ _ =>
      cases zs with
      | nil => cases h2
      | cons _ _ => rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases h1
    | cons b ys =>
      cases zs with
      | nil => cases h2
      | cons c zs =>
        unfold bytesLt at h1 h2 ⊢
        cases hab : u8Eq a b with
        | true =>
          have heq1 : a = b := (u8Eq_iff a b).mp hab
          subst heq1
          simp only [hab, ↓reduceIte] at h1
          cases hbc : u8Eq a c with
          | true =>
            simp only [hbc, ↓reduceIte] at h2 ⊢
            exact ih ys zs h1 h2
          | false =>
            simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact h2
        | false =>
          simp only [hab, Bool.false_eq_true, ↓reduceIte] at h1
          have hlt1 := (u64Lt_iff_lt (u8_toUInt64_lt a) (u8_toUInt64_lt b)).mp h1
          cases hbc : u8Eq b c with
          | true =>
            have heq2 : b = c := (u8Eq_iff b c).mp hbc
            subst heq2
            simp only [hab, Bool.false_eq_true, ↓reduceIte]
            exact h1
          | false =>
            simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h2
            have hlt2 := (u64Lt_iff_lt (u8_toUInt64_lt b) (u8_toUInt64_lt c)).mp h2
            have hlt13 : a.toUInt64.toNat < c.toUInt64.toNat := Nat.lt_trans hlt1 hlt2
            have hac : u8Eq a c = false := by
              cases h' : u8Eq a c with
              | false => rfl
              | true =>
                have heq := (u8Eq_iff a c).mp h'
                subst heq
                omega
            simp only [hac, Bool.false_eq_true, ↓reduceIte]
            exact (u64Lt_iff_lt (u8_toUInt64_lt a) (u8_toUInt64_lt c)).mpr hlt13

private theorem bytesLt_trichotomy (xs ys : List UInt8) :
    bytesLt xs ys = true ∨ xs = ys ∨ bytesLt ys xs = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons a xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b ys =>
      unfold bytesLt
      cases hab : u8Eq a b with
      | true =>
        have heq : a = b := (u8Eq_iff a b).mp hab
        subst heq
        simp only [hab, ↓reduceIte]
        rcases ih ys with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      | false =>
        have hne : a ≠ b := fun h => by rw [(u8Eq_iff a b).mpr h] at hab; cases hab
        have hba : u8Eq b a = false := by
          cases h' : u8Eq b a with
          | false => rfl
          | true => exact absurd ((u8Eq_iff b a).mp h').symm hne
        simp only [hba, Bool.false_eq_true, ↓reduceIte]
        have hnatNe : a.toUInt64.toNat ≠ b.toUInt64.toNat := by
          intro h
          have h1 := UInt8.toNat_toUInt64 a
          have h2 := UInt8.toNat_toUInt64 b
          exact hne (UInt8.toNat_inj.mp (by omega))
        cases Nat.lt_or_gt_of_ne hnatNe with
        | inl hlt =>
          exact Or.inl ((u64Lt_iff_lt (u8_toUInt64_lt a) (u8_toUInt64_lt b)).mpr hlt)
        | inr hgt =>
          exact Or.inr (Or.inr ((u64Lt_iff_lt (u8_toUInt64_lt b) (u8_toUInt64_lt a)).mpr hgt))

private theorem bytesLe_trans (xs ys zs : List UInt8)
    (h1 : bytesLt ys xs = false) (h2 : bytesLt zs ys = false) :
    bytesLt zs xs = false := by
  rcases bytesLt_trichotomy xs ys with hxy | rfl | hyx
  · rcases bytesLt_trichotomy ys zs with hyz | rfl | hzy
    · exact bytesLt_asymm xs zs (bytesLt_trans xs ys zs hxy hyz)
    · exact bytesLt_asymm xs ys hxy
    · rw [hzy] at h2; cases h2
  · exact h2
  · rw [hyx] at h1; cases h1

private theorem mem_insertDirEntry (item : DirListingItem) (xs : List DirListingItem)
    (z : DirListingItem) (hz : z ∈ insertDirEntry item xs) :
    z = item ∨ z ∈ xs := by
  induction xs with
  | nil =>
    simp only [insertDirEntry, List.mem_singleton] at hz
    exact Or.inl hz
  | cons x rest ih =>
    unfold insertDirEntry at hz
    split at hz
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem x hmem)
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hmem with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hm)

private theorem dirSorted_insertDirEntry (item : DirListingItem) (xs : List DirListingItem)
    (hxs : DirSorted xs) :
    DirSorted (insertDirEntry item xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ item
  | cons x rest ih =>
    unfold DirSorted at hxs ⊢
    rw [List.pairwise_cons] at hxs
    rcases hxs with ⟨hx, hrest⟩
    unfold insertDirEntry
    cases hlt : bytesLt item.nameBytes x.nameBytes with
    | true =>
      simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hx, hrest⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with hyx | hmem
      · rw [hyx]
        exact bytesLt_asymm item.nameBytes x.nameBytes hlt
      · exact bytesLe_trans item.nameBytes x.nameBytes y.nameBytes
          (bytesLt_asymm item.nameBytes x.nameBytes hlt) (hx y hmem)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ih hrest⟩
      intro z hz
      rcases mem_insertDirEntry item rest z hz with rfl | hmem
      · exact hlt
      · exact hx z hmem

theorem sortDirEntries_sorted (xs : List DirListingItem) :
    DirSorted (sortDirEntries xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    exact dirSorted_insertDirEntry x (sortDirEntries rest) ih

private theorem mem_insertDirEntry_iff (item : DirListingItem) (xs : List DirListingItem)
    (z : DirListingItem) :
    z ∈ insertDirEntry item xs ↔ z = item ∨ z ∈ xs := by
  constructor
  · exact mem_insertDirEntry item xs z
  · intro h
    induction xs with
    | nil =>
      rcases h with rfl | hm
      · exact List.mem_cons_self ..
      · cases hm
    | cons x rest ih =>
      unfold insertDirEntry
      split
      · rcases h with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem item hm
      · rcases h with rfl | hm
        · exact List.mem_cons_of_mem x (ih (Or.inl rfl))
        · cases hm with
          | head => exact List.mem_cons_self ..
          | tail _ hrest => exact List.mem_cons_of_mem x (ih (Or.inr hrest))

theorem sortDirEntries_mem (xs : List DirListingItem) (z : DirListingItem) :
    z ∈ sortDirEntries xs ↔ z ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sortDirEntries, mem_insertDirEntry_iff, ih, List.mem_cons]

/-! ## 5. Host-Mount Linux FS Server (`IxOS.FsServer.linuxDispatchReq`) Theorems -/

/-- In the executed host-mount Linux FS server (`linuxDispatchReq`), every mutating request
targeting `"."` or `""` (`write`, `mkdir`, `unlink`, and `rename` in either source or
destination position) immediately replies `FsResp.err errAcces` without issuing any host
filesystem syscall and leaving `cache` untouched — even for an attenuated writable
subdirectory `MountCap`. -/
theorem linuxDispatchReq_mutating_dot_rejected (caps : List MountCap)
    (cache : List PageCacheEntry) (cap : MountCap) :
    (∀ off fl d,
      linuxDispatchReq caps cache cap (FsReq.write "." off fl d) =
        linuxReply caps cache cap.respCid (FsResp.err errAcces) ∧
      linuxDispatchReq caps cache cap (FsReq.write "" off fl d) =
        linuxReply caps cache cap.respCid (FsResp.err errAcces)) ∧
    (linuxDispatchReq caps cache cap (FsReq.mkdir ".") =
       linuxReply caps cache cap.respCid (FsResp.err errAcces) ∧
     linuxDispatchReq caps cache cap (FsReq.mkdir "") =
       linuxReply caps cache cap.respCid (FsResp.err errAcces)) ∧
    (∀ isDir,
      linuxDispatchReq caps cache cap (FsReq.unlink "." isDir) =
        linuxReply caps cache cap.respCid (FsResp.err errAcces) ∧
      linuxDispatchReq caps cache cap (FsReq.unlink "" isDir) =
        linuxReply caps cache cap.respCid (FsResp.err errAcces)) ∧
    (∀ other,
      linuxDispatchReq caps cache cap (FsReq.rename "." other) =
        linuxReply caps cache cap.respCid (FsResp.err errAcces) ∧
      linuxDispatchReq caps cache cap (FsReq.rename "" other) =
        linuxReply caps cache cap.respCid (FsResp.err errAcces) ∧
      linuxDispatchReq caps cache cap (FsReq.rename other ".") =
        linuxReply caps cache cap.respCid (FsResp.err errAcces) ∧
      linuxDispatchReq caps cache cap (FsReq.rename other "") =
        linuxReply caps cache cap.respCid (FsResp.err errAcces)) := by
  have hdot := (resolveChildUnderPrefix_rejects_dot cap.prefix).2
  have hemp := (resolveChildUnderPrefix_rejects_dot cap.prefix).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off fl d
    constructor
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hdot]
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hemp]
  · constructor
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hdot]
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hemp]
  · intro isDir
    constructor
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hdot]
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hemp]
  · intro other
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hdot]
    · simp only [linuxDispatchReq]; cases canMutate cap <;> simp [hemp]
    · simp only [linuxDispatchReq]; cases canMutate cap
      · rfl
      · cases resolveChildUnderPrefix cap.prefix other <;> simp [hdot]
    · simp only [linuxDispatchReq]; cases canMutate cap
      · rfl
      · cases resolveChildUnderPrefix cap.prefix other <;> simp [hemp]

/-- Concrete non-vacuity witness for `linuxDispatchReq_mutating_dot_rejected` with an attenuated
writable subdirectory `MountCap` scoped to `"alice"`. -/
theorem linuxDispatchReq_mutating_dot_rejected_witness :
    let subRwCap : MountCap :=
      { reqCid := 2, respCid := 3, writable := true, isRoot := false, «prefix» := "alice" }
    linuxDispatchReq [subRwCap] [] subRwCap (FsReq.unlink "." 1) =
      linuxReply [subRwCap] [] 3 (FsResp.err errAcces) ∧
    linuxDispatchReq [subRwCap] [] subRwCap (FsReq.write "." 0 openAtomic "pwn".toByteArray) =
      linuxReply [subRwCap] [] 3 (FsResp.err errAcces) := by
  dsimp only
  have h := linuxDispatchReq_mutating_dot_rejected
    [{ reqCid := 2, respCid := 3, writable := true, isRoot := false, «prefix» := "alice" }]
    []
    { reqCid := 2, respCid := 3, writable := true, isRoot := false, «prefix» := "alice" }
  exact ⟨(h.2.2.1 1).1, (h.1 0 openAtomic "pwn".toByteArray).1⟩

/-- In the executed host-mount Linux FS server (`linuxDispatchReq`), every authorized
`FsReq.rename` flushes the entire `PF_R` page cache (`invalidateAll cache = []`), guaranteeing
that no cached descendant beneath a renamed directory can ever be served stale or remain pinned. -/
theorem linuxDispatchReq_rename_invalidates_cache (caps : List MountCap)
    (cache : List PageCacheEntry) (cap : MountCap) (oldPath newPath h1 h2 : String)
    (hw : cap.writable = true)
    (h1ok : resolveChildUnderPrefix cap.prefix oldPath = some h1)
    (h2ok : resolveChildUnderPrefix cap.prefix newPath = some h2) :
    linuxDispatchReq caps cache cap (FsReq.rename oldPath newPath) =
      FsServerStep.hostFsRename h1 h2
        (LinuxFsState.afterUnit caps (invalidateAll cache) cap.respCid) ∧
    (∀ p off reqLen sz mtime,
      lookupCache (invalidateAll cache) p off reqLen sz mtime = none) := by
  constructor
  · simp [linuxDispatchReq, canMutate, hw, h1ok, h2ok]
  · intro p off reqLen sz mtime
    rfl

/-- Concrete non-vacuity witness: renaming `"dir1"` to `"dir2"` clears a previously cached
`PF_R` page-cache entry for descendant `"dir1/sub/file.txt"`. -/
theorem linuxDispatchReq_rename_invalidates_cache_witness :
    let rootCap := rootMountCap 0 1 true
    let cached : PageCacheEntry :=
      { hostPath := "dir1/sub/file.txt"
        offset   := 0
        reqLen   := maxChunkBytes
        fileSize := 5
        mtime    := 10
        resp     := FsResp.okBytes 5 10 "hello".toByteArray }
    let cache := insertCache maxPageCache [] cached
    lookupCache cache "dir1/sub/file.txt" 0 maxChunkBytes 5 10 = some cached.resp ∧
    linuxDispatchReq [rootCap] cache rootCap (FsReq.rename "dir1" "dir2") =
      FsServerStep.hostFsRename "dir1" "dir2"
        (LinuxFsState.afterUnit [rootCap] [] rootCap.respCid) ∧
    lookupCache [] "dir1/sub/file.txt" 0 maxChunkBytes 5 10 = none := by
  refine ⟨rfl, ?_, rfl⟩
  exact (linuxDispatchReq_rename_invalidates_cache [rootMountCap 0 1 true]
    (insertCache maxPageCache []
      { hostPath := "dir1/sub/file.txt"
        offset   := 0
        reqLen   := maxChunkBytes
        fileSize := 5
        mtime    := 10
        resp     := FsResp.okBytes 5 10 "hello".toByteArray })
    (rootMountCap 0 1 true) "dir1" "dir2" "dir1" "dir2" rfl (by decide) (by decide)).1

end IxOS.FsProof
