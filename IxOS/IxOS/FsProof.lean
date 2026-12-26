import IxOS.FsCore

/-!
# Formal Soundness & Confinement Proofs for `IxOS.FsCore` (`IxOS.FsProof`)

Machine-checked soundness, path confinement, monotonic capability attenuation,
bounded `PF_R` page-cache integrity, and pure-Ix in-memory VFS theorems proved
**directly about the executed functions in `IxOS.FsCore`**, using exclusively
Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `native_decide`, zero `bv_decide`, zero custom axioms):

1. **Path Confinement & Validation (`isValidRelBytes`, `resolveUnderPrefixBytes`,
   `resolveUnderPrefix`)**:
   Rejects empty paths, leading/trailing `'/'`, `"//"`, `".."`, control bytes
   (`< 0x20`, including NUL), `'\\'`, and non-ASCII bytes (`>= 128`); confines
   all resolved paths strictly beneath any non-empty capability prefix; rejects
   all canonical traversal strings for every prefix.
2. **Capability Mount Table & Monotonic Attenuation (`MountCap`, `canMutate`,
   `canQuit`, `mintAttenuatedCap`)**:
   Read-only capabilities cannot mutate and cannot mint writable children;
   non-root capabilities cannot quit; minted children are never root.
3. **Bounded Zero-Copy `PF_R` Page Cache (`lookupCache`, `insertCache`,
   `invalidatePath`, `invalidateAll`)**:
   Exact path invalidation clears all matching entries while preserving all
   other paths; full flush clears all entries; insertion respects `maxCap` and
   makes the inserted entry immediately retrievable whenever `maxCap ≠ 0`.
4. **Pure-Ix In-Memory VFS (`MemFsTree`, `memFsDispatch`, `sortDirEntries`)**:
   Read-only capabilities preserve the tree across all requests and refuse all
   mutating requests with `errAcces`; non-root capabilities refuse `quit` with
   `errAcces`; atomic write followed by read roundtrips byte-for-byte;
   `sortDirEntries` produces lexicographically sorted listings (`DirSorted`),
   accompanied by concrete non-vacuity checks.
-/

set_option autoImplicit false

namespace IxOS.FsProof

open IxOS.Fs IxOS.Abi IxOS.FsAbi IxOS.FsCore

/-! ## 0. Shared Primitives (`u64Lt`, `takeU64`, `dropU64`, `listLenU64`) -/

theorem u64Lt_iff_lt {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = true ↔ a.toNat < b.toNat := by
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

private theorem u8_toUInt64_lt (b : UInt8) : b.toUInt64.toNat < 2 ^ 63 := by
  have h1 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h2 : b.toNat < 256 := b.toBitVec.isLt
  omega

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
  have hnotDot : strEq name "." = false := by
    cases hs : strEq name "." with
    | false => rfl
    | true => exact absurd ((strEq_iff name ".").mp hs) hneDot
  have hpar : checkParentDir emptyMemTree name = none :=
    checkParentDir_single_component emptyMemTree name hnoSlash
  have hflag : (!u64Eq (openAtomic &&& openAtomic) 0) = true := by decide
  have hwrite : memWrite emptyMemTree name 0 openAtomic data =
      ({ nextTick := emptyMemTree.nextTick + 1
         entries := [{ path := name, node := MemNode.file emptyMemTree.nextTick data }] },
       FsResp.okWrite (byteArrayLenU64 data)) := by
    unfold memWrite
    rw [hpar]
    simp only [hnotDot, Bool.false_eq_true, ↓reduceIte, emptyMemTree, findMemEntry,
      hflag, upsertMemEntry, removeMemEntry]
  rw [hwrite]
  dsimp only
  constructor
  · rw [byteArrayLenU64_eq]
  · unfold memRead
    have hself : strEq name name = true := (strEq_iff name name).mpr rfl
    have hwant : (u64Eq maxChunkBytes 0 || u64Lt maxChunkBytes maxChunkBytes) = false := by
      decide
    simp only [hnotDot, Bool.false_eq_true, ↓reduceIte, findMemEntry, hself, hwant,
      dropU64_eq, takeU64_eq, listLenU64_eq]
    have hlen : (listOfByteArray data).length = data.size := Array.length_toList
    have hdrop : (listOfByteArray data).drop (0 : UInt64).toNat = listOfByteArray data := by
      simp
    have htake : (listOfByteArray data).take maxChunkBytes.toNat = listOfByteArray data :=
      List.take_of_length_le (by rw [hlen]; exact hsize)
    rw [hlen, hdrop, htake, byteArrayOfList_listOfByteArray]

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

end IxOS.FsProof
