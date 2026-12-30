import IxCC.X86.Proof.Sep
import IxCC.X86.IxMP.Machine

/-!
# Separation-Logic Memory, Stack, Vector & Array Predicates (`IxCC.X86.Proof.SepMem`)

Zero-TCB memory predicates and frame rules over `IxCC.X86.Memory` (`bytes`, `readable`,
`writable`) and `IxCC.X86.Avx2.Avx512` (`read512?`, `write512?`), plus a proved bridge
to `IxCC.X86.IxMP.MemArray` / `MemWritable` / `DisjointRanges`.
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.IxMP
open SepPred

/-! ## 1. 64-Bit Address Arithmetic Helpers -/

theorem u64_add_sub_cancel_left (a b : Word) : (a + b) - a = b := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
  grind

theorem u64_add_sub_cancel_right (a b : Word) : (a + b) - b = a := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
  grind

theorem u64_sub_add_cancel (a b : Word) : (a - b) + b = a := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  grind

theorem u64_add_sub_self (a b : Word) : a + (b - a) = b := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  grind

theorem u64_ofNat_toNat_lt {k : Nat} (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]

theorem u64_sub_ofNat_offset (a addr : Word) (n : Nat) (hn : n < 2 ^ 64) :
    ((a - (addr + UInt64.ofNat n)).toNat =
      if n ≤ (a - addr).toNat then (a - addr).toNat - n
      else 2 ^ 64 + (a - addr).toNat - n) := by
  have heq : a - (addr + UInt64.ofNat n) = (a - addr) - UInt64.ofNat n := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    grind
  rw [heq, UInt64.toNat_sub, u64_ofNat_toNat_lt hn]
  have hlt : (a - addr).toNat < 2 ^ 64 := (a - addr).toNat_lt
  change (2 ^ 64 - n + (a - addr).toNat) % 2 ^ 64 = _
  split
  · rename_i hle
    have h1 : 2 ^ 64 - n + (a - addr).toNat = ((a - addr).toNat - n) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rename_i hlt'
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 2. Little-Endian Byte Representations -/

/-- Little-endian `n`-byte list of a `Word` (byte `k` is `(v >>> (8 * k)).toUInt8`). -/
def wordBytes (n : Nat) (v : Word) : List UInt8 :=
  (List.range n).map fun k => (v >>> UInt64.ofNat (8 * k)).toUInt8

@[simp] theorem wordBytes_length (n : Nat) (v : Word) : (wordBytes n v).length = n := by
  simp [wordBytes]

theorem wordBytes_getElem? (n : Nat) (v : Word) (k : Nat) :
    (wordBytes n v)[k]? = if k < n then some ((v >>> UInt64.ofNat (8 * k)).toUInt8) else none := by
  by_cases hk : k < n
  · simp [wordBytes, hk]
  · simp [wordBytes, hk]

theorem wordBytes_getElem (n : Nat) (v : Word) (k : Nat) (hk : k < n) :
    (wordBytes n v)[k]'(by simp [hk]) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  simp [wordBytes]

/-- 16 little-endian bytes of a `Vec128`. -/
def vec128Bytes (v : Vec128) : List UInt8 :=
  wordBytes 8 v.lo ++ wordBytes 8 v.hi

@[simp] theorem vec128Bytes_length (v : Vec128) : (vec128Bytes v).length = 16 := by
  simp [vec128Bytes]

/-- 64 little-endian bytes of a `Vec512`. -/
def vec512Bytes (v : Vec512) : List UInt8 :=
  (List.finRange 64).map fun i => lane8_512 v i

@[simp] theorem vec512Bytes_length (v : Vec512) : (vec512Bytes v).length = 64 := by
  simp [vec512Bytes]

theorem vec512Bytes_getElem? (v : Vec512) (k : Nat) :
    (vec512Bytes v)[k]? = if hk : k < 64 then some (lane8_512 v ⟨k, hk⟩) else none := by
  unfold vec512Bytes
  by_cases hk : k < 64
  · rw [dite_eq_left hk, List.getElem?_eq_getElem (by simp [hk])]
    simp
  · rw [dite_eq_right hk, List.getElem?_eq_none (by simp; omega)]

/-- Little-endian byte stream of a `UInt64` limb array. -/
def arr64Bytes (arr : Array UInt64) : List UInt8 :=
  arr.toList.flatMap (wordBytes 8)

theorem arr64Bytes_length (arr : Array UInt64) : (arr64Bytes arr).length = 8 * arr.size := by
  have haux : ∀ l : List UInt64, (l.flatMap (wordBytes 8)).length = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, wordBytes_length, ih, List.length_cons]
        omega
  simpa [arr64Bytes] using haux arr.toList

theorem arr64Bytes_getElem? (arr : Array UInt64) (k : Nat) (hk : k < 8 * arr.size) :
    (arr64Bytes arr)[k]? =
      some ((arr[k / 8]'(by omega) >>> UInt64.ofNat (8 * (k % 8))).toUInt8) := by
  have haux : ∀ (l : List UInt64) (k : Nat) (hk : k < 8 * l.length),
      (l.flatMap (wordBytes 8))[k]? =
        some ((l[k / 8]'(by omega) >>> UInt64.ofNat (8 * (k % 8))).toUInt8) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
        intro k hk
        rw [List.flatMap_cons]
        by_cases h8 : k < 8
        · rw [List.getElem?_append_left (by simp [h8])]
          have hq : k / 8 = 0 := Nat.div_eq_of_lt h8
          have hr : k % 8 = k := Nat.mod_eq_of_lt h8
          simp only [hq, hr, List.getElem_cons_zero]
          rw [wordBytes_getElem?, ite_eq_left h8]
        · rw [List.getElem?_append_right (by simp; omega), wordBytes_length]
          have hq : k / 8 = (k - 8) / 8 + 1 := by omega
          have hr : k % 8 = (k - 8) % 8 := by omega
          simp only [hq, hr, List.getElem_cons_succ]
          exact ih (k - 8) (by simp at hk; omega)
  simpa [arr64Bytes] using haux arr.toList k (by simpa using hk)

/-! ## 3. Contiguous Byte, Word, Vector, Stack & Array Predicates -/

def bytesFrag (addr : Word) (bs : List UInt8) (r w : Bool) : MemFrag :=
  fun a =>
    match bs[(a - addr).toNat]? with
    | some b => some ⟨b, r, w⟩
    | none => none

def bytesFragRO (addr : Word) (bs : List UInt8) (ws : Word → Bool) : MemFrag :=
  fun a =>
    match bs[(a - addr).toNat]? with
    | some b => some ⟨b, true, ws a⟩
    | none => none

def bytesRW (addr : Word) (bs : List UInt8) : SepPred :=
  fun f => f = bytesFrag addr bs true true

def bytesRO (addr : Word) (bs : List UInt8) : SepPred :=
  fun f => ∃ ws : Word → Bool, f = bytesFragRO addr bs ws

abbrev byteRW (addr : Word) (b : UInt8) : SepPred := bytesRW addr [b]
abbrev byteRO (addr : Word) (b : UInt8) : SepPred := bytesRO addr [b]
abbrev wordAt (w : Width) (addr : Word) (v : Word) : SepPred := bytesRW addr (wordBytes w.bytes v)
abbrev wordRO (w : Width) (addr : Word) (v : Word) : SepPred := bytesRO addr (wordBytes w.bytes v)
abbrev word64RW (addr : Word) (v : Word) : SepPred := wordAt .w64 addr v
abbrev word64RO (addr : Word) (v : Word) : SepPred := wordRO .w64 addr v
abbrev vec128RW (addr : Word) (v : Vec128) : SepPred := bytesRW addr (vec128Bytes v)
abbrev vec128RO (addr : Word) (v : Vec128) : SepPred := bytesRO addr (vec128Bytes v)
abbrev vec512RW (addr : Word) (v : Vec512) : SepPred := bytesRW addr (vec512Bytes v)
abbrev vec512RO (addr : Word) (v : Vec512) : SepPred := bytesRO addr (vec512Bytes v)

def Owned (n : Nat) (addr : Word) : SepPred :=
  fun f => ∃ bs : List UInt8, bs.length = n ∧ bytesRW addr bs f

abbrev Reserve (d : Nat) (rsp : Word) : SepPred :=
  Owned d (rsp - UInt64.ofNat d)

abbrev RetCell (ra rsp : Word) : SepPred := word64RW rsp ra
abbrev arr64RW (base : Word) (arr : Array UInt64) : SepPred := bytesRW base (arr64Bytes arr)
abbrev arr64RO (base : Word) (arr : Array UInt64) : SepPred := bytesRO base (arr64Bytes arr)

/-! ## 4. Splitting, Joining & Weakening Laws -/

@[simp] theorem bytesRW_nil (addr : Word) : bytesRW addr [] = emp := by
  funext f; apply propext; constructor <;> (rintro rfl; rfl)

@[simp] theorem bytesRO_nil (addr : Word) : bytesRO addr [] = emp := by
  funext f; apply propext
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨fun _ => false, rfl⟩

theorem bytesRW_to_bytesRO (addr : Word) (bs : List UInt8) :
    bytesRW addr bs ⊢ₛ bytesRO addr bs := by
  rintro f rfl; exact ⟨fun _ => true, rfl⟩

theorem wordAt_to_wordRO (w : Width) (addr v : Word) :
    wordAt w addr v ⊢ₛ wordRO w addr v :=
  bytesRW_to_bytesRO addr (wordBytes w.bytes v)

theorem word64RW_to_word64RO (addr v : Word) :
    word64RW addr v ⊢ₛ word64RO addr v :=
  wordAt_to_wordRO .w64 addr v

theorem vec128RW_to_vec128RO (addr : Word) (v : Vec128) :
    vec128RW addr v ⊢ₛ vec128RO addr v :=
  bytesRW_to_bytesRO addr (vec128Bytes v)

theorem vec512RW_to_vec512RO (addr : Word) (v : Vec512) :
    vec512RW addr v ⊢ₛ vec512RO addr v :=
  bytesRW_to_bytesRO addr (vec512Bytes v)

theorem arr64RW_to_arr64RO (base : Word) (arr : Array UInt64) :
    arr64RW base arr ⊢ₛ arr64RO base arr :=
  bytesRW_to_bytesRO base (arr64Bytes arr)

theorem bytesFrag_append_disjoint (addr : Word) (bs₁ bs₂ : List UInt8) (r w : Bool)
    (hlen : bs₁.length + bs₂.length ≤ 2 ^ 64) :
    (bytesFrag addr bs₁ r w).disjoint (bytesFrag (addr + UInt64.ofNat bs₁.length) bs₂ r w) := by
  intro a
  cases bs₂ with
  | nil => right; rfl
  | cons b₂ rest₂ =>
      by_cases h1 : (a - addr).toNat < bs₁.length
      · right
        unfold bytesFrag
        have hlt1 : bs₁.length < 2 ^ 64 := by simp at hlen; omega
        rw [u64_sub_ofNat_offset a addr bs₁.length hlt1, ite_eq_right (by omega),
            List.getElem?_eq_none (by simp at hlen ⊢; omega)]
      · left
        unfold bytesFrag
        rw [List.getElem?_eq_none (by omega)]

theorem bytesFrag_append_union (addr : Word) (bs₁ bs₂ : List UInt8) (r w : Bool)
    (hlen : bs₁.length + bs₂.length ≤ 2 ^ 64) :
    (bytesFrag addr bs₁ r w).union (bytesFrag (addr + UInt64.ofNat bs₁.length) bs₂ r w) =
      bytesFrag addr (bs₁ ++ bs₂) r w := by
  funext a
  unfold MemFrag.union bytesFrag
  by_cases h1 : (a - addr).toNat < bs₁.length
  · rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega)]
    cases bs₂ with
    | nil => rfl
    | cons b₂ rest₂ =>
        have hlt1 : bs₁.length < 2 ^ 64 := by simp at hlen; omega
        rw [u64_sub_ofNat_offset a addr bs₁.length hlt1, ite_eq_left (by omega)]
        rfl

theorem bytesRW_append (addr : Word) (bs₁ bs₂ : List UInt8)
    (hlen : bs₁.length + bs₂.length ≤ 2 ^ 64) :
    bytesRW addr (bs₁ ++ bs₂) =
      bytesRW addr bs₁ ⋆ bytesRW (addr + UInt64.ofNat bs₁.length) bs₂ := by
  funext f
  apply propext
  constructor
  · rintro rfl
    exact ⟨bytesFrag addr bs₁ true true, bytesFrag (addr + UInt64.ofNat bs₁.length) bs₂ true true,
      bytesFrag_append_disjoint addr bs₁ bs₂ true true hlen,
      bytesFrag_append_union addr bs₁ bs₂ true true hlen, rfl, rfl⟩
  · rintro ⟨f₁, f₂, _, hu, rfl, rfl⟩
    rw [← hu, bytesFrag_append_union addr bs₁ bs₂ true true hlen]
    rfl

theorem bytesRO_append (addr : Word) (bs₁ bs₂ : List UInt8)
    (hlen : bs₁.length + bs₂.length ≤ 2 ^ 64) :
    bytesRO addr (bs₁ ++ bs₂) =
      bytesRO addr bs₁ ⋆ bytesRO (addr + UInt64.ofNat bs₁.length) bs₂ := by
  funext f
  apply propext
  constructor
  · rintro ⟨ws, rfl⟩
    refine ⟨bytesFragRO addr bs₁ ws, bytesFragRO (addr + UInt64.ofNat bs₁.length) bs₂ ws,
      ?_, ?_, ⟨ws, rfl⟩, ⟨ws, rfl⟩⟩
    · intro a
      cases bs₂ with
      | nil => right; rfl
      | cons b₂ rest₂ =>
          by_cases h1 : (a - addr).toNat < bs₁.length
          · right; unfold bytesFragRO
            have hlt1 : bs₁.length < 2 ^ 64 := by simp at hlen; omega
            rw [u64_sub_ofNat_offset a addr bs₁.length hlt1, ite_eq_right (by omega),
                List.getElem?_eq_none (by simp at hlen ⊢; omega)]
          · left; unfold bytesFragRO; rw [List.getElem?_eq_none (by omega)]
    · funext a; unfold MemFrag.union bytesFragRO
      by_cases h1 : (a - addr).toNat < bs₁.length
      · rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]; rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega)]
        cases bs₂ with
        | nil => rfl
        | cons b₂ rest₂ =>
            have hlt1 : bs₁.length < 2 ^ 64 := by simp at hlen; omega
            rw [u64_sub_ofNat_offset a addr bs₁.length hlt1, ite_eq_left (by omega)]; rfl
  · rintro ⟨_, _, _, hu, ⟨ws₁, rfl⟩, ⟨ws₂, rfl⟩⟩
    refine ⟨fun a => if (a - addr).toNat < bs₁.length then ws₁ a else ws₂ a, ?_⟩
    rw [← hu]
    funext a; unfold MemFrag.union bytesFragRO
    dsimp only
    by_cases h1 : (a - addr).toNat < bs₁.length
    · rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, ite_eq_left h1]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega), ite_eq_right h1]
      cases bs₂ with
      | nil => rfl
      | cons b₂ rest₂ =>
          have hlt1 : bs₁.length < 2 ^ 64 := by simp at hlen; omega
          rw [u64_sub_ofNat_offset a addr bs₁.length hlt1, ite_eq_left (by omega)]; rfl

theorem Owned.elim {n : Nat} {addr : Word} {R : SepPred} {f : MemFrag}
    (h : f =⋆ Owned n addr ⋆ R) :
    ∃ bs : List UInt8, bs.length = n ∧ (f =⋆ bytesRW addr bs ⋆ R) :=
  let ⟨f₁, f₂, hd, hu, ⟨bs, hl, hf₁⟩, hf₂⟩ := h
  ⟨bs, hl, f₁, f₂, hd, hu, hf₁, hf₂⟩

theorem Owned.intro {n : Nat} {addr : Word} {bs : List UInt8} (hl : bs.length = n) :
    bytesRW addr bs ⊢ₛ Owned n addr :=
  fun _ hf => ⟨bs, hl, hf⟩

theorem Owned.of_wordAt {w : Width} {addr v : Word} :
    wordAt w addr v ⊢ₛ Owned w.bytes addr :=
  Owned.intro (wordBytes_length w.bytes v)

theorem Owned.of_word64RW {addr v : Word} :
    word64RW addr v ⊢ₛ Owned 8 addr :=
  Owned.of_wordAt

theorem Owned.of_vec512RW {addr : Word} {v : Vec512} :
    vec512RW addr v ⊢ₛ Owned 64 addr :=
  Owned.intro (vec512Bytes_length v)

@[simp, grind =] theorem Owned.zero (addr : Word) : Owned 0 addr = emp := by
  funext f; apply propext
  constructor
  · rintro ⟨bs, hl, hf⟩
    have : bs = [] := List.eq_nil_of_length_eq_zero hl
    subst this; exact hf
  · rintro rfl; exact ⟨[], rfl, rfl⟩

theorem Owned.split (i j : Nat) (addr : Word) (h : i + j ≤ 2 ^ 64) :
    Owned (i + j) addr = Owned i addr ⋆ Owned j (addr + UInt64.ofNat i) := by
  funext f; apply propext; constructor
  · rintro ⟨bs, hl, hf⟩
    have hti : (bs.take i).length = i := by simp; omega
    have hdi : (bs.drop i).length = j := by simp; omega
    have happ := bytesRW_append addr (bs.take i) (bs.drop i) (by omega)
    rw [List.take_append_drop, hti] at happ
    rw [happ] at hf
    exact sep_mono (Owned.intro hti) (Owned.intro hdi) f hf
  · rintro ⟨f₁, f₂, hd, hu, ⟨b1, h1, hf₁⟩, ⟨b2, h2, hf₂⟩⟩
    refine ⟨b1 ++ b2, by simp; omega, ?_⟩
    rw [bytesRW_append addr b1 b2 (by omega), h1]
    exact ⟨f₁, f₂, hd, hu, hf₁, hf₂⟩

/-- Split `n` bytes off the top of a stack reservation `Reserve d rsp`. -/
theorem reserve_split {d n : Nat} {rsp : Word} (hn : n ≤ d) (hd : d < 2 ^ 64) :
    Reserve d rsp = Owned n (rsp - UInt64.ofNat n) ⋆ Reserve (d - n) (rsp - UInt64.ofNat n) := by
  unfold Reserve
  have hsplit := Owned.split (d - n) n (rsp - UInt64.ofNat d) (by omega)
  rw [show d - n + n = d by omega] at hsplit
  rw [hsplit, sep_comm]
  have heq1 : rsp - UInt64.ofNat d + UInt64.ofNat (d - n) = rsp - UInt64.ofNat n := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat']
    have hsub : BitVec.ofNat 64 (d - n) = BitVec.ofNat 64 d - BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show d - n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
      have : 2 ^ 64 - n + d = (d - n) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; grind
  have heq2 : rsp - UInt64.ofNat d = rsp - UInt64.ofNat n - UInt64.ofNat (d - n) := by
    rw [← heq1, u64_add_sub_cancel_right]
  rw [heq1, ← heq2]

theorem vec128RW_eq_pair64 (addr : Word) (v : Vec128) :
    vec128RW addr v = word64RW addr v.lo ⋆ word64RW (addr + 8) v.hi := by
  unfold vec128RW vec128Bytes word64RW wordAt
  have h := bytesRW_append addr (wordBytes 8 v.lo) (wordBytes 8 v.hi) (by simp)
  simpa [Width.bytes] using h

theorem vec128RO_eq_pair64 (addr : Word) (v : Vec128) :
    vec128RO addr v = word64RO addr v.lo ⋆ word64RO (addr + 8) v.hi := by
  unfold vec128RO vec128Bytes word64RO wordRO
  have h := bytesRO_append addr (wordBytes 8 v.lo) (wordBytes 8 v.hi) (by simp)
  simpa [Width.bytes] using h

/-! ## 5. Little-Endian Word Reconstruction & Frame Rules over `IxCC.X86.Memory` -/

private theorem getLsbD_mask (k : Nat) (i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem packLittle_width (m : Memory) (addr v : Word) (w : Width)
    (hbytes : ∀ k < w.bytes, m.bytes (addr + UInt64.ofNat k) = (v >>> UInt64.ofNat (8 * k)).toUInt8) :
    m.read w addr = w.truncate v := by
  cases w with
  | w8 =>
      have h0 := hbytes 0 (by decide)
      have hmask : (0xff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
      simp only [Memory.read, Memory.readLittle, Width.bytes, Width.truncate, Width.mask]
      change ((0 : UInt64) ||| (m.bytes (addr + UInt64.ofNat 0)).toUInt64 <<< 0) = v &&& 0xff
      rw [h0]
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, UInt64.toBitVec_and,
        hmask, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_setWidth, getLsbD_mask 8 i hi]
      by_cases h8 : i < 8 <;> simp (discharger := omega) [decide_eq_true, decide_eq_false]
  | w16 =>
      have h0 := hbytes 0 (by decide)
      have h1 := hbytes 1 (by decide)
      have hmask : (0xffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
      simp only [Memory.read, Memory.readLittle, Width.bytes, Width.truncate, Width.mask]
      rw [h0, h1]
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, UInt64.toBitVec_and,
        hmask, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_setWidth, getLsbD_mask 16 i hi]
      have hr : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i := by omega
      rcases hr with h | h | h <;> simp (discharger := omega) [decide_eq_true, decide_eq_false]
  | w32 =>
      have h0 := hbytes 0 (by decide)
      have h1 := hbytes 1 (by decide)
      have h2 := hbytes 2 (by decide)
      have h3 := hbytes 3 (by decide)
      have hmask : (0xffffffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
      simp only [Memory.read, Memory.readLittle, Width.bytes, Width.truncate, Width.mask]
      rw [h0, h1, h2, h3]
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, UInt64.toBitVec_and,
        hmask, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_setWidth, getLsbD_mask 32 i hi]
      have hr : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i := by omega
      rcases hr with h | h | h | h | h <;> simp (discharger := omega) [decide_eq_true, decide_eq_false]
  | w64 =>
      have h0 := hbytes 0 (by decide)
      have h1 := hbytes 1 (by decide)
      have h2 := hbytes 2 (by decide)
      have h3 := hbytes 3 (by decide)
      have h4 := hbytes 4 (by decide)
      have h5 := hbytes 5 (by decide)
      have h6 := hbytes 6 (by decide)
      have h7 := hbytes 7 (by decide)
      simp only [Memory.read, Memory.readLittle, Width.bytes]
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
      have htr : Width.w64.truncate v = v := by
        apply UInt64.toBitVec_inj.mp
        change (v &&& 0xffffffffffffffff).toBitVec = v.toBitVec
        rw [UInt64.toBitVec_and, show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
        exact BitVec.and_allOnes
      rw [htr]
      simpa using Memory.pack64 v

private theorem lookup_of_bytesRO {m : Memory} {addr : Word} {bs : List UInt8} {R : SepPred}
    (hm : m ⊨ bytesRO addr bs ⋆ R) (hlen : bs.length ≤ 2 ^ 64)
    {k : Nat} (hk : k < bs.length) :
    m.bytes (addr + UInt64.ofNat k) = bs[k]'hk ∧
    m.readable (addr + UInt64.ofNat k) = true := by
  obtain ⟨f₁, f₂, _, hu, ⟨ws, rfl⟩, _⟩ := hm
  have hsub : ((addr + UInt64.ofNat k) - addr).toNat = k := by
    rw [u64_add_sub_cancel_left, u64_ofNat_toNat_lt (by omega)]
  have h1 : bytesFragRO addr bs ws (addr + UInt64.ofNat k) = some ⟨bs[k]'hk, true, ws (addr + UInt64.ofNat k)⟩ := by
    unfold bytesFragRO
    rw [hsub, List.getElem?_eq_getElem hk]
  have h2 := congrFun hu (addr + UInt64.ofNat k)
  rw [MemFrag.union_left_lookup h1] at h2
  unfold MemFrag.ofMemory at h2
  have hbp := Option.some.inj h2
  exact ⟨(congrArg BytePerm.val hbp).symm, (congrArg BytePerm.readable hbp).symm⟩

private theorem lookup_of_bytesRW {m : Memory} {addr : Word} {bs : List UInt8} {R : SepPred}
    (hm : m ⊨ bytesRW addr bs ⋆ R) (hlen : bs.length ≤ 2 ^ 64)
    {k : Nat} (hk : k < bs.length) :
    m.bytes (addr + UInt64.ofNat k) = bs[k]'hk ∧
    m.readable (addr + UInt64.ofNat k) = true ∧
    m.writable (addr + UInt64.ofNat k) = true := by
  obtain ⟨f₁, f₂, _, hu, rfl, _⟩ := hm
  have hsub : ((addr + UInt64.ofNat k) - addr).toNat = k := by
    rw [u64_add_sub_cancel_left, u64_ofNat_toNat_lt (by omega)]
  have h1 : bytesFrag addr bs true true (addr + UInt64.ofNat k) = some ⟨bs[k]'hk, true, true⟩ := by
    unfold bytesFrag
    rw [hsub, List.getElem?_eq_getElem hk]
  have h2 := congrFun hu (addr + UInt64.ofNat k)
  rw [MemFrag.union_left_lookup h1] at h2
  unfold MemFrag.ofMemory at h2
  have hbp := Option.some.inj h2
  exact ⟨(congrArg BytePerm.val hbp).symm,
    (congrArg BytePerm.readable hbp).symm, (congrArg BytePerm.writable hbp).symm⟩

theorem read?_sep_ro {m : Memory} {w : Width} {addr v : Word} {R : SepPred}
    (hm : m ⊨ wordRO w addr v ⋆ R) :
    m.read? w addr = .ok (w.truncate v) := by
  have hwle : (wordBytes w.bytes v).length ≤ 2 ^ 64 := by
    rw [wordBytes_length]; cases w <;> decide
  have hallow : Memory.rangeAllowed m.readable addr w.bytes = true := by
    apply Memory.rangeAllowed_of_forall
    intro k hk
    exact (lookup_of_bytesRO hm hwle (by rw [wordBytes_length]; exact hk)).2
  unfold Memory.read?
  rw [ite_eq_left hallow]
  congr 1
  apply packLittle_width
  intro k hk
  have hb := (lookup_of_bytesRO hm hwle (k := k) (by rw [wordBytes_length]; exact hk)).1
  exact hb.trans (wordBytes_getElem w.bytes v k hk)

theorem read?_sep_rw {m : Memory} {w : Width} {addr v : Word} {R : SepPred}
    (hm : m ⊨ wordAt w addr v ⋆ R) :
    m.read? w addr = .ok (w.truncate v) :=
  read?_sep_ro (satisfies_mono (sep_mono (wordAt_to_wordRO w addr v) (ent_refl R)) hm)

theorem read64?_sep_ro {m : Memory} {addr v : Word} {R : SepPred}
    (hm : m ⊨ word64RO addr v ⋆ R) :
    m.read64? addr = .ok v := by
  have h := read?_sep_ro hm
  have htr : Width.w64.truncate v = v := by
    apply UInt64.toBitVec_inj.mp
    change (v &&& 0xffffffffffffffff).toBitVec = v.toBitVec
    rw [UInt64.toBitVec_and, show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
    exact BitVec.and_allOnes
  simpa [Memory.read64?, htr] using h

theorem read64?_sep_rw {m : Memory} {addr v : Word} {R : SepPred}
    (hm : m ⊨ word64RW addr v ⋆ R) :
    m.read64? addr = .ok v :=
  read64?_sep_ro (satisfies_mono (sep_mono (word64RW_to_word64RO addr v) (ent_refl R)) hm)

private theorem writeLittle_readable (m : Memory) (addr v : Word) (n : Nat) :
    (m.writeLittle addr v n).readable = m.readable := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem writeLittle_writable (m : Memory) (addr v : Word) (n : Nat) :
    (m.writeLittle addr v n).writable = m.writable := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem writeLittle_sep_bytes {m : Memory} {addr v : Word} {n : Nat} {bs : List UInt8} {R : SepPred}
    (hn : n ≤ 8) (hlen : bs.length = n) (hm : m ⊨ bytesRW addr bs ⋆ R) :
    Memory.rangeAllowed m.writable addr n = true ∧
    (m.writeLittle addr v n) ⊨ bytesRW addr (wordBytes n v) ⋆ R := by
  have hallow : Memory.rangeAllowed m.writable addr n = true := by
    apply Memory.rangeAllowed_of_forall
    intro k hk
    exact (lookup_of_bytesRW hm (by omega) (by omega)).2.2
  refine ⟨hallow, ?_⟩
  obtain ⟨f₁, f₂, hdisj, hu, rfl, hR⟩ := hm
  refine ⟨bytesFrag addr (wordBytes n v) true true, f₂, ?_, ?_, rfl, hR⟩
  · intro a
    rcases hdisj a with h1 | h2
    · left
      unfold bytesFrag at h1 ⊢
      cases hget : bs[(a - addr).toNat]? with
      | some b => rw [hget] at h1; cases h1
      | none =>
          have hge : bs.length ≤ (a - addr).toNat := List.getElem?_eq_none_iff.mp hget
          rw [List.getElem?_eq_none (by simp; omega)]
    · exact Or.inr h2
  · funext a
    unfold MemFrag.union MemFrag.ofMemory
    by_cases hk : (a - addr).toNat < n
    · have ha : a = addr + UInt64.ofNat (a - addr).toNat := by
        have hlt : (a - addr).toNat < 2 ^ 64 := (a - addr).toNat_lt
        have h1 : UInt64.ofNat (a - addr).toNat = a - addr := UInt64.toNat_inj.mp (u64_ofNat_toNat_lt hlt)
        rw [h1, u64_add_sub_self]
      have hwb : (m.writeLittle addr v n).bytes a = (v >>> UInt64.ofNat (8 * (a - addr).toNat)).toUInt8 := by
        have h1 := Memory.writeLittle_bytes m addr v hn hk
        rwa [← ha] at h1
      have hperm := congrFun hu a
      have h1 : bytesFrag addr bs true true a = some ⟨bs[(a - addr).toNat]'(by omega), true, true⟩ := by
        unfold bytesFrag; rw [List.getElem?_eq_getElem (by omega)]
      rw [MemFrag.union_left_lookup h1] at hperm
      unfold MemFrag.ofMemory at hperm
      have hbp := Option.some.inj hperm
      have hmr : m.readable a = true := (congrArg BytePerm.readable hbp).symm
      have hmw : m.writable a = true := (congrArg BytePerm.writable hbp).symm
      have hf1 : bytesFrag addr (wordBytes n v) true true a =
          some ⟨(v >>> UInt64.ofNat (8 * (a - addr).toNat)).toUInt8, true, true⟩ := by
        unfold bytesFrag; rw [wordBytes_getElem?, ite_eq_left hk]
      rw [hf1, hwb, writeLittle_readable, writeLittle_writable, hmr, hmw]
      rfl
    · have hout : ∀ k < n, a ≠ addr + UInt64.ofNat k := by
        intro k hkn heq
        have hsub : (a - addr).toNat = k := by
          rw [heq, u64_add_sub_cancel_left, u64_ofNat_toNat_lt (by omega)]
        omega
      have hwb := Memory.writeLittle_bytes_outside m addr v a n hout
      have hf1_new : bytesFrag addr (wordBytes n v) true true a = none := by
        unfold bytesFrag; rw [List.getElem?_eq_none (by simp; omega)]
      have hf1_old : bytesFrag addr bs true true a = none := by
        unfold bytesFrag; rw [List.getElem?_eq_none (by omega)]
      have hprev := congrFun hu a
      unfold MemFrag.union MemFrag.ofMemory at hprev
      rw [hf1_old] at hprev
      rw [hf1_new, hwb, writeLittle_readable, writeLittle_writable]
      exact hprev

theorem write?_sep_owned {m : Memory} {w : Width} {addr v : Word} {R : SepPred}
    (hm : m ⊨ Owned w.bytes addr ⋆ R) :
    m.write? w addr v = .ok (m.write w addr v) ∧
    (m.write w addr v) ⊨ wordAt w addr v ⋆ R := by
  obtain ⟨bs, hlen, hsep⟩ := Owned.elim hm
  have hw := writeLittle_sep_bytes (v := v) (n := w.bytes) (by cases w <;> decide) hlen hsep
  refine ⟨?_, hw.2⟩
  unfold Memory.write?
  rw [ite_eq_left hw.1]

theorem write?_sep_rw {m : Memory} {w : Width} {addr old v : Word} {R : SepPred}
    (hm : m ⊨ wordAt w addr old ⋆ R) :
    m.write? w addr v = .ok (m.write w addr v) ∧
    (m.write w addr v) ⊨ wordAt w addr v ⋆ R :=
  write?_sep_owned (satisfies_mono (sep_mono Owned.of_wordAt (ent_refl R)) hm)

theorem write64?_sep_owned {m : Memory} {addr v : Word} {R : SepPred}
    (hm : m ⊨ Owned 8 addr ⋆ R) :
    m.write64? addr v = .ok (m.write64 addr v) ∧
    (m.write64 addr v) ⊨ word64RW addr v ⋆ R :=
  write?_sep_owned (w := .w64) hm

theorem write64?_sep_rw {m : Memory} {addr old v : Word} {R : SepPred}
    (hm : m ⊨ word64RW addr old ⋆ R) :
    m.write64? addr v = .ok (m.write64 addr v) ∧
    (m.write64 addr v) ⊨ word64RW addr v ⋆ R :=
  write?_sep_rw (w := .w64) hm

theorem write64?_sep_reserve {m : Memory} {d : Nat} {rsp v : Word} {R : SepPred}
    (hd : 8 ≤ d) (hdBound : d < 2 ^ 64) (hm : m ⊨ Reserve d rsp ⋆ R) :
    m.write64? (rsp - 8) v = .ok (m.write64 (rsp - 8) v) ∧
    (m.write64 (rsp - 8) v) ⊨ word64RW (rsp - 8) v ⋆ (Reserve (d - 8) (rsp - 8) ⋆ R) := by
  have hm' : m ⊨ Owned 8 (rsp - 8) ⋆ (Reserve (d - 8) (rsp - 8) ⋆ R) := by
    have hs := reserve_split (d := d) (n := 8) (rsp := rsp) hd hdBound
    unfold SepPred.satisfies at hm ⊢
    rw [hs, sep_assoc] at hm
    exact hm
  exact write64?_sep_owned hm'

theorem pop64_sep_reserve {m : Memory} {d : Nat} {rsp v : Word} {R : SepPred}
    (hdBound : d + 8 < 2 ^ 64)
    (hm : m ⊨ word64RW rsp v ⋆ (Reserve d rsp ⋆ R)) :
    m.read64? rsp = .ok v ∧
    m ⊨ Reserve (d + 8) (rsp + 8) ⋆ R := by
  refine ⟨read64?_sep_rw hm, ?_⟩
  have hm' : m ⊨ Owned 8 rsp ⋆ (Reserve d rsp ⋆ R) :=
    satisfies_mono (sep_mono Owned.of_word64RW (ent_refl _)) hm
  have hs := reserve_split (d := d + 8) (n := 8) (rsp := rsp + 8) (by omega) hdBound
  have hr : rsp + 8 - UInt64.ofNat 8 = rsp := u64_add_sub_cancel_right rsp 8
  have hsub : d + 8 - 8 = d := by omega
  rw [hr, hsub] at hs
  unfold SepPred.satisfies at hm' ⊢
  rw [hs, sep_assoc]
  exact hm'

theorem alloc_stack_sep {m : Memory} {d n : Nat} {rsp : Word} {R : SepPred}
    (hn : n ≤ d) (hd : d < 2 ^ 64) (hm : m ⊨ Reserve d rsp ⋆ R) :
    m ⊨ Owned n (rsp - UInt64.ofNat n) ⋆ (Reserve (d - n) (rsp - UInt64.ofNat n) ⋆ R) := by
  unfold SepPred.satisfies at hm ⊢
  rw [reserve_split hn hd, sep_assoc] at hm
  exact hm

theorem free_stack_sep {m : Memory} {d n : Nat} {rsp : Word} {R : SepPred}
    (hd : d + n < 2 ^ 64)
    (hm : m ⊨ Owned n rsp ⋆ (Reserve d rsp ⋆ R)) :
    m ⊨ Reserve (d + n) (rsp + UInt64.ofNat n) ⋆ R := by
  have hs := reserve_split (d := d + n) (n := n) (rsp := rsp + UInt64.ofNat n) (by omega) hd
  rw [u64_add_sub_cancel_right, show d + n - n = d by omega] at hs
  unfold SepPred.satisfies at hm ⊢
  rw [hs, sep_assoc]
  exact hm

/-! ## 6. 128-Bit & 512-Bit Vector Frame Rules -/

theorem read128?_sep_ro {m : Memory} {addr : Word} {v : Vec128} {R : SepPred}
    (hm : m ⊨ vec128RO addr v ⋆ R) :
    m.read128? addr = .ok v := by
  have hallow : Memory.rangeAllowed m.readable addr 16 = true := by
    apply Memory.rangeAllowed_of_forall
    intro k hk
    exact (lookup_of_bytesRO hm (by simp) (by simp [hk])).2
  have hm2 : m ⊨ word64RO addr v.lo ⋆ (word64RO (addr + 8) v.hi ⋆ R) := by
    unfold SepPred.satisfies at hm ⊢
    rw [vec128RO_eq_pair64, sep_assoc] at hm
    exact hm
  have hlo := read64?_sep_ro hm2
  have hm3 : m ⊨ word64RO (addr + 8) v.hi ⋆ (word64RO addr v.lo ⋆ R) := by
    unfold SepPred.satisfies at hm2 ⊢
    rw [sep_comm_l] at hm2
    exact hm2
  have hhi := read64?_sep_ro hm3
  unfold Memory.read64? Memory.read? at hlo hhi
  have hlo_eq : m.read .w64 addr = v.lo := by
    split at hlo
    · exact Except.ok.inj hlo
    · cases hlo
  have hhi_eq : m.read .w64 (addr + 8) = v.hi := by
    split at hhi
    · exact Except.ok.inj hhi
    · cases hhi
  unfold Memory.read128? Memory.read128
  rw [ite_eq_left hallow]
  congr 1
  change Vec128.ofWords (m.read .w64 addr) (m.read .w64 (addr + 8)) = v
  rw [hlo_eq, hhi_eq, Vec128.ofWords_lo_hi]

theorem read128?_sep_rw {m : Memory} {addr : Word} {v : Vec128} {R : SepPred}
    (hm : m ⊨ vec128RW addr v ⋆ R) :
    m.read128? addr = .ok v :=
  read128?_sep_ro (satisfies_mono (sep_mono (vec128RW_to_vec128RO addr v) (ent_refl R)) hm)

theorem write128?_sep_rw {m : Memory} {addr : Word} {old v : Vec128} {R : SepPred}
    (hm : m ⊨ vec128RW addr old ⋆ R) :
    m.write128? addr v = .ok (m.write128 addr v) ∧
    (m.write128 addr v) ⊨ vec128RW addr v ⋆ R := by
  have hallow : Memory.rangeAllowed m.writable addr 16 = true := by
    apply Memory.rangeAllowed_of_forall
    intro k hk
    exact (lookup_of_bytesRW hm (by simp) (by simp [hk])).2.2
  have hm1 : m ⊨ word64RW addr old.lo ⋆ (word64RW (addr + 8) old.hi ⋆ R) := by
    unfold SepPred.satisfies at hm ⊢
    rw [vec128RW_eq_pair64, sep_assoc] at hm; exact hm
  have ⟨_, hpost1⟩ := write64?_sep_rw (v := v.lo) hm1
  have hm2 : (m.write64 addr v.lo) ⊨ word64RW (addr + 8) old.hi ⋆ (word64RW addr v.lo ⋆ R) := by
    unfold SepPred.satisfies at hpost1 ⊢
    rw [sep_comm_l] at hpost1; exact hpost1
  have ⟨_, hpost2⟩ := write64?_sep_rw (v := v.hi) hm2
  refine ⟨by unfold Memory.write128?; rw [ite_eq_left hallow], ?_⟩
  change ((m.write64 addr v.lo).write64 (addr + 8) v.hi) ⊨ vec128RW addr v ⋆ R
  unfold SepPred.satisfies at hpost2 ⊢
  rw [vec128RW_eq_pair64, sep_assoc, sep_comm_l]
  exact hpost2

theorem read512?_sep_ro {m : Memory} {addr : Word} {v : Vec512} {R : SepPred}
    (hm : m ⊨ vec512RO addr v ⋆ R) :
    Avx512.read512? m addr = .ok v := by
  have hallow : Memory.rangeAllowed m.readable addr 64 = true := by
    apply Memory.rangeAllowed_of_forall
    intro k hk
    exact (lookup_of_bytesRO hm (by simp) (by simp [hk])).2
  unfold Avx512.read512?
  rw [ite_eq_left hallow]
  congr 1
  have hbytes : (fun i : Fin 64 => m.bytes (addr + UInt64.ofNat i.val)) = fun i : Fin 64 => lane8_512 v i := by
    funext i
    have hb := (lookup_of_bytesRO hm (by simp) (k := i.val) (by simp [i.isLt])).1
    have hget : (vec512Bytes v)[i.val]'(by simp [i.isLt]) = lane8_512 v i := by
      have hq := vec512Bytes_getElem? v i.val
      rw [dite_eq_left i.isLt, List.getElem?_eq_getElem (by simp [i.isLt])] at hq
      exact Option.some.inj hq
    exact hb.trans hget
  rw [hbytes]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hj : b / 8 < 64 := by omega
  have hbit8 : b % 8 < 8 := Nat.mod_lt _ (by decide)
  have h := congrArg (fun x : UInt8 => x.toBitVec.getLsbD (b % 8))
    (lane8_512_ofLanes8_512 (fun i : Fin 64 => lane8_512 v i) ⟨b / 8, hj⟩)
  simpa [lane8_512, BitVec.getLsbD_extractLsb', hbit8, show 8 * (b / 8) + b % 8 = b by omega] using h

theorem read512?_sep_rw {m : Memory} {addr : Word} {v : Vec512} {R : SepPred}
    (hm : m ⊨ vec512RW addr v ⋆ R) :
    Avx512.read512? m addr = .ok v :=
  read512?_sep_ro (satisfies_mono (sep_mono (vec512RW_to_vec512RO addr v) (ent_refl R)) hm)

private theorem foldl_writeByte_perm (xs : List (Fin 64)) (m : Memory) (addr : Word) (v : Vec512) :
    (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).readable = m.readable ∧
    (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).writable = m.writable := by
  induction xs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => exact ih _

private theorem foldl_writeByte_in (xs : List (Fin 64)) (hnd : xs.Nodup) (m : Memory) (addr : Word)
    (v : Vec512) {j : Fin 64} (hj : j ∈ xs) :
    (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).bytes
      (addr + UInt64.ofNat j.val) = lane8_512 v j := by
  induction xs generalizing m with
  | nil => cases hj
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hj with rfl | hmem
      · have hnot : ∀ y ∈ xs, addr + UInt64.ofNat j.val ≠ addr + UInt64.ofNat y.val := by
          intro y hy heq
          have hsub : (UInt64.ofNat j.val).toNat = (UInt64.ofNat y.val).toNat := by
            have := congrArg (fun z => (z - addr).toNat) heq
            simpa [u64_add_sub_cancel_left] using this
          rw [u64_ofNat_toNat_lt (by omega), u64_ofNat_toNat_lt (by omega)] at hsub
          exact hnd.1 (Fin.ext hsub ▸ hy)
        have hout : ∀ (ys : List (Fin 64)) (m' : Memory),
            (∀ y ∈ ys, addr + UInt64.ofNat j.val ≠ addr + UInt64.ofNat y.val) →
            (ys.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m').bytes
              (addr + UInt64.ofNat j.val) = m'.bytes (addr + UInt64.ofNat j.val) := by
          intro ys
          induction ys with
          | nil => intro _ _; rfl
          | cons y ys ihy =>
              intro m' hall
              rw [List.foldl_cons, ihy _ (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
              simp [Memory.writeByte, hall y List.mem_cons_self]
        rw [List.foldl_cons, hout xs _ hnot]
        simp [Memory.writeByte]
      · exact ih hnd.2 _ hmem

private theorem foldl_writeByte_out (xs : List (Fin 64)) (m : Memory) (addr : Word) (v : Vec512)
    (a : Word) (hout : ∀ i ∈ xs, a ≠ addr + UInt64.ofNat i.val) :
    (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).bytes a =
      m.bytes a := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, ih _ (fun i hi => hout i (List.mem_cons_of_mem _ hi))]
      simp [Memory.writeByte, hout x List.mem_cons_self]

theorem write512?_sep_owned {m : Memory} {addr : Word} {v : Vec512} {R : SepPred}
    (hm : m ⊨ Owned 64 addr ⋆ R) :
    Avx512.write512? m addr v = .ok (Avx512.writeBytes64 m addr v) ∧
    (Avx512.writeBytes64 m addr v) ⊨ vec512RW addr v ⋆ R := by
  obtain ⟨bs, hlen, hsep⟩ := Owned.elim hm
  have hallow : Memory.rangeAllowed m.writable addr 64 = true := by
    apply Memory.rangeAllowed_of_forall
    intro k hk
    exact (lookup_of_bytesRW hsep (by omega) (by omega)).2.2
  refine ⟨by unfold Avx512.write512?; rw [ite_eq_left hallow], ?_⟩
  obtain ⟨f₁, f₂, hdisj, hu, rfl, hR⟩ := hsep
  refine ⟨bytesFrag addr (vec512Bytes v) true true, f₂, ?_, ?_, rfl, hR⟩
  · intro a
    rcases hdisj a with h1 | h2
    · left
      unfold bytesFrag at h1 ⊢
      cases hget : bs[(a - addr).toNat]? with
      | some b => rw [hget] at h1; cases h1
      | none =>
          have hge : bs.length ≤ (a - addr).toNat := List.getElem?_eq_none_iff.mp hget
          rw [List.getElem?_eq_none (by simp; omega)]
    · exact Or.inr h2
  · funext a
    unfold MemFrag.union MemFrag.ofMemory Avx512.writeBytes64
    have hperm := foldl_writeByte_perm (List.finRange 64) m addr v
    by_cases hk : (a - addr).toNat < 64
    · have ha : a = addr + UInt64.ofNat (a - addr).toNat := by
        have hlt : (a - addr).toNat < 2 ^ 64 := (a - addr).toNat_lt
        have h1 : UInt64.ofNat (a - addr).toNat = a - addr := UInt64.toNat_inj.mp (u64_ofNat_toNat_lt hlt)
        rw [h1, u64_add_sub_self]
      have hwb : ((List.finRange 64).foldl
          (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).bytes a =
          lane8_512 v ⟨(a - addr).toNat, hk⟩ := by
        have h1 := foldl_writeByte_in (List.finRange 64) (List.nodup_finRange 64) m addr v
          (j := ⟨(a - addr).toNat, hk⟩) (List.mem_finRange _)
        rwa [← ha] at h1
      have hprev := congrFun hu a
      have h1 : bytesFrag addr bs true true a = some ⟨bs[(a - addr).toNat]'(by omega), true, true⟩ := by
        unfold bytesFrag; rw [List.getElem?_eq_getElem (by omega)]
      rw [MemFrag.union_left_lookup h1] at hprev
      unfold MemFrag.ofMemory at hprev
      have hbp := Option.some.inj hprev
      have hmr : m.readable a = true := (congrArg BytePerm.readable hbp).symm
      have hmw : m.writable a = true := (congrArg BytePerm.writable hbp).symm
      have hf1 : bytesFrag addr (vec512Bytes v) true true a =
          some ⟨lane8_512 v ⟨(a - addr).toNat, hk⟩, true, true⟩ := by
        unfold bytesFrag; rw [vec512Bytes_getElem?, dite_eq_left hk]
      rw [hf1, hwb, hperm.1, hperm.2, hmr, hmw]
      rfl
    · have hout : ∀ i ∈ List.finRange 64, a ≠ addr + UInt64.ofNat i.val := by
        intro i _ heq
        have hsub : (a - addr).toNat = i.val := by
          rw [heq, u64_add_sub_cancel_left, u64_ofNat_toNat_lt (by have := i.isLt; omega)]
        have := i.isLt; omega
      have hwb := foldl_writeByte_out (List.finRange 64) m addr v a hout
      have hf1_new : bytesFrag addr (vec512Bytes v) true true a = none := by
        unfold bytesFrag; rw [List.getElem?_eq_none (by simp; omega)]
      have hf1_old : bytesFrag addr bs true true a = none := by
        unfold bytesFrag; rw [List.getElem?_eq_none (by omega)]
      have hprev := congrFun hu a
      unfold MemFrag.union MemFrag.ofMemory at hprev
      rw [hf1_old] at hprev
      rw [hf1_new, hwb, hperm.1, hperm.2]
      exact hprev

theorem write512?_sep_rw {m : Memory} {addr : Word} {old v : Vec512} {R : SepPred}
    (hm : m ⊨ vec512RW addr old ⋆ R) :
    Avx512.write512? m addr v = .ok (Avx512.writeBytes64 m addr v) ∧
    (Avx512.writeBytes64 m addr v) ⊨ vec512RW addr v ⋆ R :=
  write512?_sep_owned (satisfies_mono (sep_mono Owned.of_vec512RW (ent_refl R)) hm)

/-! ## 7. Proved Bridge to `IxCC.X86.IxMP.MemArray` & `DisjointRanges` -/

private theorem read64_of_arr64RO {m : Memory} {base : Word} {arr : Array UInt64} {R : SepPred}
    (hm : m ⊨ arr64RO base arr ⋆ R) (hbound : 8 * arr.size ≤ 2 ^ 64)
    {i : Nat} (hi : i < arr.size) :
    m.read64? (base + UInt64.ofNat (8 * i)) = .ok (arr[i]'hi) := by
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 8 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, u64_ofNat_toNat_lt (show 8 * i < 2 ^ 64 by omega),
        u64_ofNat_toNat_lt (show off < 2 ^ 64 by omega),
        u64_ofNat_toNat_lt (show 8 * i + off < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [heq]
    exact (lookup_of_bytesRO hm (by rw [arr64Bytes_length]; exact hbound)
      (k := 8 * i + off) (by rw [arr64Bytes_length]; omega)).2
  unfold Memory.read64? Memory.read?
  change (if Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 8 = true then _ else _) = _
  rw [ite_eq_left hallow]
  congr 1
  have htr : Width.w64.truncate (arr[i]'hi) = arr[i]'hi := by
    apply UInt64.toBitVec_inj.mp
    change ((arr[i]'hi) &&& 0xffffffffffffffff).toBitVec = (arr[i]'hi).toBitVec
    rw [UInt64.toBitVec_and, show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
    exact BitVec.and_allOnes
  rw [← htr]
  apply packLittle_width
  intro off hoff
  have hoff8 : off < 8 := hoff
  have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
    rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, u64_ofNat_toNat_lt (show 8 * i < 2 ^ 64 by omega),
      u64_ofNat_toNat_lt (show off < 2 ^ 64 by omega),
      u64_ofNat_toNat_lt (show 8 * i + off < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [heq]
  have hb := (lookup_of_bytesRO hm (by rw [arr64Bytes_length]; exact hbound)
    (k := 8 * i + off) (by rw [arr64Bytes_length]; omega)).1
  have hq := arr64Bytes_getElem? arr (8 * i + off) (by omega)
  rw [List.getElem?_eq_getElem (by rw [arr64Bytes_length]; omega)] at hq
  have hbyte := Option.some.inj hq
  have hd : (8 * i + off) / 8 = i := by omega
  have hr : (8 * i + off) % 8 = off := by omega
  simpa [hd, hr] using hb.trans hbyte

theorem memArray_of_arr64RO {m : Memory} {base : Word} {arr : Array UInt64} {R : SepPred}
    (hal : base.toNat % 8 = 0) (hno : base.toNat + 8 * arr.size < 2 ^ 64)
    (hm : m ⊨ arr64RO base arr ⋆ R) :
    MemArray m base arr := by
  refine ⟨hal, hno, fun k hk => ?_, fun i hi => ?_⟩
  · exact (lookup_of_bytesRO hm (by rw [arr64Bytes_length]; omega)
      (by rw [arr64Bytes_length]; exact hk)).2
  · have hr := read64_of_arr64RO hm (by omega) hi
    unfold Memory.read64? Memory.read? at hr
    split at hr
    · exact Except.ok.inj hr
    · cases hr

theorem memArray_of_arr64RW {m : Memory} {base : Word} {arr : Array UInt64} {R : SepPred}
    (hal : base.toNat % 8 = 0) (hno : base.toNat + 8 * arr.size < 2 ^ 64)
    (hm : m ⊨ arr64RW base arr ⋆ R) :
    MemArray m base arr ∧ MemWritable m base arr.size := by
  refine ⟨memArray_of_arr64RO hal hno (satisfies_mono (sep_mono (arr64RW_to_arr64RO base arr) (ent_refl R)) hm), ?_⟩
  intro k hk
  exact (lookup_of_bytesRW hm (by rw [arr64Bytes_length]; omega)
    (by rw [arr64Bytes_length]; exact hk)).2.2

private theorem arr_toList_split (arr : Array UInt64) {i : Nat} (hi : i < arr.size) :
    arr.toList = (arr.extract 0 i).toList ++ [arr[i]'hi] ++ (arr.extract (i + 1) arr.size).toList := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList,
      Array.size_extract]; omega
  · intro j h1 h2
    by_cases hj1 : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · by_cases hj2 : j = i
      · subst hj2
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [Nat.min_eq_left (by omega : j ≤ arr.size)]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList,
          Array.size_extract, Nat.min_eq_left (by omega : i ≤ arr.size), Nat.sub_zero,
          Array.getElem_toList, Array.getElem_extract]
        congr 1; omega

theorem arr64RW_split_elem {base : Word} {arr : Array UInt64} {i : Nat}
    (hi : i < arr.size) (hbound : 8 * arr.size ≤ 2 ^ 64) :
    arr64RW base arr =
      arr64RW base (arr.extract 0 i) ⋆
      word64RW (base + UInt64.ofNat (8 * i)) (arr[i]'hi) ⋆
      arr64RW (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size) := by
  have hbytes : arr64Bytes arr =
      arr64Bytes (arr.extract 0 i) ++ wordBytes 8 (arr[i]'hi) ++ arr64Bytes (arr.extract (i + 1) arr.size) := by
    unfold arr64Bytes
    rw [arr_toList_split arr hi, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  have hl1 : (arr64Bytes (arr.extract 0 i)).length = 8 * i := by
    rw [arr64Bytes_length, Array.size_extract]; omega
  have hl2 : (wordBytes 8 (arr[i]'hi)).length = 8 := wordBytes_length 8 _
  have hl3 : (arr64Bytes (arr.extract (i + 1) arr.size)).length = 8 * (arr.size - (i + 1)) := by
    rw [arr64Bytes_length, Array.size_extract]; omega
  unfold arr64RW word64RW wordAt
  rw [hbytes]
  rw [bytesRW_append base (arr64Bytes (arr.extract 0 i) ++ wordBytes 8 (arr[i]'hi))
        (arr64Bytes (arr.extract (i + 1) arr.size)) (by simp [hl1, hl2, hl3]; omega)]
  rw [bytesRW_append base (arr64Bytes (arr.extract 0 i)) (wordBytes 8 (arr[i]'hi))
        (by simp [hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, show 8 * i + 8 = 8 * (i + 1) by omega]
  rfl

theorem arr64RO_split_elem {base : Word} {arr : Array UInt64} {i : Nat}
    (hi : i < arr.size) (hbound : 8 * arr.size ≤ 2 ^ 64) :
    arr64RO base arr =
      arr64RO base (arr.extract 0 i) ⋆
      word64RO (base + UInt64.ofNat (8 * i)) (arr[i]'hi) ⋆
      arr64RO (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size) := by
  have hbytes : arr64Bytes arr =
      arr64Bytes (arr.extract 0 i) ++ wordBytes 8 (arr[i]'hi) ++ arr64Bytes (arr.extract (i + 1) arr.size) := by
    unfold arr64Bytes
    rw [arr_toList_split arr hi, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  have hl1 : (arr64Bytes (arr.extract 0 i)).length = 8 * i := by
    rw [arr64Bytes_length, Array.size_extract]; omega
  have hl2 : (wordBytes 8 (arr[i]'hi)).length = 8 := wordBytes_length 8 _
  have hl3 : (arr64Bytes (arr.extract (i + 1) arr.size)).length = 8 * (arr.size - (i + 1)) := by
    rw [arr64Bytes_length, Array.size_extract]; omega
  unfold arr64RO word64RO wordRO
  rw [hbytes]
  rw [bytesRO_append base (arr64Bytes (arr.extract 0 i) ++ wordBytes 8 (arr[i]'hi))
        (arr64Bytes (arr.extract (i + 1) arr.size)) (by simp [hl1, hl2, hl3]; omega)]
  rw [bytesRO_append base (arr64Bytes (arr.extract 0 i)) (wordBytes 8 (arr[i]'hi))
        (by simp [hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, show 8 * i + 8 = 8 * (i + 1) by omega]
  rfl

theorem write64?_sep_arr64RW {m : Memory} {base v : Word} {arr : Array UInt64} {i : Nat}
    {R : SepPred} (hi : i < arr.size) (hbound : 8 * arr.size ≤ 2 ^ 64)
    (hm : m ⊨ arr64RW base arr ⋆ R) :
    m.write64? (base + UInt64.ofNat (8 * i)) v = .ok (m.write64 (base + UInt64.ofNat (8 * i)) v) ∧
    (m.write64 (base + UInt64.ofNat (8 * i)) v) ⊨ arr64RW base (arr.set i v hi) ⋆ R := by
  have hsp1 := arr64RW_split_elem (base := base) (arr := arr) hi hbound
  have hsp2 := arr64RW_split_elem (base := base) (arr := arr.set i v hi)
    (i := i) (by rw [Array.size_set]; exact hi) (by rw [Array.size_set]; exact hbound)
  have hex1 : (arr.set i v hi).extract 0 i = arr.extract 0 i := by
    apply Array.ext
    · simp [Array.size_extract, Array.size_set]
    · intro j hj1 hj2
      simp only [Array.getElem_extract, Nat.zero_add]
      rw [Array.getElem_set_ne _ _ (by simp [Array.size_extract, Array.size_set] at hj1; omega)]
  have hex2 : (arr.set i v hi).extract (i + 1) (arr.set i v hi).size = arr.extract (i + 1) arr.size := by
    apply Array.ext
    · simp [Array.size_extract, Array.size_set]
    · intro j hj1 hj2
      simp only [Array.getElem_extract]
      rw [Array.getElem_set_ne _ _ (by omega)]
  have hget : (arr.set i v hi)[i]'(by rw [Array.size_set]; exact hi) = v := Array.getElem_set_self ..
  rw [hex1, hex2, hget] at hsp2
  have hm1 : m ⊨ word64RW (base + UInt64.ofNat (8 * i)) (arr[i]'hi) ⋆
      (arr64RW base (arr.extract 0 i) ⋆ arr64RW (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size) ⋆ R) := by
    unfold SepPred.satisfies at hm ⊢
    rw [hsp1] at hm
    have heq :
        ((arr64RW base (arr.extract 0 i) ⋆ word64RW (base + UInt64.ofNat (8 * i)) (arr[i]'hi)) ⋆
            arr64RW (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size)) ⋆ R =
        word64RW (base + UInt64.ofNat (8 * i)) (arr[i]'hi) ⋆
          ((arr64RW base (arr.extract 0 i) ⋆
            arr64RW (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size)) ⋆ R) := by
      ac_rfl
    rw [heq] at hm; exact hm
  have ⟨hw, hpost⟩ := write64?_sep_rw (v := v) hm1
  refine ⟨hw, ?_⟩
  unfold SepPred.satisfies at hpost ⊢
  rw [hsp2]
  have heq :
      word64RW (base + UInt64.ofNat (8 * i)) v ⋆
        ((arr64RW base (arr.extract 0 i) ⋆
          arr64RW (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size)) ⋆ R) =
      ((arr64RW base (arr.extract 0 i) ⋆ word64RW (base + UInt64.ofNat (8 * i)) v) ⋆
          arr64RW (base + UInt64.ofNat (8 * (i + 1))) (arr.extract (i + 1) arr.size)) ⋆ R := by
    ac_rfl
  rw [heq] at hpost; exact hpost

private theorem read64_byte_eq (m : Memory) (addr : Word) (off : Nat) (hoff : off < 8) :
    m.bytes (addr + UInt64.ofNat off) = (m.read64 addr >>> UInt64.ofNat (8 * off)).toUInt8 := by
  change m.bytes (addr + UInt64.ofNat off) =
    (m.readLittle addr 8 >>> UInt64.ofNat (8 * off)).toUInt8
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [Memory.readLittle, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_ofNat, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  have hcases : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (discharger := omega) [decide_eq_true, decide_eq_false]

private theorem memArray_fragRO_sub {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) :
    (bytesFragRO base (arr64Bytes arr) m.writable).sub (MemFrag.ofMemory m) := by
  intro a bp hbp
  unfold bytesFragRO at hbp
  cases hget : (arr64Bytes arr)[(a - base).toNat]? with
  | none => rw [hget] at hbp; cases hbp
  | some b =>
      rw [hget] at hbp
      cases hbp
      have hlt : (a - base).toNat < (arr64Bytes arr).length := (List.getElem?_eq_some_iff.mp hget).1
      have hk : (a - base).toNat < 8 * arr.size := by rwa [arr64Bytes_length] at hlt
      have ha : a = base + UInt64.ofNat (a - base).toNat := by
        have hlt64 : (a - base).toNat < 2 ^ 64 := (a - base).toNat_lt
        rw [UInt64.toNat_inj.mp (u64_ofNat_toNat_lt hlt64), u64_add_sub_self]
      have hread : m.readable a = true := by rw [ha]; exact hm.readable _ hk
      have hq := arr64Bytes_getElem? arr (a - base).toNat hk
      rw [hget] at hq
      have hb_eq : b = (arr[(a - base).toNat / 8]'(by omega) >>> UInt64.ofNat (8 * ((a - base).toNat % 8))).toUInt8 :=
        Option.some.inj hq
      have hlim := hm.matchesLimbs ((a - base).toNat / 8) (by omega)
      have ha_split : a = base + UInt64.ofNat (8 * ((a - base).toNat / 8)) + UInt64.ofNat ((a - base).toNat % 8) := by
        have hstep : base + UInt64.ofNat (a - base).toNat =
            base + UInt64.ofNat (8 * ((a - base).toNat / 8)) + UInt64.ofNat ((a - base).toNat % 8) := by
          rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
          have hno := hm.noWrap
          rw [UInt64.toNat_add,
              u64_ofNat_toNat_lt (show (a - base).toNat < 2 ^ 64 by omega),
              u64_ofNat_toNat_lt (show 8 * ((a - base).toNat / 8) < 2 ^ 64 by omega),
              u64_ofNat_toNat_lt (show (a - base).toNat % 8 < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (by omega)]
          omega
        exact ha.trans hstep
      have hmb : m.bytes a = b := by
        rw [ha_split, read64_byte_eq m _ ((a - base).toNat % 8) (Nat.mod_lt _ (by decide)), hlim]
        exact hb_eq.symm
      unfold MemFrag.ofMemory
      rw [hmb, hread]

private theorem memArray_fragRW_sub {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) (hw : MemWritable m base arr.size) :
    (bytesFrag base (arr64Bytes arr) true true).sub (MemFrag.ofMemory m) := by
  intro a bp hbp
  unfold bytesFrag at hbp
  cases hget : (arr64Bytes arr)[(a - base).toNat]? with
  | none => rw [hget] at hbp; cases hbp
  | some b =>
      rw [hget] at hbp; cases hbp
      have hlt : (a - base).toNat < (arr64Bytes arr).length := (List.getElem?_eq_some_iff.mp hget).1
      have hk : (a - base).toNat < 8 * arr.size := by rwa [arr64Bytes_length] at hlt
      have ha : a = base + UInt64.ofNat (a - base).toNat := by
        have hlt64 : (a - base).toNat < 2 ^ 64 := (a - base).toNat_lt
        rw [UInt64.toNat_inj.mp (u64_ofNat_toNat_lt hlt64), u64_add_sub_self]
      have hwrt : m.writable a = true := by rw [ha]; exact hw _ hk
      have hro := memArray_fragRO_sub hm a ⟨b, true, m.writable a⟩ (by unfold bytesFragRO; rw [hget])
      rwa [hwrt] at hro

private theorem disjointRanges_frags_disjoint {b1 b2 : Word} {a1 a2 : Array UInt64}
    (hno1 : b1.toNat + 8 * a1.size < 2 ^ 64) (hno2 : b2.toNat + 8 * a2.size < 2 ^ 64)
    (hdisj : DisjointRanges b1 a1.size b2 a2.size) (a : Word) :
    (arr64Bytes a1)[(a - b1).toNat]? = none ∨ (arr64Bytes a2)[(a - b2).toNat]? = none := by
  by_cases h1 : (a - b1).toNat < 8 * a1.size
  · right
    refine List.getElem?_eq_none ?_
    rw [arr64Bytes_length]
    have ha1 : a.toNat = b1.toNat + (a - b1).toNat := by
      have heq : a = b1 + UInt64.ofNat (a - b1).toNat := by
        rw [UInt64.toNat_inj.mp (u64_ofNat_toNat_lt (a - b1).toNat_lt), u64_add_sub_self]
      have htn := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, u64_ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      exact htn
    exact Classical.byContradiction fun h2 => by
      have h2' : (a - b2).toNat < 8 * a2.size := Nat.lt_of_not_le h2
      have ha2 : a.toNat = b2.toNat + (a - b2).toNat := by
        have heq : a = b2 + UInt64.ofNat (a - b2).toNat := by
          rw [UInt64.toNat_inj.mp (u64_ofNat_toNat_lt (a - b2).toNat_lt), u64_add_sub_self]
        have htn := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add, u64_ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
        exact htn
      rcases hdisj with h | h <;> omega
  · left
    rw [List.getElem?_eq_none (by rw [arr64Bytes_length]; omega)]

theorem sep_of_memArray_disjoint2 {m : Memory} {b1 b2 : Word} {a1 a2 : Array UInt64}
    (hm1 : MemArray m b1 a1) (hw1 : MemWritable m b1 a1.size)
    (hm2 : MemArray m b2 a2)
    (hdisj : DisjointRanges b1 a1.size b2 a2.size) :
    ∃ R : SepPred, m ⊨ arr64RW b1 a1 ⋆ arr64RO b2 a2 ⋆ R := by
  let f1 := bytesFrag b1 (arr64Bytes a1) true true
  let f2 := bytesFragRO b2 (arr64Bytes a2) m.writable
  have hd12 : f1.disjoint f2 := by
    intro a
    rcases disjointRanges_frags_disjoint hm1.noWrap hm2.noWrap hdisj a with h1 | h2
    · left; unfold f1 bytesFrag; rw [h1]
    · right; unfold f2 bytesFragRO; rw [h2]
  have hsub : (f1.union f2).sub (MemFrag.ofMemory m) := by
    intro a bp hbp
    unfold MemFrag.union at hbp
    cases h1 : f1 a with
    | some bp1 =>
        rw [h1] at hbp
        have heq : bp1 = bp := Option.some.inj hbp
        subst heq
        exact memArray_fragRW_sub hm1 hw1 a bp1 h1
    | none =>
        rw [h1] at hbp
        exact memArray_fragRO_sub hm2 a bp hbp
  have ⟨hdRest, huRest⟩ := MemFrag.sub_decompose hsub
  refine ⟨fun f => f = MemFrag.diff (MemFrag.ofMemory m) (f1.union f2), ?_⟩
  exact ⟨f1.union f2, MemFrag.diff (MemFrag.ofMemory m) (f1.union f2), hdRest, huRest,
    ⟨f1, f2, hd12, rfl, rfl, ⟨m.writable, rfl⟩⟩, rfl⟩

theorem sep_of_memArray_disjoint3 {m : Memory} {dstP aP bP : Word} {dst a b : Array UInt64}
    (hmD : MemArray m dstP dst) (hwD : MemWritable m dstP dst.size)
    (hmA : MemArray m aP a) (hmB : MemArray m bP b)
    (hDA : DisjointRanges dstP dst.size aP a.size)
    (hDB : DisjointRanges dstP dst.size bP b.size)
    (hAB : DisjointRanges aP a.size bP b.size) :
    ∃ R : SepPred, m ⊨ arr64RW dstP dst ⋆ arr64RO aP a ⋆ arr64RO bP b ⋆ R := by
  let fD := bytesFrag dstP (arr64Bytes dst) true true
  let fA := bytesFragRO aP (arr64Bytes a) m.writable
  let fB := bytesFragRO bP (arr64Bytes b) m.writable
  have hdDA : fD.disjoint fA := fun x => by
    rcases disjointRanges_frags_disjoint hmD.noWrap hmA.noWrap hDA x with h1 | h2
    · left; unfold fD bytesFrag; rw [h1]
    · right; unfold fA bytesFragRO; rw [h2]
  have hdDB : fD.disjoint fB := fun x => by
    rcases disjointRanges_frags_disjoint hmD.noWrap hmB.noWrap hDB x with h1 | h2
    · left; unfold fD bytesFrag; rw [h1]
    · right; unfold fB bytesFragRO; rw [h2]
  have hdAB : fA.disjoint fB := fun x => by
    rcases disjointRanges_frags_disjoint hmA.noWrap hmB.noWrap hAB x with h1 | h2
    · left; unfold fA bytesFragRO; rw [h1]
    · right; unfold fB bytesFragRO; rw [h2]
  have hdDAB : (fD.union fA).disjoint fB := (MemFrag.disjoint_union_l fD fA fB).mpr ⟨hdDB, hdAB⟩
  have hsub : ((fD.union fA).union fB).sub (MemFrag.ofMemory m) := by
    intro x bp hbp
    unfold MemFrag.union at hbp
    cases h1 : fD x with
    | some bp1 =>
        rw [h1] at hbp
        have heq : bp1 = bp := Option.some.inj hbp
        subst heq
        exact memArray_fragRW_sub hmD hwD x bp1 h1
    | none =>
        rw [h1] at hbp
        cases h2 : fA x with
        | some bp2 =>
            rw [h2] at hbp
            have heq : bp2 = bp := Option.some.inj hbp
            subst heq
            exact memArray_fragRO_sub hmA x bp2 h2
        | none =>
            rw [h2] at hbp
            exact memArray_fragRO_sub hmB x bp hbp
  have ⟨hdRest, huRest⟩ := MemFrag.sub_decompose hsub
  refine ⟨fun f => f = MemFrag.diff (MemFrag.ofMemory m) ((fD.union fA).union fB), ?_⟩
  exact ⟨(fD.union fA).union fB, MemFrag.diff (MemFrag.ofMemory m) ((fD.union fA).union fB),
    hdRest, huRest, ⟨fD.union fA, fB, hdDAB, rfl, ⟨fD, fA, hdDA, rfl, rfl, ⟨m.writable, rfl⟩⟩,
    ⟨m.writable, rfl⟩⟩, rfl⟩

end IxCC.X86.Proof
