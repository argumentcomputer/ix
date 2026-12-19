import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Process
import IxCC.X86.Exe.Machine.Proof.Call
import IxCC.X86.Exe.Machine.Proof.Shell
import IxCC.Exe.Machine.Exe
import IxCC.X86.Exe.Validate

/-! # Shipped `.ix.cert` Trailer Soundness & Memory-Safety Transfer Engine

Proves that attaching a hardened `.ix.cert` v1 trailer (`X86.Exe.Cert.checkTrailer`)
preserves ELF64 loading (`Read.parse`, `extractTrailer`, `execImage`) and provides
the generic execution-transfer and memory-preservation (`Kept`) engine used by both
plain and machine standalone executables:

1. **Structural ELF preservation**:
   - `read_parse_trailer`: `checkTrailer core payload shipped = true` preserves
     `header.entry` and `programs` identically under `Read.parse`, while setting
     `sectionOffset = shoff`, `sectionEntrySize = 64`, `sectionCount = 3`,
     `sectionNames = 2`.
   - `extractTrailer_of_checked`: for any checked core `c : Checked f object`,
     `checkTrailer c.bytes payload shipped = true` implies
     `extractTrailer shipped = .ok (c.bytes.size, payload)`.
   - `execAgree_trailer`: `shipped.extract 0 (alignUp core.size 4096)` agrees with
     `core` on every byte at offset `≥ 64`.
2. **Generic execution transfer & memory-envelope engine**:
   - `HeaderAddr`: the 64-byte ELF64 header range `[fileBase .. fileBase + 64)`.
   - `HeaderEquiv`: identical `rip`, `flags`, `registers`, and identical memory
     bytes outside `HeaderAddr` (with arbitrary permissions on either state).
   - `execute_equiv_of_strict`: any instruction succeeding under permissions
     `noHeaderR` / `inSegsW segs` preserves `HeaderEquiv`, never hits
     `.undefinedCondition`, and never modifies bytes outside `segs` under ANY
     process permissions.
   - `SafeByteRun` / `Run.through_safe` / `Trace.through_safe`: lifts deterministic
     safe byte runs and `syscall` steps to any image `img` with `ExecAgree core img`
     and any state `s_img` with `HeaderEquiv s_core s_img`, simultaneously proving
     trace transfer (`Run core`), `¬ Unspecified img`, and `OutsideSegments` preservation.
   - `call_lifts_safe` / `two_calls_safe`: lifts `ObjectEval.call` (`cx_init` and
     the root/step export) directly into `SafeByteRun` via `execute_mono_perms`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cert

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Resource Obs)

/-! ## Part 1: Structural ELF64 Trailer Preservation -/

private theorem byteArray_getElem?_eq_data (a : ByteArray) (i : Nat) :
    a[i]? = a.data[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a i h, Array.getElem?_eq_getElem (show i < a.data.size from h),
      ByteArray.getElem_eq_getElem_data]
  · rw [getElem?_neg a i h, Array.getElem?_eq_none (show a.data.size ≤ i from Nat.le_of_not_lt h)]

theorem natural_congr {a b : ByteArray} {off : Nat} :
    ∀ w, (∀ j < w, a[off + j]? = b[off + j]?) →
      ELFRead.natural a off w = ELFRead.natural b off w
  | 0, _ => rfl
  | w + 1, h => by
    unfold ELFRead.natural
    rw [natural_congr w (fun j hj => h j (by omega)), h w (by omega)]

theorem slice_congr {a b : ByteArray} {off len : Nat}
    (ha : off + len ≤ a.size) (hb : off + len ≤ b.size)
    (h : ∀ j < len, a[off + j]? = b[off + j]?) :
    ELFRead.slice a off len = ELFRead.slice b off len := by
  unfold ELFRead.slice
  rw [ite_eq_left ha, ite_eq_left hb]
  congr 1
  apply ByteArray.ext
  apply Array.ext
  · change (a.extract off (off + len)).size = (b.extract off (off + len)).size
    rw [ByteArray.size_extract, ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hi : i < len := by
      change i < (a.extract off (off + len)).size at hi1
      rw [ByteArray.size_extract] at hi1; omega
    have hget := h i hi
    rw [byteArray_getElem?_eq_data, byteArray_getElem?_eq_data,
      Array.getElem?_eq_getElem (show off + i < a.data.size by change off + len ≤ a.data.size at ha; omega),
      Array.getElem?_eq_getElem (show off + i < b.data.size by change off + len ≤ b.data.size at hb; omega)] at hget
    have heq := Option.some.inj hget
    have h1 : (a.extract off (off + len)).data[i]? = a.data[off + i]? := by
      rw [ByteArray.data_extract, Array.getElem?_extract, ite_eq_left (by change off + len ≤ a.data.size at ha; omega)]
    have h2 : (b.extract off (off + len)).data[i]? = b.data[off + i]? := by
      rw [ByteArray.data_extract, Array.getElem?_extract, ite_eq_left (by change off + len ≤ b.data.size at hb; omega)]
    rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem (show off + i < a.data.size by change off + len ≤ a.data.size at ha; omega)] at h1
    rw [Array.getElem?_eq_getElem hi2, Array.getElem?_eq_getElem (show off + i < b.data.size by change off + len ≤ b.data.size at hb; omega)] at h2
    exact (Option.some.inj h1).trans (heq.trans (Option.some.inj h2).symm)

theorem natural_of_le_mod {a : ByteArray} {off v : Nat} :
    ∀ w, (∀ j < w, a[off + j]? = some (UInt8.ofNat (v / 256 ^ j))) →
      ELFRead.natural a off w = some (v % 256 ^ w)
  | 0, _ => by simp [ELFRead.natural, Nat.mod_one]
  | w + 1, h => by
    unfold ELFRead.natural
    rw [natural_of_le_mod w (fun j hj => h j (by omega)), h w (by omega)]
    simp only [bind, Option.bind, pure, Option.some.injEq, UInt8.toNat_ofNat']
    have hpow : 256 ^ (w + 1) = 256 ^ w * 256 := Nat.pow_succ _ _
    have hdiv := Nat.div_add_mod (v % (256 ^ w * 256)) (256 ^ w)
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hdiv
    rw [hpow, ← hdiv, Nat.mul_comm (256 ^ w), Nat.add_comm]

theorem natural_of_le {a : ByteArray} {off w v : Nat} (hv : v < 256 ^ w)
    (h : ∀ j < w, a[off + j]? = some (UInt8.ofNat (v / 256 ^ j))) :
    ELFRead.natural a off w = some v := by
  rw [natural_of_le_mod w h, Nat.mod_eq_of_lt hv]

private theorem le16_getElem? (v j : Nat) (hj : j < 2) :
    (le16 v)[j]? = some (UInt8.ofNat (v / 256 ^ j)) := by
  match j with
  | 0 => simp [le16]
  | 1 => simp [le16]

private theorem le32_getElem? (v j : Nat) (hj : j < 4) :
    (le32 v)[j]? = some (UInt8.ofNat (v / 256 ^ j)) := by
  simp [le32, hj]

private theorem le64_getElem? (v j : Nat) (hj : j < 8) :
    (le64 v)[j]? = some (UInt8.ofNat (v / 256 ^ j)) := by
  simp [le64, hj]

private theorem option_bind_eq {α β : Type} {o : Option α} {f : α → Option β} {a : α}
    (h : o = some a) : (o >>= f) = f a := by
  rw [h]; rfl

private theorem except_bind_eq {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {a : α}
    (h : e = .ok a) : (e >>= f) = f a := by
  rw [h]; rfl

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem option_mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self,
      option_mapM_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem checkTrailer_sizes {core payload shipped : ByteArray}
    (h : checkTrailer core payload shipped = true) :
    let pageEnd := alignUp core.size certPageSize
    let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
    64 ≤ core.size ∧ core.size < 2 ^ 40 ∧ payload.size < 2 ^ 32 ∧
    core.size ≤ pageEnd ∧ pageEnd + payload.size + shstrtabBytes.size ≤ shoff ∧
    shipped.size = shoff + shdrTableSize := by
  obtain ⟨h64, _, _, hcoreLt, hpayLt, _⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  have hflush := checkTrailer_flush_eof h
  have hpe : core.size ≤ alignUp core.size certPageSize := by
    simp only [alignUp, certPageSize]; omega
  have hsh : alignUp core.size certPageSize + payload.size + shstrtabBytes.size ≤
      alignUp (alignUp core.size certPageSize + payload.size + shstrtabBytes.size) 8 := by
    simp only [alignUp]; omega
  exact ⟨h64, hcoreLt, hpayLt, hpe, hsh, hflush⟩

/-- **Structural ELF header & program-header preservation:**
any shipped trailered image passing `checkTrailer core payload shipped = true`
parses under `Read.parse` with the exact same `header.entry` and `programs` as
`core`, and with the hardened 3-entry section header pointers `(shoff, 64, 3, 2)`. -/
theorem read_parse_trailer {core payload shipped : ByteArray}
    (h : checkTrailer core payload shipped = true)
    {view : Read.View} (hp : Read.parse core = some view)
    (hpo : 64 ≤ view.header.programOffset) :
    let pageEnd := alignUp core.size certPageSize
    let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
    ∃ view', Read.parse shipped = some view' ∧
      view'.header.entry = view.header.entry ∧
      view'.programs = view.programs ∧
      view'.header.sectionOffset = shoff ∧
      view'.header.sectionEntrySize = shdrEntrySize ∧
      view'.header.sectionCount = shdrCount ∧
      view'.header.sectionNames = 2 := by
  obtain ⟨h64, hcoreLt, hpayLt, hpe, hsh, hflush⟩ := checkTrailer_sizes h
  obtain ⟨_, _, hshent, _, _, _⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  let pageEnd := alignUp core.size certPageSize
  let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
  have hshipGe : core.size ≤ shipped.size := by
    have : shdrTableSize = 192 := rfl; omega
  have hkeep : ∀ i < core.size, (i < 40 ∨ (48 ≤ i ∧ i < 60) ∨ 64 ≤ i) →
      shipped[i]? = core[i]? := fun i hi hk => by
    rw [byteArray_getElem?_eq_data, byteArray_getElem?_eq_data]
    exact checkTrailer_bytes_eq h hi hk
  unfold Read.parse at hp
  obtain ⟨hdr, hhdr, hp⟩ := option_bind_eq_some hp
  obtain ⟨_, hreq, hp⟩ := option_bind_eq_some hp
  obtain ⟨progs, hprogs, hp⟩ := option_bind_eq_some hp
  simp only [Option.pure_def, Option.some.injEq] at hp
  subst hp
  unfold ELFRead.require at hreq
  split at hreq
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨hpent, hpcnt⟩, hpfit⟩ := hcond
    -- Show ELFRead.header shipped = some hdr'
    unfold ELFRead.header at hhdr
    obtain ⟨v0, hv0, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v1, hv1, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v2, hv2, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v3, hv3, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v4, hv4, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v5, hv5, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v6, hv6, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v7, hv7, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v8, hv8, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v9, hv9, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v10, hv10, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v11, hv11, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v12, hv12, hhdr⟩ := option_bind_eq_some hhdr
    obtain ⟨v13, hv13, hhdr⟩ := option_bind_eq_some hhdr
    simp only [Option.pure_def, Option.some.injEq] at hhdr
    subst hhdr
    have hv11Eq : v11 = shdrEntrySize := Option.some.inj (hv11.symm.trans hshent)
    have hshLt64 : shoff < 256 ^ 8 := by
      have h1 : shstrtabBytes.size = 20 := rfl
      have h2 : pageEnd ≤ core.size + certPageSize := by
        simp only [pageEnd, alignUp, certPageSize]; omega
      have h3 : shoff ≤ pageEnd + payload.size + shstrtabBytes.size + 8 := by
        simp only [shoff, alignUp]; omega
      have h4 : certPageSize = 4096 := rfl
      omega
    have hnat40 : ELFRead.natural shipped 40 8 = some shoff := by
      apply natural_of_le hshLt64
      intro j hj
      rw [byteArray_getElem?_eq_data, checkTrailer_getElem?_core h (by omega),
        patchShdr_data_getElem? h64 _ (40 + j) (by omega)]
      have h1 : ¬ 40 + j < 40 := by omega
      have h2 : 40 + j < 48 := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      exact le64_getElem? shoff j hj
    have hnat60 : ELFRead.natural shipped 60 2 = some shdrCount := by
      apply natural_of_le (by show shdrCount < 256 ^ 2; decide)
      intro j hj
      rw [byteArray_getElem?_eq_data, checkTrailer_getElem?_core h (by omega),
        patchShdr_data_getElem? h64 _ (60 + j) (by omega)]
      have h1 : ¬ 60 + j < 40 := by omega
      have h2 : ¬ 60 + j < 48 := by omega
      have h3 : ¬ 60 + j < 60 := by omega
      have h4 : 60 + j < 64 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp [le16]; omega)]
      exact le16_getElem? shdrCount j hj
    have hnat62 : ELFRead.natural shipped 62 2 = some 2 := by
      apply natural_of_le (by decide)
      intro j hj
      rw [byteArray_getElem?_eq_data, checkTrailer_getElem?_core h (by omega),
        patchShdr_data_getElem? h64 _ (62 + j) (by omega)]
      have h1 : ¬ 62 + j < 40 := by omega
      have h2 : ¬ 62 + j < 48 := by omega
      have h3 : ¬ 62 + j < 60 := by omega
      have h4 : 62 + j < 64 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      have hsub : 62 + j - 60 = 2 + j := by omega
      rw [hsub, List.getElem?_append_right (by simp [le16])]
      have hlen : (le16 shdrCount).length = 2 := rfl
      rw [hlen, Nat.add_sub_cancel_left]
      exact le16_getElem? 2 j hj
    have hs0 : ELFRead.slice shipped 0 16 = some v0 :=
      (slice_congr (by omega) (by omega) (fun j hj => hkeep (0 + j) (by omega) (.inl (by omega)))).trans hv0
    have hs1 : ELFRead.natural shipped 16 2 = some v1 :=
      (natural_congr 2 (fun j hj => hkeep (16 + j) (by omega) (.inl (by omega)))).trans hv1
    have hs2 : ELFRead.natural shipped 18 2 = some v2 :=
      (natural_congr 2 (fun j hj => hkeep (18 + j) (by omega) (.inl (by omega)))).trans hv2
    have hs3 : ELFRead.natural shipped 20 4 = some v3 :=
      (natural_congr 4 (fun j hj => hkeep (20 + j) (by omega) (.inl (by omega)))).trans hv3
    have hs4 : ELFRead.natural shipped 24 8 = some v4 :=
      (natural_congr 8 (fun j hj => hkeep (24 + j) (by omega) (.inl (by omega)))).trans hv4
    have hs5 : ELFRead.natural shipped 32 8 = some v5 :=
      (natural_congr 8 (fun j hj => hkeep (32 + j) (by omega) (.inl (by omega)))).trans hv5
    have hs7 : ELFRead.natural shipped 48 4 = some v7 :=
      (natural_congr 4 (fun j hj => hkeep (48 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv7
    have hs8 : ELFRead.natural shipped 52 2 = some v8 :=
      (natural_congr 2 (fun j hj => hkeep (52 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv8
    have hs9 : ELFRead.natural shipped 54 2 = some v9 :=
      (natural_congr 2 (fun j hj => hkeep (54 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv9
    have hs10 : ELFRead.natural shipped 56 2 = some v10 :=
      (natural_congr 2 (fun j hj => hkeep (56 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv10
    have hs11 : ELFRead.natural shipped 58 2 = some v11 :=
      (natural_congr 2 (fun j hj => hkeep (58 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv11
    let hdr' : ELFRead.Header := ⟨v0, v1, v2, v3, v4, v5, shoff, v7, v8, v9, v10, v11, shdrCount, 2⟩
    have hhdr' : ELFRead.header shipped = some hdr' := by
      unfold ELFRead.header
      simp only [hs0, hs1, hs2, hs3, hs4, hs5, hnat40, hs7, hs8, hs9, hs10, hs11, hnat60, hnat62,
        bind, Option.bind, Option.pure_def]
      rfl
    have hph_eq : ∀ i ∈ List.range v10,
        Read.programHeader shipped (v5 + 56 * i) = Read.programHeader core (v5 + 56 * i) := by
      intro i hi
      have hilt : i < v10 := List.mem_range.mp hi
      have hpo' : 64 ≤ v5 := hpo
      have hfit' : v5 + 56 * i + 56 ≤ core.size := by
        have : v5 + 56 * v10 ≤ core.size := hpfit
        omega
      have hk : ∀ d w, d + w ≤ 56 →
          ELFRead.natural shipped (v5 + 56 * i + d) w = ELFRead.natural core (v5 + 56 * i + d) w := by
        intro d w hdw
        exact natural_congr w (fun j hj => hkeep (v5 + 56 * i + d + j) (by omega) (.inr (.inr (by omega))))
      unfold Read.programHeader
      rw [natural_congr 4 (fun j hj => hkeep (v5 + 56 * i + j) (by omega) (.inr (.inr (by omega)))),
        hk 4 4 (by omega), hk 8 8 (by omega), hk 16 8 (by omega), hk 24 8 (by omega),
        hk 32 8 (by omega), hk 40 8 (by omega), hk 48 8 (by omega)]
    have hprogs' : (List.range v10).mapM (fun i => Read.programHeader shipped (v5 + 56 * i)) = some progs :=
      (option_mapM_congr _ hph_eq).trans hprogs
    have hreq' : ELFRead.require (hdr'.programEntrySize == 56 && decide (hdr'.programCount ≤ 16) &&
        decide (hdr'.programOffset + 56 * hdr'.programCount ≤ shipped.size)) = some () := by
      unfold ELFRead.require
      have hfitC : v5 + 56 * v10 ≤ core.size := hpfit
      have hc : (hdr'.programEntrySize == 56 && decide (hdr'.programCount ≤ 16) &&
          decide (hdr'.programOffset + 56 * hdr'.programCount ≤ shipped.size)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨hpent, hpcnt⟩, by change v5 + 56 * v10 ≤ shipped.size; omega⟩
      rw [hc]; rfl
    refine ⟨⟨hdr', progs⟩, ?_, rfl, rfl, rfl, hv11Eq, rfl, rfl⟩
    unfold Read.parse
    rw [option_bind_eq hhdr', option_bind_eq hreq']
    change ((List.range v10).mapM fun i => Read.programHeader shipped (v5 + 56 * i)) >>= _ = _
    rw [option_bind_eq hprogs']; rfl
  · cases hreq

private theorem sectionHeader_at_shdrBytes {img : ByteArray} {off a b c d e f g h i j : Nat}
    (hbytes : ∀ k < 64, img[off + k]? = (shdrBytes a b c d e f g h i j)[k]?)
    (ha : a < 256 ^ 4) (hb : b < 256 ^ 4) (hc : c < 256 ^ 8) (hd : d < 256 ^ 8)
    (he : e < 256 ^ 8) (hf : f < 256 ^ 8) (hg : g < 256 ^ 4) (hh : h < 256 ^ 4)
    (hi : i < 256 ^ 8) (hj : j < 256 ^ 8) :
    ELFRead.sectionHeader img off = some ⟨a, b, c, d, e, f, g, h, i, j⟩ := by
  have hl4 (n : Nat) : (le32 n).length = 4 := by simp [le32]
  have hl8 (n : Nat) : (le64 n).length = 8 := by simp [le64]
  have hfld (lo w : Nat) (val : Nat) (hval : val < 256 ^ w)
      (heq : ∀ k < w, (shdrBytes a b c d e f g h i j)[lo + k]? = some (UInt8.ofNat (val / 256 ^ k)))
      (hhi : lo + w ≤ 64) :
      ELFRead.natural img (off + lo) w = some val := by
    apply natural_of_le hval
    intro k hk
    have h1 := hbytes (lo + k) (by omega)
    rw [Nat.add_assoc]
    exact h1.trans (heq k hk)
  have hf0 : ELFRead.natural img off 4 = some a := by
    have := hfld 0 4 a ha (fun k hk => by
      simp only [Nat.zero_add, shdrBytes]
      repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
      exact le32_getElem? a k hk) (by decide)
    simpa using this
  have hf1 : ELFRead.natural img (off + 4) 4 = some b := by
    apply hfld 4 4 b hb _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4]), hl4, Nat.add_sub_cancel_left]
    exact le32_getElem? b k hk
  have hf2 : ELFRead.natural img (off + 8) 8 = some c := by
    apply hfld 8 8 c hc _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4]), List.length_append, hl4, hl4]
    have : 8 + k - (4 + 4) = k := by omega
    rw [this]; exact le64_getElem? c k hk
  have hf3 : ELFRead.natural img (off + 16) 8 = some d := by
    apply hfld 16 8 d hd _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 16 + k - (4 + 4 + 8) = k := by omega
    rw [this]; exact le64_getElem? d k hk
  have hf4 : ELFRead.natural img (off + 24) 8 = some e := by
    apply hfld 24 8 e he _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 24 + k - (4 + 4 + 8 + 8) = k := by omega
    rw [this]; exact le64_getElem? e k hk
  have hf5 : ELFRead.natural img (off + 32) 8 = some f := by
    apply hfld 32 8 f hf _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 32 + k - (4 + 4 + 8 + 8 + 8) = k := by omega
    rw [this]; exact le64_getElem? f k hk
  have hf6 : ELFRead.natural img (off + 40) 4 = some g := by
    apply hfld 40 4 g hg _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 40 + k - (4 + 4 + 8 + 8 + 8 + 8) = k := by omega
    rw [this]; exact le32_getElem? g k hk
  have hf7 : ELFRead.natural img (off + 44) 4 = some h := by
    apply hfld 44 4 h hh _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 44 + k - (4 + 4 + 8 + 8 + 8 + 8 + 4) = k := by omega
    rw [this]; exact le32_getElem? h k hk
  have hf8 : ELFRead.natural img (off + 48) 8 = some i := by
    apply hfld 48 8 i hi _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 48 + k - (4 + 4 + 8 + 8 + 8 + 8 + 4 + 4) = k := by omega
    rw [this]; exact le64_getElem? i k hk
  have hf9 : ELFRead.natural img (off + 56) 8 = some j := by
    apply hfld 56 8 j hj _ (by decide)
    intro k hk
    simp only [shdrBytes]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 56 + k - (4 + 4 + 8 + 8 + 8 + 8 + 4 + 4 + 8) = k := by omega
    rw [this]; exact le64_getElem? j k hk
  unfold ELFRead.sectionHeader
  simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, bind, Option.bind, Option.pure_def]

private theorem extractTrailer_of_fields {shipped payload : ByteArray} {view : Read.View}
    {coreSz pageEnd paySz shstrOff shstrEnd shoff : Nat}
    (hpShip : Read.parse shipped = some view)
    (hshoff : view.header.sectionOffset = shoff)
    (hshent : view.header.sectionEntrySize = shdrEntrySize)
    (hshcnt : view.header.sectionCount = shdrCount)
    (hshstr : view.header.sectionNames = 2)
    (hflush : shipped.size = shoff + shdrTableSize)
    (hph0 : view.programs[0]? = some ⟨1, 5, 0, fileBase, fileBase, coreSz, coreSz, 0x1000⟩)
    (hpeDef : pageEnd = alignUp coreSz certPageSize)
    (hshstrOffDef : shstrOff = pageEnd + paySz)
    (hshstrEndDef : shstrEnd = shstrOff + shstrtabBytes.size)
    (hshoffDef : shoff = alignUp shstrEnd 8)
    (h64 : 64 ≤ coreSz) (hcoreLe : coreSz ≤ shoff + shdrTableSize)
    (hpeLe : pageEnd ≤ shoff) (hshstrLe : shstrOff ≤ shoff)
    (hs0 : ELFRead.sectionHeader shipped shoff = some ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (hs1 : ELFRead.sectionHeader shipped (shoff + 64) = some ⟨1, 1, 0, 0, pageEnd, paySz, 0, 0, 8, 0⟩)
    (hs2 : ELFRead.sectionHeader shipped (shoff + 128) = some ⟨10, 3, 0, 0, shstrOff, shstrtabBytes.size, 0, 0, 1, 0⟩)
    (hsled : allByteInRange shipped coreSz pageEnd trapByte = true)
    (hshstrEq : shipped.extract shstrOff shstrEnd = shstrtabBytes)
    (hpad : allByteInRange shipped shstrEnd shoff 0 = true)
    (hpayEq : shipped.extract pageEnd shstrOff = payload) :
    extractTrailer shipped = .ok (coreSz, payload) := by
  have hnull : ((⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : ELFRead.SectionHeader) ==
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = true := by decide
  have hshstrBeq : (shstrtabBytes == shstrtabBytes) = true := by
    show (shstrtabBytes.data == shstrtabBytes.data) = true; simp
  have hshoffEq : (shoff == alignUp shstrEnd 8) = true := by rw [hshoffDef]; simp
  have hshstrChk : (shipped.extract shstrOff shstrEnd == shstrtabBytes) = true := by
    rw [hshstrEq]; exact hshstrBeq
  have hcoreChk : (decide (64 ≤ coreSz) && decide (coreSz ≤ shoff + shdrTableSize)) = true := by
    simp [h64, hcoreLe]
  have hph0Chk : ((1 : Nat) == 1 && (0 : Nat) == 0 && coreSz == coreSz) = true := by simp
  have hs1Chk : ((1 : Nat) == 1 && (1 : Nat) == 1 && (0 : Nat) == 0 && (0 : Nat) == 0 &&
      pageEnd == pageEnd && (0 : Nat) == 0 && (0 : Nat) == 0 && (8 : Nat) == 8 && (0 : Nat) == 0) = true := by simp
  have hs2Chk : ((10 : Nat) == 10 && (3 : Nat) == 3 && (0 : Nat) == 0 && (0 : Nat) == 0 &&
      shstrOff == shstrOff && shstrtabBytes.size == shstrtabBytes.size && (0 : Nat) == 0 && (0 : Nat) == 0 &&
      (1 : Nat) == 1 && (0 : Nat) == 0) = true := by simp
  unfold extractTrailer
  rw [hpShip]; dsimp only
  rw [hshoff, hshent, hshcnt, hshstr, hflush]
  simp only [show (shdrEntrySize == shdrEntrySize) = true by simp,
    show (shdrCount == shdrCount) = true by simp,
    show ((2 : Nat) == 2) = true by simp,
    show (shoff + shdrTableSize == shoff + shdrTableSize) = true by simp, ↓reduceIte]
  rw [hph0]; dsimp only
  simp only [hph0Chk, hcoreChk, ↓reduceIte]
  rw [← hpeDef, ite_eq_left hpeLe]
  rw [hs0]; dsimp only
  rw [hs1]; dsimp only
  rw [hs2]; dsimp only
  simp only [hnull, hs1Chk, ↓reduceIte]
  rw [← hshstrOffDef, ite_eq_left hshstrLe]
  simp only [hs2Chk, ↓reduceIte]
  rw [← hshstrEndDef]
  simp only [hshoffEq, hsled, hshstrChk, hpad, ↓reduceIte]
  show Except.ok (coreSz, shipped.extract pageEnd shstrOff) = Except.ok (coreSz, payload)
  rw [hpayEq]

/-- **Trailer extraction roundtrip on any checked executable core:**
if `c : Checked f object` and `checkTrailer c.bytes payload shipped = true`,
then `extractTrailer shipped = .ok (c.bytes.size, payload)`. -/
theorem extractTrailer_of_checked {f : Frame} {object : ByteArray} (c : Checked f object)
    {payload shipped : ByteArray} (h : checkTrailer c.bytes payload shipped = true) :
    extractTrailer shipped = .ok (c.bytes.size, payload) := by
  obtain ⟨h64, hcoreLt, hpayLt, hpe, hsh, hflush⟩ := checkTrailer_sizes h
  obtain ⟨_, _, _, _, _, himgEq⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hpCore, hhdrCore, hprogCore⟩ := hf.header
  have hpo : 64 ≤ view.header.programOffset := by
    have := congrArg ELFRead.Header.programOffset hhdrCore
    simp only [expectedHeaderFor] at this; omega
  obtain ⟨view', hpShip, -, hprogsEq, hshoff, hshent, hshcnt, hshstr⟩ :=
    read_parse_trailer h hpCore hpo
  have hph0 : view'.programs[0]? = some ⟨1, 5, 0, fileBase, fileBase, c.bytes.size, c.bytes.size, 0x1000⟩ := by
    rw [hprogsEq, hprogCore, hf.size]
    unfold expectedProgramsFor programHeadersFor
    rfl
  let pageEnd := alignUp c.bytes.size certPageSize
  let shstrOff := pageEnd + payload.size
  let shstrEnd := shstrOff + shstrtabBytes.size
  let shoff := alignUp shstrEnd 8
  have hshstrSz : shstrtabBytes.size = 20 := rfl
  have hpageSz : certPageSize = 4096 := rfl
  have hshtSz : shdrTableSize = 192 := rfl
  have hpeLe : c.bytes.size ≤ pageEnd := hpe
  have hshLe : shstrEnd ≤ shoff := hsh
  have hflush' : shipped.size = shoff + shdrTableSize := hflush
  have hpreSz : (patchShdr c.bytes shoff ++
      ByteArray.mk (Array.replicate (pageEnd - c.bytes.size) trapByte) ++
      payload ++ shstrtabBytes ++
      ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)).size = shoff := by
    simp only [ByteArray.size_append, size_patchShdr h64 shoff]
    have hrep1 : (ByteArray.mk (Array.replicate (pageEnd - c.bytes.size) trapByte)).size =
        pageEnd - c.bytes.size := Array.size_replicate
    have hrep2 : (ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)).size =
        shoff - shstrEnd := Array.size_replicate
    rw [hrep1, hrep2]
    omega
  have hshtByte : ∀ k < 192, shipped[shoff + k]? = (sectionTableBytes pageEnd payload.size shstrOff).data[k]? := by
    intro k hk
    rw [himgEq, byteArray_getElem?_eq_data]
    unfold attachTrailerRaw
    dsimp only
    let pre := patchShdr c.bytes shoff ++
      ByteArray.mk (Array.replicate (pageEnd - c.bytes.size) trapByte) ++
      payload ++ shstrtabBytes ++
      ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
    have hpreEq : pre.data.size = shoff := hpreSz
    change (pre ++ sectionTableBytes pageEnd payload.size shstrOff).data[shoff + k]? = _
    rw [ByteArray.data_append, Array.getElem?_append_right (by omega), hpreEq, Nat.add_sub_cancel_left]
  have hs0 : ELFRead.sectionHeader shipped shoff = some ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    apply sectionHeader_at_shdrBytes _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro k hk
    rw [hshtByte k (by omega)]
    unfold sectionTableBytes
    rw [List.getElem?_toArray]
    rw [List.getElem?_append_left (by simp [shdrBytes, le32, le64]; omega)]
    rw [List.getElem?_append_left (by simp [shdrBytes, le32, le64]; omega)]
  have hpeBound : pageEnd ≤ c.bytes.size + 4096 := by
    change alignUp c.bytes.size certPageSize ≤ c.bytes.size + 4096
    simp only [alignUp, certPageSize]; omega
  have hpeLt : pageEnd < 256 ^ 8 := by omega
  have hpayLt8 : payload.size < 256 ^ 8 := by omega
  have hshstrOffLt : shstrOff < 256 ^ 8 := by omega
  have hs1 : ELFRead.sectionHeader shipped (shoff + 64) =
      some ⟨1, 1, 0, 0, pageEnd, payload.size, 0, 0, 8, 0⟩ := by
    apply sectionHeader_at_shdrBytes _ (by omega) (by omega) (by omega) (by omega)
      hpeLt hpayLt8 (by omega) (by omega) (by omega) (by omega)
    intro k hk
    rw [Nat.add_assoc, hshtByte (64 + k) (by omega)]
    unfold sectionTableBytes
    rw [List.getElem?_toArray]
    rw [List.getElem?_append_left (by simp [shdrBytes, le32, le64]; omega)]
    rw [List.getElem?_append_right (by simp [shdrBytes, le32, le64])]
    have hlen : (shdrBytes 0 0 0 0 0 0 0 0 0 0).length = 64 := by simp [shdrBytes, le32, le64]
    rw [hlen, Nat.add_sub_cancel_left]
  have hs2 : ELFRead.sectionHeader shipped (shoff + 128) =
      some ⟨10, 3, 0, 0, shstrOff, shstrtabBytes.size, 0, 0, 1, 0⟩ := by
    apply sectionHeader_at_shdrBytes _ (by omega) (by omega) (by omega) (by omega)
      hshstrOffLt (by omega) (by omega) (by omega) (by omega) (by omega)
    intro k hk
    rw [Nat.add_assoc, hshtByte (128 + k) (by omega)]
    unfold sectionTableBytes
    rw [List.getElem?_toArray]
    rw [List.getElem?_append_right (by simp [shdrBytes, le32, le64])]
    have hlen : (shdrBytes 0 0 0 0 0 0 0 0 0 0 ++
        shdrBytes 1 1 0 0 pageEnd payload.size 0 0 8 0).length = 128 := by
      simp [shdrBytes, le32, le64]
    rw [hlen, Nat.add_sub_cancel_left]
  have hsled : allByteInRange shipped c.bytes.size pageEnd trapByte = true := by
    unfold allByteInRange
    have hle : pageEnd ≤ shipped.size := by omega
    rw [ite_eq_left (by simp [hle, hpeLe])]
    rw [List.all_eq_true]
    intro k hk
    have hlt : k < pageEnd - c.bytes.size := List.mem_range.mp hk
    have hget : shipped[c.bytes.size + k]? = some trapByte := by
      rw [byteArray_getElem?_eq_data]
      exact checkTrailer_sled_int3 h (c.bytes.size + k) (by omega) (by omega)
    simp [hget]
  have hshstrEq : shipped.extract shstrOff shstrEnd = shstrtabBytes := by
    rw [himgEq]
    unfold attachTrailerRaw
    dsimp only
    let p := patchShdr c.bytes shoff
    let sled := ByteArray.mk (Array.replicate (pageEnd - c.bytes.size) trapByte)
    let pad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
    let sht := sectionTableBytes pageEnd payload.size shstrOff
    have hpSz : p.size = c.bytes.size := size_patchShdr h64 shoff
    have haSz : (p ++ sled ++ payload).size = shstrOff := by
      simp only [ByteArray.size_append]
      have hrep1 : sled.size = pageEnd - c.bytes.size := Array.size_replicate
      rw [hpSz, hrep1]; omega
    have hassoc : p ++ sled ++ payload ++ shstrtabBytes ++ pad ++ sht =
        (p ++ sled ++ payload) ++ shstrtabBytes ++ (pad ++ sht) := by
      simp [ByteArray.append_assoc]
    change (p ++ sled ++ payload ++ shstrtabBytes ++ pad ++ sht).extract shstrOff (shstrOff + shstrtabBytes.size) = _
    rw [hassoc, ← haSz, byteArray_extract_append_mid]
  have hpad : allByteInRange shipped shstrEnd shoff 0 = true := by
    unfold allByteInRange
    have hle : shoff ≤ shipped.size := by omega
    rw [ite_eq_left (by simp [hle, hshLe])]
    rw [List.all_eq_true]
    intro k hk
    have hlt : k < shoff - shstrEnd := List.mem_range.mp hk
    have hget : shipped[shstrEnd + k]? = some 0 := by
      rw [himgEq, byteArray_getElem?_eq_data]
      unfold attachTrailerRaw
      dsimp only
      let p := patchShdr c.bytes shoff
      let sled := ByteArray.mk (Array.replicate (pageEnd - c.bytes.size) trapByte)
      let pad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
      have hpSz : p.size = c.bytes.size := size_patchShdr h64 shoff
      have h1Sz : (p ++ sled ++ payload ++ shstrtabBytes).data.size = shstrEnd := by
        change (p ++ sled ++ payload ++ shstrtabBytes).size = shstrEnd
        simp only [ByteArray.size_append]
        have hrep1 : sled.size = pageEnd - c.bytes.size := Array.size_replicate
        rw [hpSz, hrep1]; omega
      have h2Sz : (p ++ sled ++ payload ++ shstrtabBytes ++ pad).data.size = shoff := by
        change (p ++ sled ++ payload ++ shstrtabBytes ++ pad).size = shoff
        rw [ByteArray.size_append]
        have hrep2 : pad.size = shoff - shstrEnd := Array.size_replicate
        change (p ++ sled ++ payload ++ shstrtabBytes).data.size + pad.size = shoff
        rw [h1Sz, hrep2]; omega
      change (p ++ sled ++ payload ++ shstrtabBytes ++ pad ++ _).data[shstrEnd + k]? = some 0
      rw [ByteArray.data_append, Array.getElem?_append_left (by omega)]
      rw [ByteArray.data_append, Array.getElem?_append_right (by omega), h1Sz, Nat.add_sub_cancel_left]
      simp only [pad, Array.getElem?_replicate, ite_eq_left hlt]
    simp [hget]
  exact extractTrailer_of_fields hpShip hshoff hshent hshcnt hshstr hflush' hph0
    rfl rfl rfl rfl h64 (by omega) (by omega) (by omega)
    hs0 hs1 hs2 hsled hshstrEq hpad (checkTrailer_payload_eq h).2.2

/-- Agreement of two executable fetch images on every byte at offset `≥ 64`
(where all `.note.ixcc`, `.text`, shell data, and shell instructions reside). -/
def ExecAgree (core img : ByteArray) : Prop :=
  core.size ≤ img.size ∧ ∀ i, 64 ≤ i → i < core.size → img[i]? = core[i]?

theorem ExecAgree.refl (core : ByteArray) : ExecAgree core core :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

/-- The page-rounded mapped prefix `shipped[0 .. alignUp core.size 4096)` of a
shipped trailered executable satisfies `ExecAgree core`. -/
theorem execAgree_trailer {core payload shipped : ByteArray}
    (h : checkTrailer core payload shipped = true) :
    ExecAgree core (shipped.extract 0 (alignUp core.size certPageSize)) := by
  obtain ⟨h64, _, _, hpe, hsh, hflush⟩ := checkTrailer_sizes h
  have hle : alignUp core.size certPageSize ≤ shipped.size := by
    have : shdrTableSize = 192 := rfl; omega
  have hsz : (shipped.extract 0 (alignUp core.size certPageSize)).size =
      alignUp core.size certPageSize := by
    rw [ByteArray.size_extract]; omega
  refine ⟨by omega, fun i hlo hhi => ?_⟩
  rw [byteArray_getElem?_eq_data, byteArray_getElem?_eq_data,
    ByteArray.data_extract, Array.getElem?_extract,
    ite_eq_left (by change alignUp core.size certPageSize ≤ shipped.data.size at hle; omega),
    Nat.zero_add]
  exact checkTrailer_bytes_eq h hhi (.inr (.inr hlo))

/-! ## Part 2: Generic Execution Transfer & Memory-Safety Engine -/

/-- The 64-byte ELF64 header virtual address range `[fileBase .. fileBase + 64)`. -/
def HeaderAddr (a : Word) : Prop :=
  fileBase ≤ a.toNat ∧ a.toNat < fileBase + 64

instance : DecidablePred HeaderAddr := fun a => inferInstanceAs (Decidable (fileBase ≤ a.toNat ∧ a.toNat < fileBase + 64))

/-- Read permission allowing every byte EXCEPT the 64-byte ELF64 header. -/
def noHeaderR : Word → Bool := fun a => !decide (HeaderAddr a)

/-- Write permission allowing every byte inside the zero-filled segments `segs`. -/
def inSegsW (segs : List (Nat × Nat)) : Word → Bool :=
  fun a => segs.any fun seg => decide (seg.1 ≤ a.toNat ∧ a.toNat < seg.1 + seg.2)

theorem noHeaderR_true_iff {a : Word} : noHeaderR a = true ↔ ¬ HeaderAddr a := by
  simp [noHeaderR]

theorem inSegsW_false_iff {segs : List (Nat × Nat)} {a : Word} :
    inSegsW segs a = false ↔ OutsideSegments segs a := by
  unfold inSegsW OutsideSegments
  rw [List.any_eq_false]
  constructor
  · intro h seg hmem
    have := h seg hmem
    simp only [decide_eq_true_eq] at this
    omega
  · intro h seg hmem
    have := h seg hmem
    simp only [decide_eq_true_eq]
    omega

theorem inSegsW_true_iff {segs : List (Nat × Nat)} {a : Word} :
    inSegsW segs a = true ↔ ¬ OutsideSegments segs a := by
  rw [← inSegsW_false_iff]
  cases inSegsW segs a <;> simp

/-- Two byte-machine states agree everywhere except possibly on the 64-byte ELF64
header bytes (`HeaderAddr`) and on memory permissions. -/
structure HeaderEquiv (s₁ s₂ : ByteEval.State) : Prop where
  rip : s₁.rip = s₂.rip
  flags : s₁.flags = s₂.flags
  regs : s₁.core.registers = s₂.core.registers
  xmms : s₁.core.xmms = s₂.core.xmms
  bytes : ∀ a, ¬ HeaderAddr a → s₁.core.memory.bytes a = s₂.core.memory.bytes a

theorem HeaderEquiv.refl (s : ByteEval.State) : HeaderEquiv s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem HeaderEquiv.symm {s₁ s₂ : ByteEval.State} (h : HeaderEquiv s₁ s₂) : HeaderEquiv s₂ s₁ :=
  ⟨h.rip.symm, h.flags.symm, h.regs.symm, h.xmms.symm, fun a ha => (h.bytes a ha).symm⟩

theorem HeaderEquiv.trans {s₁ s₂ s₃ : ByteEval.State} (h₁ : HeaderEquiv s₁ s₂) (h₂ : HeaderEquiv s₂ s₃) :
    HeaderEquiv s₁ s₃ :=
  ⟨h₁.rip.trans h₂.rip, h₁.flags.trans h₂.flags, h₁.regs.trans h₂.regs, h₁.xmms.trans h₂.xmms,
    fun a ha => (h₁.bytes a ha).trans (h₂.bytes a ha)⟩

theorem HeaderEquiv.withPerms_left {s₁ s₂ : ByteEval.State} (h : HeaderEquiv s₁ s₂) (R W : Word → Bool) :
    HeaderEquiv (s₁.withPerms R W) s₂ :=
  ⟨h.rip, h.flags, h.regs, h.xmms, h.bytes⟩

theorem HeaderEquiv.withPerms_right {s₁ s₂ : ByteEval.State} (h : HeaderEquiv s₁ s₂) (R W : Word → Bool) :
    HeaderEquiv s₁ (s₂.withPerms R W) :=
  ⟨h.rip, h.flags, h.regs, h.xmms, h.bytes⟩

/-- Replace ONLY the 64-byte ELF64 header bytes `[fileBase .. fileBase + 64)` in
`s` with those of `core`, leaving all other memory bytes, registers, `rip`,
flags, and permissions untouched. -/
def restoreHeaderState (core : ByteArray) (s : ByteEval.State) : ByteEval.State :=
  { s with
    core := { s.core with
      memory := { s.core.memory with
        bytes := fun a =>
          if HeaderAddr a then core[a.toNat - fileBase]!
          else s.core.memory.bytes a } } }

theorem headerEquiv_restoreHeaderState (core : ByteArray) (s : ByteEval.State) :
    HeaderEquiv (restoreHeaderState core s) s :=
  ⟨rfl, rfl, rfl, rfl, fun a ha => by simp [restoreHeaderState, ha]⟩

theorem restoreHeaderState_file_bytes {core : ByteArray} {s : ByteEval.State}
    (hsz : core.size < 2 ^ 64 - fileBase)
    (hge64 : ∀ i, 64 ≤ i → i < core.size → s.core.memory.bytes (UInt64.ofNat (fileBase + i)) = core[i]!) :
    ∀ i < core.size, (restoreHeaderState core s).core.memory.bytes (UInt64.ofNat (fileBase + i)) = core[i]! := by
  intro i hi
  have hto : (UInt64.ofNat (fileBase + i)).toNat = fileBase + i :=
    UInt64.toNat_ofNat_of_lt' (by show fileBase + i < 2 ^ 64; omega)
  simp only [restoreHeaderState, HeaderAddr, hto]
  by_cases hlt : i < 64
  · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega)]
    exact hge64 i (by omega) hi

theorem restoreHeaderState_argBlock {core : ByteArray} {s : ByteEval.State}
    {args : List (List Nat)} {apart : Word → Prop}
    (hab : ArgBlock s.core.memory (s.core.readReg .rsp) args (fun a => apart a ∧ ¬ HeaderAddr a)) :
    ArgBlock (restoreHeaderState core s).core.memory ((restoreHeaderState core s).core.readReg .rsp)
      args (fun a => apart a ∧ ¬ HeaderAddr a) := by
  have hrsp : (restoreHeaderState core s).core.readReg .rsp = s.core.readReg .rsp := rfl
  rw [hrsp]
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  have hbe : ∀ a, ¬ HeaderAddr a → (restoreHeaderState core s).core.memory.bytes a = s.core.memory.bytes a :=
    (headerEquiv_restoreHeaderState core s).bytes
  have hr64 : ∀ slot, (∀ b < 8, ¬ HeaderAddr (slot + UInt64.ofNat b)) →
      (restoreHeaderState core s).core.memory.read64 slot = s.core.memory.read64 slot := fun slot hs =>
    Memory.readLittle_congr _ _ _ _ (fun j hj => hbe _ (hs j hj))
  refine ⟨argc, h1, ?_, h3, ?_, ?_, h6, ?_⟩
  · rw [hr64 _ (fun b hb => by simpa using (h6 0 (by omega) b hb).2)]; exact h2
  · rw [hr64 _ (fun b hb => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]; exact (h6 (argc + 1) (Nat.le_refl _) b hb).2)]
    exact h4
  · intro i a ha
    have hlt : i < args.length := (List.getElem?_eq_some_iff.mp ha).1
    have hle : i + 2 ≤ argc + 1 := by
      rcases h3 with ⟨rfl, rfl⟩ | rfl
      · simp at hlt
      · omega
    have hslot : (restoreHeaderState core s).core.memory.read64 (s.core.readReg .rsp + UInt64.ofNat (8 * (i + 2))) =
        s.core.memory.read64 (s.core.readReg .rsp + UInt64.ofNat (8 * (i + 2))) :=
      hr64 _ (fun b hb => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]; exact (h6 (i + 2) hle b hb).2)
    obtain ⟨hp, hbs, hnul⟩ := h5 i a ha
    refine ⟨by rw [hslot]; exact hp, fun j hj => ?_, ?_⟩
    · rw [hslot, hbe _ (h7 i a ha j (by omega)).2]; exact hbs j hj
    · rw [hslot, hbe _ (h7 i a ha a.length (Nat.le_refl _)).2]; exact hnul
  · intro i a ha j hj
    have hlt : i < args.length := (List.getElem?_eq_some_iff.mp ha).1
    have hle : i + 2 ≤ argc + 1 := by
      rcases h3 with ⟨rfl, rfl⟩ | rfl
      · simp at hlt
      · omega
    have hslot : (restoreHeaderState core s).core.memory.read64 (s.core.readReg .rsp + UInt64.ofNat (8 * (i + 2))) =
        s.core.memory.read64 (s.core.readReg .rsp + UInt64.ofNat (8 * (i + 2))) :=
      hr64 _ (fun b hb => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]; exact (h6 (i + 2) hle b hb).2)
    rw [hslot]; exact h7 i a ha j hj

/-! ### Decoder & `syscall` Transfer -/

private theorem extract_eq_of_getElem? {a b : ByteArray} {offA offB len : Nat}
    (hlen : min (offA + len) a.size - offA = min (offB + len) b.size - offB)
    (h : ∀ i < min (offA + len) a.size - offA, a[offA + i]? = b[offB + i]?) :
    a.extract offA (offA + len) = b.extract offB (offB + len) := by
  apply ByteArray.ext
  apply Array.ext
  · change (a.extract offA (offA + len)).size = (b.extract offB (offB + len)).size
    rw [ByteArray.size_extract, ByteArray.size_extract]; exact hlen
  · intro i hi1 hi2
    have h1 : i < min (offA + len) a.size - offA := by
      change i < (a.extract offA (offA + len)).size at hi1
      rwa [ByteArray.size_extract] at hi1
    have h2 : i < min (offB + len) b.size - offB := by omega
    have he1 : (a.extract offA (offA + len)).data[i]? = a.data[offA + i]? := by
      rw [ByteArray.data_extract, Array.getElem?_extract, ite_eq_left (by change i < min (offA + len) a.size - offA; exact h1)]
    have he2 : (b.extract offB (offB + len)).data[i]? = b.data[offB + i]? := by
      rw [ByteArray.data_extract, Array.getElem?_extract, ite_eq_left (by change i < min (offB + len) b.size - offB; exact h2)]
    have hEq := h i h1
    rw [byteArray_getElem?_eq_data, byteArray_getElem?_eq_data] at hEq
    rw [Array.getElem?_eq_getElem hi1] at he1
    rw [Array.getElem?_eq_getElem hi2] at he2
    exact Option.some.inj (he1.trans (hEq.trans he2.symm))

/-- Any instruction decoded in `core` at offset `pos ≥ 64` decodes identically in
any image `img` satisfying `ExecAgree core img`. -/
theorem decodeAt_transfer {core img : ByteArray} (hag : ExecAgree core img)
    {pos : Nat} (h64 : 64 ≤ pos) {d : Decode.Decoded}
    (hd : Decode.decodeAt core pos = some d) :
    Decode.decodeAt img pos = some d := by
  have hlt : pos < core.size := decodeAt_lt hd
  have htail : ∀ (tail : ByteArray), tail = core.extract 64 core.size → Decode.decodeAt img pos = some d := by
    intro tail htailEq
    have htailSz : tail.size = core.size - 64 := by
      rw [htailEq, ByteArray.size_extract]; omega
    have hcoreW : ∀ i < tail.size, core[64 + i]? = tail[i]? := by
      intro i hi
      rw [htailEq, byteArray_getElem?_eq_data, byteArray_getElem?_eq_data,
        ByteArray.data_extract, Array.getElem?_extract,
        ite_eq_left (by change i < min core.size core.size - 64; omega)]
    have himgW : ∀ i < tail.size, img[64 + i]? = tail[i]? := fun i hi =>
      (hag.2 (64 + i) (by omega) (by omega)).trans (hcoreW i hi)
    have htailDec : Decode.decodeAt tail (pos - 64) = some d := by
      rw [← Decode.decodeWindowAt_eq] at hd ⊢
      unfold Decode.decodeWindowAt at hd ⊢
      have h1 : ¬ pos ≥ core.size := by omega
      have h2 : ¬ pos - 64 ≥ tail.size := by omega
      simp only [h1, h2, ↓reduceIte] at hd ⊢
      have hex : tail.extract (pos - 64) (pos - 64 + 15) = core.extract pos (pos + 15) :=
        extract_eq_of_getElem? (by omega) (fun i hi => by
          have := hcoreW (pos - 64 + i) (by omega)
          rw [show 64 + (pos - 64 + i) = pos + i by omega] at this
          exact this.symm)
      rw [hex]; exact hd
    have hwin := Decode.decodeAt_window (drop_window himgW) htailDec
    rwa [show 64 + (pos - 64) = pos by omega] at hwin
  exact htail (core.extract 64 core.size) rfl

/-- The `syscall` opcode (`0F 05`) is never accepted by the byte decoder `Decode.one`,
regardless of any following bytes (including `0xCC` trap-sled bytes). -/
theorem one_syscall_none (rest : List UInt8) : Decode.one (0x0f :: 0x05 :: rest) = none := by
  have htbl8 : Table.lookup (Table.key .none false .x0F 0x05 8) = none := by decide
  have htblD : ∀ d < 8, Table.lookup (Table.key .none false .x0F 0x05 d) = none := by
    intro d hd
    match d with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
  have hstep : Decode.one (0x0f :: 0x05 :: rest) = Decode.body .none none .x0F 0x05 rest := rfl
  rw [hstep]
  unfold Decode.body
  have hrw : (Decode.Rex.bits none).w = false := rfl
  rw [hrw, htbl8]
  dsimp only
  cases rest with
  | nil => rfl
  | cons modrm tail =>
    have hlt : Decode.modReg modrm < 8 := Nat.mod_lt _ (by decide)
    simp only [Decode.byte, Decode.lift, Decode.fail, bind, Option.bind, StateT.bind, htblD _ hlt]

theorem decodeAt_syscall_none {img : ByteArray} {rip : Word} (hsys : syscallAt img rip) :
    Decode.decodeAt img (rip - fetchBase).toNat = none := by
  obtain ⟨h0, h1⟩ := hsys
  have h0' : img.data.toList[(rip - fetchBase).toNat]? = some 0x0f := by
    rw [Array.getElem?_toList, ← byteArray_getElem?_eq_data]; exact h0
  have h1' : img.data.toList[(rip - fetchBase).toNat + 1]? = some 0x05 := by
    rw [Array.getElem?_toList, ← byteArray_getElem?_eq_data]; exact h1
  unfold Decode.decodeAt
  by_cases hge : (rip - fetchBase).toNat ≥ img.size
  · rw [ite_eq_left hge]
  · rw [ite_eq_right hge]
    cases hdrop : img.data.toList.drop (rip - fetchBase).toNat with
    | nil =>
      have := @List.getElem?_drop _ img.data.toList (rip - fetchBase).toNat 0
      rw [hdrop, Nat.add_zero] at this; rw [h0'] at this; cases this
    | cons b0 r0 =>
      have hb0 : b0 = 0x0f := by
        have := @List.getElem?_drop _ img.data.toList (rip - fetchBase).toNat 0
        rw [hdrop, Nat.add_zero] at this; rw [h0'] at this
        exact Option.some.inj this
      subst hb0
      cases r0 with
      | nil =>
        have := @List.getElem?_drop _ img.data.toList (rip - fetchBase).toNat 1
        rw [hdrop] at this; rw [h1'] at this; cases this
      | cons b1 r1 =>
        have hb1 : b1 = 0x05 := by
          have := @List.getElem?_drop _ img.data.toList (rip - fetchBase).toNat 1
          rw [hdrop] at this; rw [h1'] at this
          exact Option.some.inj this
        subst hb1
        simp only [one_syscall_none, bind, Option.bind]

theorem syscallAt_transfer {core img : ByteArray} (hag : ExecAgree core img)
    {rip : Word} (h64 : 64 ≤ (rip - fetchBase).toNat)
    (hlt : (rip - fetchBase).toNat + 1 < core.size) (hsys : syscallAt core rip) :
    syscallAt img rip :=
  ⟨(hag.2 _ h64 (by omega)).trans hsys.1, (hag.2 _ (by omega) hlt).trans hsys.2⟩

/-! ### Permission Monotonicity & `HeaderEquiv` Execution Congruence -/

private theorem rangeAllowed_mono {P Q : Word → Bool} (hm : ∀ a, P a = true → Q a = true)
    (a : Word) : ∀ n, Memory.rangeAllowed P a n = true → Memory.rangeAllowed Q a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true] at h ⊢
    exact ⟨rangeAllowed_mono hm a n h.1, hm _ h.2⟩

private theorem rangeAllowed_forall {P : Word → Bool} {a : Word} :
    ∀ n, Memory.rangeAllowed P a n = true → ∀ k < n, P (a + UInt64.ofNat k) = true
  | 0, _, k, hk => by omega
  | n + 1, h, k, hk => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
    by_cases heq : k = n
    · subst heq; exact h.2
    · exact rangeAllowed_forall n h.1 k (by omega)

/-- If `ByteEval.execute d` succeeds under permissions `(R₁, W₁)`, it succeeds
with identical registers/bytes under any weaker (larger) permissions `(R₂, W₂)`. -/
theorem execute_mono_perms {R₁ W₁ R₂ W₂ : Word → Bool}
    (hR : ∀ a, R₁ a = true → R₂ a = true) (hW : ∀ a, W₁ a = true → W₂ a = true)
    {d : Decode.Decoded} {s u : ByteEval.State}
    (h : ByteEval.execute d (s.withPerms R₁ W₁) = .ok u) :
    ByteEval.execute d (s.withPerms R₂ W₂) = .ok (u.withPerms R₂ W₂) := by
  have read_mono : ∀ {m : Memory} {w : Width} {a v : Word},
      (m.withPerms R₁ W₁).read? w a = .ok v → (m.withPerms R₂ W₂).read? w a = .ok v := by
    intro m w a v hr
    unfold Memory.read? at hr ⊢
    simp only [Memory.withPerms] at hr ⊢
    by_cases hra : Memory.rangeAllowed R₁ a w.bytes = true
    · simp only [hra, ↓reduceIte] at hr
      simp only [rangeAllowed_mono hR a _ hra, ↓reduceIte]
      cases hr
      unfold Memory.read
      change Except.ok ((m.withPerms R₂ W₂).readLittle a w.bytes) = Except.ok ((m.withPerms R₁ W₁).readLittle a w.bytes)
      rw [ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms]
    · simp only [hra] at hr; cases hr
  have write_mono : ∀ {m m' : Memory} {w : Width} {a v : Word},
      (m.withPerms R₁ W₁).write? w a v = .ok m' →
      (m.withPerms R₂ W₂).write? w a v = .ok (m'.withPerms R₂ W₂) := by
    intro m m' w a v hw
    unfold Memory.write? at hw ⊢
    simp only [Memory.withPerms] at hw ⊢
    by_cases hwa : Memory.rangeAllowed W₁ a w.bytes = true
    · simp only [hwa, ↓reduceIte] at hw
      simp only [rangeAllowed_mono hW a _ hwa, ↓reduceIte]
      cases hw
      unfold Memory.write
      change Except.ok ((m.withPerms R₂ W₂).writeLittle a v w.bytes) =
        Except.ok (((m.withPerms R₁ W₁).writeLittle a v w.bytes).withPerms R₂ W₂)
      rw [ByteAgree.writeLittle_withPerms, ByteAgree.writeLittle_withPerms]
      rfl
    · simp only [hwa] at hw; cases hw
  have load_mono : ∀ {c : Core} {w : Width} {arg : Arg} {v : Word},
      arg.load (c.withPerms R₁ W₁) w = .ok v → arg.load (c.withPerms R₂ W₂) w = .ok v := by
    intro c w arg v hl
    cases arg with
    | reg r => exact hl
    | xmm r => exact hl
    | imm x => exact hl
    | mem ad => exact read_mono hl
  have store_mono : ∀ {before c c' : Core} {w : Width} {v : Word} {arg : Arg},
      arg.store (before.withPerms R₁ W₁) w v (c.withPerms R₁ W₁) = .ok c' →
      arg.store (before.withPerms R₂ W₂) w v (c.withPerms R₂ W₂) = .ok (c'.withPerms R₂ W₂) := by
    intro before c c' w v arg hs
    cases arg with
    | reg r =>
      cases hs
      show Except.ok ((c.withPerms R₂ W₂).writeReg w r v) = Except.ok (((c.withPerms R₁ W₁).writeReg w r v).withPerms R₂ W₂)
      rw [ByteAgree.withPerms_writeReg, ByteAgree.withPerms_writeReg]; rfl
    | xmm r => cases hs; rfl
    | imm x => cases hs; rfl
    | mem ad =>
      obtain ⟨m', hm, hc⟩ := ByteAgree.bind_ok hs
      cases hc
      unfold Arg.store; dsimp only [Core.withPerms] at hm ⊢
      have heval : ad.eval { registers := before.registers, memory := before.memory.withPerms R₂ W₂, xmms := before.xmms } =
          ad.eval { registers := before.registers, memory := before.memory.withPerms R₁ W₁, xmms := before.xmms } := rfl
      rw [heval, except_bind_eq (write_mono hm)]; rfl
  have read128_mono : ∀ {m : Memory} {a : Word} {v : Vec128},
      (m.withPerms R₁ W₁).read128? a = .ok v → (m.withPerms R₂ W₂).read128? a = .ok v := by
    intro m a v hr
    unfold Memory.read128? at hr ⊢
    simp only [Memory.withPerms] at hr ⊢
    by_cases hra : Memory.rangeAllowed R₁ a 16 = true
    · simp only [hra, ↓reduceIte] at hr
      simp only [rangeAllowed_mono hR a _ hra, ↓reduceIte]
      cases hr
      unfold Memory.read128 Memory.read64 Memory.read
      change Except.ok (Vec128.ofWords ((m.withPerms R₂ W₂).readLittle a _) ((m.withPerms R₂ W₂).readLittle (a + 8) _)) =
        Except.ok (Vec128.ofWords ((m.withPerms R₁ W₁).readLittle a _) ((m.withPerms R₁ W₁).readLittle (a + 8) _))
      rw [ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms,
        ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms]
    · simp only [hra] at hr; cases hr
  have write128_mono : ∀ {m m' : Memory} {a : Word} {v : Vec128},
      (m.withPerms R₁ W₁).write128? a v = .ok m' →
      (m.withPerms R₂ W₂).write128? a v = .ok (m'.withPerms R₂ W₂) := by
    intro m m' a v hw
    unfold Memory.write128? at hw ⊢
    simp only [Memory.withPerms] at hw ⊢
    by_cases hwa : Memory.rangeAllowed W₁ a 16 = true
    · simp only [hwa, ↓reduceIte] at hw
      simp only [rangeAllowed_mono hW a _ hwa, ↓reduceIte]
      cases hw
      unfold Memory.write128 Memory.write64 Memory.write
      change Except.ok (((m.withPerms R₂ W₂).writeLittle a v.lo _).writeLittle (a + 8) v.hi _) =
        Except.ok ((((m.withPerms R₁ W₁).writeLittle a v.lo _).writeLittle (a + 8) v.hi _).withPerms R₂ W₂)
      rw [ByteAgree.writeLittle_withPerms, ByteAgree.writeLittle_withPerms,
        ByteAgree.writeLittle_withPerms, ByteAgree.writeLittle_withPerms]
      rfl
    · simp only [hwa] at hw; cases hw
  have readVecSlots_mono : ∀ {c : Core} (slots : List Slot) (args : List Arg) {vs : List RegVal},
      readVecSlots (c.withPerms R₁ W₁) slots args = .ok vs →
      readVecSlots (c.withPerms R₂ W₂) slots args = .ok vs := by
    intro c slots
    induction slots with
    | nil => intro args vs hr; cases args <;> exact hr
    | cons slot slots ih =>
      intro args vs hr
      cases args with
      | nil => exact hr
      | cons arg args =>
        have hlv : ∀ {v}, arg.loadVec (c.withPerms R₁ W₁) slot = .ok v → arg.loadVec (c.withPerms R₂ W₂) slot = .ok v := by
          intro v hl
          unfold Arg.loadVec at hl ⊢
          cases arg with
          | xmm r => exact hl
          | reg r => exact hl
          | imm x => exact hl
          | mem ad =>
            cases hb : slot.vec <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢
            · obtain ⟨w, hw, hl⟩ := ByteAgree.bind_ok hl; cases hl
              have hev : ad.eval (c.withPerms R₂ W₂) = ad.eval (c.withPerms R₁ W₁) := rfl
              rw [hev]; dsimp only [Core.withPerms] at hw ⊢
              rw [except_bind_eq (read_mono hw)]; rfl
            · obtain ⟨w, hw, hl⟩ := ByteAgree.bind_ok hl; cases hl
              have hev : ad.eval (c.withPerms R₂ W₂) = ad.eval (c.withPerms R₁ W₁) := rfl
              rw [hev]; dsimp only [Core.withPerms] at hw ⊢
              rw [except_bind_eq (read128_mono hw)]; rfl
        unfold readVecSlots at hr ⊢
        cases hrole : slot.role <;> simp only [hrole] at hr ⊢
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr; rw [except_bind_eq (hlv hv), except_bind_eq (ih args hvs)]; rfl
        · exact ih args hr
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr; rw [except_bind_eq (hlv hv), except_bind_eq (ih args hvs)]; rfl
        · obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr; rw [except_bind_eq (ih args hvs)]; rfl
  have writeVecSlots_mono : ∀ {before : Core} (slots : List Slot) (c : Core) (args : List Arg) (res : List RegVal) {c' : Core},
      writeVecSlots (before.withPerms R₁ W₁) (c.withPerms R₁ W₁) slots args res = .ok c' →
      writeVecSlots (before.withPerms R₂ W₂) (c.withPerms R₂ W₂) slots args res = .ok (c'.withPerms R₂ W₂) := by
    intro before slots
    induction slots with
    | nil => intro c args res c' hw; cases hw; rfl
    | cons slot slots ih =>
      intro c args res c' hw
      cases args with
      | nil => cases hw; rfl
      | cons arg args =>
        have hsv : ∀ {v c₁}, arg.storeVec (before.withPerms R₁ W₁) slot v (c.withPerms R₁ W₁) = .ok c₁ →
            arg.storeVec (before.withPerms R₂ W₂) slot v (c.withPerms R₂ W₂) = .ok (c₁.withPerms R₂ W₂) := by
          intro v c₁ hs
          unfold Arg.storeVec at hs ⊢
          cases arg with
          | xmm r => cases hs; rfl
          | reg r =>
            cases hs
            show Except.ok ((c.withPerms R₂ W₂).writeReg slot.width r v.asWord) =
              Except.ok (((c.withPerms R₁ W₁).writeReg slot.width r v.asWord).withPerms R₂ W₂)
            rw [ByteAgree.withPerms_writeReg, ByteAgree.withPerms_writeReg]; rfl
          | imm x => cases hs; rfl
          | mem ad =>
            cases hb : slot.vec <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            · obtain ⟨m', hm, hc⟩ := ByteAgree.bind_ok hs; cases hc
              have hev : ad.eval (before.withPerms R₂ W₂) = ad.eval (before.withPerms R₁ W₁) := rfl
              rw [hev]; dsimp only [Core.withPerms] at hm ⊢
              rw [except_bind_eq (write_mono hm)]; rfl
            · obtain ⟨m', hm, hc⟩ := ByteAgree.bind_ok hs; cases hc
              have hev : ad.eval (before.withPerms R₂ W₂) = ad.eval (before.withPerms R₁ W₁) := rfl
              rw [hev]; dsimp only [Core.withPerms] at hm ⊢
              rw [except_bind_eq (write128_mono hm)]; rfl
        unfold writeVecSlots at hw ⊢
        cases hrole : slot.role <;> simp only [hrole] at hw ⊢
        · exact ih c args res hw
        · obtain ⟨c₁, h₁, hw⟩ := ByteAgree.bind_ok hw
          have h1eq : c₁ = c₁.withPerms R₁ W₁ := by
            have hfr := ByteAgree.storeVec_frame h₁
            cases c₁ with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = R₁ := hfr.readable; have hw' : w = W₁ := hfr.writable
                subst hr'; subst hw'; rfl
          rw [except_bind_eq (hsv h₁)]
          exact ih c₁ args res.tail (by rw [← h1eq]; exact hw)
        · obtain ⟨c₁, h₁, hw⟩ := ByteAgree.bind_ok hw
          have h1eq : c₁ = c₁.withPerms R₁ W₁ := by
            have hfr := ByteAgree.storeVec_frame h₁
            cases c₁ with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = R₁ := hfr.readable; have hw' : w = W₁ := hfr.writable
                subst hr'; subst hw'; rfl
          rw [except_bind_eq (hsv h₁)]
          exact ih c₁ args res.tail (by rw [← h1eq]; exact hw)
        · exact ih c args res hw
  have readSlots_mono : ∀ {c : Core} (slots : List Slot) (args : List Arg) {vs : List Word},
      readSlots (c.withPerms R₁ W₁) slots args = .ok vs →
      readSlots (c.withPerms R₂ W₂) slots args = .ok vs := by
    intro c slots
    induction slots with
    | nil => intro args vs hr; cases args <;> exact hr
    | cons slot slots ih =>
      intro args vs hr
      cases args with
      | nil => exact hr
      | cons arg args =>
        unfold readSlots at hr ⊢
        cases hrole : slot.role <;> simp only [hrole] at hr ⊢
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          rw [except_bind_eq (load_mono hv), except_bind_eq (ih args hvs)]; rfl
        · exact ih args hr
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          rw [except_bind_eq (load_mono hv), except_bind_eq (ih args hvs)]; rfl
        · obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          rw [except_bind_eq (ih args hvs)]; rfl
  have writeSlots_mono : ∀ {before : Core} (slots : List Slot) (c : Core) (args : List Arg) (res : List Word) {c' : Core},
      writeSlots (before.withPerms R₁ W₁) (c.withPerms R₁ W₁) slots args res = .ok c' →
      writeSlots (before.withPerms R₂ W₂) (c.withPerms R₂ W₂) slots args res = .ok (c'.withPerms R₂ W₂) := by
    intro before slots
    induction slots with
    | nil => intro c args res c' hw; cases hw; rfl
    | cons slot slots ih =>
      intro c args res c' hw
      cases args with
      | nil => cases hw; rfl
      | cons arg args =>
        unfold writeSlots at hw ⊢
        cases hrole : slot.role <;> simp only [hrole] at hw ⊢
        · exact ih c args res hw
        · obtain ⟨c₁, h₁, hw⟩ := ByteAgree.bind_ok hw
          have h1m := store_mono h₁
          have h1eq : c₁ = c₁.withPerms R₁ W₁ := by
            have hfr := ByteAgree.store_frame h₁
            cases c₁ with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = R₁ := hfr.readable
                have hw' : w = W₁ := hfr.writable
                subst hr'; subst hw'; rfl
          rw [except_bind_eq h1m]
          exact ih c₁ args res.tail (by rw [← h1eq]; exact hw)
        · obtain ⟨c₁, h₁, hw⟩ := ByteAgree.bind_ok hw
          have h1m := store_mono h₁
          have h1eq : c₁ = c₁.withPerms R₁ W₁ := by
            have hfr := ByteAgree.store_frame h₁
            cases c₁ with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = R₁ := hfr.readable
                have hw' : w = W₁ := hfr.writable
                subst hr'; subst hw'; rfl
          rw [except_bind_eq h1m]
          exact ih c₁ args res.tail (by rw [← h1eq]; exact hw)
        · exact ih c args res hw
  obtain ⟨⟨o, args⟩, len⟩ := d
  revert h
  unfold ByteEval.execute
  dsimp only [ByteEval.State.withPerms, Core.withPerms]
  split
  · intro h
    obtain ⟨m, hm, h⟩ := ByteAgree.bind_ok h
    cases h
    have hm0 : (s.core.memory.withPerms R₁ W₁).write? .w64 (s.core.readReg .rsp - 8)
        (s.rip + UInt64.ofNat len) = .ok m := ByteAgree.mapError_ok hm
    have hm' := write_mono hm0
    have hme : ((s.core.memory.withPerms R₂ W₂).write64?
        (({ registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms } : Core).readReg .rsp - 8)
        (s.rip + UInt64.ofNat len)).mapError ByteEval.Fault.memory = .ok (m.withPerms R₂ W₂) := by
      unfold Memory.write64?
      change Except.mapError ByteEval.Fault.memory ((s.core.memory.withPerms R₂ W₂).write? .w64 (s.core.readReg .rsp - 8) (s.rip + UInt64.ofNat len)) = _
      rw [hm']; rfl
    rw [except_bind_eq hme]; rfl
  · intro h; cases h; rfl
  · intro h
    obtain ⟨out, ho, h⟩ := ByteAgree.bind_ok h
    cases h
    rw [except_bind_eq ho]; rfl
  · intro h
    obtain ⟨t, ht, h⟩ := ByteAgree.bind_ok h
    cases h
    have ht0 : (s.core.memory.withPerms R₁ W₁).read? .w64 (s.core.readReg .rsp) = .ok t :=
      ByteAgree.mapError_ok ht
    have ht' := read_mono ht0
    have hte : ((s.core.memory.withPerms R₂ W₂).read64?
        (({ registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms } : Core).readReg .rsp)).mapError
        ByteEval.Fault.memory = .ok t := by
      unfold Memory.read64?
      change Except.mapError ByteEval.Fault.memory ((s.core.memory.withPerms R₂ W₂).read? .w64 (s.core.readReg .rsp)) = _
      rw [ht']; rfl
    rw [except_bind_eq hte]; rfl
  · rename_i args _ _ _ _ _ _
    intro h
    obtain ⟨⟨c', f'⟩, he, h⟩ := ByteAgree.bind_ok h
    cases h
    have he' := ByteAgree.mapError_ok he
    unfold Op.exec at he'
    obtain ⟨⟨fin, out⟩, hrun, hex⟩ := ByteAgree.bind_ok he'
    cases hex
    unfold Op.run at hrun
    cases hvec : (desc o).vecSem with
    | some f =>
      simp only [hvec] at hrun
      obtain ⟨ins, hi, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨fin', hf, hrun⟩ := ByteAgree.bind_ok hrun
      cases hrun
      have hi' := readVecSlots_mono _ _ (ByteAgree.mapError_ok hi)
      have hf' := writeVecSlots_mono _ s.core _ _ (ByteAgree.mapError_ok hf)
      have hrun' : o.run args (s.core.withPerms R₂ W₂) (s.flags.restrict (desc o).flagsIn) =
          .ok (c'.withPerms R₂ W₂, { results := [] }) := by
        unfold Op.run; simp only [hvec]
        have h1 : (readVecSlots (s.core.withPerms R₂ W₂) (desc o).slots args).mapError ExecFault.memory = .ok ins := by rw [hi']; rfl
        have h2 : (writeVecSlots (s.core.withPerms R₂ W₂) (s.core.withPerms R₂ W₂) (desc o).slots args (f ins)).mapError ExecFault.memory =
            .ok (c'.withPerms R₂ W₂) := by rw [hf']; rfl
        rw [except_bind_eq h1, except_bind_eq h2]; rfl
      have hexec' : (o.exec args { registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms } s.flags).mapError ByteEval.Fault.ofExec =
          .ok (c'.withPerms R₂ W₂, s.flags.merge (desc o).flagsOut ({ results := [] } : SemOut).flags) := by
        unfold Op.exec; dsimp only [Core.withPerms] at hrun'; rw [except_bind_eq hrun']; rfl
      rw [except_bind_eq hexec']; rfl
    | none =>
      simp only [hvec] at hrun
      obtain ⟨ins, hi, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨out', ho, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨st, hs, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨fin', hf, hrun⟩ := ByteAgree.bind_ok hrun
      cases hrun
      have hi' : o.inputs args (s.core.withPerms R₂ W₂) = .ok ins := by
        have hi0 := ByteAgree.mapError_ok hi
        unfold Op.inputs at hi0 ⊢
        obtain ⟨v₁, hv₁, hi0⟩ := ByteAgree.bind_ok hi0
        rw [except_bind_eq (readSlots_mono _ _ hv₁)]
        cases hsk : (desc o).stack <;> simp only [hsk] at hi0 ⊢
        · exact hi0
        · exact hi0
        · obtain ⟨v, hv, hi0⟩ := ByteAgree.bind_ok hi0
          cases hi0
          have hv0 : (s.core.memory.withPerms R₁ W₁).read? .w64 (s.core.readReg .rsp) = .ok v := hv
          have hv' : (s.core.withPerms R₂ W₂).memory.read64? ((s.core.withPerms R₂ W₂).readReg .rsp) = .ok v :=
            read_mono hv0
          rw [except_bind_eq hv']; rfl
      have hs' : o.stage (s.core.withPerms R₂ W₂) out = .ok (st.withPerms R₂ W₂) := by
        have hs0 := ByteAgree.mapError_ok hs
        unfold Op.stage at hs0 ⊢
        cases hsk : (desc o).stack <;> simp only [hsk] at hs0 ⊢
        · cases hs0; rfl
        · obtain ⟨m, hm, hs0⟩ := ByteAgree.bind_ok hs0
          cases hs0
          have hm0 : (s.core.memory.withPerms R₁ W₁).write? .w64 (s.core.readReg .rsp - 8) (out.results.headD 0) = .ok m := hm
          have hm' : (s.core.withPerms R₂ W₂).memory.write64? ((s.core.withPerms R₂ W₂).readReg .rsp - 8)
              (out.results.headD 0) = .ok (m.withPerms R₂ W₂) := write_mono hm0
          rw [except_bind_eq hm']; rfl
        · cases hs0; rfl
      have hstEq : st = st.withPerms R₁ W₁ := by
        have hfr := ByteAgree.stage_frame (ByteAgree.mapError_ok hs)
        cases st with | mk regs mem xmms =>
          cases mem with | mk b r w =>
            simp only [Core.withPerms, Memory.withPerms]
            have hr' : r = R₁ := hfr.readable
            have hw' : w = W₁ := hfr.writable
            subst hr'; subst hw'; rfl
      have hf' : writeSlots (s.core.withPerms R₂ W₂) (st.withPerms R₂ W₂) (desc o).slots args out.results =
          .ok (fin'.withPerms R₂ W₂) :=
        writeSlots_mono _ st _ _ (by rw [← hstEq]; exact ByteAgree.mapError_ok hf)
      have hrun' : o.run args (s.core.withPerms R₂ W₂) (s.flags.restrict (desc o).flagsIn) =
          .ok ((writeImplicits fin' (desc o).implicit out.implicit).withPerms R₂ W₂, out) := by
        unfold Op.run; rw [hvec]
        have h1 : (o.inputs args (s.core.withPerms R₂ W₂)).mapError ExecFault.memory = .ok ins := by rw [hi']; rfl
        have h3 : (o.stage (s.core.withPerms R₂ W₂) out).mapError ExecFault.memory = .ok (st.withPerms R₂ W₂) := by rw [hs']; rfl
        have h4 : (writeSlots (s.core.withPerms R₂ W₂) (st.withPerms R₂ W₂) (desc o).slots args out.results).mapError ExecFault.memory =
            .ok (fin'.withPerms R₂ W₂) := by rw [hf']; rfl
        rw [except_bind_eq h1, except_bind_eq ho, except_bind_eq h3, except_bind_eq h4]
        rw [ByteAgree.writeImplicits_withPerms]; rfl
      have hexec' : (o.exec args { registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms } s.flags).mapError ByteEval.Fault.ofExec =
          .ok ((writeImplicits fin' (desc o).implicit out.implicit).withPerms R₂ W₂,
               s.flags.merge (desc o).flagsOut out.flags) := by
        unfold Op.exec
        dsimp only [Core.withPerms] at hrun'
        rw [except_bind_eq hrun']; rfl
      rw [except_bind_eq hexec']; rfl

/-! ### `HeaderEquiv` Congruence + `W`-Frame on `ByteEval.execute` -/

private def CoreEquiv (c₁ c₂ : Core) : Prop :=
  c₁.registers = c₂.registers ∧ c₁.xmms = c₂.xmms ∧
    ∀ a, ¬ HeaderAddr a → c₁.memory.bytes a = c₂.memory.bytes a

private def OkRel {α : Type} (R : α → α → Prop) : Except MemoryFault α → α → Prop
  | .ok x, v => R x v
  | .error _, _ => True

private def OkRelE {α : Type} (R : α → α → Prop) : Except ExecFault α → α → Prop
  | .ok x, v => R x v
  | .error (.memory _), _ => True
  | .error (.semantic _), _ => False

private def OkRelF {α : Type} (R : α → α → Prop) : Except ByteEval.Fault α → α → Prop
  | .ok x, v => R x v
  | .error (.memory _), _ => True
  | .error _, _ => False

private theorem okRel_bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {e : Except MemoryFault α} {a : α} {k : α → Except MemoryFault β} {b : β}
    (he : OkRel R e a) (hk : ∀ x, R x a → OkRel S (k x) b) : OkRel S (e >>= k) b := by
  cases e with
  | error _ => trivial
  | ok x => exact hk x he

private theorem okRelE_bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {e : Except ExecFault α} {a : α} {k : α → Except ExecFault β} {b : β}
    (he : OkRelE R e a) (hk : ∀ x, R x a → OkRelE S (k x) b) : OkRelE S (e >>= k) b := by
  cases e with
  | error f => cases f with | memory _ => trivial | semantic _ => cases he
  | ok x => exact hk x he

private theorem okRelF_bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {e : Except ByteEval.Fault α} {a : α} {k : α → Except ByteEval.Fault β} {b : β}
    (he : OkRelF R e a) (hk : ∀ x, R x a → OkRelF S (k x) b) : OkRelF S (e >>= k) b := by
  cases e with
  | error f => cases f <;> first | trivial | cases he
  | ok x => exact hk x he

private theorem okRel_mapError {α : Type} {R : α → α → Prop} {e : Except MemoryFault α} {a : α}
    (h : OkRel R e a) : OkRelE R (e.mapError ExecFault.memory) a := by
  cases e with | error _ => trivial | ok x => exact h

private theorem okRel_mapErrorF {α : Type} {R : α → α → Prop} {e : Except MemoryFault α} {a : α}
    (h : OkRel R e a) : OkRelF R (e.mapError ByteEval.Fault.memory) a := by
  cases e with | error _ => trivial | ok x => exact h

private theorem okRelE_mapErrorF {α : Type} {R : α → α → Prop} {e : Except ExecFault α} {a : α}
    (h : OkRelE R e a) : OkRelF R (e.mapError ByteEval.Fault.ofExec) a := by
  cases e with
  | error f => cases f with | memory _ => trivial | semantic _ => cases h
  | ok x => exact h

private def CoreStepRel (W : Word → Bool) (orig : Core) (c₂ c₁ : Core) : Prop :=
  CoreEquiv c₁ c₂ ∧ ∀ a, W a = false → c₂.memory.bytes a = orig.memory.bytes a

private theorem coreStepRel_trans {W : Word → Bool} {orig c₂ c₁ c₂' c₁' : Core}
    (h₁ : CoreStepRel W orig c₂ c₁) (h₂ : CoreStepRel W c₂ c₂' c₁') :
    CoreStepRel W orig c₂' c₁' :=
  ⟨h₂.1, fun a ha => (h₂.2 a ha).trans (h₁.2 a ha)⟩

private theorem writeLittle_equiv (m₁ m₂ : Memory) (a v : Word)
    (heq : ∀ x, ¬ HeaderAddr x → m₁.bytes x = m₂.bytes x) :
    ∀ n x, ¬ HeaderAddr x → (m₁.writeLittle a v n).bytes x = (m₂.writeLittle a v n).bytes x
  | 0, x, hx => heq x hx
  | n + 1, x, hx => by
    simp only [Memory.writeLittle, Memory.writeByte]
    split
    · rfl
    · exact writeLittle_equiv m₁ m₂ a v heq n x hx

private theorem writeLittle_out_of_range {W : Word → Bool} (m : Memory) (a v : Word)
    {x : Word} (hx : W x = false) :
    ∀ n, Memory.rangeAllowed W a n = true → (m.writeLittle a v n).bytes x = m.bytes x
  | 0, _ => rfl
  | n + 1, hr => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true] at hr
    have hne : x ≠ a + UInt64.ofNat n := fun he => by
      rw [← he, hx] at hr; exact absurd hr.2 (by simp)
    simp only [Memory.writeLittle, Memory.writeByte, beq_iff_eq, hne, ↓reduceIte]
    exact writeLittle_out_of_range m a v hx n hr.1

/-- **Master step-transfer & frame theorem**:
If `ByteEval.execute d` succeeds on `s₁` with permissions `(noHeaderR, W)` yielding `u₁`,
and `HeaderEquiv s₁ s₂` holds (for ANY permissions on `s₂`!), then on `s₂`:
1. `ByteEval.execute d s₂` never returns `.error (.undefinedCondition _)` (or any non-memory fault);
2. If `ByteEval.execute d s₂ = .ok u₂`, then `HeaderEquiv u₁ u₂` AND every address `a`
   with `W a = false` is untouched (`u₂.core.memory.bytes a = s₂.core.memory.bytes a`). -/
theorem execute_equiv_of_strict {W : Word → Bool} {d : Decode.Decoded} {s₁ s₂ u₁ : ByteEval.State}
    (hEq : HeaderEquiv s₁ s₂)
    (hOk : ByteEval.execute d (s₁.withPerms noHeaderR W) = .ok u₁) :
    OkRelF (fun u₂ u₁ => HeaderEquiv u₁ u₂ ∧
      ∀ a, W a = false → u₂.core.memory.bytes a = s₂.core.memory.bytes a)
      (ByteEval.execute d s₂) u₁ := by
  have read_eq : ∀ {m₁ m₂ : Memory} {w : Width} {a v : Word},
      (∀ x, ¬ HeaderAddr x → m₁.bytes x = m₂.bytes x) →
      (m₁.withPerms noHeaderR W).read? w a = .ok v →
      OkRel Eq (m₂.read? w a) v := by
    intro m₁ m₂ w a v hbe hr
    unfold Memory.read? at hr ⊢
    simp only [Memory.withPerms] at hr
    by_cases hra : Memory.rangeAllowed noHeaderR a w.bytes = true
    · simp only [hra, ↓reduceIte] at hr
      cases hr
      by_cases hra2 : Memory.rangeAllowed m₂.readable a w.bytes = true
      · simp only [hra2, ↓reduceIte]
        unfold Memory.read
        change m₂.readLittle a w.bytes = (m₁.withPerms noHeaderR W).readLittle a w.bytes
        rw [ByteAgree.readLittle_withPerms]
        exact (Memory.readLittle_congr _ _ _ _ fun k hk =>
          hbe _ (noHeaderR_true_iff.mp (rangeAllowed_forall _ hra k hk))).symm
      · simp only [hra2]; trivial
    · simp only [hra] at hr; cases hr
  have write_eq : ∀ {m₁ m₂ m₁' : Memory} {w : Width} {a v : Word},
      (∀ x, ¬ HeaderAddr x → m₁.bytes x = m₂.bytes x) →
      (m₁.withPerms noHeaderR W).write? w a v = .ok m₁' →
      OkRel (fun m₂' m₁' => (∀ x, ¬ HeaderAddr x → m₁'.bytes x = m₂'.bytes x) ∧
        ∀ x, W x = false → m₂'.bytes x = m₂.bytes x) (m₂.write? w a v) m₁' := by
    intro m₁ m₂ m₁' w a v hbe hw
    unfold Memory.write? at hw ⊢
    simp only [Memory.withPerms] at hw
    by_cases hwa : Memory.rangeAllowed W a w.bytes = true
    · simp only [hwa, ↓reduceIte] at hw
      cases hw
      by_cases hwa2 : Memory.rangeAllowed m₂.writable a w.bytes = true
      · simp only [hwa2, ↓reduceIte]
        unfold Memory.write
        exact ⟨fun x hx => by
          change ((m₁.withPerms noHeaderR W).writeLittle a v w.bytes).bytes x = (m₂.writeLittle a v w.bytes).bytes x
          rw [ByteAgree.writeLittle_withPerms]
          exact writeLittle_equiv m₁ m₂ a v hbe _ x hx,
          fun x hx => writeLittle_out_of_range m₂ a v hx _ hwa⟩
      · simp only [hwa2]; trivial
    · simp only [hwa] at hw; cases hw
  have eval_eq : ∀ {c₁ c₂ : Core} (ad : MemAddr), c₁.registers = c₂.registers →
      ad.eval c₁ = ad.eval c₂ := by
    intro c₁ c₂ ad hr
    simp only [MemAddr.eval, Core.readReg, hr]
  have read128_eq : ∀ {m₁ m₂ : Memory} {a : Word} {v : Vec128},
      (∀ x, ¬ HeaderAddr x → m₁.bytes x = m₂.bytes x) →
      (m₁.withPerms noHeaderR W).read128? a = .ok v →
      OkRel Eq (m₂.read128? a) v := by
    intro m₁ m₂ a v hbe hr
    unfold Memory.read128? at hr ⊢
    simp only [Memory.withPerms] at hr
    by_cases hra : Memory.rangeAllowed noHeaderR a 16 = true
    · simp only [hra, ↓reduceIte] at hr
      cases hr
      by_cases hra2 : Memory.rangeAllowed m₂.readable a 16 = true
      · simp only [hra2, ↓reduceIte]
        unfold Memory.read128 Memory.read64 Memory.read
        change Vec128.ofWords (m₂.readLittle a 8) (m₂.readLittle (a + 8) 8) =
          Vec128.ofWords ((m₁.withPerms noHeaderR W).readLittle a 8) ((m₁.withPerms noHeaderR W).readLittle (a + 8) 8)
        rw [ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms]
        have hlo := (Memory.readLittle_congr m₁ m₂ a 8 fun k hk =>
          hbe _ (noHeaderR_true_iff.mp (rangeAllowed_forall 16 hra k (by omega)))).symm
        have hhi := (Memory.readLittle_congr m₁ m₂ (a + 8) 8 fun k hk => by
          have hadd : a + 8 + UInt64.ofNat k = a + UInt64.ofNat (8 + k) := by
            rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
          rw [hadd]
          exact hbe _ (noHeaderR_true_iff.mp (rangeAllowed_forall 16 hra (8 + k) (by omega)))).symm
        rw [hlo, hhi]
      · simp only [hra2]; trivial
    · simp only [hra] at hr; cases hr
  have write128_eq : ∀ {m₁ m₂ m₁' : Memory} {a : Word} {v : Vec128},
      (∀ x, ¬ HeaderAddr x → m₁.bytes x = m₂.bytes x) →
      (m₁.withPerms noHeaderR W).write128? a v = .ok m₁' →
      OkRel (fun m₂' m₁' => (∀ x, ¬ HeaderAddr x → m₁'.bytes x = m₂'.bytes x) ∧
        ∀ x, W x = false → m₂'.bytes x = m₂.bytes x) (m₂.write128? a v) m₁' := by
    intro m₁ m₂ m₁' a v hbe hw
    unfold Memory.write128? at hw ⊢
    simp only [Memory.withPerms] at hw
    by_cases hwa : Memory.rangeAllowed W a 16 = true
    · simp only [hwa, ↓reduceIte] at hw
      cases hw
      by_cases hwa2 : Memory.rangeAllowed m₂.writable a 16 = true
      · simp only [hwa2, ↓reduceIte]
        unfold Memory.write128 Memory.write64 Memory.write
        have hwa1 : Memory.rangeAllowed W a 8 = true :=
          Memory.rangeAllowed_of_forall W a 8 fun k hk => rangeAllowed_forall 16 hwa k (by omega)
        have hwa2' : Memory.rangeAllowed W (a + 8) 8 = true :=
          Memory.rangeAllowed_of_forall W (a + 8) 8 fun k hk => by
            have hadd : a + 8 + UInt64.ofNat k = a + UInt64.ofNat (8 + k) := by
              rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
            rw [hadd]; exact rangeAllowed_forall 16 hwa (8 + k) (by omega)
        exact ⟨fun x hx => by
          change (((m₁.withPerms noHeaderR W).writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8).bytes x =
            ((m₂.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8).bytes x
          rw [ByteAgree.writeLittle_withPerms, ByteAgree.writeLittle_withPerms]
          exact writeLittle_equiv _ _ (a + 8) v.hi (writeLittle_equiv m₁ m₂ a v.lo hbe 8) 8 x hx,
          fun x hx => by
            change ((m₂.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8).bytes x = m₂.bytes x
            rw [writeLittle_out_of_range _ (a + 8) v.hi hx 8 hwa2', writeLittle_out_of_range m₂ a v.lo hx 8 hwa1]⟩
      · simp only [hwa2]; trivial
    · simp only [hwa] at hw; cases hw
  have load_eq : ∀ {c₁ c₂ : Core} {w : Width} {arg : Arg} {v : Word},
      CoreEquiv c₁ c₂ → arg.load (c₁.withPerms noHeaderR W) w = .ok v →
      OkRel Eq (arg.load c₂ w) v := by
    intro c₁ c₂ w arg v hce hl
    cases arg with
    | reg r =>
      cases hl
      show c₂.readReg r = (c₁.withPerms noHeaderR W).readReg r
      simp [Core.readReg, Core.withPerms, hce.1]
    | xmm r => cases hl; rfl
    | imm x => cases hl; rfl
    | mem ad =>
      unfold Arg.load at hl ⊢; dsimp only at hl ⊢
      rw [show ad.eval c₂ = ad.eval (c₁.withPerms noHeaderR W) from (eval_eq ad hce.1).symm]
      exact read_eq hce.2.2 hl
  have store_eq : ∀ {b₁ b₂ c₁ c₂ c₁' : Core} {w : Width} {v : Word} {arg : Arg},
      b₁.registers = b₂.registers → CoreEquiv c₁ c₂ →
      arg.store (b₁.withPerms noHeaderR W) w v (c₁.withPerms noHeaderR W) = .ok c₁' →
      OkRel (CoreStepRel W c₂) (arg.store b₂ w v c₂) c₁' := by
    intro b₁ b₂ c₁ c₂ c₁' w v arg hbr hce hs
    cases arg with
    | reg r =>
      cases hs
      refine ⟨⟨?_, ?_, fun a ha => by
        rw [ByteAgree.writeReg_memory, ByteAgree.writeReg_memory]; exact hce.2.2 a ha⟩,
        fun a _ => by rw [ByteAgree.writeReg_memory]⟩
      · cases w <;> simp [Core.writeReg, Core.setReg, Core.readReg, Core.withPerms, hce.1]
      · cases w <;> simp [Core.writeReg, Core.setReg, Core.withPerms, hce.2.1]
    | xmm r => cases hs; exact ⟨hce, fun _ _ => rfl⟩
    | imm x => cases hs; exact ⟨hce, fun _ _ => rfl⟩
    | mem ad =>
      obtain ⟨m₁', hm, hc⟩ := ByteAgree.bind_ok hs
      cases hc
      have hev : ad.eval b₂ = ad.eval (b₁.withPerms noHeaderR W) := (eval_eq ad hbr).symm
      show OkRel _ (c₂.memory.write? w (ad.eval b₂) v >>= _) _
      rw [hev]
      exact okRel_bind (write_eq hce.2.2 hm) (fun m₂' hm₂' => ⟨⟨hce.1, hce.2.1, hm₂'.1⟩, hm₂'.2⟩)
  have readVecSlots_eq : ∀ (slots : List Slot) {c₁ c₂ : Core} (args : List Arg) {vs : List RegVal},
      CoreEquiv c₁ c₂ → readVecSlots (c₁.withPerms noHeaderR W) slots args = .ok vs →
      OkRel Eq (readVecSlots c₂ slots args) vs := by
    intro slots
    induction slots with
    | nil => intro c₁ c₂ args vs _ hr; cases args <;> (cases hr; rfl)
    | cons slot slots ih =>
      intro c₁ c₂ args vs hce hr
      cases args with
      | nil => cases hr; rfl
      | cons arg args =>
        have hlv : ∀ {v}, arg.loadVec (c₁.withPerms noHeaderR W) slot = .ok v → OkRel Eq (arg.loadVec c₂ slot) v := by
          intro v hl
          unfold Arg.loadVec at hl ⊢
          cases arg with
          | xmm r => cases hl; simp [OkRel, Core.readXmm, Core.withPerms, hce.2.1]
          | reg r => cases hl; simp [OkRel, Core.readReg, Core.withPerms, hce.1]
          | imm x => cases hl; rfl
          | mem ad =>
            dsimp only at hl ⊢
            rw [show ad.eval c₂ = ad.eval (c₁.withPerms noHeaderR W) from (eval_eq ad hce.1).symm]
            cases hb : slot.vec <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢
            · obtain ⟨w, hw, hl⟩ := ByteAgree.bind_ok hl; cases hl
              exact okRel_bind (read_eq hce.2.2 hw) fun w' hw' => by subst hw'; rfl
            · obtain ⟨w, hw, hl⟩ := ByteAgree.bind_ok hl; cases hl
              exact okRel_bind (read128_eq hce.2.2 hw) fun w' hw' => by subst hw'; rfl
        unfold readVecSlots at hr ⊢
        cases hrole : slot.role <;> simp only [hrole] at hr ⊢
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          exact okRel_bind (hlv hv) fun v' hv' =>
            okRel_bind (ih args hce hvs) fun vs'' hvs'' => by subst hv' hvs''; rfl
        · exact ih args hce hr
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          exact okRel_bind (hlv hv) fun v' hv' =>
            okRel_bind (ih args hce hvs) fun vs'' hvs'' => by subst hv' hvs''; rfl
        · obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          have haddr : arg.address c₂ = arg.address (c₁.withPerms noHeaderR W) := by
            cases arg <;> simp [Arg.address, Core.readReg, Core.withPerms, MemAddr.eval, hce.1]
          exact okRel_bind (ih args hce hvs) fun vs'' hvs'' => by subst hvs''; rw [haddr]; rfl
  have writeVecSlots_eq : ∀ (slots : List Slot) {b₁ b₂ : Core} (c₁ c₂ : Core) (args : List Arg)
      (res : List RegVal) {c₁' : Core},
      b₁.registers = b₂.registers → CoreEquiv c₁ c₂ →
      writeVecSlots (b₁.withPerms noHeaderR W) (c₁.withPerms noHeaderR W) slots args res = .ok c₁' →
      OkRel (CoreStepRel W c₂) (writeVecSlots b₂ c₂ slots args res) c₁' := by
    intro slots
    induction slots with
    | nil => intro b₁ b₂ c₁ c₂ args res c₁' _ hce hw; cases hw; exact ⟨hce, fun _ _ => rfl⟩
    | cons slot slots ih =>
      intro b₁ b₂ c₁ c₂ args res c₁' hbr hce hw
      cases args with
      | nil => cases hw; exact ⟨hce, fun _ _ => rfl⟩
      | cons arg args =>
        have hsv : ∀ {v c₁''}, arg.storeVec (b₁.withPerms noHeaderR W) slot v (c₁.withPerms noHeaderR W) = .ok c₁'' →
            OkRel (CoreStepRel W c₂) (arg.storeVec b₂ slot v c₂) c₁'' := by
          intro v c₁'' hs
          unfold Arg.storeVec at hs ⊢
          cases arg with
          | xmm r =>
            cases hs
            exact ⟨⟨hce.1, by simp [Core.setXmm, Core.withPerms, hce.2.1], hce.2.2⟩, fun _ _ => rfl⟩
          | reg r =>
            cases hs
            refine ⟨⟨?_, ?_, fun a ha => by
              rw [ByteAgree.writeReg_memory, ByteAgree.writeReg_memory]; exact hce.2.2 a ha⟩,
              fun a _ => by rw [ByteAgree.writeReg_memory]⟩
            · cases slot.width <;> simp [Core.writeReg, Core.setReg, Core.readReg, Core.withPerms, hce.1]
            · cases slot.width <;> simp [Core.writeReg, Core.setReg, Core.withPerms, hce.2.1]
          | imm x => cases hs; exact ⟨hce, fun _ _ => rfl⟩
          | mem ad =>
            dsimp only at hs ⊢
            rw [show ad.eval b₂ = ad.eval (b₁.withPerms noHeaderR W) from (eval_eq ad hbr).symm]
            cases hb : slot.vec <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            · obtain ⟨m₁', hm, hc⟩ := ByteAgree.bind_ok hs; cases hc
              exact okRel_bind (write_eq hce.2.2 hm) (fun m₂' hm₂' => ⟨⟨hce.1, hce.2.1, hm₂'.1⟩, hm₂'.2⟩)
            · obtain ⟨m₁', hm, hc⟩ := ByteAgree.bind_ok hs; cases hc
              exact okRel_bind (write128_eq hce.2.2 hm) (fun m₂' hm₂' => ⟨⟨hce.1, hce.2.1, hm₂'.1⟩, hm₂'.2⟩)
        unfold writeVecSlots at hw ⊢
        cases hrole : slot.role <;> simp only [hrole] at hw ⊢
        · exact ih c₁ c₂ args res hbr hce hw
        · obtain ⟨mid, h₁, hw⟩ := ByteAgree.bind_ok hw
          have hmidEq : mid = mid.withPerms noHeaderR W := by
            have hfr := ByteAgree.storeVec_frame h₁
            cases mid with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = noHeaderR := hfr.readable; have hw' : w = W := hfr.writable
                subst hr'; subst hw'; rfl
          exact okRel_bind (hsv h₁) fun mid₂ hmid₂ =>
            have hrest := ih mid mid₂ args res.tail hbr hmid₂.1 (by rw [← hmidEq]; exact hw)
            by cases hw2 : writeVecSlots b₂ mid₂ slots args res.tail with | error _ => trivial | ok fin₂ => rw [hw2] at hrest; exact coreStepRel_trans hmid₂ hrest
        · obtain ⟨mid, h₁, hw⟩ := ByteAgree.bind_ok hw
          have hmidEq : mid = mid.withPerms noHeaderR W := by
            have hfr := ByteAgree.storeVec_frame h₁
            cases mid with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = noHeaderR := hfr.readable; have hw' : w = W := hfr.writable
                subst hr'; subst hw'; rfl
          exact okRel_bind (hsv h₁) fun mid₂ hmid₂ =>
            have hrest := ih mid mid₂ args res.tail hbr hmid₂.1 (by rw [← hmidEq]; exact hw)
            by cases hw2 : writeVecSlots b₂ mid₂ slots args res.tail with | error _ => trivial | ok fin₂ => rw [hw2] at hrest; exact coreStepRel_trans hmid₂ hrest
        · exact ih c₁ c₂ args res hbr hce hw
  have readSlots_eq : ∀ (slots : List Slot) {c₁ c₂ : Core} (args : List Arg) {vs : List Word},
      CoreEquiv c₁ c₂ → readSlots (c₁.withPerms noHeaderR W) slots args = .ok vs →
      OkRel Eq (readSlots c₂ slots args) vs := by
    intro slots
    induction slots with
    | nil => intro c₁ c₂ args vs _ hr; cases args <;> (cases hr; rfl)
    | cons slot slots ih =>
      intro c₁ c₂ args vs hce hr
      cases args with
      | nil => cases hr; rfl
      | cons arg args =>
        unfold readSlots at hr ⊢
        cases hrole : slot.role <;> simp only [hrole] at hr ⊢
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          exact okRel_bind (load_eq hce hv) fun v' hv' =>
            okRel_bind (ih args hce hvs) fun vs'' hvs'' => by subst hv' hvs''; rfl
        · exact ih args hce hr
        · obtain ⟨v, hv, hr⟩ := ByteAgree.bind_ok hr
          obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          exact okRel_bind (load_eq hce hv) fun v' hv' =>
            okRel_bind (ih args hce hvs) fun vs'' hvs'' => by subst hv' hvs''; rfl
        · obtain ⟨vs', hvs, hr⟩ := ByteAgree.bind_ok hr
          cases hr
          have haddr : arg.address c₂ = arg.address (c₁.withPerms noHeaderR W) := by
            cases arg <;> simp [Arg.address, Core.readReg, Core.withPerms, MemAddr.eval, hce.1]
          exact okRel_bind (ih args hce hvs) fun vs'' hvs'' => by subst hvs''; rw [haddr]; rfl
  have writeSlots_eq : ∀ (slots : List Slot) {b₁ b₂ : Core} (c₁ c₂ : Core) (args : List Arg)
      (res : List Word) {c₁' : Core},
      b₁.registers = b₂.registers → CoreEquiv c₁ c₂ →
      writeSlots (b₁.withPerms noHeaderR W) (c₁.withPerms noHeaderR W) slots args res = .ok c₁' →
      OkRel (CoreStepRel W c₂) (writeSlots b₂ c₂ slots args res) c₁' := by
    intro slots
    induction slots with
    | nil => intro b₁ b₂ c₁ c₂ args res c₁' _ hce hw; cases hw; exact ⟨hce, fun _ _ => rfl⟩
    | cons slot slots ih =>
      intro b₁ b₂ c₁ c₂ args res c₁' hbr hce hw
      cases args with
      | nil => cases hw; exact ⟨hce, fun _ _ => rfl⟩
      | cons arg args =>
        unfold writeSlots at hw ⊢
        cases hrole : slot.role <;> simp only [hrole] at hw ⊢
        · exact ih c₁ c₂ args res hbr hce hw
        · obtain ⟨mid, h₁, hw⟩ := ByteAgree.bind_ok hw
          have hmidEq : mid = mid.withPerms noHeaderR W := by
            have hfr := ByteAgree.store_frame h₁
            cases mid with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = noHeaderR := hfr.readable
                have hw' : w = W := hfr.writable
                subst hr'; subst hw'; rfl
          exact okRel_bind (store_eq hbr hce h₁) fun mid₂ hmid₂ =>
            have hrest := ih mid mid₂ args res.tail hbr hmid₂.1 (by rw [← hmidEq]; exact hw)
            by
              cases hw2 : writeSlots b₂ mid₂ slots args res.tail with
              | error _ => trivial
              | ok fin₂ =>
                rw [hw2] at hrest
                exact coreStepRel_trans hmid₂ hrest
        · obtain ⟨mid, h₁, hw⟩ := ByteAgree.bind_ok hw
          have hmidEq : mid = mid.withPerms noHeaderR W := by
            have hfr := ByteAgree.store_frame h₁
            cases mid with | mk regs mem xmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = noHeaderR := hfr.readable
                have hw' : w = W := hfr.writable
                subst hr'; subst hw'; rfl
          exact okRel_bind (store_eq hbr hce h₁) fun mid₂ hmid₂ =>
            have hrest := ih mid mid₂ args res.tail hbr hmid₂.1 (by rw [← hmidEq]; exact hw)
            by
              cases hw2 : writeSlots b₂ mid₂ slots args res.tail with
              | error _ => trivial
              | ok fin₂ =>
                rw [hw2] at hrest
                exact coreStepRel_trans hmid₂ hrest
        · exact ih c₁ c₂ args res hbr hce hw
  have writeImp_eq : ∀ (is : List Implicit) (c₁ c₂ : Core) (rs : List Word),
      CoreEquiv c₁ c₂ → CoreEquiv (writeImplicits c₁ is rs) (writeImplicits c₂ is rs) := by
    intro is
    induction is with
    | nil => intro c₁ c₂ rs hce; simpa [writeImplicits_nil] using hce
    | cons i is ih =>
      intro c₁ c₂ rs hce
      unfold writeImplicits
      split
      · apply ih
        refine ⟨?_, ?_, fun a ha => by rw [ByteAgree.writeReg_memory, ByteAgree.writeReg_memory]; exact hce.2.2 a ha⟩
        · cases i.width <;> simp [Core.writeReg, Core.setReg, Core.readReg, hce.1]
        · cases i.width <;> simp [Core.writeReg, Core.setReg, hce.2.1]
      · exact ih c₁ c₂ rs hce
  have hce0 : CoreEquiv s₁.core s₂.core := ⟨hEq.regs, hEq.xmms, hEq.bytes⟩
  obtain ⟨⟨o, args⟩, len⟩ := d
  revert hOk
  unfold ByteEval.execute
  dsimp only [ByteEval.State.withPerms, Core.withPerms]
  split
  · intro hOk
    obtain ⟨m₁', hm, hOk⟩ := ByteAgree.bind_ok hOk
    cases hOk
    have hsp : s₂.core.readReg .rsp - 8 = s₁.core.readReg .rsp - 8 := by
      simp [Core.readReg, hEq.regs]
    have hrip : s₂.rip + UInt64.ofNat len = s₁.rip + UInt64.ofNat len := by rw [hEq.rip]
    have hm0 : (s₁.core.memory.withPerms noHeaderR W).write? .w64 (s₁.core.readReg .rsp - 8)
        (s₁.rip + UInt64.ofNat len) = .ok m₁' := ByteAgree.mapError_ok hm
    have hm_ok := okRel_mapErrorF (write_eq hEq.bytes hm0)
    unfold Memory.write64?
    rw [hsp, hrip]
    exact okRelF_bind hm_ok fun m₂' hm₂' => by
      refine ⟨⟨by rw [hEq.rip], hEq.flags, by simp [Core.setReg, Core.readReg, hEq.regs], hEq.xmms, hm₂'.1⟩, hm₂'.2⟩
  · intro hOk
    cases hOk
    exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, hEq.xmms, hEq.bytes⟩, fun _ _ => rfl⟩
  · intro hOk
    obtain ⟨out, ho, hOk⟩ := ByteAgree.bind_ok hOk
    cases hOk
    rw [← hEq.flags, except_bind_eq ho]
    exact ⟨⟨by rw [hEq.rip], rfl, hEq.regs, hEq.xmms, hEq.bytes⟩, fun _ _ => rfl⟩
  · intro hOk
    obtain ⟨t, ht, hOk⟩ := ByteAgree.bind_ok hOk
    cases hOk
    have hsp : s₂.core.readReg .rsp = s₁.core.readReg .rsp := by
      simp [Core.readReg, hEq.regs]
    have ht0 : (s₁.core.memory.withPerms noHeaderR W).read? .w64 (s₁.core.readReg .rsp) = .ok t :=
      ByteAgree.mapError_ok ht
    have ht_ok := okRel_mapErrorF (read_eq hEq.bytes ht0)
    unfold Memory.read64?
    rw [hsp]
    exact okRelF_bind ht_ok fun t' ht' => by
      subst ht'
      exact ⟨⟨rfl, hEq.flags, by simp [Core.setReg, Core.readReg, hEq.regs], hEq.xmms, hEq.bytes⟩, fun _ _ => rfl⟩
  · rename_i args _ _ _ _ _ _
    intro hOk
    obtain ⟨⟨c₁', f₁'⟩, he, hOk⟩ := ByteAgree.bind_ok hOk
    cases hOk
    have he0 := ByteAgree.mapError_ok he
    unfold Op.exec at he0
    obtain ⟨⟨fin₁, out⟩, hrun, hex⟩ := ByteAgree.bind_ok he0
    cases hex
    unfold Op.run at hrun
    cases hvec : (desc o).vecSem with
    | some f =>
      simp only [hvec] at hrun
      obtain ⟨ins, hi, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨fin₁', hf, hrun⟩ := ByteAgree.bind_ok hrun
      cases hrun
      have hi_ok := readVecSlots_eq _ args hce0 (ByteAgree.mapError_ok hi)
      have hrun_ok : OkRelE (fun p₂ p₁ => CoreStepRel W s₂.core p₂.1 p₁.1 ∧ p₂.2 = p₁.2)
          (o.run args s₂.core (s₂.flags.restrict (desc o).flagsIn)) (c₁', { results := [] }) := by
        unfold Op.run; simp only [hvec]
        refine okRelE_bind (okRel_mapError hi_ok) fun ins₂ hins₂ => ?_
        subst hins₂
        have hws := writeVecSlots_eq _ s₁.core s₂.core args (f ins₂) hEq.regs hce0 (ByteAgree.mapError_ok hf)
        refine okRelE_bind (okRel_mapError hws) fun fin₂' hfin₂' => ⟨hfin₂', rfl⟩
      have hexec_ok : OkRelE (fun p₂ p₁ => CoreStepRel W s₂.core p₂.1 p₁.1 ∧ p₂.2 = p₁.2)
          (o.exec args s₂.core s₂.flags) (c₁', s₁.flags.merge (desc o).flagsOut ({ results := [] } : SemOut).flags) := by
        unfold Op.exec
        exact okRelE_bind hrun_ok fun p hp => by
          rcases p with ⟨c₂, out₂⟩; rcases hp with ⟨hc₂, hout₂⟩; subst hout₂; exact ⟨hc₂, by rw [hEq.flags]⟩
      exact okRelF_bind (okRelE_mapErrorF hexec_ok) fun p hp => by
        rcases p with ⟨c₂, f₂⟩; rcases hp with ⟨hc₂, hf₂⟩; subst hf₂
        exact ⟨⟨by rw [hEq.rip], rfl, hc₂.1.1, hc₂.1.2.1, hc₂.1.2.2⟩, hc₂.2⟩
    | none =>
      simp only [hvec] at hrun
      obtain ⟨ins, hi, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨out', ho, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨st₁, hs, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨fin₁', hf, hrun⟩ := ByteAgree.bind_ok hrun
      cases hrun
      have hi_ok : OkRel Eq (o.inputs args s₂.core) ins := by
        have hi0 := ByteAgree.mapError_ok hi
        unfold Op.inputs at hi0 ⊢
        obtain ⟨v₁, hv₁, hi0⟩ := ByteAgree.bind_ok hi0
        refine okRel_bind (readSlots_eq _ _ hce0 hv₁) fun v₂ hv₂ => ?_
        subst hv₂
        have himp : readImplicits s₂.core (desc o).implicit = readImplicits (s₁.core.withPerms noHeaderR W) (desc o).implicit := by
          simp [readImplicits, Core.readReg, Core.withPerms, hEq.regs]
        rw [himp]
        cases hsk : (desc o).stack <;> simp only [hsk] at hi0 ⊢
        · cases hi0; rfl
        · cases hi0; rfl
        · obtain ⟨v, hv, hi0⟩ := ByteAgree.bind_ok hi0
          cases hi0
          have hsp : s₂.core.readReg .rsp = s₁.core.readReg .rsp := by
            simp [Core.readReg, hEq.regs]
          have hv0 : (s₁.core.memory.withPerms noHeaderR W).read? .w64 (s₁.core.readReg .rsp) = .ok v := hv
          unfold Memory.read64?
          rw [hsp]
          exact okRel_bind (read_eq hEq.bytes hv0) fun v' hv' => by subst hv'; rfl
      have hs_ok : OkRel (CoreStepRel W s₂.core) (o.stage s₂.core out) st₁ := by
        have hs0 := ByteAgree.mapError_ok hs
        unfold Op.stage at hs0 ⊢
        cases hsk : (desc o).stack <;> simp only [hsk] at hs0 ⊢
        · cases hs0; exact ⟨hce0, fun _ _ => rfl⟩
        · obtain ⟨m₁', hm, hs0⟩ := ByteAgree.bind_ok hs0
          cases hs0
          have hsp : s₂.core.readReg .rsp - 8 = s₁.core.readReg .rsp - 8 := by
            simp [Core.readReg, hEq.regs]
          have hm0 : (s₁.core.memory.withPerms noHeaderR W).write? .w64 (s₁.core.readReg .rsp - 8)
              (out.results.headD 0) = .ok m₁' := hm
          unfold Memory.write64?
          rw [hsp]
          exact okRel_bind (write_eq hEq.bytes hm0) fun m₂' hm₂' =>
            ⟨⟨by simp [Core.setReg, Core.readReg, hEq.regs], hEq.xmms, hm₂'.1⟩, hm₂'.2⟩
        · cases hs0
          exact ⟨⟨by simp [Core.setReg, Core.readReg, hEq.regs], hEq.xmms, hEq.bytes⟩, fun _ _ => rfl⟩
      have hstEq : st₁ = st₁.withPerms noHeaderR W := by
        have hfr := ByteAgree.stage_frame (ByteAgree.mapError_ok hs)
        cases st₁ with | mk regs mem xmms =>
          cases mem with | mk b r w =>
            simp only [Core.withPerms, Memory.withPerms]
            have hr' : r = noHeaderR := hfr.readable
            have hw' : w = W := hfr.writable
            subst hr'; subst hw'; rfl
      have hrun_ok : OkRelE (fun p₂ p₁ => CoreStepRel W s₂.core p₂.1 p₁.1 ∧ p₂.2 = p₁.2)
          (o.run args s₂.core (s₂.flags.restrict (desc o).flagsIn))
          (writeImplicits fin₁' (desc o).implicit out.implicit, out) := by
        unfold Op.run; rw [hvec]
        refine okRelE_bind (okRel_mapError hi_ok) fun ins₂ hins₂ => ?_
        subst hins₂
        rw [← hEq.flags, except_bind_eq ho]
        refine okRelE_bind (okRel_mapError hs_ok) fun st₂ hst₂ => ?_
        have hws := writeSlots_eq _ st₁ st₂ args out.results hEq.regs hst₂.1 (by rw [← hstEq]; exact ByteAgree.mapError_ok hf)
        refine okRelE_bind (okRel_mapError hws) fun fin₂' hfin₂' => ?_
        have hcomb := coreStepRel_trans hst₂ hfin₂'
        exact ⟨⟨writeImp_eq _ _ _ _ hcomb.1,
          fun a ha => by rw [ByteAgree.writeImplicits_memory]; exact hcomb.2 a ha⟩, rfl⟩
      have hexec_ok : OkRelE (fun p₂ p₁ => CoreStepRel W s₂.core p₂.1 p₁.1 ∧ p₂.2 = p₁.2)
          (o.exec args s₂.core s₂.flags)
          (writeImplicits fin₁' (desc o).implicit out.implicit, s₁.flags.merge (desc o).flagsOut out.flags) := by
        unfold Op.exec
        exact okRelE_bind hrun_ok fun p hp => by
          rcases p with ⟨c₂, out₂⟩
          rcases hp with ⟨hc₂, hout₂⟩
          subst hout₂; exact ⟨hc₂, by rw [hEq.flags]⟩
      exact okRelF_bind (okRelE_mapErrorF hexec_ok) fun p hp => by
        rcases p with ⟨c₂, f₂⟩
        rcases hp with ⟨hc₂, hf₂⟩
        subst hf₂
        exact ⟨⟨by rw [hEq.rip], rfl, hc₂.1.1, hc₂.1.2.1, hc₂.1.2.2⟩, hc₂.2⟩

/-! ### All-Permissions States Never Memory-Fault -/

private theorem rangeAllowed_true (a : Word) : ∀ n, Memory.rangeAllowed (fun _ => true) a n = true
  | 0 => rfl
  | n + 1 => by simp [Memory.rangeAllowed, rangeAllowed_true a n]

theorem execute_ne_memory_of_allPerms {d : Decode.Decoded} {s : ByteEval.State}
    (hR : s.core.memory.readable = fun _ => true) (hW : s.core.memory.writable = fun _ => true)
    (f : MemoryFault) : ByteEval.execute d s ≠ .error (.memory f) := by
  have hread : ∀ w a, ∃ v, s.core.memory.read? w a = .ok v := fun w a => by
    unfold Memory.read?; rw [hR, rangeAllowed_true]; exact ⟨_, rfl⟩
  have hwrite : ∀ w a v, ∃ m', s.core.memory.write? w a v = .ok m' ∧
      m'.readable = (fun _ => true) ∧ m'.writable = (fun _ => true) := fun w a v => by
    unfold Memory.write?; rw [hW, rangeAllowed_true]
    exact ⟨_, rfl, (ByteAgree.writeLittle_perms _ _ _ _).1.trans hR, (ByteAgree.writeLittle_perms _ _ _ _).2.trans hW⟩
  have hload : ∀ w (arg : Arg), ∃ v, arg.load s.core w = .ok v := fun w arg => by
    cases arg with
    | reg r => exact ⟨_, rfl⟩
    | xmm r => exact ⟨_, rfl⟩
    | imm x => exact ⟨_, rfl⟩
    | mem ad => exact hread w _
  have hread128 : ∀ a, ∃ v, s.core.memory.read128? a = .ok v := fun a => by
    unfold Memory.read128?; rw [hR, rangeAllowed_true]; exact ⟨_, rfl⟩
  have hreadVecSlots : ∀ slots args, ∃ vs, readVecSlots s.core slots args = .ok vs := by
    intro slots
    induction slots with
    | nil => intro args; cases args <;> exact ⟨[], rfl⟩
    | cons sl sls ih =>
      intro args
      cases args with
      | nil => exact ⟨[], rfl⟩
      | cons arg args =>
        have hlv : ∃ v, arg.loadVec s.core sl = .ok v := by
          unfold Arg.loadVec
          cases arg with
          | xmm r => exact ⟨_, rfl⟩
          | reg r => exact ⟨_, rfl⟩
          | imm x => exact ⟨_, rfl⟩
          | mem ad =>
            dsimp only
            cases hb : sl.vec <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · obtain ⟨w, hw⟩ := hread sl.width (ad.eval s.core); rw [except_bind_eq hw]; exact ⟨_, rfl⟩
            · obtain ⟨w, hw⟩ := hread128 (ad.eval s.core); rw [except_bind_eq hw]; exact ⟨_, rfl⟩
        unfold readVecSlots
        cases sl.role
        · obtain ⟨v, hv⟩ := hlv; obtain ⟨vs, hvs⟩ := ih args
          exact ⟨v :: vs, by rw [except_bind_eq hv, except_bind_eq hvs]; rfl⟩
        · exact ih args
        · obtain ⟨v, hv⟩ := hlv; obtain ⟨vs, hvs⟩ := ih args
          exact ⟨v :: vs, by rw [except_bind_eq hv, except_bind_eq hvs]; rfl⟩
        · obtain ⟨vs, hvs⟩ := ih args
          exact ⟨.word (arg.address s.core) :: vs, by rw [except_bind_eq hvs]; rfl⟩
  have hwriteVecSlots : ∀ slots (c : Core) args res,
      c.memory.readable = (fun _ => true) → c.memory.writable = (fun _ => true) →
      ∃ c', writeVecSlots s.core c slots args res = .ok c' := by
    intro slots
    induction slots with
    | nil => intro c args res _ _; exact ⟨c, rfl⟩
    | cons sl sls ih =>
      intro c args res hRc hWc
      cases args with
      | nil => exact ⟨c, rfl⟩
      | cons arg args =>
        have hst : ∀ v, ∃ c₁, arg.storeVec s.core sl v c = .ok c₁ ∧
            c₁.memory.readable = (fun _ => true) ∧ c₁.memory.writable = (fun _ => true) := fun v => by
          unfold Arg.storeVec
          cases arg with
          | xmm r => exact ⟨_, rfl, hRc, hWc⟩
          | reg r => exact ⟨_, rfl, by rw [ByteAgree.writeReg_memory]; exact hRc, by rw [ByteAgree.writeReg_memory]; exact hWc⟩
          | imm x => exact ⟨c, rfl, hRc, hWc⟩
          | mem ad =>
            dsimp only
            cases hb : sl.vec <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · have hm : c.memory.write? sl.width (ad.eval s.core) v.asWord =
                  .ok (c.memory.write sl.width (ad.eval s.core) v.asWord) := by
                unfold Memory.write?; rw [hWc, rangeAllowed_true]; rfl
              rw [except_bind_eq hm]
              exact ⟨_, rfl, (ByteAgree.writeLittle_perms _ _ _ _).1.trans hRc,
                (ByteAgree.writeLittle_perms _ _ _ _).2.trans hWc⟩
            · have hm : c.memory.write128? (ad.eval s.core) v.asVec =
                  .ok (c.memory.write128 (ad.eval s.core) v.asVec) := by
                unfold Memory.write128?; rw [hWc, rangeAllowed_true]; rfl
              rw [except_bind_eq hm]
              have hfr := ByteAgree.write128?_frame hm
              exact ⟨_, rfl, hfr.1.trans hRc, hfr.2.1.trans hWc⟩
        unfold writeVecSlots
        cases sl.role
        · exact ih c args res hRc hWc
        · obtain ⟨c₁, h₁, hr₁, hw₁⟩ := hst (res.headD (.vec 0))
          obtain ⟨c₂, h₂⟩ := ih c₁ args res.tail hr₁ hw₁
          exact ⟨c₂, by rw [except_bind_eq h₁, h₂]⟩
        · obtain ⟨c₁, h₁, hr₁, hw₁⟩ := hst (res.headD (.vec 0))
          obtain ⟨c₂, h₂⟩ := ih c₁ args res.tail hr₁ hw₁
          exact ⟨c₂, by rw [except_bind_eq h₁, h₂]⟩
        · exact ih c args res hRc hWc
  have hreadSlots : ∀ slots args, ∃ vs, readSlots s.core slots args = .ok vs := by
    intro slots
    induction slots with
    | nil => intro args; cases args <;> exact ⟨[], rfl⟩
    | cons sl sls ih =>
      intro args
      cases args with
      | nil => exact ⟨[], rfl⟩
      | cons arg args =>
        unfold readSlots
        cases sl.role
        · obtain ⟨v, hv⟩ := hload sl.width arg
          obtain ⟨vs, hvs⟩ := ih args
          exact ⟨v :: vs, by rw [except_bind_eq hv, except_bind_eq hvs]; rfl⟩
        · exact ih args
        · obtain ⟨v, hv⟩ := hload sl.width arg
          obtain ⟨vs, hvs⟩ := ih args
          exact ⟨v :: vs, by rw [except_bind_eq hv, except_bind_eq hvs]; rfl⟩
        · obtain ⟨vs, hvs⟩ := ih args
          exact ⟨arg.address s.core :: vs, by rw [except_bind_eq hvs]; rfl⟩
  have hwriteSlots : ∀ slots (c : Core) args res,
      c.memory.readable = (fun _ => true) → c.memory.writable = (fun _ => true) →
      ∃ c', writeSlots s.core c slots args res = .ok c' := by
    intro slots
    induction slots with
    | nil => intro c args res _ _; exact ⟨c, rfl⟩
    | cons sl sls ih =>
      intro c args res hRc hWc
      cases args with
      | nil => exact ⟨c, rfl⟩
      | cons arg args =>
        have hst : ∀ v, ∃ c₁, arg.store s.core sl.width v c = .ok c₁ ∧
            c₁.memory.readable = (fun _ => true) ∧ c₁.memory.writable = (fun _ => true) := fun v => by
          cases arg with
          | reg r => exact ⟨_, rfl, by rw [ByteAgree.writeReg_memory]; exact hRc, by rw [ByteAgree.writeReg_memory]; exact hWc⟩
          | xmm r => exact ⟨c, rfl, hRc, hWc⟩
          | imm x => exact ⟨c, rfl, hRc, hWc⟩
          | mem ad =>
            unfold Arg.store; dsimp only
            have hm : c.memory.write? sl.width (ad.eval s.core) v =
                .ok (c.memory.write sl.width (ad.eval s.core) v) := by
              unfold Memory.write?; rw [hWc, rangeAllowed_true]; rfl
            rw [except_bind_eq hm]
            exact ⟨_, rfl, (ByteAgree.writeLittle_perms _ _ _ _).1.trans hRc,
              (ByteAgree.writeLittle_perms _ _ _ _).2.trans hWc⟩
        unfold writeSlots
        cases sl.role
        · exact ih c args res hRc hWc
        · obtain ⟨c₁, h₁, hr₁, hw₁⟩ := hst (res.headD 0)
          obtain ⟨c₂, h₂⟩ := ih c₁ args res.tail hr₁ hw₁
          exact ⟨c₂, by rw [except_bind_eq h₁, h₂]⟩
        · obtain ⟨c₁, h₁, hr₁, hw₁⟩ := hst (res.headD 0)
          obtain ⟨c₂, h₂⟩ := ih c₁ args res.tail hr₁ hw₁
          exact ⟨c₂, by rw [except_bind_eq h₁, h₂]⟩
        · exact ih c args res hRc hWc
  obtain ⟨⟨o, args⟩, len⟩ := d
  unfold ByteEval.execute
  dsimp only
  split
  · obtain ⟨m', hm', -, -⟩ := hwrite .w64 (s.core.readReg .rsp - 8) (s.rip + UInt64.ofNat len)
    unfold Memory.write64?
    have hme : (s.core.memory.write? .w64 (s.core.readReg .rsp - 8) (s.rip + UInt64.ofNat len)).mapError
        ByteEval.Fault.memory = .ok m' := by rw [hm']; rfl
    rw [except_bind_eq hme]
    intro h; cases h
  · intro h; cases h
  · rename_i cond disp _
    cases hsem : (desc o).sem ⟨[disp], s.flags.restrict (desc o).flagsIn⟩ with
    | error sf =>
      cases sf <;> (intro h; cases h)
    | ok out =>
      intro h; cases h
  · obtain ⟨t, ht⟩ := hread .w64 (s.core.readReg .rsp)
    unfold Memory.read64?
    have hte : (s.core.memory.read? .w64 (s.core.readReg .rsp)).mapError ByteEval.Fault.memory = .ok t := by
      rw [ht]; rfl
    rw [except_bind_eq hte]
    intro h; cases h
  · rename_i args _ _ _ _ _ _
    unfold Op.exec Op.run
    cases hvec : (desc o).vecSem with
    | some fv =>
      dsimp only
      obtain ⟨vs, hvs⟩ := hreadVecSlots (desc o).slots args
      obtain ⟨fin, hfin⟩ := hwriteVecSlots (desc o).slots s.core args (fv vs) hR hW
      have h1 : (readVecSlots s.core (desc o).slots args).mapError ExecFault.memory = .ok vs := by rw [hvs]; rfl
      have h2 : (writeVecSlots s.core s.core (desc o).slots args (fv vs)).mapError ExecFault.memory = .ok fin := by rw [hfin]; rfl
      rw [except_bind_eq h1, except_bind_eq h2]
      intro h; cases h
    | none =>
      dsimp only
      have hins : ∃ vs, o.inputs args s.core = .ok vs := by
        unfold Op.inputs
        obtain ⟨v₁, hv₁⟩ := hreadSlots (desc o).slots args
        rw [except_bind_eq hv₁]
        cases hsk : (desc o).stack <;> dsimp only
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · obtain ⟨v, hv⟩ := hread .w64 (s.core.readReg .rsp)
          unfold Memory.read64?
          rw [except_bind_eq hv]
          exact ⟨_, rfl⟩
      obtain ⟨vs, hvs⟩ := hins
      have h1 : (o.inputs args s.core).mapError ExecFault.memory = .ok vs := by rw [hvs]; rfl
      rw [except_bind_eq h1]
      cases hsem : (desc o).sem ⟨vs, s.flags.restrict (desc o).flagsIn⟩ with
      | error sf =>
        cases sf <;> (intro h; cases h)
      | ok out =>
        dsimp only [Except.mapError, bind, Except.bind]
        have hstg : ∃ st, o.stage s.core out = .ok st ∧
            st.memory.readable = (fun _ => true) ∧ st.memory.writable = (fun _ => true) := by
          unfold Op.stage
          cases hsk : (desc o).stack
          · exact ⟨s.core, rfl, hR, hW⟩
          · obtain ⟨m', hm', hr', hw'⟩ := hwrite .w64 (s.core.readReg .rsp - 8) (out.results.headD 0)
            unfold Memory.write64?
            rw [except_bind_eq hm']
            exact ⟨_, rfl, hr', hw'⟩
          · exact ⟨_, rfl, hR, hW⟩
        obtain ⟨st, hst, hrst, hwst⟩ := hstg
        obtain ⟨fin, hfin⟩ := hwriteSlots (desc o).slots st args out.results hrst hwst
        rw [hst]; dsimp only
        rw [hfin]; dsimp only
        intro h; cases h

theorem not_faultsWithin_allPerms {img : ByteArray} {s : ByteEval.State}
    (hR : s.core.memory.readable = fun _ => true) (hW : s.core.memory.writable = fun _ => true)
    (n : Nat) : ¬ FaultsWithin img s n := by
  rintro ⟨m, -, s', f, hrun, hstep⟩
  have hfr := ByteAgree.run_frame m hrun
  have hR' : s'.core.memory.readable = fun _ => true := hfr.readable.trans hR
  have hW' : s'.core.memory.writable = fun _ => true := hfr.writable.trans hW
  unfold ByteEval.step at hstep
  cases hd : Decode.decodeAt img (s'.rip - fetchBase).toNat with
  | none => rw [hd] at hstep; cases hstep
  | some d => rw [hd] at hstep; exact execute_ne_memory_of_allPerms hR' hW' f hstep

/-! ### `SafeByteStep`, `SafeByteRun`, `SafeSysStep`, and `Run`/`Trace` Transfer -/

/-- A single byte-machine step at `s` that fetches at offset `≥ 64`, never reads
the 64-byte ELF header (`noHeaderR`), and never writes outside `segs` (`inSegsW segs`). -/
def SafeByteStep (core : ByteArray) (segs : List (Nat × Nat)) (s u : ByteEval.State) : Prop :=
  64 ≤ (s.rip - fetchBase).toNat ∧
  ByteEval.step core fetchBase (s.withPerms noHeaderR (inSegsW segs)) = .ok u

/-- `n` consecutive `SafeByteStep`s starting from `s` and ending at `u` (which
carries permissions `(noHeaderR, inSegsW segs)`). -/
def SafeByteRun (core : ByteArray) (segs : List (Nat × Nat)) : Nat → ByteEval.State → ByteEval.State → Prop
  | 0, s, u => u = s.withPerms noHeaderR (inSegsW segs)
  | n + 1, s, u => ∃ s₁, SafeByteStep core segs s s₁ ∧ SafeByteRun core segs n s₁ u

theorem SafeByteRun.refl (core : ByteArray) (segs : List (Nat × Nat)) (s : ByteEval.State) :
    SafeByteRun core segs 0 s (s.withPerms noHeaderR (inSegsW segs)) := rfl

theorem SafeByteRun.one {core : ByteArray} {segs : List (Nat × Nat)} {s u : ByteEval.State}
    (h : SafeByteStep core segs s u) : SafeByteRun core segs 1 s u := by
  refine ⟨u, h, ?_⟩
  have hfr := ByteAgree.step_frame h.2
  cases u with | mk core' rip fl =>
    cases core' with | mk regs mem =>
      cases mem with | mk b r w =>
        have hr' : r = noHeaderR := hfr.readable
        have hw' : w = inSegsW segs := hfr.writable
        subst hr'; subst hw'; rfl

theorem SafeByteRun.comp {core : ByteArray} {segs : List (Nat × Nat)} {m n : Nat}
    {s s₁ s₂ : ByteEval.State}
    (h₁ : SafeByteRun core segs m s s₁) (h₂ : SafeByteRun core segs n s₁ s₂) :
    SafeByteRun core segs (m + n) s s₂ := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    have hs : s₁ = s.withPerms noHeaderR (inSegsW segs) := h₁
    subst hs
    cases n with
    | zero => exact h₂
    | succ n' =>
      obtain ⟨s', hs', hrest⟩ := h₂
      exact ⟨s', hs', hrest⟩
  | succ m ih =>
    rw [Nat.succ_add]
    obtain ⟨s', hs', hrest⟩ := h₁
    exact ⟨s', hs', ih hrest⟩

theorem SafeByteRun.toRun {core : ByteArray} {segs : List (Nat × Nat)} :
    ∀ {n : Nat} {s u : ByteEval.State}, SafeByteRun core segs n s u →
      ByteEval.run core fetchBase n (s.withPerms noHeaderR (inSegsW segs)) = .ok u
  | 0, _, _, h => by rw [h]; rfl
  | n + 1, s, u, ⟨s₁, hstep, hrest⟩ => by
    show (ByteEval.step core fetchBase (s.withPerms noHeaderR (inSegsW segs)) >>=
      ByteEval.run core fetchBase n) = .ok u
    rw [except_bind_eq hstep.2]
    have hfr := ByteAgree.step_frame hstep.2
    have hs₁ : s₁.withPerms noHeaderR (inSegsW segs) = s₁ := by
      cases s₁ with | mk core' rip fl =>
        cases core' with | mk regs mem =>
          cases mem with | mk b r w =>
            have hr' : r = noHeaderR := hfr.readable
            have hw' : w = inSegsW segs := hfr.writable
            subst hr'; subst hw'; rfl
    have h := SafeByteRun.toRun hrest
    rwa [hs₁] at h

theorem SafeByteStep.not_unspecified {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {s_core u_core s_img : ByteEval.State}
    (hsafe : SafeByteStep core segs s_core u_core) (heq : HeaderEquiv s_core s_img) :
    ¬ Unspecified img s_img := by
  obtain ⟨h64, hst⟩ := hsafe
  unfold ByteEval.step at hst
  have hripEq : (s_core.withPerms noHeaderR (inSegsW segs)).rip = s_core.rip := rfl
  rw [hripEq] at hst
  cases hd : Decode.decodeAt core (s_core.rip - fetchBase).toNat with
  | none => rw [hd] at hst; cases hst
  | some d =>
    rw [hd] at hst
    have hdImg : Decode.decodeAt img (s_img.rip - fetchBase).toNat = some d := by
      rw [← heq.rip]; exact decodeAt_transfer hag h64 hd
    rintro (⟨hnone, -⟩ | ⟨c, hundef⟩)
    · rw [hdImg] at hnone; cases hnone
    · unfold ByteEval.step at hundef
      rw [hdImg] at hundef; dsimp only at hundef
      have hrel := execute_equiv_of_strict heq hst
      rw [hundef] at hrel
      exact hrel

/-- Any `Process.Step img s_img e t` from a `HeaderEquiv` state at a `SafeByteStep`
must be a `.byte` step preserving `HeaderEquiv` and every byte outside `segs`. -/
theorem Step.of_safeByte {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {s_core u_core s_img : ByteEval.State}
    (hsafe : SafeByteStep core segs s_core u_core) (heq : HeaderEquiv s_core s_img)
    {e : Option Sys} {t : Option ByteEval.State} (hstep : Step img s_img e t) :
    e = none ∧ ∃ u_img, t = some u_img ∧ HeaderEquiv u_core u_img ∧
      (∀ a, OutsideSegments segs a → u_img.core.memory.bytes a = s_img.core.memory.bytes a) := by
  obtain ⟨h64, hst⟩ := hsafe
  unfold ByteEval.step at hst
  have hripEq : (s_core.withPerms noHeaderR (inSegsW segs)).rip = s_core.rip := rfl
  rw [hripEq] at hst
  cases hd : Decode.decodeAt core (s_core.rip - fetchBase).toNat with
  | none => rw [hd] at hst; cases hst
  | some d =>
    rw [hd] at hst
    have hdImg : Decode.decodeAt img (s_img.rip - fetchBase).toNat = some d := by
      rw [← heq.rip]; exact decodeAt_transfer hag h64 hd
    have hrel := execute_equiv_of_strict heq hst
    have hneUndef : ∀ c, ByteEval.step img fetchBase s_img ≠ .error (.undefinedCondition c) := by
      intro c hc
      unfold ByteEval.step at hc; rw [hdImg] at hc; dsimp only at hc; rw [hc] at hrel; exact hrel
    obtain ⟨rfl, u_img, hu_img, rfl⟩ := Step.of_decodes (by rw [hdImg]; simp) hneUndef hstep
    unfold ByteEval.step at hu_img; rw [hdImg] at hu_img; dsimp only at hu_img
    rw [hu_img] at hrel
    exact ⟨rfl, u_img, rfl, hrel.1, fun a ha => hrel.2 a (inSegsW_false_iff.mpr ha)⟩

/-- **Safe byte-run transfer for `Run`**:
a process `Run img s_img σ t` starting at a `SafeByteRun core segs n s_core u_core`
either stops cleanly inside the run (with `σ = []`, `¬ Unspecified img t`, and all
bytes outside `segs` untouched), or passes through the end in a `HeaderEquiv` state
with all bytes outside `segs` untouched. -/
theorem Run.through_safe {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) :
    ∀ {n : Nat} {s_core u_core s_img t : ByteEval.State} {σ : List Sys},
      SafeByteRun core segs n s_core u_core →
      HeaderEquiv s_core s_img →
      Run img s_img σ t →
      (σ = [] ∧ ¬ Unspecified img t ∧
        (∀ a, OutsideSegments segs a → t.core.memory.bytes a = s_img.core.memory.bytes a)) ∨
      ∃ s_img', HeaderEquiv u_core s_img' ∧
        (∀ a, OutsideSegments segs a → s_img'.core.memory.bytes a = s_img.core.memory.bytes a) ∧
        Run img s_img' σ t
  | 0, s_core, u_core, s_img, t, σ, hrun, heq, hr => by
    have hu : u_core = s_core.withPerms noHeaderR (inSegsW segs) := hrun
    subst hu
    exact .inr ⟨s_img, heq.withPerms_left _ _, fun _ _ => rfl, hr⟩
  | n + 1, s_core, u_core, s_img, t, σ, ⟨s₁, hstep, hrest⟩, heq, hr => by
    cases hr with
    | refl =>
      exact .inl ⟨rfl, hstep.not_unspecified hag heq, fun _ _ => rfl⟩
    | step hs r =>
      obtain ⟨rfl, u_img, hsu, heq', hkept⟩ := Step.of_safeByte hag hstep heq hs
      cases hsu
      rcases Run.through_safe hag hrest heq' r with ⟨rfl, hnu, hk2⟩ | ⟨s_img', heq'', hk2, hr'⟩
      · exact .inl ⟨rfl, hnu, fun a ha => (hk2 a ha).trans (hkept a ha)⟩
      · exact .inr ⟨s_img', heq'', fun a ha => (hk2 a ha).trans (hkept a ha), hr'⟩

/-- **Safe byte-run transfer for `Trace`**. -/
theorem Trace.through_safe {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {n : Nat} {s_core u_core s_img : ByteEval.State} {σ : List Sys}
    (hrun : SafeByteRun core segs n s_core u_core)
    (heq : HeaderEquiv s_core s_img)
    (ht : Trace img s_img σ) :
    σ = [] ∨ ∃ s_img', HeaderEquiv u_core s_img' ∧
      (∀ a, OutsideSegments segs a → s_img'.core.memory.bytes a = s_img.core.memory.bytes a) ∧
      Trace img s_img' σ := by
  rcases ht with ⟨t, hr⟩ | ⟨σ₀, t, ev, rfl, hr, hs⟩
  · rcases Run.through_safe hag hrun heq hr with ⟨rfl, -, -⟩ | ⟨s_img', heq', hk', hr'⟩
    · exact .inl rfl
    · exact .inr ⟨s_img', heq', hk', .inl ⟨t, hr'⟩⟩
  · -- If hr stops inside hrun, the last state `t` is at a SafeByteStep, contradicting `hs` having `some ev`!
    have hstep_end : ∀ {n : Nat} {sc uc si t : ByteEval.State} {σ₀ : List Sys} {ev : Sys},
        SafeByteRun core segs n sc uc → HeaderEquiv sc si → Run img si σ₀ t →
        Step img t (some ev) none →
        ∃ si', HeaderEquiv uc si' ∧
          (∀ a, OutsideSegments segs a → si'.core.memory.bytes a = si.core.memory.bytes a) ∧
          Run img si' σ₀ t := by
      intro m
      induction m with
      | zero =>
        intro sc uc si t σ₀ ev hrun' heq' hr' _
        have hu : uc = sc.withPerms noHeaderR (inSegsW segs) := hrun'
        subst hu
        exact ⟨si, heq'.withPerms_left _ _, fun _ _ => rfl, hr'⟩
      | succ m ih =>
        intro sc uc si t σ₀ ev ⟨s₁, hst, hrest'⟩ heq' hr' hlast
        cases hr' with
        | refl =>
          exact absurd (Step.of_safeByte hag hst heq' hlast).1 (by simp)
        | step hs' r' =>
          obtain ⟨rfl, u_img, hsu, heq'', hkept⟩ := Step.of_safeByte hag hst heq' hs'
          cases hsu
          obtain ⟨si', heq''', hk''', hr''⟩ := ih hrest' heq'' r' hlast
          exact ⟨si', heq''', fun a ha => (hk''' a ha).trans (hkept a ha), hr''⟩
    obtain ⟨s_img', heq', hk', hr'⟩ := hstep_end hrun heq hr hs
    exact .inr ⟨s_img', heq', hk', .inr ⟨σ₀, t, ev, rfl, hr', hs⟩⟩

/-- Safe `syscall` step at `s_core`: fetches `0F 05` inside `[64 .. core.size - 1)`,
is one of the documented shell syscalls (`prctl`, `seccomp`, `write`, `exit`),
and if `rax = 1` (`write`), the written buffer avoids `HeaderAddr`. -/
def SafeSysStep (core : ByteArray) (s_core : ByteEval.State) : Prop :=
  64 ≤ (s_core.rip - fetchBase).toNat ∧
  (s_core.rip - fetchBase).toNat + 1 < core.size ∧
  syscallAt core s_core.rip ∧
  Documented s_core ∧
  (s_core.core.readReg .rax = 1 →
    ∀ i < (s_core.core.readReg .rdx).toNat, ¬ HeaderAddr (s_core.core.readReg .rsi + UInt64.ofNat i))

theorem SafeSysStep.not_unspecified {core img : ByteArray} (hag : ExecAgree core img)
    {s_core s_img : ByteEval.State} (hsys : SafeSysStep core s_core) (heq : HeaderEquiv s_core s_img) :
    ¬ Unspecified img s_img := by
  have hsysImg : syscallAt img s_img.rip := by
    rw [← heq.rip]; exact syscallAt_transfer hag hsys.1 hsys.2.1 hsys.2.2.1
  have hnone : Decode.decodeAt img (s_img.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hsysImg
  rintro (⟨-, hns⟩ | ⟨c, hundef⟩)
  · exact hns hsysImg
  · unfold ByteEval.step at hundef; rw [hnone] at hundef; cases hundef

theorem syscall_headerEquiv_transfer {core img : ByteArray} (hag : ExecAgree core img)
    {s_core s_img : ByteEval.State} (hsys : SafeSysStep core s_core) (heq : HeaderEquiv s_core s_img)
    {e : Option Sys} {after : Option ByteEval.State} (hstep : Step img s_img e after) :
    ∃ ev, e = some ev ∧
      match after with
      | none => Step core s_core (some ev) none
      | some u_img =>
        ∃ u_core, Step core s_core (some ev) (some u_core) ∧
          HeaderEquiv u_core u_img ∧
          u_img.core.memory.bytes = s_img.core.memory.bytes := by
  have hsysImg : syscallAt img s_img.rip := by
    rw [← heq.rip]; exact syscallAt_transfer hag hsys.1 hsys.2.1 hsys.2.2.1
  have hnoneImg : Decode.decodeAt img (s_img.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hsysImg
  have hnoneCore : Decode.decodeAt core (s_core.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hsys.2.2.1
  cases hstep with
  | byte hb =>
    unfold ByteEval.step at hb; rw [hnoneImg] at hb; cases hb
  | unknown hu =>
    exact absurd hu (hsys.not_unspecified hag heq)
  | sys _ _ hsc =>
    have hreg : ∀ r, s_core.core.readReg r = s_img.core.readReg r := fun r => by
      simp [Core.readReg, heq.regs]
    have hretEq : ∀ r rcx r11 fl,
        HeaderEquiv (returned s_core r rcx r11 fl) (returned s_img r rcx r11 fl) := fun r rcx r11 fl =>
      ⟨by simp [returned, heq.rip], rfl,
       by simp [returned, Core.setReg, heq.regs],
       by simp [returned, Core.setReg, heq.xmms],
       fun a ha => by simpa [returned, Core.setReg] using heq.bytes a ha⟩
    cases hsc with
    | write hax hcount =>
      have haxC : s_core.core.readReg .rax = 1 := (hreg .rax).trans hax
      have hslice : slice s_core.core.memory (s_core.core.readReg .rsi) (s_core.core.readReg .rdx).toNat =
          slice s_img.core.memory (s_img.core.readReg .rsi) (s_img.core.readReg .rdx).toNat := by
        rw [hreg .rsi, hreg .rdx]
        apply List.ext_getElem
        · simp [slice]
        · intro i h1 h2
          simp only [slice, List.getElem_map, List.getElem_range]
          have hi : i < (s_core.core.readReg .rdx).toNat := by
            rw [hreg .rdx]; simpa [slice] using h1
          exact heq.bytes _ (by rw [← hreg .rsi]; exact hsys.2.2.2.2 haxC i hi)
      refine ⟨_, rfl, returned s_core _ _ _ _, .sys hnoneCore hsys.2.2.1 ?_, hretEq _ _ _ _, rfl⟩
      rw [← hreg .rdi, ← hslice]
      exact .write haxC (by rw [hreg .rdx]; exact hcount)
    | exit hax =>
      refine ⟨_, rfl, .sys hnoneCore hsys.2.2.1 ?_⟩
      rw [← hreg .rdi]
      exact .exit ((hreg .rax).trans hax)
    | prctl hax hopt =>
      refine ⟨_, rfl, returned s_core _ _ _ _, .sys hnoneCore hsys.2.2.1 ?_, hretEq _ _ _ _, rfl⟩
      rw [← hreg .rdi, ← hreg .rsi]
      exact .prctl ((hreg .rax).trans hax) ((hreg .rdi).trans hopt)
    | seccomp hax hop hflags =>
      refine ⟨_, rfl, returned s_core _ _ _ _, .sys hnoneCore hsys.2.2.1 ?_, hretEq _ _ _ _, rfl⟩
      rw [← hreg .rdi, ← hreg .rsi, ← hreg .rdx]
      exact .seccomp ((hreg .rax).trans hax) ((hreg .rdi).trans hop) ((hreg .rsi).trans hflags)
    | read hax _ _ =>
      exact absurd ((hreg .rax).trans hax) hsys.2.2.2.1.rax_ne_zero
    | other hnd =>
      exfalso
      apply hnd
      rcases hsys.2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1 | h1
      · exact .inl ⟨(hreg .rax).symm.trans h1, (hreg .rdi).symm.trans h2⟩
      · exact .inr (.inl ⟨(hreg .rax).symm.trans h1, (hreg .rdi).symm.trans h2, (hreg .rsi).symm.trans h3⟩)
      · exact .inr (.inr (.inl ((hreg .rax).symm.trans h1)))
      · exact .inr (.inr (.inr ((hreg .rax).symm.trans h1)))

/-! ### Lifting `ObjectEval.call` and `two_calls` into `SafeByteRun` -/

/-- Outcome of one `ObjectEval.call` lifted directly into `SafeByteRun` (no
`FaultsWithin` disjunct because `s.withPerms noHeaderR (inSegsW segs)` covers
every byte in `D.mapped`). -/
def SafeLifts (core : ByteArray) (segs : List (Nat × Nat)) (D : Driver) (bytes : Word → UInt8)
    (s : ByteEval.State) (k : Nat) (exitXmms : XMMRegisters) : Result (Word × Memory) → Prop
  | .timeout => ∃ s', SafeByteRun core segs (k + 1) s s'
  | .stuck => True
  | .ok (w, mem) => ∃ m s', m ≤ k + 1 ∧ SafeByteRun core segs m s s' ∧ Returned D bytes 0 s' ∧
      s'.core.readReg .rdx = w ∧ s'.core.memory.bytes = mem.bytes ∧ s'.core.xmms = exitXmms
  | .resource f => ∃ m s', m ≤ k + 1 ∧ SafeByteRun core segs m s s' ∧
      Returned D bytes (ObjectEval.Resource.code f) s'
  | .trap => ∃ m s', m ≤ k + 1 ∧ SafeByteRun core segs m s s' ∧ Returned D bytes 4 s'

/-- Every byte-machine run on `text` under `D.mapped` lifts into `SafeByteRun` on `core`. -/
theorem run_window_safe {text core : ByteArray} {segs : List (Nat × Nat)} {textOffset : Nat}
    (h64 : 64 ≤ textOffset)
    (hw : ∀ i < text.size, core[textOffset + i]? = text[i]?)
    (hfit : textOffset + text.size ≤ 2 ^ 64) {base : Word}
    (hbase : base = UInt64.ofNat (fileBase + textOffset))
    {R W : Word → Bool}
    (hR : ∀ a, R a = true → noHeaderR a = true)
    (hW : ∀ a, W a = true → inSegsW segs a = true) :
    ∀ (m : Nat) {st st' : ByteEval.State},
      st.core.memory.readable = R → st.core.memory.writable = W →
      ByteEval.run text base m st = .ok st' →
      SafeByteRun core segs m st (st'.withPerms noHeaderR (inSegsW segs))
  | 0, st, st', _, _, h => by cases h; rfl
  | m + 1, st, st', hRs, hWs, h => by
    obtain ⟨s₁, h₁, hrest⟩ := ByteAgree.bind_ok h
    have hfr := ByteAgree.step_frame h₁
    have hstEq : st = st.withPerms R W := by
      cases st with | mk c rip fl =>
        cases c with | mk regs mem =>
          cases mem with | mk b r w =>
            simp only [ByteEval.State.withPerms, Core.withPerms, Memory.withPerms]
            subst hRs; subst hWs; rfl
    have hstStep : ByteEval.step core fetchBase (st.withPerms R W) = .ok s₁ :=
      step_window hw hfit hbase (by rw [← hstEq]; exact h₁)
    have hrip64 : 64 ≤ (st.rip - fetchBase).toNat := by
      unfold ByteEval.step at h₁
      cases hd : Decode.decodeAt text (st.rip - base).toNat with
      | none => rw [hd] at h₁; cases h₁
      | some d =>
        have hlt := decodeAt_lt hd
        have he : st.rip - fetchBase = (st.rip - base) + UInt64.ofNat textOffset := by
          rw [hbase, UInt64.ofNat_add]
          show st.rip - UInt64.ofNat fileBase =
            st.rip - (UInt64.ofNat fileBase + UInt64.ofNat textOffset) + UInt64.ofNat textOffset
          generalize st.rip = r
          generalize UInt64.ofNat textOffset = o
          generalize UInt64.ofNat fileBase = b
          have h1 : r = (r - (b + o)) + (b + o) := (UInt64.sub_add_cancel _ _).symm
          calc r - b = ((r - (b + o)) + o) + b - b := by
                rw [UInt64.add_assoc, UInt64.add_comm o b, ← h1]
            _ = (r - (b + o)) + o := UInt64.add_sub_cancel _ _
        have hoff : (UInt64.ofNat textOffset).toNat = textOffset :=
          UInt64.toNat_ofNat_of_lt' (by show textOffset < 2 ^ 64; omega)
        rw [he, UInt64.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]
        omega
    have hstepStrict : ByteEval.step core fetchBase (st.withPerms noHeaderR (inSegsW segs)) =
        .ok (s₁.withPerms noHeaderR (inSegsW segs)) := by
      unfold ByteEval.step at hstStep ⊢
      have hr1 : (st.withPerms R W).rip = st.rip := rfl
      have hr2 : (st.withPerms noHeaderR (inSegsW segs)).rip = st.rip := rfl
      rw [hr1] at hstStep
      rw [hr2]
      cases hd : Decode.decodeAt core (st.rip - fetchBase).toNat with
      | none => rw [hd] at hstStep; cases hstStep
      | some d =>
        rw [hd] at hstStep
        exact execute_mono_perms hR hW hstStep
    have hih := run_window_safe h64 hw hfit hbase hR hW m
      (hfr.readable.trans hRs) (hfr.writable.trans hWs) hrest
    refine ⟨s₁.withPerms noHeaderR (inSegsW segs), ⟨hrip64, hstepStrict⟩, ?_⟩
    cases m with
    | zero => exact hih
    | succ m' =>
      obtain ⟨s₂, hs₂, hrest'⟩ := hih
      exact ⟨s₂, hs₂, hrest'⟩

/-- **Safe object-call lift**: any `AtCall` into `object` whose driver mapping
lies inside `segs` and outside `HeaderAddr` lifts directly into `SafeByteRun`
(with no `FaultsWithin` disjunct). -/
theorem call_lifts_safe {object core text : ByteArray} {segs : List (Nat × Nat)} {textOffset : Nat}
    (h64Text : 64 ≤ textOffset)
    (htext : ELFRead.text? object = some text) (hw : ∀ i < text.size, core[textOffset + i]? = text[i]?)
    (hfit : textOffset + text.size ≤ 2 ^ 64)
    {name : String} {offset : Nat} (hsym : ELF.symbol? object name = some offset)
    {D : Driver} {n : Nat} (hD : D.Ok n)
    (hMapR : ∀ a, D.mapped a = true → noHeaderR a = true)
    (hMapW : ∀ a, D.mapped a = true → inSegsW segs a = true)
    (hbase : D.base = UInt64.ofNat (fileBase + textOffset))
    {args : List Word} {bytes : Word → UInt8} {s : ByteEval.State}
    (h64Call : 64 ≤ (s.rip - fetchBase).toNat)
    (hcall : CallsTo core s (D.base + UInt64.ofNat offset)) (hret : D.ret = s.rip + 5)
    (hregs : ∀ r, r ≠ .rsp → s.core.readReg r = (D.core args bytes).readReg r)
    (hrsp : s.core.readReg .rsp = D.sp + 8) (hbytes : s.core.memory.bytes = bytes)
    (hflags : s.flags = D.flags) (hxmms : s.core.xmms = D.otherXmm) (k : Nat) :
    SafeLifts core segs D bytes s k (callExitXmms object name D args bytes k)
      (ObjectEval.call object name D.base (D.core args bytes) D.flags k) := by
  have hslot : (D.core args bytes).memory.read64? ((D.core args bytes).readReg .rsp) = .ok D.ret :=
    mem_slot hD bytes
  have hmodel : ObjectEval.call object name D.base (D.core args bytes) D.flags k =
      match ObjectEval.runTo text D.base D.ret k ⟨D.core args bytes, D.base + UInt64.ofNat offset, D.flags⟩ with
      | .ok state => ObjectEval.finish (D.core args bytes) D.ret state
      | .error _ => .stuck := by
    unfold ObjectEval.call
    rw [htext, hsym, hslot]; rfl
  rw [hmodel]
  let sStrict := s.withPerms noHeaderR (inSegsW segs)
  have hcallS : CallsTo core sStrict (D.base + UInt64.ofNat offset) := hcall
  have hstep := call_step hcallS
  have hrsp8 : sStrict.core.readReg .rsp - 8 = D.sp := by
    change s.core.readReg .rsp - 8 = D.sp
    rw [hrsp]; exact UInt64.add_sub_cancel _ _
  have hrangeW : Memory.rangeAllowed (inSegsW segs) D.sp Width.w64.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun i hi => hMapW _ (slot_mapped hD (show i < 8 from hi)))
  have hwr : sStrict.core.memory.write64? D.sp D.ret = .ok ((D.mem bytes).withPerms noHeaderR (inSegsW segs)) := by
    unfold Memory.write64? Memory.write?
    change (if Memory.rangeAllowed (inSegsW segs) D.sp Width.w64.bytes = true then _ else _) = _
    rw [ite_eq_left hrangeW]
    congr 1
    show (s.core.memory.withPerms noHeaderR (inSegsW segs)).writeLittle D.sp D.ret 8 = _
    rw [ByteAgree.writeLittle_withPerms]
    show ((⟨s.core.memory.bytes, _, _⟩ : Memory).writeLittle D.sp D.ret 8).withPerms _ _ = _
    have hbe : s.core.memory.bytes = bytes := hbytes
    rw [hbe]; rfl
  have hregs' : Registers.set s.core.registers .rsp D.sp = D.regs args := by
    funext r
    by_cases hr : r = .rsp
    · subst hr; simp [Registers.set, Driver.regs]
    · simp only [Registers.set, beq_iff_eq, hr, ite_false]; exact hregs r hr
  have hcallStep : ByteEval.step core fetchBase sStrict =
      .ok ((⟨D.core args bytes, D.base + UInt64.ofNat offset, D.flags⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs)) := by
    rw [hstep, hrsp8, show sStrict.rip + 5 = D.ret from hret.symm, hwr]
    dsimp only [sStrict, ByteEval.State.withPerms, Core.withPerms, Core.setReg, Driver.core]
    rw [hregs', hflags, hxmms]
  cases hrun : ObjectEval.runTo text D.base D.ret k ⟨D.core args bytes, D.base + UInt64.ofNat offset, D.flags⟩ with
  | error _ => trivial
  | ok st =>
    simp only
    obtain ⟨j, hjk, hj, hjeq⟩ := runTo_run k hrun
    have hfr := ByteAgree.run_frame j hj
    have hsafeBody : SafeByteRun core segs j
        ⟨D.core args bytes, D.base + UInt64.ofNat offset, D.flags⟩
        (st.withPerms noHeaderR (inSegsW segs)) :=
      run_window_safe h64Text hw hfit hbase hMapR hMapW j
        (mem_readable D bytes) (mem_writable D bytes) hj
    have hsafeAll : SafeByteRun core segs (j + 1) s (st.withPerms noHeaderR (inSegsW segs)) := by
      refine ⟨(⟨D.core args bytes, D.base + UInt64.ofNat offset, D.flags⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs),
        ⟨h64Call, hcallStep⟩, ?_⟩
      cases j with
      | zero => exact hsafeBody
      | succ j' =>
        obtain ⟨s₂, hs₂, hrest'⟩ := hsafeBody
        exact ⟨s₂, hs₂, hrest'⟩
    have hframe : ∀ a, D.mapped a = false → (st.withPerms noHeaderR (inSegsW segs)).core.memory.bytes a = bytes a := by
      intro a ha
      show st.core.memory.bytes a = bytes a
      rw [hfr.bytes a (by show (D.mem bytes).writable a = false; rw [mem_writable]; exact ha)]
      exact mem_unmapped hD bytes ha
    unfold ObjectEval.finish
    by_cases hr : st.rip = D.ret
    · rw [ite_eq_left hr]
      by_cases hres : ObjectEval.restored (D.core args bytes) st = true
      · rw [ite_eq_left hres]
        have hsp : (st.withPerms noHeaderR (inSegsW segs)).core.readReg .rsp = D.sp + 8 := (restored_saved hres).1
        have hsaved : ∀ r ∈ SysV.calleeSaved, (st.withPerms noHeaderR (inSegsW segs)).core.readReg r = D.other r :=
          (restored_saved hres).2
        have hret' : (st.withPerms noHeaderR (inSegsW segs)).rip = D.ret := hr
        unfold ObjectEval.statusResult
        by_cases h0 : st.core.readReg .rax = 0
        · rw [ite_eq_left h0]
          have hxmmsEq : (st.withPerms noHeaderR (inSegsW segs)).core.xmms =
              callExitXmms object name D args bytes k := by
            simp only [callExitXmms, htext, hsym, hslot, hrun]
            rfl
          exact ⟨j + 1, st.withPerms noHeaderR (inSegsW segs), by omega, hsafeAll, ⟨hret', hsp, h0, hframe, hsaved⟩, rfl, rfl, hxmmsEq⟩
        rw [ite_eq_right h0]
        by_cases h1 : st.core.readReg .rax = 1
        · rw [ite_eq_left h1]
          exact ⟨j + 1, st.withPerms noHeaderR (inSegsW segs), by omega, hsafeAll, ⟨hret', hsp, h1, hframe, hsaved⟩⟩
        rw [ite_eq_right h1]
        by_cases h2 : st.core.readReg .rax = 2
        · rw [ite_eq_left h2]
          exact ⟨j + 1, st.withPerms noHeaderR (inSegsW segs), by omega, hsafeAll, ⟨hret', hsp, h2, hframe, hsaved⟩⟩
        rw [ite_eq_right h2]
        by_cases h3 : st.core.readReg .rax = 3
        · rw [ite_eq_left h3]
          exact ⟨j + 1, st.withPerms noHeaderR (inSegsW segs), by omega, hsafeAll, ⟨hret', hsp, h3, hframe, hsaved⟩⟩
        rw [ite_eq_right h3]
        by_cases h4 : st.core.readReg .rax = 4
        · rw [ite_eq_left h4]
          exact ⟨j + 1, st.withPerms noHeaderR (inSegsW segs), by omega, hsafeAll, ⟨hret', hsp, h4, hframe, hsaved⟩⟩
        rw [ite_eq_right h4]; trivial
      · rw [ite_eq_right hres]; trivial
    · rw [ite_eq_right hr]
      exact ⟨_, hjeq hr ▸ hsafeAll⟩

/-- Outcome of `two_calls_safe` (`cx_init` + safe glue + root/step export). -/
def SafeCallsLift (core : ByteArray) (segs : List (Nat × Nat)) (L : LinkedAt) (r : Linked.Root)
    (s₀ : ByteEval.State) (bound k : Nat) : Result (Option Obs) → Prop
  | .timeout => ∃ s', SafeByteRun core segs (k + 1) s₀ s'
  | .stuck => True
  | .ok o => ∃ m s' w mem, m ≤ bound ∧ SafeByteRun core segs m s₀ s' ∧
      Returned L.rootDriver L.linked.driver.initBytes 0 s' ∧ s'.core.readReg .rdx = w ∧
      s'.core.memory.bytes = mem.bytes ∧ L.linked.observe r w mem = o
  | .resource f => ∃ m s', m ≤ bound ∧ SafeByteRun core segs m s₀ s' ∧
      (Returned L.linked.driver L.linked.driver.initBytes (ObjectEval.Resource.code f) s' ∨
        Returned L.rootDriver L.linked.driver.initBytes (ObjectEval.Resource.code f) s')
  | .trap => ∃ m s', m ≤ bound ∧ SafeByteRun core segs m s₀ s' ∧
      (Returned L.linked.driver L.linked.driver.initBytes 4 s' ∨
        Returned L.rootDriver L.linked.driver.initBytes 4 s')

theorem safeByteRun_prefix {core : ByteArray} {segs : List (Nat × Nat)} :
    ∀ {m n : Nat} {s s₂ : ByteEval.State}, SafeByteRun core segs (m + n) s s₂ →
      ∃ s₁, SafeByteRun core segs m s s₁
  | 0, _, s, _, _ => ⟨s.withPerms noHeaderR (inSegsW segs), rfl⟩
  | m + 1, n, s, s₂, h => by
    rw [Nat.succ_add] at h
    obtain ⟨s', hst, hrest⟩ := h
    obtain ⟨s₁, hpref⟩ := safeByteRun_prefix hrest
    exact ⟨s₁, s', hst, hpref⟩

/-- **Safe two-call lift**: composes `cx_init` + safe glue + root/step call into
a single `SafeByteRun` with no `FaultsWithin` disjunct. -/
theorem two_calls_safe {core text : ByteArray} {segs : List (Nat × Nat)} {textOffset : Nat}
    {L : LinkedAt} (h64Text : 64 ≤ textOffset)
    (htext : ELFRead.text? L.linked.object = some text)
    (hw : ∀ i < text.size, core[textOffset + i]? = text[i]?)
    (hfit : textOffset + text.size ≤ 2 ^ 64) {n : Nat}
    (hD : L.linked.driver.Ok n) (hD' : L.rootDriver.Ok n)
    (hMapR : ∀ a, L.linked.driver.mapped a = true → noHeaderR a = true)
    (hMapW : ∀ a, L.linked.driver.mapped a = true → inSegsW segs a = true)
    (hbase : L.linked.driver.base = UInt64.ofNat (fileBase + textOffset))
    {r : Linked.Root} {ns : List Nat} (hns : ns.all (· < 2 ^ 64) = true)
    {s₀ : ByteEval.State} (h64Init : 64 ≤ (s₀.rip - fetchBase).toNat)
    (hinit : AtCall core L.linked.object L.linked.init L.linked.driver
      [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.initBytes s₀)
    {g : Nat} (k : Nat)
    (hglue : ∀ s₁, Returned L.linked.driver L.linked.driver.initBytes 0 s₁ →
      s₁.core.xmms = callExitXmms L.linked.object L.linked.init L.linked.driver
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.initBytes k →
      ∃ s₂, SafeByteRun core segs g s₁ s₂ ∧ 64 ≤ (s₂.rip - fetchBase).toNat ∧
        AtCall core L.linked.object r.symbol L.rootDriver (ns.map UInt64.ofNat) s₁.core.memory.bytes s₂) :
    SafeCallsLift core segs L r s₀ (k + 1 + g + (k + 1)) k (L.call r ns k) := by
  obtain ⟨off₁, hsym₁, hcall₁⟩ := hinit.lands
  have h₁ := call_lifts_safe h64Text htext hw hfit hsym₁ hD hMapR hMapW hbase h64Init
    hcall₁ hinit.ret hinit.regs hinit.rsp hinit.bytes hinit.flags hinit.xmms k
  unfold LinkedAt.call
  rw [ite_eq_left hns]
  unfold Linked.initCall
  cases hi : ObjectEval.call L.linked.object L.linked.init L.linked.driver.base
      (L.linked.driver.core [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.initBytes)
      L.linked.driver.flags k with
  | timeout => rw [hi] at h₁; exact h₁
  | stuck => trivial
  | resource f =>
    rw [hi] at h₁
    obtain ⟨m, s', hm, hr, hret⟩ := h₁
    exact ⟨m, s', by omega, hr, .inl hret⟩
  | trap =>
    rw [hi] at h₁
    obtain ⟨m, s', hm, hr, hret⟩ := h₁
    exact ⟨m, s', by omega, hr, .inl hret⟩
  | ok v =>
    obtain ⟨w₀, mem₀⟩ := v
    rw [hi] at h₁
    obtain ⟨m₁, s₁, hm₁, hr₁, hret₁, -, hb₁, hxmms₁⟩ := h₁
    obtain ⟨s₂, hr₂, h64Root, hat⟩ := hglue s₁ hret₁ hxmms₁
    rw [hb₁] at hat
    obtain ⟨off₂, hsym₂, hcall₂⟩ := hat.lands
    have hMapR' : ∀ a, L.rootDriver.mapped a = true → noHeaderR a = true := fun a ha =>
      hMapR a (by unfold LinkedAt.rootDriver at ha; simpa [Driver.withSite_mapped] using ha)
    have hMapW' : ∀ a, L.rootDriver.mapped a = true → inSegsW segs a = true := fun a ha =>
      hMapW a (by unfold LinkedAt.rootDriver at ha; simpa [Driver.withSite_mapped] using ha)
    have h₂ := call_lifts_safe h64Text htext hw hfit hsym₂ hD' hMapR' hMapW' hbase h64Root
      hcall₂ hat.ret hat.regs hat.rsp hat.bytes hat.flags hat.xmms k
    have hr₁₂ := hr₁.comp hr₂
    have hfr : ∀ (s' : ByteEval.State),
        (∀ a, L.rootDriver.mapped a = false → s'.core.memory.bytes a = mem₀.bytes a) →
        ∀ a, L.rootDriver.mapped a = false → s'.core.memory.bytes a = L.linked.driver.initBytes a := by
      intro s' hs' a ha
      rw [hs' a ha, ← hb₁]
      exact hret₁.frame a ha
    show SafeCallsLift core segs L r s₀ (k + 1 + g + (k + 1)) k
      (Sem.Result.map (fun v' => L.linked.observe r v'.1 v'.2)
        (ObjectEval.call L.linked.object r.symbol L.rootDriver.base
          (L.rootDriver.core (ns.map UInt64.ofNat) mem₀.bytes) L.rootDriver.flags k))
    cases hc : ObjectEval.call L.linked.object r.symbol L.rootDriver.base
        (L.rootDriver.core (ns.map UInt64.ofNat) mem₀.bytes) L.rootDriver.flags k with
    | timeout =>
      rw [hc] at h₂
      obtain ⟨s₃, hr₃⟩ := h₂
      obtain ⟨s₄, hr₄⟩ := safeByteRun_prefix (n := m₁ + g) (m := k + 1)
        (by rw [Nat.add_comm (k + 1) (m₁ + g)]; exact hr₁₂.comp hr₃)
      exact ⟨s₄, hr₄⟩
    | stuck => trivial
    | ok v' =>
      obtain ⟨w, mem⟩ := v'
      rw [hc] at h₂
      obtain ⟨m₃, s₃, hm₃, hr₃, hret₃, hrdx, hbytes, -⟩ := h₂
      exact ⟨m₁ + g + m₃, s₃, w, mem, by omega, hr₁₂.comp hr₃,
        ⟨hret₃.rip, hret₃.rsp, hret₃.rax, hfr s₃ hret₃.frame, hret₃.saved⟩, hrdx, hbytes, rfl⟩
    | resource f =>
      rw [hc] at h₂
      obtain ⟨m₃, s₃, hm₃, hr₃, hret₃⟩ := h₂
      exact ⟨m₁ + g + m₃, s₃, by omega, hr₁₂.comp hr₃,
        .inr ⟨hret₃.rip, hret₃.rsp, hret₃.rax, hfr s₃ hret₃.frame, hret₃.saved⟩⟩
    | trap =>
      rw [hc] at h₂
      obtain ⟨m₃, s₃, hm₃, hr₃, hret₃⟩ := h₂
      exact ⟨m₁ + g + m₃, s₃, by omega, hr₁₂.comp hr₃,
        .inr ⟨hret₃.rip, hret₃.rsp, hret₃.rax, hfr s₃ hret₃.frame, hret₃.saved⟩⟩

/-! ### Step-Indexed `RunN` and Compositional `SafeRunResult` Combinators -/

/-- Step-indexed process run (counts exact `Process.Step` transitions for strong induction). -/
inductive RunN (image : ByteArray) : Nat → ByteEval.State → List Sys → ByteEval.State → Prop
  | refl (s : ByteEval.State) : RunN image 0 s [] s
  | step {n : Nat} {s s₁ s' : ByteEval.State} {e : Option Sys} {σ : List Sys}
      (h : Step image s e (some s₁)) (r : RunN image n s₁ σ s') :
      RunN image (n + 1) s (e.toList ++ σ) s'

theorem Run.toRunN {image : ByteArray} {s s' : ByteEval.State} {σ : List Sys}
    (h : Run image s σ s') : ∃ n, RunN image n s σ s' := by
  induction h with
  | refl s => exact ⟨0, .refl s⟩
  | step hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hs hn⟩

theorem RunN.toRun {image : ByteArray} {n : Nat} {s s' : ByteEval.State} {σ : List Sys}
    (h : RunN image n s σ s') : Run image s σ s' := by
  induction h with
  | refl s => exact .refl s
  | step hs _ ih => exact .step hs ih

theorem SafeByteRun.toProcessRun {core : ByteArray} {segs : List (Nat × Nat)}
    {n : Nat} {s u : ByteEval.State} (h : SafeByteRun core segs n s u) :
    Run core (s.withPerms noHeaderR (inSegsW segs)) [] u :=
  Run.ofByteRun n (SafeByteRun.toRun h)

theorem SafeByteRun.perms {core : ByteArray} {segs : List (Nat × Nat)}
    {n : Nat} {s u : ByteEval.State} (h : SafeByteRun core segs n s u) :
    u.withPerms noHeaderR (inSegsW segs) = u := by
  have hfr := ByteAgree.run_frame n (SafeByteRun.toRun h)
  cases u with | mk c rip fl =>
    cases c with | mk regs mem =>
      cases mem with | mk b r w =>
        have hr : r = noHeaderR := hfr.readable
        have hw : w = inSegsW segs := hfr.writable
        subst hr; subst hw; rfl

theorem SafeByteRun.mono_allPerms {core : ByteArray} {segs : List (Nat × Nat)} :
    ∀ {n : Nat} {s u : ByteEval.State}, SafeByteRun core segs n s u →
      ByteEval.run core fetchBase n (s.withPerms (fun _ => true) (fun _ => true)) =
        .ok (u.withPerms (fun _ => true) (fun _ => true))
  | 0, s, u, h => by rw [h]; rfl
  | n + 1, s, u, ⟨s₁, hstep, hrest⟩ => by
    have hst : ByteEval.step core fetchBase (s.withPerms (fun _ => true) (fun _ => true)) =
        .ok (s₁.withPerms (fun _ => true) (fun _ => true)) := by
      have h2 := hstep.2
      unfold ByteEval.step at h2 ⊢
      have hr1 : (s.withPerms noHeaderR (inSegsW segs)).rip = s.rip := rfl
      have hr2 : (s.withPerms (fun _ => true) (fun _ => true)).rip = s.rip := rfl
      rw [hr1] at h2; rw [hr2]
      cases hd : Decode.decodeAt core (s.rip - fetchBase).toNat with
      | none => rw [hd] at h2; cases h2
      | some d =>
        rw [hd] at h2
        exact execute_mono_perms (fun _ _ => rfl) (fun _ _ => rfl) h2
    show (ByteEval.step core fetchBase _ >>= _) = _
    rw [except_bind_eq hst]
    exact SafeByteRun.mono_allPerms hrest

/-- Complete safe simulation result for `Run img s_img σ t_img`:
transfers the run to `core` (with strict permissions `(noHeaderR, inSegsW segs)`),
preserves `HeaderEquiv`, guarantees `¬ Unspecified img t_img`, preserves every
byte outside `segs`, and transfers any terminal `exit` step `Step img t_img (some ev) none`. -/
def SafeRunResult (core img : ByteArray) (segs : List (Nat × Nat))
    (s_core s_img t_img : ByteEval.State) (σ : List Sys) : Prop :=
  (∃ t_core, Run core (s_core.withPerms noHeaderR (inSegsW segs)) σ t_core ∧
    HeaderEquiv t_core t_img ∧
    ∀ ev, Step img t_img (some ev) none → Step core t_core (some ev) none) ∧
  ¬ Unspecified img t_img ∧
  ∀ a, OutsideSegments segs a → t_img.core.memory.bytes a = s_img.core.memory.bytes a

/-- Step a `RunN img k` cleanly through a `SafeByteRun core segs n`: either the run
stops inside the `n` byte steps (yielding `SafeRunResult`), or it passes all `n`
steps with `n ≤ k` and remaining step count `k - n`. -/
theorem RunN.through_safe {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) :
    ∀ {n k : Nat} {s_core u_core s_img t_img : ByteEval.State} {σ : List Sys},
      SafeByteRun core segs n s_core u_core →
      HeaderEquiv s_core s_img →
      RunN img k s_img σ t_img →
      SafeRunResult core img segs s_core s_img t_img σ ∨
      ∃ s_img', HeaderEquiv u_core s_img' ∧
        (∀ a, OutsideSegments segs a → s_img'.core.memory.bytes a = s_img.core.memory.bytes a) ∧
        n ≤ k ∧ RunN img (k - n) s_img' σ t_img
  | 0, k, s_core, u_core, s_img, t_img, σ, hrun, heq, hr => by
    have hu : u_core = s_core.withPerms noHeaderR (inSegsW segs) := hrun
    subst hu
    exact .inr ⟨s_img, heq.withPerms_left _ _, fun _ _ => rfl, Nat.zero_le k, hr⟩
  | n + 1, k, s_core, u_core, s_img, t_img, σ, ⟨s₁, hstep, hrest⟩, heq, hr => by
    cases hr with
    | refl =>
      refine .inl ⟨⟨s_core.withPerms noHeaderR (inSegsW segs), .refl _, heq.withPerms_left _ _,
        fun ev hterm => absurd (Step.of_safeByte hag hstep heq hterm).1 (by simp)⟩,
        hstep.not_unspecified hag heq, fun _ _ => rfl⟩
    | step hs r =>
      obtain ⟨rfl, u_img, hsu, heq', hkept⟩ := Step.of_safeByte hag hstep heq hs
      cases hsu
      have hs₁Perms : s₁.withPerms noHeaderR (inSegsW segs) = s₁ := by
        have hfr := ByteAgree.step_frame hstep.2
        cases s₁ with | mk c rip fl =>
          cases c with | mk regs mem =>
            cases mem with | mk b r' w' =>
              have hrr : r' = noHeaderR := hfr.readable
              have hww : w' = inSegsW segs := hfr.writable
              subst hrr; subst hww; rfl
      rcases RunN.through_safe hag hrest heq' r with
        ⟨⟨t_core, hrc, heqT, hexitT⟩, hnu, hk2⟩ | ⟨s_img', heq'', hk2, hle, hr'⟩
      · rw [hs₁Perms] at hrc
        exact .inl ⟨⟨t_core, .step (.byte hstep.2) hrc, heqT, hexitT⟩, hnu,
          fun a ha => (hk2 a ha).trans (hkept a ha)⟩
      · exact .inr ⟨s_img', heq'', fun a ha => (hk2 a ha).trans (hkept a ha),
          Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hr'⟩

/-- Compositional continuation through a `SafeByteRun`: reduces proving
`SafeRunResult ... ∨ P` before the byte run to proving it after the byte run
with strictly smaller step count `k - n`. -/
theorem safeRun_through_bytes {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {n k : Nat} {s_core u_core s_img t_img : ByteEval.State} {σ : List Sys}
    (hrun : SafeByteRun core segs n s_core u_core) (heq : HeaderEquiv s_core s_img)
    (hr : RunN img k s_img σ t_img) {P : Prop}
    (hcont : ∀ s_img', HeaderEquiv u_core s_img' →
      (∀ a, OutsideSegments segs a → s_img'.core.memory.bytes a = s_img.core.memory.bytes a) →
      n ≤ k → RunN img (k - n) s_img' σ t_img →
      SafeRunResult core img segs u_core s_img' t_img σ ∨ P) :
    SafeRunResult core img segs s_core s_img t_img σ ∨ P := by
  rcases RunN.through_safe hag hrun heq hr with hres | ⟨s_img', heq', hk', hle, hr'⟩
  · exact .inl hres
  · rcases hcont s_img' heq' hk' hle hr' with ⟨⟨t_core, hrc, heqT, hexitT⟩, hnu, hk2⟩ | hp
    · rw [hrun.perms] at hrc
      exact .inl ⟨⟨t_core, hrun.toProcessRun.trans hrc, heqT, hexitT⟩, hnu,
        fun a ha => (hk2 a ha).trans (hk' a ha)⟩
    · exact .inr hp

/-- Compositional continuation through a `SafeSysStep`: either the run stops
cleanly at the `syscall` (yielding `SafeRunResult`), or it executes the `syscall`
with strictly smaller step count `k' < k`. -/
theorem safeRun_through_sys {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {k : Nat} {s_core s_img t_img : ByteEval.State} {σ : List Sys}
    (hsys : SafeSysStep core s_core) (heq : HeaderEquiv s_core s_img)
    (hr : RunN img k s_img σ t_img) {P : Prop}
    (hcont : ∀ k' ev σ' u_core u_img, k = k' + 1 → σ = ev :: σ' →
      Step core (s_core.withPerms noHeaderR (inSegsW segs)) (some ev) (some u_core) →
      HeaderEquiv u_core u_img →
      u_img.core.memory.bytes = s_img.core.memory.bytes →
      RunN img k' u_img σ' t_img →
      SafeRunResult core img segs u_core u_img t_img σ' ∨ P) :
    SafeRunResult core img segs s_core s_img t_img σ ∨ P := by
  have hsysS : SafeSysStep core (s_core.withPerms noHeaderR (inSegsW segs)) := hsys
  have heqS : HeaderEquiv (s_core.withPerms noHeaderR (inSegsW segs)) s_img := heq.withPerms_left _ _
  cases hr with
  | refl =>
    refine .inl ⟨⟨s_core.withPerms noHeaderR (inSegsW segs), .refl _, heqS, fun ev hterm => ?_⟩,
      hsysS.not_unspecified hag heqS, fun _ _ => rfl⟩
    obtain ⟨ev', heqEv, htr⟩ := syscall_headerEquiv_transfer hag hsysS heqS hterm
    cases heqEv; exact htr
  | @step k' _ u_img _ e σ' hs r =>
    obtain ⟨ev, rfl, u_core, hsc, heqU, hbytesU⟩ := syscall_headerEquiv_transfer hag hsysS heqS hs
    have huPerms : u_core.withPerms noHeaderR (inSegsW segs) = u_core := by
      cases hsc with
      | unknown hu => exact absurd hu (hsysS.not_unspecified (ExecAgree.refl core) (HeaderEquiv.refl _))
      | sys _ _ hsy =>
        cases hsy with
        | prctl _ _ => rfl
        | seccomp _ _ _ => rfl
        | write _ _ => rfl
        | read h _ _ => exact absurd h hsysS.2.2.2.1.rax_ne_zero
        | other hnd => exact absurd hsysS.2.2.2.1 hnd
    rcases hcont k' ev σ' u_core u_img rfl rfl hsc heqU hbytesU r with
      ⟨⟨t_core, hrc, heqT, hexitT⟩, hnu, hk2⟩ | hp
    · rw [huPerms] at hrc
      exact .inl ⟨⟨t_core, .step hsc hrc, heqT, hexitT⟩, hnu,
        fun a ha => (hk2 a ha).trans (congrFun hbytesU a)⟩
    · exact .inr hp

/-- At an `exit` syscall (`rax = 60`), no step produces `some u_img`, so every
`RunN img k` from `s_img` must be `.refl` and satisfies `SafeRunResult` immediately. -/
theorem safeRun_at_exit {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {k : Nat} {s_core s_img t_img : ByteEval.State} {σ : List Sys}
    (hsys : SafeSysStep core s_core) (hax : s_core.core.readReg .rax = 60)
    (heq : HeaderEquiv s_core s_img) (hr : RunN img k s_img σ t_img) :
    SafeRunResult core img segs s_core s_img t_img σ := by
  have hres : SafeRunResult core img segs s_core s_img t_img σ ∨ False :=
    safeRun_through_sys (segs := segs) (P := False) hag hsys heq hr
      fun k' ev σ' u_core u_img _ _ hsc _ _ _ => by
        exfalso
        cases hsc with
        | unknown hu =>
          exact absurd hu (hsys.not_unspecified (ExecAgree.refl core) ((HeaderEquiv.refl _).withPerms_right _ _))
        | sys _ _ hsy =>
          cases hsy with
          | prctl h _ => change s_core.core.readReg .rax = 157 at h; rw [hax] at h; cases h
          | seccomp h _ _ => change s_core.core.readReg .rax = 317 at h; rw [hax] at h; cases h
          | write h _ => change s_core.core.readReg .rax = 1 at h; rw [hax] at h; cases h
          | read h _ _ => change s_core.core.readReg .rax = 0 at h; rw [hax] at h; cases h
          | other hnd => exact absurd hsys.2.2.2.1 hnd
  exact hres.elim id False.elim

/-- Lift any `Run`-level `SafeRunResult ∨ Stuck` theorem directly to `Trace`. -/
theorem SafeRunResult.toTrace {core img : ByteArray} {segs : List (Nat × Nat)}
    {s_core s_img : ByteEval.State} {Stuck : List Sys → Prop}
    (hup : ∀ {σ₀ σ}, Stuck σ₀ → σ₀ <+: σ → Stuck σ)
    (hrun : ∀ {σ t_img}, Run img s_img σ t_img →
      SafeRunResult core img segs s_core s_img t_img σ ∨ Stuck σ)
    {σ : List Sys} (ht : Trace img s_img σ) :
    Trace core (s_core.withPerms noHeaderR (inSegsW segs)) σ ∨ Stuck σ := by
  rcases ht with ⟨t_img, hr⟩ | ⟨σ₀, t_img, ev, rfl, hr, hterm⟩
  · rcases hrun hr with ⟨⟨t_core, hrc, -, -⟩, -, -⟩ | hst
    · exact .inl (.inl ⟨t_core, hrc⟩)
    · exact .inr hst
  · rcases hrun hr with ⟨⟨t_core, hrc, -, hexit⟩, -, -⟩ | hst
    · exact .inl (.inr ⟨σ₀, t_core, ev, rfl, hrc, hexit ev hterm⟩)
    · exact .inr (hup hst (List.prefix_append _ _))

/-- Determinism of `ByteEval.run` up to a non-decodable `rip` (e.g., `rip = 0`). -/
private theorem byteRun_add {img : ByteArray} :
    ∀ (m n : Nat) {s u : ByteEval.State},
      ByteEval.run img fetchBase (m + n) s = .ok u →
      ∃ mid, ByteEval.run img fetchBase m s = .ok mid ∧ ByteEval.run img fetchBase n mid = .ok u
  | 0, n, s, u, h => ⟨s, rfl, by simpa using h⟩
  | m + 1, n, s, u, h => by
    rw [Nat.succ_add] at h
    obtain ⟨s₁, h₁, hrest⟩ := ByteAgree.bind_ok h
    obtain ⟨mid, hm, hn⟩ := byteRun_add m n hrest
    exact ⟨mid, by show (ByteEval.step img fetchBase s >>= _) = _; rw [except_bind_eq h₁]; exact hm, hn⟩

theorem run_unique_at_dead_rip {img : ByteArray} {s u₁ u₂ : ByteEval.State} {m₁ m₂ : Nat}
    (h₁ : ByteEval.run img fetchBase m₁ s = .ok u₁)
    (h₂ : ByteEval.run img fetchBase m₂ s = .ok u₂)
    (hd₁ : Decode.decodeAt img (u₁.rip - fetchBase).toNat = none)
    (hd₂ : Decode.decodeAt img (u₂.rip - fetchBase).toNat = none) :
    m₁ = m₂ ∧ u₁ = u₂ := by
  by_cases heq : m₁ = m₂
  · subst heq; rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩
  · by_cases hlt : m₁ < m₂
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, m₂ = m₁ + (k + 1) := ⟨m₂ - m₁ - 1, by omega⟩
      rw [hk] at h₂
      obtain ⟨mid, hm, hrem⟩ := byteRun_add m₁ (k + 1) h₂
      rw [h₁] at hm; cases hm
      obtain ⟨s', hst, -⟩ := ByteAgree.bind_ok hrem
      unfold ByteEval.step at hst; rw [hd₁] at hst; cases hst
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, m₁ = m₂ + (k + 1) := ⟨m₁ - m₂ - 1, by omega⟩
      rw [hk] at h₁
      obtain ⟨mid, hm, hrem⟩ := byteRun_add m₂ (k + 1) h₁
      rw [h₂] at hm; cases hm
      obtain ⟨s', hst, -⟩ := ByteAgree.bind_ok hrem
      unfold ByteEval.step at hst; rw [hd₂] at hst; cases hst

/-- For any checked executable `c : Checked f object`, all file sections (`note`,
`text`, `data`, `shell`) begin at file offset `≥ 64`, past the 64-byte ELF header. -/
theorem checked_offsets_ge64 {f : Frame} {object : ByteArray} (c : Checked f object) :
    64 ≤ c.plan.placement.textOffset ∧
    64 ≤ c.plan.placement.dataOffset ∧
    64 ≤ c.plan.placement.shellOffset := by
  obtain ⟨parts, -, hplan, -⟩ := c.valid
  have hp := planFor_facts hplan
  have hno : 64 ≤ c.plan.placement.noteOffset := by
    rw [hp.noteOffset]; unfold headersSizeWith; omega
  have ht : c.plan.placement.noteOffset + parts.note.size ≤ c.plan.placement.textOffset := by
    rw [hp.textOffset]; exact le_alignUp _ 64 (by decide)
  have hro : c.plan.placement.textOffset + c.plan.placement.textSize ≤ c.plan.placement.rodataOffset := by
    rw [hp.rodataOffset]; unfold rodataOffsetFor
    split
    · exact le_alignUp _ 0x1000 (by decide)
    · exact Nat.le_refl _
  have hd : c.plan.placement.rodataOffset + c.plan.placement.rodataSize ≤ c.plan.placement.dataOffset := by
    rw [hp.dataOffset]; unfold dataOffsetFor
    split
    · exact le_alignUp _ 0x1000 (by decide)
    · exact le_alignUp _ 8 (by decide)
  have hs : c.plan.placement.dataOffset + c.plan.placement.dataSize ≤ c.plan.placement.shellOffset := by
    rw [hp.shellOffset]; exact le_alignUp _ 16 (by decide)
  omega

/-- `Loaded` is independent of memory permissions. -/
theorem Loaded.withPerms {f : Frame} {object : ByteArray} {c : Checked f object}
    {args : List (List Nat)} {s : ByteEval.State} (h : Loaded c args s) (R W : Word → Bool) :
    Loaded c args (s.withPerms R W) := h

/-- `ArgBlock` is independent of memory permissions. -/
theorem ArgBlock.withPerms {m : Memory} {sp : Word} {args : List (List Nat)} {apart : Word → Prop}
    (h : ArgBlock m sp args apart) (R W : Word → Bool) :
    ArgBlock (m.withPerms R W) sp args apart := by
  have hr : ∀ a, (m.withPerms R W).read64 a = m.read64 a := fun a => by
    unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨argc, h1, ?_, h3, ?_, ?_, h6, ?_⟩
  · rw [hr]; exact h2
  · rw [hr]; exact h4
  · intro i a ha
    rw [hr]; exact h5 i a ha
  · intro i a ha j hj
    rw [hr]; exact h7 i a ha j hj

/-- Lift any `Shell.Valid` branch terminator (`cmp`/`test`/`add` + `jcc` + optional `jmp`)
into a `SafeByteRun` of 2 or 3 steps, provided `64 ≤ origin`. -/
theorem safe_run_branch {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} {segs : List (Nat × Nat)}
    (hv : Shell.Valid p image origin ex) (h64 : 64 ≤ origin)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {o : Op} {args : List Arg}
    {cond : Condition} {yes no : BlockId}
    (hterm : blk.terminator = .branch o args cond yes no .rel32) {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + Shell.blockOffset p b + Shell.instrOffset blk blk.instructions.size)))
    {core : Core} {fl : ByteEval.Flags} {taken : Bool}
    (hex : ByteEval.execute ⟨.op o args, (Encode.encodeOp o args).size⟩ (s.withPerms noHeaderR (inSegsW segs)) =
      .ok ⟨core.withPerms noHeaderR (inSegsW segs), s.rip + UInt64.ofNat (Encode.encodeOp o args).size, fl⟩)
    (htest : fl.test cond = some taken) :
    SafeByteRun image segs (if taken then 2 else 3) s
      ⟨core.withPerms noHeaderR (inSegsW segs),
       UInt64.ofNat (fileBase + (origin + Shell.blockOffset p (if taken then yes else no).toNat)), fl⟩ := by
  have hm := hv.term b blk hb
  rw [hterm] at hm
  simp only [Shell.terminatorMatches, Bool.and_eq_true] at hm
  obtain ⟨⟨hprod, hyes⟩, hno⟩ := hm
  have hd := decodes_some hprod
  obtain ⟨-, hdy, hry⟩ := targets_lands hyes
  obtain ⟨-, hdn, hrn⟩ := targets_lands hno
  have hlt := decodeAt_lt hdn
  have hlt' := decodeAt_lt hd
  have hrip₁ := addr_add hrip (Encode.encodeOp o args).size
  let p0 := origin + Shell.blockOffset p b + Shell.instrOffset blk blk.instructions.size
  let p1 := p0 + (Encode.encodeOp o args).size
  let p2 := p1 + 6
  have hidx0 : (s.rip - fetchBase).toNat = p0 := by rw [hrip]; exact fetch_index (by omega)
  have hidx1 : (UInt64.ofNat (fileBase + p1) - fetchBase).toNat = p1 := fetch_index (by omega)
  have hidx2 : (UInt64.ofNat (fileBase + p2) - fetchBase).toNat = p2 := fetch_index (by omega)
  have h1 : SafeByteStep image segs s ⟨core.withPerms noHeaderR (inSegsW segs), UInt64.ofNat (fileBase + p1), fl⟩ := by
    refine ⟨by omega, ?_⟩
    unfold ByteEval.step
    have hrS : (s.withPerms noHeaderR (inSegsW segs)).rip = s.rip := rfl
    rw [hrS, hidx0, hd]; dsimp only
    rw [hex, hrip₁]
  have h2 : SafeByteStep image segs
      ⟨core.withPerms noHeaderR (inSegsW segs), UInt64.ofNat (fileBase + p1), fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs),
        if taken then UInt64.ofNat (fileBase + (origin + Shell.blockOffset p yes.toNat))
        else UInt64.ofNat (fileBase + p2), fl⟩ := by
    refine ⟨by change 64 ≤ (UInt64.ofNat (fileBase + p1) - fetchBase).toNat; omega, ?_⟩
    unfold ByteEval.step
    dsimp only [ByteEval.State.withPerms]
    rw [hidx1, hdy]; dsimp only
    rw [Encode.execute_branch]; simp only [htest]
    cases taken with
    | true => simp only [↓reduceIte]; rw [hry _ rfl]; rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [addr_add rfl 6]; rfl
  cases taken with
  | true =>
    exact ⟨_, h1, _, h2, rfl⟩
  | false =>
    have h3 : SafeByteStep image segs
        ⟨core.withPerms noHeaderR (inSegsW segs), UInt64.ofNat (fileBase + p2), fl⟩
        ⟨core.withPerms noHeaderR (inSegsW segs), UInt64.ofNat (fileBase + (origin + Shell.blockOffset p no.toNat)), fl⟩ := by
      refine ⟨by change 64 ≤ (UInt64.ofNat (fileBase + p2) - fetchBase).toNat; omega, ?_⟩
      unfold ByteEval.step
      dsimp only [ByteEval.State.withPerms]
      rw [hidx2, hdn]; dsimp only
      rw [Encode.execute_jump, hrn _ rfl]; rfl
    exact ⟨_, h1, _, h2, _, h3, rfl⟩

/-! ## Part 3: Machine Shell `Kept` and Shipped-File Trailer Transfer

Lifts the 47-block machine standalone shell (`Machine.shell`) through the
`SafeByteRun` / `SafeRunResult` engine of Part 2, simultaneously proving:
1. `Kept` (no byte outside `L.segments` is modified unless past a `.stuck` /
   source `GoesWrong` call) on both core and shipped trailered images;
2. Exact execution transfer (`machine_shell_trailer_sound`,
   `machine_exe_trailer_sound`, `Rc.machine_exe_trailer_sound`) and
   `Unspecified` exclusion (`machine_exe_trailer_unspecified`,
   `Rc.machine_exe_trailer_unspecified`) for any trailered file passing
   `checkTrailer ce.checked.bytes payload shipped = true`. -/

section MachineSafe

open IxCC.Exe.Machine (Config Event Performs Reaches Last objCallAtOf nextArg Request)

variable {L : Machine.Layout} {step : String} {object : ByteArray}
variable (ce : Machine.Certified L step object)

private abbrev maddr (b j : Nat) : Word := addr ce b j

/-- Compositional link for `SafeByteRun` eliminating intermediate `withPerms` wrappers. -/
private theorem mslink {core : ByteArray} {segs : List (Nat × Nat)} {m n : Nat}
    {s₁ : ByteEval.State} {c₂ : Core} {rip₂ : Word} {fl₂ : ByteEval.Flags} {s₃ : ByteEval.State}
    (h₁ : SafeByteRun core segs m s₁ ⟨c₂.withPerms noHeaderR (inSegsW segs), rip₂, fl₂⟩)
    (h₂ : SafeByteRun core segs n ⟨c₂, rip₂, fl₂⟩ s₃) :
    SafeByteRun core segs (m + n) s₁ s₃ := by
  have h₂' : SafeByteRun core segs n ⟨c₂.withPerms noHeaderR (inSegsW segs), rip₂, fl₂⟩ s₃ := by
    cases n with
    | zero => exact h₂
    | succ k =>
      obtain ⟨u, hst, hrest⟩ := h₂
      exact ⟨u, hst, hrest⟩
  exact h₁.comp h₂'

local infixr:60 " ⟫ " => mslink

include ce in
private theorem m_offsets_ge64 :
    64 ≤ ce.checked.plan.placement.textOffset ∧
    64 ≤ ce.checked.plan.placement.dataOffset ∧
    64 ≤ ce.checked.plan.placement.shellOffset :=
  checked_offsets_ge64 ce.checked

include ce in
private theorem m_addr_ge64 {b j : Nat}
    (hfit : shellAddr L step ce.checked b j < fileBase + ce.checked.bytes.size) :
    64 ≤ (maddr ce b j - fetchBase).toNat := by
  have hff := file_fit ce
  have h64 := (m_offsets_ge64 ce).2.2
  have hsub : (maddr ce b j - fetchBase).toNat =
      ce.checked.plan.placement.shellOffset + Shell.blockOffset (shellOf ce.checked) b +
        Shell.instrOffset (blockAt (shellOf ce.checked) b) j := by
    unfold maddr addr shellAddr
    exact fetch_index (by unfold shellAddr at hfit; omega)
  omega

private theorem m_in_stack_w {a : Word} (h1 : dataBase ≤ a.toNat) (h2 : a.toNat < dataBase + L.stackArea) :
    inSegsW L.segments a = true :=
  inSegsW_true_iff.mpr (inside_stack h1 h2)

private theorem m_in_region_w {a : Word} (h1 : L.regionStart ≤ a.toNat)
    (h2 : a.toNat < L.regionStart + alignUp L.region 0x1000) :
    inSegsW L.segments a = true :=
  inSegsW_true_iff.mpr (inside_region h1 h2)

private theorem m_noHeaderR_of_ge {a : Word} (h : dataBase ≤ a.toNat) : noHeaderR a = true := by
  rw [noHeaderR_true_iff]
  intro hh
  have hd : dataBase = 268435456 := rfl
  have hf : fileBase = 4194304 := rfl
  unfold HeaderAddr at hh
  omega

include ce in
private theorem m_cTop_inStack_w {k : Nat} (hk : k < 256) :
    inSegsW L.segments (cTop L + UInt64.ofNat k) = true := by
  obtain ⟨h1, h2, -, -, -, -, -, -, -, hd⟩ := numbers ce
  have hnat := cTop_add ce k (by omega)
  exact m_in_stack_w (L := L) (by omega) (by omega)

include ce in
private theorem m_cTop_noHeaderR {k : Nat} (hk : k < 256) :
    noHeaderR (cTop L + UInt64.ofNat k) = true := by
  obtain ⟨h1, h2, -, -, -, -, -, -, -, hd⟩ := numbers ce
  have hnat := cTop_add ce k (by omega)
  exact m_noHeaderR_of_ge (by omega)

include ce in
private theorem m_cTop_write_ok {k : Nat} {w : Width} (hk : k + w.bytes ≤ 256) :
    ∀ j < w.bytes, inSegsW L.segments (cTop L + UInt64.ofNat k + UInt64.ofNat j) = true := fun j hj => by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  exact m_cTop_inStack_w ce (by omega)

include ce in
private theorem m_cTop_read_ok {k : Nat} {w : Width} (hk : k + w.bytes ≤ 256) :
    ∀ j < w.bytes, noHeaderR (cTop L + UInt64.ofNat k + UInt64.ofNat j) = true := fun j hj => by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  exact m_cTop_noHeaderR ce (by omega)

include ce in
private theorem m_shellTop_sub8_inStack_w :
    ∀ j < 8, inSegsW L.segments (UInt64.ofNat L.shellTop - 8 + UInt64.ofNat j) = true := fun j hj => by
  obtain ⟨h1, h2, h3, h4, -, h6, -, -, -, hd⟩ := numbers ce
  have hst : (UInt64.ofNat L.shellTop).toNat = L.shellTop := toNat_small (by omega)
  have h8 : (8 : Word).toNat = 8 := rfl
  have hsub : (UInt64.ofNat L.shellTop - 8).toNat = L.shellTop - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hst, h8]; omega), hst, h8]
  have hadd : (UInt64.ofNat L.shellTop - 8 + UInt64.ofNat j).toNat = L.shellTop - 8 + j := by
    rw [toNat_add_small _ _ (by omega), hsub]
  exact m_in_stack_w (L := L) (by omega) (by omega)

include ce in
private theorem m_shellTop_sub8_noHeaderR :
    ∀ j < 8, noHeaderR (UInt64.ofNat L.shellTop - 8 + UInt64.ofNat j) = true := fun j hj => by
  obtain ⟨h1, h2, h3, h4, -, h6, -, -, -, hd⟩ := numbers ce
  have hst : (UInt64.ofNat L.shellTop).toNat = L.shellTop := toNat_small (by omega)
  have h8 : (8 : Word).toNat = 8 := rfl
  have hsub : (UInt64.ofNat L.shellTop - 8).toNat = L.shellTop - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hst, h8]; omega), hst, h8]
  have hadd : (UInt64.ofNat L.shellTop - 8 + UInt64.ofNat j).toNat = L.shellTop - 8 + j := by
    rw [toNat_add_small _ _ (by omega), hsub]
  exact m_noHeaderR_of_ge (by omega)

include ce in
private theorem m_region16_inRegion_w :
    ∀ j < 8, inSegsW L.segments (UInt64.ofNat L.regionStart + UInt64.ofNat 16 + UInt64.ofNat j) = true :=
  fun j hj => by
    obtain ⟨-, -, -, -, h5, -, -, -, -, -⟩ := numbers ce
    have hr := (initDriver_ok ce anyState).minSize
    have hs : ((initDriverOf L ce anyState).size).toNat = L.region := toNat_small (by
      have := (numbers ce).2.2.2.2.1; have := (numbers ce).2.2.2.2.2.1; omega)
    rw [hs] at hr
    have hnat : (UInt64.ofNat L.regionStart + UInt64.ofNat 16 + UInt64.ofNat j).toNat = L.regionStart + 16 + j := by
      rw [UInt64.add_assoc, ← UInt64.ofNat_add, region_add ce (16 + j) (by omega)]; omega
    exact m_in_region_w (L := L) (by omega) (by omega)

include ce in
private theorem m_driver_mapped_safe (s₀ : ByteEval.State) :
    (∀ a, (initDriverOf L ce s₀).mapped a = true → noHeaderR a = true) ∧
    (∀ a, (initDriverOf L ce s₀).mapped a = true → inSegsW L.segments a = true) := by
  constructor
  · intro a ha
    rw [noHeaderR_true_iff]
    intro hh
    have hout : OutsideSegments L.segments a := by
      have ff := Machine.fileFacts ce.checked
      have hd : dataBase = 268435456 := rfl
      have hf : fileBase = 4194304 := rfl
      obtain ⟨-, -, -, h4, -, -, -, -, -, -⟩ := numbers ce
      unfold HeaderAddr at hh
      intro seg hseg
      simp only [Machine.Layout.segments, List.mem_cons, List.mem_nil_iff, or_false] at hseg
      rcases hseg with rfl | rfl <;> left <;> omega
    have hfalse := kept_unmapped ce s₀ (.inl hout)
    rw [hfalse] at ha; cases ha
  · intro a ha
    by_cases hw : inSegsW L.segments a = true
    · exact hw
    · have hfalse : inSegsW L.segments a = false := by cases h : inSegsW L.segments a <;> simp_all
      have hout := inSegsW_false_iff.mp hfalse
      have hun := kept_unmapped ce s₀ (.inl hout)
      rw [hun] at ha; cases ha

include ce in
private theorem m_message_noHeaderR (f : Machine.Failure) :
    let base := UInt64.ofNat (Machine.messageAt (fileBase + ce.checked.plan.placement.dataOffset) f).1
    let len := (Machine.messageAt (fileBase + ce.checked.plan.placement.dataOffset) f).2
    ∀ i < len, ¬ HeaderAddr (base + UInt64.ofNat i) := by
  intro base len i hi hh
  have ff := Machine.fileFacts ce.checked
  have h64 := (m_offsets_ge64 ce).2.1
  have hfst := messageAt_fst (fileBase + ce.checked.plan.placement.dataOffset) f
  have hend := message_end_le (fileBase + ce.checked.plan.placement.dataOffset) f
  rw [ff.data.1] at hend
  have hde := ff.dataEnd
  have hsz := ff.size
  have hfit := file_fit ce
  have hfs : ce.checked.plan.placement.fileSize =
      ce.checked.plan.placement.shellOffset + ce.checked.plan.placement.shellSize := rfl
  have hnat : (base + UInt64.ofNat i).toNat =
      (Machine.messageAt (fileBase + ce.checked.plan.placement.dataOffset) f).1 + i := by
    show (UInt64.ofNat _ + UInt64.ofNat i).toNat = _
    rw [← UInt64.ofNat_add, toNat_small (by omega)]
  unfold HeaderAddr at hh
  omega

/-! ### Machine Safe Single-Step and Branch Wrappers -/

include ce in
private theorem m_safe_linear {b j : Nat} (hb : b < 47) {i : X86.Instr}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (.instr i))
    (hnc : ∀ t, i ≠ .call t) {core core' : Core} {fl fl' : ByteEval.Flags}
    (hex : ByteEval.execute ⟨Encode.instructionOperation i, Shell.Instr.size (.instr i)⟩
      ((⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments)) =
      .ok ⟨core'.withPerms noHeaderR (inSegsW L.segments),
        maddr ce b j + UInt64.ofNat (Shell.Instr.size (.instr i)), fl'⟩) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨core'.withPerms noHeaderR (inSegsW L.segments), maddr ce b (j + 1), fl'⟩ :=
  ⟨_, ⟨m_addr_ge64 ce (shellAddr_in ce hb hi hnc),
    mstep_ok ce hb hi hnc (s := (⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments))
      rfl hex⟩, rfl⟩

include ce in
private theorem m_safe_movI {b j : Nat} (hb : b < 47) {r : GPR} {v : Nat}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.mI r v))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg r (UInt64.ofNat v)).withPerms noHeaderR (inSegsW L.segments), maddr ce b (j + 1), fl⟩ :=
  m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) (exec_mov _ _ _ _)

include ce in
private theorem m_safe_movR {b j : Nat} (hb : b < 47) {d r : GPR}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.mR d r))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg d (core.readReg r)).withPerms noHeaderR (inSegsW L.segments), maddr ce b (j + 1), fl⟩ :=
  m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) (exec_mov _ _ _ _)

include ce in
private theorem m_safe_lea {b j : Nat} (hb : b < 47) {d : GPR} {a : MemAddr}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (.instr (Instr.lea d a)))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg d (a.eval core)).withPerms noHeaderR (inSegsW L.segments), maddr ce b (j + 1), fl⟩ :=
  m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) (exec_lea _ _ _ _)

include ce in
private theorem m_safe_alu {b j : Nat} (hb : b < 47) {op : AluOp} {w : Width} {r : GPR} {src : AluSource}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (.instr (Instr.alu op w r src)))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.writeReg w r (op.eval (core.readReg r) (src.eval core))).withPerms noHeaderR (inSegsW L.segments),
       maddr ce b (j + 1), fl'⟩ := by
  have hnc : ∀ t, Instr.alu op w r src ≠ .call t := fun t h => by cases src <;> cases h
  obtain ⟨fl', hst⟩ := mstep_alu ce hb hi hnc (core.withPerms noHeaderR (inSegsW L.segments)) fl
  rw [ByteAgree.withPerms_writeReg] at hst
  exact ⟨fl', ⟨_, ⟨m_addr_ge64 ce (shellAddr_in ce hb hi hnc), hst⟩, rfl⟩⟩

include ce in
private theorem m_safe_shr {b j : Nat} (hb : b < 47) {r : GPR} {v : Nat}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.shrI r v))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg r ⟨(ShiftOp.shr.apply .w64 (core.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩).withPerms
          noHeaderR (inSegsW L.segments),
       maddr ce b (j + 1), fl'⟩ :=
  ⟨_, m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) (exec_shr _ _ _ _)⟩

private theorem m_strict_read? {m : Memory} {w : Width} {a : Word}
    (h : ∀ j < w.bytes, noHeaderR (a + UInt64.ofNat j) = true) :
    (m.withPerms noHeaderR (inSegsW L.segments)).read? w a = .ok (m.read w a) := by
  unfold Memory.read?
  have hra : Memory.rangeAllowed noHeaderR a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ h
  simp only [Memory.withPerms, hra, ↓reduceIte]
  unfold Memory.read
  change Except.ok ((m.withPerms noHeaderR (inSegsW L.segments)).readLittle a w.bytes) = _
  rw [ByteAgree.readLittle_withPerms]

private theorem m_strict_write? {m : Memory} {w : Width} {a v : Word}
    (h : ∀ j < w.bytes, inSegsW L.segments (a + UInt64.ofNat j) = true) :
    (m.withPerms noHeaderR (inSegsW L.segments)).write? w a v =
      .ok ((m.write w a v).withPerms noHeaderR (inSegsW L.segments)) := by
  unfold Memory.write?
  have hwa : Memory.rangeAllowed (inSegsW L.segments) a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ h
  simp only [Memory.withPerms, hwa, ↓reduceIte]
  unfold Memory.write
  change Except.ok ((m.withPerms noHeaderR (inSegsW L.segments)).writeLittle a v w.bytes) = _
  rw [ByteAgree.writeLittle_withPerms]; rfl

include ce in
private theorem m_safe_load64 {b j : Nat} (hb : b < 47) {r : GPR} {A : MemAddr}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.ld r A))
    (core : Core) (fl : ByteEval.Flags) {a : Word} (ha : A.eval core = a)
    (hrd : ∀ i < 8, noHeaderR (a + UInt64.ofNat i) = true) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg r (core.memory.read64 a)).withPerms noHeaderR (inSegsW L.segments), maddr ce b (j + 1), fl⟩ := by
  have hr : (core.memory.withPerms noHeaderR (inSegsW L.segments)).read64? a = .ok (core.memory.read64 a) :=
    m_strict_read? hrd
  refine m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) ?_
  rw [exec_load64]; dsimp only [ByteEval.State.withPerms, Core.withPerms]
  have ha' : A.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } = a := ha
  rw [ha', hr]; rfl

include ce in
private theorem m_safe_load8 {b j : Nat} (hb : b < 47) {r : GPR} {A : MemAddr}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.ld8 r A))
    (core : Core) (fl : ByteEval.Flags) {a : Word} (ha : A.eval core = a)
    (hrd : noHeaderR a = true) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg r (Width.w8.truncate (core.memory.read .w8 a))).withPerms noHeaderR (inSegsW L.segments),
       maddr ce b (j + 1), fl⟩ := by
  have hr : (core.memory.withPerms noHeaderR (inSegsW L.segments)).read? .w8 a = .ok (core.memory.read .w8 a) :=
    m_strict_read? (fun i hi => by
      have hi0 : i = 0 := by simp [Width.bytes] at hi; omega
      subst hi0; simpa using hrd)
  refine m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) ?_
  rw [exec_load8]; dsimp only [ByteEval.State.withPerms, Core.withPerms]
  have ha' : A.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } = a := ha
  rw [ha', hr]; rfl

include ce in
private theorem m_safe_store64 {b j : Nat} (hb : b < 47) {A : MemAddr} {r : GPR}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.st A r))
    (core : Core) (fl : ByteEval.Flags) {a : Word} (ha : A.eval core = a)
    (hwr : ∀ i < 8, inSegsW L.segments (a + UInt64.ofNat i) = true) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨({ core with memory := core.memory.write .w64 a (core.readReg r) }).withPerms noHeaderR (inSegsW L.segments),
       maddr ce b (j + 1), fl⟩ := by
  have hw : (core.memory.withPerms noHeaderR (inSegsW L.segments)).write64? a (core.readReg r) =
      .ok ((core.memory.write .w64 a (core.readReg r)).withPerms noHeaderR (inSegsW L.segments)) :=
    m_strict_write? hwr
  refine m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) ?_
  rw [exec_store64]; dsimp only [ByteEval.State.withPerms, Core.withPerms]
  have ha' : A.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } = a := ha
  have hrr : ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } : Core).readReg r = core.readReg r := rfl
  rw [ha', hrr, hw]

include ce in
private theorem m_safe_store8 {b j : Nat} (hb : b < 47) {A : MemAddr} {r : GPR}
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.st8 A r))
    (core : Core) (fl : ByteEval.Flags) {a : Word} (ha : A.eval core = a)
    (hwr : inSegsW L.segments a = true) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨({ core with memory := core.memory.write .w8 a (core.readReg r) }).withPerms noHeaderR (inSegsW L.segments),
       maddr ce b (j + 1), fl⟩ := by
  have hw : (core.memory.withPerms noHeaderR (inSegsW L.segments)).write? .w8 a (core.readReg r) =
      .ok ((core.memory.write .w8 a (core.readReg r)).withPerms noHeaderR (inSegsW L.segments)) :=
    m_strict_write? (fun i hi => by
      have hi0 : i = 0 := by simp [Width.bytes] at hi; omega
      subst hi0; simpa using hwr)
  refine m_safe_linear ce hb hi (ne_call_of_op ⟨_, _, rfl⟩) ?_
  rw [exec_store8]; dsimp only [ByteEval.State.withPerms, Core.withPerms]
  have ha' : A.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } = a := ha
  have hrr : ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } : Core).readReg r = core.readReg r := rfl
  rw [ha', hrr, hw]

include ce in
private theorem m_safe_jmp {b j t : Nat} (hb : b < 47)
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j)
    (hterm : (blockAt (shellOf ce.checked) b).terminator = SB.jmp t)
    (ht : t < 47 := by decide) (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments), maddr ce t 0, fl⟩ := by
  have hm := (shell_valid ce).term b _ (shell_get ce.checked hb)
  rw [hterm] at hm
  obtain ⟨-, hdec, -⟩ := targets_lands hm
  have hlt := decodeAt_lt hdec
  have hfit : shellAddr L step ce.checked b j < fileBase + ce.checked.bytes.size := by
    unfold shellAddr; rw [← hsz]; omega
  exact ⟨_, ⟨m_addr_ge64 ce hfit,
    mstep_jmp ce hb hsz hterm ht (core.withPerms noHeaderR (inSegsW L.segments)) fl⟩, rfl⟩

include ce in
private theorem m_safe_call {b j t : Nat} (hb : b < 47) (ht : t < 47)
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (core : Core) (fl : ByteEval.Flags)
    (hwr : ∀ i < 8, inSegsW L.segments (core.readReg .rsp - 8 + UInt64.ofNat i) = true) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨({ core.setReg .rsp (core.readReg .rsp - 8) with
          memory := core.memory.write .w64 (core.readReg .rsp - 8) (maddr ce b (j + 1)) }).withPerms
            noHeaderR (inSegsW L.segments),
       maddr ce t 0, fl⟩ := by
  have hm := (shell_valid ce).instr b _ (shell_get ce.checked hb) j _ hi
  simp only [Shell.instrMatches] at hm
  obtain ⟨-, hdec, -⟩ := targets_lands hm
  have hlt := decodeAt_lt hdec
  have hfit : shellAddr L step ce.checked b j < fileBase + ce.checked.bytes.size := by
    unfold shellAddr; omega
  have hstep := mstep_call ce hb hi
    (s := (⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments)) rfl
  have hw : (core.memory.withPerms noHeaderR (inSegsW L.segments)).write64?
      (core.readReg .rsp - 8) (maddr ce b (j + 1)) =
      .ok ((core.memory.write .w64 (core.readReg .rsp - 8) (maddr ce b (j + 1))).withPerms
        noHeaderR (inSegsW L.segments)) := m_strict_write? hwr
  dsimp only [ByteEval.State.withPerms, Core.withPerms] at hstep
  rw [show ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } : Core).readReg .rsp =
      core.readReg .rsp from rfl, hw] at hstep
  rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at hstep
  exact ⟨_, ⟨m_addr_ge64 ce hfit, hstep⟩, rfl⟩

include ce in
private theorem m_safe_ret {b j : Nat} (hb : b < 47)
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j)
    (hterm : (blockAt (shellOf ce.checked) b).terminator = .ret)
    (core : Core) (fl : ByteEval.Flags)
    (hrd : ∀ i < 8, noHeaderR (core.readReg .rsp + UInt64.ofNat i) = true) :
    SafeByteRun ce.checked.bytes L.segments 1 ⟨core, maddr ce b j, fl⟩
      ⟨(core.setReg .rsp (core.readReg .rsp + 8)).withPerms noHeaderR (inSegsW L.segments),
       core.memory.read64 (core.readReg .rsp), fl⟩ := by
  have hm := (shell_valid ce).term b _ (shell_get ce.checked hb)
  rw [hterm] at hm
  have hlt := decodeAt_lt (decodes_some hm)
  have hfit : shellAddr L step ce.checked b j < fileBase + ce.checked.bytes.size := by
    unfold shellAddr; rw [← hsz]; omega
  have hstep := mstep_ret ce hb hterm
    (s := (⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments))
    (by dsimp only [ByteEval.State.withPerms]; rw [hsz])
  have hr : (core.memory.withPerms noHeaderR (inSegsW L.segments)).read64? (core.readReg .rsp) =
      .ok (core.memory.read64 (core.readReg .rsp)) := m_strict_read? hrd
  dsimp only [ByteEval.State.withPerms, Core.withPerms] at hstep
  rw [show ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW L.segments), xmms := core.xmms } : Core).readReg .rsp =
      core.readReg .rsp from rfl, hr] at hstep
  exact ⟨_, ⟨m_addr_ge64 ce hfit, hstep⟩, rfl⟩

include ce in
private theorem m_safe_ifNz_exact {b j : Nat} (hb : b < 47)
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt (shellOf ce.checked) b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : (core.readReg r != 0) = taken)
    (ht : t < 47 := by decide) (hf : f < 47 := by decide) :
    SafeByteRun ce.checked.bytes L.segments (if taken then 2 else 3) ⟨core, maddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments), maddr ce (if taken then t else f) 0,
       ByteEval.aluFlags .and .w64 (core.readReg r) (core.readReg r)⟩ := by
  have hex := exec_test ((⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments))
    r r (Encode.encodeOp { mn := .test, w := .w64, form := .MR } [.reg r, .reg r]).size
  dsimp only [ByteEval.State.withPerms] at hex
  let fl' := ByteEval.aluFlags .and .w64 (core.readReg r) (core.readReg r)
  have h := safe_run_branch (segs := L.segments) (shell_valid ce) (m_offsets_ge64 ce).2.2 (file_fit ce)
    (shell_get ce.checked hb)
    (o := { mn := .test, w := .w64, form := .MR }) (args := [.reg r, .reg r])
    (cond := .ne) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, maddr ce b j, fl⟩) (by rw [hsz]; rfl) (core := core) (fl := fl')
    hex (taken := taken) (by rw [test_ne_self, htk])
  cases taken with
  | true =>
    have heq : UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
        Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat t).toNat)) = maddr ce t 0 := by
      rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)]
      unfold maddr addr; rw [shellAddr_zero]
    have h' : SafeByteRun ce.checked.bytes L.segments 2 ⟨core, maddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW L.segments),
         UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
           Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat t).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact h'
  | false =>
    have heq : UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
        Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat f).toNat)) = maddr ce f 0 := by
      rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)]
      unfold maddr addr; rw [shellAddr_zero]
    have h' : SafeByteRun ce.checked.bytes L.segments 3 ⟨core, maddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW L.segments),
         UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
           Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat f).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact h'

include ce in
private theorem m_safe_ifNz {b j : Nat} (hb : b < 47)
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt (shellOf ce.checked) b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : (core.readReg r != 0) = taken)
    (ht : t < 47 := by decide) (hf : f < 47 := by decide) :
    ∃ fl', SafeByteRun ce.checked.bytes L.segments (if taken then 2 else 3) ⟨core, maddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments), maddr ce (if taken then t else f) 0, fl'⟩ :=
  ⟨_, m_safe_ifNz_exact ce hb hsz hterm core fl htk ht hf⟩

include ce in
private theorem m_safe_cmpI {b j : Nat} (hb : b < 47)
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j)
    {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt (shellOf ce.checked) b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 47 := by decide) (hf : f < 47 := by decide) :
    ∃ fl', SafeByteRun ce.checked.bytes L.segments (if taken then 2 else 3) ⟨core, maddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments), maddr ce (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
  let fl' := cmp.flags (core.withPerms noHeaderR (inSegsW L.segments))
  have hex := exec_compare cmp ((⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments))
    (Encode.encodeOp cmp.row.1 cmp.row.2).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := L.segments) (shell_valid ce) (m_offsets_ge64 ce).2.2 (file_fit ce)
    (shell_get ce.checked hb)
    (o := cmp.row.1) (args := cmp.row.2) (cond := c) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, maddr ce b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := fl') hex (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  cases taken with
  | true =>
    have heq : UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
        Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat t).toNat)) = maddr ce t 0 := by
      rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)]
      unfold maddr addr; rw [shellAddr_zero]
    have h' : SafeByteRun ce.checked.bytes L.segments 2 ⟨core, maddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW L.segments),
         UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
           Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat t).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact ⟨fl', h'⟩
  | false =>
    have heq : UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
        Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat f).toNat)) = maddr ce f 0 := by
      rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)]
      unfold maddr addr; rw [shellAddr_zero]
    have h' : SafeByteRun ce.checked.bytes L.segments 3 ⟨core, maddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW L.segments),
         UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
           Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat f).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact ⟨fl', h'⟩

include ce in
private theorem m_safe_cmpR {b j : Nat} (hb : b < 47)
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j)
    {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt (shellOf ce.checked) b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 47 := by decide) (hf : f < 47 := by decide) :
    ∃ fl', SafeByteRun ce.checked.bytes L.segments (if taken then 2 else 3) ⟨core, maddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments), maddr ce (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .reg s }
  let fl' := cmp.flags (core.withPerms noHeaderR (inSegsW L.segments))
  have hex := exec_compare cmp ((⟨core, maddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW L.segments))
    (Encode.encodeOp cmp.row.1 cmp.row.2).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := L.segments) (shell_valid ce) (m_offsets_ge64 ce).2.2 (file_fit ce)
    (shell_get ce.checked hb)
    (o := cmp.row.1) (args := cmp.row.2) (cond := c) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, maddr ce b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := fl') hex (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  cases taken with
  | true =>
    have heq : UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
        Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat t).toNat)) = maddr ce t 0 := by
      rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)]
      unfold maddr addr; rw [shellAddr_zero]
    have h' : SafeByteRun ce.checked.bytes L.segments 2 ⟨core, maddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW L.segments),
         UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
           Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat t).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact ⟨fl', h'⟩
  | false =>
    have heq : UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
        Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat f).toNat)) = maddr ce f 0 := by
      rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)]
      unfold maddr addr; rw [shellAddr_zero]
    have h' : SafeByteRun ce.checked.bytes L.segments 3 ⟨core, maddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW L.segments),
         UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset +
           Shell.blockOffset (shellOf ce.checked) (UInt32.ofNat f).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact ⟨fl', h'⟩

include ce in
private theorem m_safe_sys {b j : Nat} (hb : b < 47)
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = maddr ce b j)
    (hdoc : Documented s)
    (hbuf : s.core.readReg .rax = 1 →
      ∀ i < (s.core.readReg .rdx).toNat, ¬ HeaderAddr (s.core.readReg .rsi + UInt64.ofNat i)) :
    SafeSysStep ce.checked.bytes s := by
  obtain ⟨-, hsys, -⟩ := msyscall_at ce hb hi hrip
  have hlt1 : (s.rip - fetchBase).toNat + 1 < ce.checked.bytes.size := by
    by_cases h : (s.rip - fetchBase).toNat + 1 < ce.checked.bytes.size
    · exact h
    · exfalso
      have hnone := getElem?_neg ce.checked.bytes ((s.rip - fetchBase).toNat + 1) h
      unfold syscallAt at hsys
      rw [hnone] at hsys
      cases hsys.2
  have hlt0 : shellAddr L step ce.checked b j < fileBase + ce.checked.bytes.size := by
    have hm := (shell_valid ce).instr b _ (shell_get ce.checked hb) j _ hi
    simp only [Shell.instrMatches, Bool.and_eq_true, beq_iff_eq] at hm
    let off := ce.checked.plan.placement.shellOffset + Shell.blockOffset (shellOf ce.checked) b +
        Shell.instrOffset (blockAt (shellOf ce.checked) b) j
    have hlt_off : off < ce.checked.bytes.size := by
      by_cases hlt' : off < ce.checked.bytes.size
      · exact hlt'
      · exfalso
        have hnone := getElem?_neg ce.checked.bytes off hlt'
        have h1 : ce.checked.bytes[off]? = some 15 := hm.1.2
        rw [hnone] at h1
        cases h1
    unfold shellAddr; omega
  exact ⟨by rw [hrip]; exact m_addr_ge64 ce hlt0, hlt1, hsys, hdoc, hbuf⟩

/-! ### Machine Exit, Write Loop, Report, and Confinement -/

include ce in
private theorem m_safe_exit {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, maddr ce 27 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce 27 0, fl⟩ s_img t_img σ := by
  have e1 := m_safe_movI ce (b := 27) (j := 0) (by decide) (r := .rax) (v := 60)
    (by rw [block_exit] <;> rfl) core fl
  have hres : SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce 27 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag e1 heq hr fun s_img' heq' _ _ hr' => by
      have hsys := m_safe_sys ce (b := 27) (j := 1) (by decide) (by rw [block_exit] <;> rfl)
        (s := ⟨(core.setReg .rax 60).withPerms noHeaderR (inSegsW L.segments), maddr ce 27 1, fl⟩)
        rfl (.inr (.inr (.inr rfl))) (fun h => by change (60 : Word) = 1 at h; cases h)
      exact .inl (safeRun_at_exit hag hsys rfl heq' hr')
  exact hres.elim id False.elim

include ce in
private theorem m_safe_write_loop {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (k : Nat) :
    ∀ {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
      {len : Nat},
      (core.readReg .rdx).toNat = len →
      (∀ i < len, ¬ HeaderAddr (core.readReg .rsi + UInt64.ofNat i)) →
      core.readReg .rsp = UInt64.ofNat L.shellTop - 8 →
      core.memory.read64 (UInt64.ofNat L.shellTop - 8) = maddr ce 32 4 →
      HeaderEquiv ⟨core, maddr ce 33 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce 33 0, fl⟩ s_img t_img σ := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro core fl s_img t_img σ len hrdx hbuf hrsp hret heq hr
    by_cases h0 : len = 0
    · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 33) (j := 0) (by decide)
        (by rw [block_write] <;> rfl) (r := .rdx) (v := 0) (c := .eq) (t := 36) (f := 34)
        (by rw [block_write] <;> rfl) core fl (taken := true)
        (by simp [Condition.holds,
          show core.readReg .rdx = 0 from UInt64.toNat_inj.mp (by rw [hrdx, h0]; rfl)])
      have e2 := m_safe_ret ce (b := 36) (j := 0) (by decide)
        (by rw [block_writeRet] <;> rfl) (by rw [block_writeRet] <;> rfl) core f1
        (by rw [hrsp]; exact m_shellTop_sub8_noHeaderR ce)
      rw [hrsp, hret] at e2
      let c2 := core.setReg .rsp (UInt64.ofNat L.shellTop - 8 + 8)
      have e3 := m_safe_movR ce (b := 32) (j := 4) (by decide) (d := .rdi) (r := .r15)
        (by rw [block_report] <;> rfl) c2 f1
      have e4 := m_safe_jmp ce (b := 32) (j := 5) (t := 27) (by decide)
        (by rw [block_report] <;> rfl) (by rw [block_report] <;> rfl) (by decide)
        (c2.setReg .rdi (c2.readReg .r15)) f1
      have hres : SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce 33 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2 ⟫ e3 ⟫ e4) heq hr fun s_img' heq' _ _ hr' =>
          .inl (m_safe_exit ce hag heq' hr')
      exact hres.elim id False.elim
    · have hnz : core.readReg .rdx ≠ 0 := fun h => h0 (by rw [← hrdx, h]; rfl)
      obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 33) (j := 0) (by decide)
        (by rw [block_write] <;> rfl) (r := .rdx) (v := 0) (c := .eq) (t := 36) (f := 34)
        (by rw [block_write] <;> rfl) core fl (taken := false)
        (by simp [Condition.holds, hnz])
      have e2 := m_safe_movI ce (b := 34) (j := 0) (by decide) (r := .rax) (v := 1)
        (by rw [block_writeSys] <;> rfl) core f1
      have hres : SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce 33 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img' heq' _ hle hr' => by
          let c1 := (core.setReg .rax 1).withPerms noHeaderR (inSegsW L.segments)
          have hsys := m_safe_sys ce (b := 34) (j := 1) (by decide) (by rw [block_writeSys] <;> rfl)
            (s := ⟨c1, maddr ce 34 1, f1⟩) rfl (.inr (.inr (.inl rfl)))
            (fun _ i hi => hbuf i (by
              have hrdx1 : c1.readReg .rdx = core.readReg .rdx := rfl
              rw [hrdx1, hrdx] at hi; exact hi))
          exact safeRun_through_sys hag hsys heq' hr' fun k' ev σ' u_core u_img hk' _ hsc heqU _ hrU => by
            obtain ⟨r, rcx, r11, flW, hu, hbd⟩ :
                ∃ r rcx r11 flW,
                  u_core = returned ⟨c1, maddr ce 34 1, f1⟩ r rcx r11 flW ∧
                  (r.toNat < 2 ^ 63 → r.toNat ≤ (c1.readReg .rdx).toNat) := by
              cases hsc with
              | unknown hu =>
                exact absurd hu (hsys.not_unspecified (ExecAgree.refl _) ((HeaderEquiv.refl _).withPerms_right _ _))
              | sys _ _ hsy =>
                cases hsy with
                | prctl h _ => change (1 : Word) = 157 at h; cases h
                | seccomp h _ _ => change (1 : Word) = 317 at h; cases h
                | @write r rcx r11 flW _ hbd => exact ⟨r, rcx, r11, flW, rfl, hbd⟩
                | read h _ _ => change (1 : Word) = 0 at h; cases h
                | other hnd => exact absurd hsys.2.2.2.1 hnd
            subst hu
            have hrip2 : (returned ⟨c1, maddr ce 34 1, f1⟩ r rcx r11 flW).rip = maddr ce 34 2 :=
              (msyscall_at ce (b := 34) (j := 1) (by decide) (by rw [block_writeSys] <;> rfl)
                (s := ⟨c1, maddr ce 34 1, f1⟩) rfl).2.2
            let cW := (returned ⟨c1, maddr ce 34 1, f1⟩ r rcx r11 flW).core
            have hretEq : returned ⟨c1, maddr ce 34 1, f1⟩ r rcx r11 flW = ⟨cW, maddr ce 34 2, flW⟩ := by
              show ByteEval.State.mk cW (maddr ce 34 1 + 2) flW = ⟨cW, maddr ce 34 2, flW⟩
              rw [show maddr ce 34 1 + 2 = maddr ce 34 2 from hrip2]
            rw [hretEq] at heqU ⊢
            by_cases hbad : r.toNat = 0 ∨ 2 ^ 63 ≤ r.toNat
            · obtain ⟨f2, e3⟩ := m_safe_cmpI ce (b := 34) (j := 2) (by decide)
                (by rw [block_writeSys] <;> rfl) (r := .rax) (v := 0) (c := .signedLe) (t := 37) (f := 35)
                (by rw [block_writeSys] <;> rfl) cW flW (taken := true)
                (by rw [signedLe_zero]; exact decide_eq_true hbad)
              have e4 := m_safe_movI ce (b := 37) (j := 0) (by decide) (r := .rdi) (v := 74)
                (by rw [block_writeErr] <;> rfl) cW f2
              have e5 := m_safe_jmp ce (b := 37) (j := 1) (t := 27) (by decide)
                (by rw [block_writeErr] <;> rfl) (by rw [block_writeErr] <;> rfl) (by decide)
                (cW.setReg .rdi 74) f2
              exact safeRun_through_bytes hag (e3 ⟫ e4 ⟫ e5) heqU hrU fun s_img2 heq2 _ _ hr2 =>
                .inl (m_safe_exit ce hag heq2 hr2)
            · have hrPos : 0 < r.toNat ∧ r.toNat < 2 ^ 63 := by omega
              have hrLe : r.toNat ≤ len := by rw [← hrdx]; exact hbd hrPos.2
              obtain ⟨f2, e3⟩ := m_safe_cmpI ce (b := 34) (j := 2) (by decide)
                (by rw [block_writeSys] <;> rfl) (r := .rax) (v := 0) (c := .signedLe) (t := 37) (f := 35)
                (by rw [block_writeSys] <;> rfl) cW flW (taken := false)
                (by rw [signedLe_zero]; exact decide_eq_false hbad)
              obtain ⟨f3, e4⟩ := m_safe_cmpR ce (b := 35) (j := 0) (by decide)
                (by rw [block_writeAdv] <;> rfl) (r := .rax) (s := .rdx) (c := .unsignedGt) (t := 37) (f := 46)
                (by rw [block_writeAdv] <;> rfl) cW f2 (taken := false)
                (by simp [Condition.holds, UInt64.lt_iff_toNat_lt, show cW.readReg .rax = r from rfl,
                  show cW.readReg .rdx = core.readReg .rdx from rfl, hrdx]; omega)
              obtain ⟨f4, e5⟩ := m_safe_alu ce (b := 46) (j := 0) (by decide) (op := .add) (w := .w64)
                (r := .rsi) (src := .reg .rax) (by rw [block_writeStep] <;> rfl) cW f3
              let cA := cW.writeReg .w64 .rsi (AluOp.add.eval (cW.readReg .rsi) (cW.readReg .rax))
              obtain ⟨f5, e6⟩ := m_safe_alu ce (b := 46) (j := 1) (by decide) (op := .sub) (w := .w64)
                (r := .rdx) (src := .reg .rax) (by rw [block_writeStep] <;> rfl) cA f4
              let cB := cA.writeReg .w64 .rdx (AluOp.sub.eval (cA.readReg .rdx) (cA.readReg .rax))
              have e7 := m_safe_jmp ce (b := 46) (j := 2) (t := 33) (by decide)
                (by rw [block_writeStep] <;> rfl) (by rw [block_writeStep] <;> rfl) (by decide) cB f5
              exact safeRun_through_bytes hag (e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7) heqU hrU
                fun s_img2 heq2 _ hle2 hr2 => by
                  have hrdx2 : (cB.readReg .rdx).toNat = len - r.toNat := by
                    show (core.readReg .rdx - r).toNat = _
                    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hrdx]; exact hrLe), hrdx]
                  have hbuf2 : ∀ i < len - r.toNat, ¬ HeaderAddr (cB.readReg .rsi + UInt64.ofNat i) := by
                    intro i hi
                    show ¬ HeaderAddr (core.readReg .rsi + r + UInt64.ofNat i)
                    rw [UInt64.add_assoc, show r + UInt64.ofNat i = UInt64.ofNat (r.toNat + i) from by
                      rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
                    exact hbuf (r.toNat + i) (by omega)
                  have hret2 : (cB.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (UInt64.ofNat L.shellTop - 8) =
                      maddr ce 32 4 :=
                    (Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl)).trans hret
                  exact .inl (ih (k' - (3 + (3 + (1 + (1 + 1))))) (by omega) hrdx2 hbuf2 hrsp hret2 heq2 hr2)
      exact hres.elim id False.elim

include ce in
private theorem m_safe_report {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (f : Machine.Failure) {k : Nat} {core : Core} {fl : ByteEval.Flags}
    {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, maddr ce (Machine.B.message f) 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce (Machine.B.message f) 0, fl⟩ s_img t_img σ := by
  have hb := message_index f
  have hblk := block_message L step (fileBase + ce.checked.plan.placement.dataOffset) f
  let D := fileBase + ce.checked.plan.placement.dataOffset
  have e1 := m_safe_movI ce hb (j := 0) (r := .rsi) (v := (Machine.messageAt D f).1)
    (by rw [hblk] <;> rfl) core fl
  let k1 := core.setReg .rsi (UInt64.ofNat (Machine.messageAt D f).1)
  have e2 := m_safe_movI ce hb (j := 1) (r := .rdx) (v := (Machine.messageAt D f).2)
    (by rw [hblk] <;> rfl) k1 fl
  let k2 := k1.setReg .rdx (UInt64.ofNat (Machine.messageAt D f).2)
  have e3 := m_safe_movI ce hb (j := 2) (r := .r15) (v := f.status)
    (by rw [hblk] <;> rfl) k2 fl
  let k3 := k2.setReg .r15 (UInt64.ofNat f.status)
  have e4 := m_safe_jmp ce hb (j := 3) (t := 32) (by rw [hblk] <;> rfl) (by rw [hblk] <;> rfl) (by decide) k3 fl
  have e5 := m_safe_movI ce (b := 32) (j := 0) (by decide) (r := .r11) (v := L.shellTop)
    (by rw [block_report] <;> rfl) k3 fl
  let k4 := k3.setReg .r11 (UInt64.ofNat L.shellTop)
  have e6 := m_safe_movR ce (b := 32) (j := 1) (by decide) (d := .rsp) (r := .r11)
    (by rw [block_report] <;> rfl) k4 fl
  let k5 := k4.setReg .rsp (k4.readReg .r11)
  have e7 := m_safe_movI ce (b := 32) (j := 2) (by decide) (r := .rdi) (v := 2)
    (by rw [block_report] <;> rfl) k5 fl
  let k6 := k5.setReg .rdi 2
  have hrsp6 : k6.readReg .rsp = UInt64.ofNat L.shellTop := rfl
  have e8 := m_safe_call ce (b := 32) (j := 3) (t := 33) (by decide) (by decide)
    (by rw [block_report] <;> rfl) k6 fl (by rw [hrsp6]; exact m_shellTop_sub8_inStack_w ce)
  have hres : SafeRunResult ce.checked.bytes img L.segments
      ⟨core, maddr ce (Machine.B.message f) 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag (e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8) heq hr
      fun s_img' heq' _ _ hr' => by
        have hlen := message_length_lt ce f
        have hretW : ((k6.memory.write .w64 (k6.readReg .rsp - 8) (maddr ce 32 4)).withPerms
            noHeaderR (inSegsW L.segments)).read64 (UInt64.ofNat L.shellTop - 8) = maddr ce 32 4 := by
          rw [show ((k6.memory.write .w64 (k6.readReg .rsp - 8) (maddr ce 32 4)).withPerms
              noHeaderR (inSegsW L.segments)).read64 (UInt64.ofNat L.shellTop - 8) =
            (k6.memory.write .w64 (UInt64.ofNat L.shellTop - 8) (maddr ce 32 4)).read64 (UInt64.ofNat L.shellTop - 8)
            from Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl), write_read64_same]
        exact .inl (m_safe_write_loop ce hag _ (len := (Machine.messageAt D f).2)
          (toNat_small hlen) (m_message_noHeaderR ce f) rfl hretW heq' hr')
  exact hres.elim id False.elim

include ce in
private theorem m_safe_confine {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, maddr ce 0 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) {P : Prop}
    (hcont : ∀ (c' : Core) (fl' : ByteEval.Flags) (s_img' : ByteEval.State) (k' : Nat) (σ' : List Sys),
      σ = started (fileBase + ce.checked.plan.placement.dataOffset) ++ σ' →
      c'.memory.bytes = core.memory.bytes →
      c'.readReg .rsp = core.readReg .rsp →
      HeaderEquiv ⟨c', maddr ce 2 0, fl'⟩ s_img' →
      (∀ a, OutsideSegments L.segments a → s_img'.core.memory.bytes a = s_img.core.memory.bytes a) →
      Cert.RunN img k' s_img' σ' t_img →
      SafeRunResult ce.checked.bytes img L.segments ⟨c', maddr ce 2 0, fl'⟩ s_img' t_img σ' ∨ P) :
    SafeRunResult ce.checked.bytes img L.segments ⟨core, maddr ce 0 0, fl⟩ s_img t_img σ ∨ P := by
  let D := fileBase + ce.checked.plan.placement.dataOffset
  have e1 := m_safe_movI ce (b := 0) (j := 0) (by decide) (r := .rax) (v := 157) (by rw [block_start] <;> rfl) core fl
  let k1 := core.setReg .rax 157
  have e2 := m_safe_movI ce (b := 0) (j := 1) (by decide) (r := .rdi) (v := 38) (by rw [block_start] <;> rfl) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := m_safe_movI ce (b := 0) (j := 2) (by decide) (r := .rsi) (v := 1) (by rw [block_start] <;> rfl) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := m_safe_movI ce (b := 0) (j := 3) (by decide) (r := .rdx) (v := 0) (by rw [block_start] <;> rfl) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := m_safe_movI ce (b := 0) (j := 4) (by decide) (r := .r10) (v := 0) (by rw [block_start] <;> rfl) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := m_safe_movI ce (b := 0) (j := 5) (by decide) (r := .r8) (v := 0) (by rw [block_start] <;> rfl) k5 fl
  let k6 := k5.setReg .r8 0
  refine safeRun_through_bytes hag (e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6) heq hr fun s_img1 heq1 hk1 _ hr1 => ?_
  have hsys1 := m_safe_sys ce (b := 0) (j := 6) (by decide) (by rw [block_start] <;> rfl)
    (s := ⟨k6.withPerms noHeaderR (inSegsW L.segments), maddr ce 0 6, fl⟩) rfl
    (.inl ⟨rfl, rfl⟩) (fun h => by change (157 : Word) = 1 at h; cases h)
  refine safeRun_through_sys hag hsys1 heq1 hr1 fun k1' ev1 σ1 u_core1 u_img1 _ hσ1 hsc1 heqU1 hbU1 hrU1 => ?_
  obtain ⟨r1, rcx1, r11_1, fl1, rfl, hu1⟩ :
      ∃ r1 rcx1 r11_1 fl1,
        ev1 = .prctl prSetNoNewPrivs 1 r1 ∧
        u_core1 = returned ⟨k6.withPerms noHeaderR (inSegsW L.segments), maddr ce 0 6, fl⟩ r1 rcx1 r11_1 fl1 := by
    cases hsc1 with
    | unknown hu =>
      exact absurd hu (hsys1.not_unspecified (ExecAgree.refl _) ((HeaderEquiv.refl _).withPerms_right _ _))
    | sys _ _ hsy =>
      cases hsy with
      | @prctl r1 rcx1 r11_1 fl1 _ _ => exact ⟨r1, rcx1, r11_1, fl1, rfl, rfl⟩
      | seccomp h _ _ => change (157 : Word) = 317 at h; cases h
      | write h _ => change (157 : Word) = 1 at h; cases h
      | read h _ _ => change (157 : Word) = 0 at h; cases h
      | other hnd => exact absurd hsys1.2.2.2.1 hnd
  subst hu1
  have hrip1 : (returned ⟨k6.withPerms noHeaderR (inSegsW L.segments), maddr ce 0 6, fl⟩ r1 rcx1 r11_1 fl1).rip =
      maddr ce 0 7 :=
    (msyscall_at ce (b := 0) (j := 6) (by decide) (by rw [block_start] <;> rfl)
      (s := ⟨k6.withPerms noHeaderR (inSegsW L.segments), maddr ce 0 6, fl⟩) rfl).2.2
  let cP := (returned ⟨k6.withPerms noHeaderR (inSegsW L.segments), maddr ce 0 6, fl⟩ r1 rcx1 r11_1 fl1).core
  have hret1Eq : returned ⟨k6.withPerms noHeaderR (inSegsW L.segments), maddr ce 0 6, fl⟩ r1 rcx1 r11_1 fl1 =
      ⟨cP, maddr ce 0 7, fl1⟩ := by
    show ByteEval.State.mk cP (maddr ce 0 6 + 2) fl1 = ⟨cP, maddr ce 0 7, fl1⟩
    rw [show maddr ce 0 6 + 2 = maddr ce 0 7 from hrip1]
  rw [hret1Eq] at heqU1 ⊢
  by_cases hr1z : r1 = 0
  · subst hr1z
    obtain ⟨f3, e7⟩ := m_safe_ifNz ce (b := 0) (j := 7) (by decide) (by rw [block_start] <;> rfl)
      (r := .rax) (t := 45) (f := 1) (by rw [block_start] <;> rfl) cP fl1 (taken := false) rfl
    have g1 := m_safe_movI ce (b := 1) (j := 0) (by decide) (r := .rax) (v := 317) (by rw [block_seccomp] <;> rfl) cP f3
    let c1 := cP.setReg .rax 317
    have g2 := m_safe_movI ce (b := 1) (j := 1) (by decide) (r := .rdi) (v := 1) (by rw [block_seccomp] <;> rfl) c1 f3
    let c2 := c1.setReg .rdi 1
    have g3 := m_safe_movI ce (b := 1) (j := 2) (by decide) (r := .rsi) (v := 0) (by rw [block_seccomp] <;> rfl) c2 f3
    let c3 := c2.setReg .rsi 0
    have g4 := m_safe_movI ce (b := 1) (j := 3) (by decide) (r := .rdx) (v := fprogAddr D)
      (by rw [block_seccomp] <;> rfl) c3 f3
    let c4 := c3.setReg .rdx (UInt64.ofNat (fprogAddr D))
    refine safeRun_through_bytes hag (e7 ⟫ g1 ⟫ g2 ⟫ g3 ⟫ g4) heqU1 hrU1 fun s_img2 heq2 hk2 _ hr2 => ?_
    have hsys2 := m_safe_sys ce (b := 1) (j := 4) (by decide) (by rw [block_seccomp] <;> rfl)
      (s := ⟨c4.withPerms noHeaderR (inSegsW L.segments), maddr ce 1 4, f3⟩) rfl
      (.inr (.inl ⟨rfl, rfl, rfl⟩)) (fun h => by change (317 : Word) = 1 at h; cases h)
    refine safeRun_through_sys hag hsys2 heq2 hr2 fun k2' ev2 σ2 u_core2 u_img2 _ hσ2 hsc2 heqU2 hbU2 hrU2 => ?_
    obtain ⟨r2, rcx2, r11_2, fl2, rfl, hu2⟩ :
        ∃ r2 rcx2 r11_2 fl2,
          ev2 = .seccomp seccompSetModeFilter 0 (UInt64.ofNat (fprogAddr D)) r2 ∧
          u_core2 = returned ⟨c4.withPerms noHeaderR (inSegsW L.segments), maddr ce 1 4, f3⟩ r2 rcx2 r11_2 fl2 := by
      cases hsc2 with
      | unknown hu =>
        exact absurd hu (hsys2.not_unspecified (ExecAgree.refl _) ((HeaderEquiv.refl _).withPerms_right _ _))
      | sys _ _ hsy =>
        cases hsy with
        | prctl h _ => change (317 : Word) = 157 at h; cases h
        | @seccomp r2 rcx2 r11_2 fl2 _ _ _ => exact ⟨r2, rcx2, r11_2, fl2, rfl, rfl⟩
        | write h _ => change (317 : Word) = 1 at h; cases h
        | read h _ _ => change (317 : Word) = 0 at h; cases h
        | other hnd => exact absurd hsys2.2.2.2.1 hnd
    subst hu2
    have hrip2 : (returned ⟨c4.withPerms noHeaderR (inSegsW L.segments), maddr ce 1 4, f3⟩ r2 rcx2 r11_2 fl2).rip =
        maddr ce 1 5 :=
      (msyscall_at ce (b := 1) (j := 4) (by decide) (by rw [block_seccomp] <;> rfl)
        (s := ⟨c4.withPerms noHeaderR (inSegsW L.segments), maddr ce 1 4, f3⟩) rfl).2.2
    let cS := (returned ⟨c4.withPerms noHeaderR (inSegsW L.segments), maddr ce 1 4, f3⟩ r2 rcx2 r11_2 fl2).core
    have hret2Eq : returned ⟨c4.withPerms noHeaderR (inSegsW L.segments), maddr ce 1 4, f3⟩ r2 rcx2 r11_2 fl2 =
        ⟨cS, maddr ce 1 5, fl2⟩ := by
      show ByteEval.State.mk cS (maddr ce 1 4 + 2) fl2 = ⟨cS, maddr ce 1 5, fl2⟩
      rw [show maddr ce 1 4 + 2 = maddr ce 1 5 from hrip2]
    rw [hret2Eq] at heqU2 ⊢
    by_cases hr2z : r2 = 0
    · subst hr2z
      obtain ⟨f4, e8⟩ := m_safe_ifNz ce (b := 1) (j := 5) (by decide) (by rw [block_seccomp] <;> rfl)
        (r := .rax) (t := 45) (f := 2) (by rw [block_seccomp] <;> rfl) cS fl2 (taken := false) rfl
      refine safeRun_through_bytes hag e8 heqU2 hrU2 fun s_img3 heq3 hk3 _ hr3 => ?_
      have hσEq : σ = started D ++ σ2 := by rw [hσ1, hσ2]; rfl
      exact hcont (cS.withPerms noHeaderR (inSegsW L.segments)) f4 s_img3 _ σ2 hσEq rfl rfl heq3
        (fun a ha => (hk3 a ha).trans ((congrFun hbU2 a).trans ((hk2 a ha).trans ((congrFun hbU1 a).trans (hk1 a ha)))))
        hr3
    · obtain ⟨f4, e8⟩ := m_safe_ifNz ce (b := 1) (j := 5) (by decide) (by rw [block_seccomp] <;> rfl)
        (r := .rax) (t := 45) (f := 2) (by rw [block_seccomp] <;> rfl) cS fl2 (taken := true)
        (by show (r2 != 0) = true; simp [hr2z])
      exact safeRun_through_bytes hag e8 heqU2 hrU2 fun s_img3 heq3 _ _ hr3 =>
        .inl (m_safe_report ce hag .confine heq3 hr3)
  · obtain ⟨f3, e7⟩ := m_safe_ifNz ce (b := 0) (j := 7) (by decide) (by rw [block_start] <;> rfl)
      (r := .rax) (t := 45) (f := 1) (by rw [block_start] <;> rfl) cP fl1 (taken := true)
      (by show (r1 != 0) = true; simp [hr1z])
    exact safeRun_through_bytes hag e7 heqU1 hrU1 fun s_img2 heq2 _ _ hr2 =>
      .inl (m_safe_report ce hag .confine heq2 hr2)

/-! ### Machine Safe Loop Invariant and Safe Iteration -/

/-- Apart predicate for the machine cursor: outside zero-filled segments AND
outside the 64-byte ELF64 header. -/
private def SafeApart (L : Machine.Layout) (a : Word) : Prop :=
  OutsideSegments L.segments a ∧ ¬ HeaderAddr a

/-- Strengthened `AtLoop` carrying `¬ HeaderAddr` on the argument cursor. -/
private def SafeAtLoop (ce : Machine.Certified L step object) (cfg : Config) (s : ByteEval.State) : Prop :=
  let C : Word := cTop L
  s.rip = addr ce 6 0 ∧
  cfg.state < 2 ^ 64 ∧ s.core.memory.read64 C = UInt64.ofNat cfg.state ∧
  cfg.event < 2 ^ 64 ∧ s.core.memory.read64 (C + 8) = UInt64.ofNat cfg.event ∧
  (∀ a ∈ cfg.args, ∀ b ∈ a, 0 < b ∧ b < 256) ∧
  Cursor s.core.memory (SafeApart L) (s.core.memory.read64 (C + 16)) (s.core.memory.read64 (C + 24)) cfg.args

set_option maxRecDepth 20000 in
include ce in
private theorem m_safe_args {args : List (List Nat)} (hargs : ArgsOk args)
    (core : Core) (fl : ByteEval.Flags)
    (hab : ArgBlock core.memory (core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a)) :
    ∃ m e, SafeByteRun ce.checked.bytes L.segments m ⟨core, maddr ce 2 0, fl⟩ e ∧
      SafeAtLoop ce (Config.initial args) e := by
  obtain ⟨argc, hargc, hrd, hcase, hnull, hstr, hwords, hbytes⟩ := hab
  have hrsp0 : ∀ i < 8, noHeaderR (core.readReg .rsp + UInt64.ofNat i) = true := fun i hi => by
    rw [noHeaderR_true_iff]
    simpa [Nat.mul_zero, Nat.zero_add] using (hwords 0 (Nat.zero_le _) i hi).2.2
  have e1 := m_safe_load64 ce (b := 2) (j := 0) (by decide) (r := .rbx) (A := SB.at_ .rsp)
    (by rw [block_args] <;> rfl) core fl (a := core.readReg .rsp)
    (by rw [eval_at core .rsp (by decide), add_zero']) hrsp0
  let k1 := core.setReg .rbx (core.memory.read64 (core.readReg .rsp))
  have e2 := m_safe_lea ce (b := 2) (j := 1) (by decide) (d := .r12) (a := SB.at_ .rsp 8)
    (by rw [block_args] <;> rfl) k1 fl
  let k2 := k1.setReg .r12 ((SB.at_ .rsp 8).eval k1)
  have hr12 : k2.readReg .r12 = core.readReg .rsp + UInt64.ofNat 8 := eval_at k1 .rsp (by decide)
  have e3 := m_safe_movI ce (b := 2) (j := 2) (by decide) (r := .r10) (v := L.callTop)
    (by rw [block_args] <;> rfl) k2 fl
  let k3 := k2.setReg .r10 (UInt64.ofNat L.callTop)
  have hrbx : k3.readReg .rbx = UInt64.ofNat argc := hrd
  have hpre := e1 ⟫ e2 ⟫ e3
  have hsetup : ∀ (c : Core) (fls : ByteEval.Flags), c.readReg .r10 = cTop L →
      ∃ c' : Core, SafeByteRun ce.checked.bytes L.segments 5 ⟨c, maddr ce 5 0, fls⟩
        ⟨c'.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 0, fls⟩ ∧
        c'.memory = c.memory.write .w64 (cTop L + UInt64.ofNat 0) (UInt64.ofNat 0) := fun c fls h10 => by
    have s1 := m_safe_movI ce (b := 5) (j := 0) (by decide) (r := .rax) (v := 0) (by rw [block_setup] <;> rfl) c fls
    let c1 := c.setReg .rax 0
    have s2 := m_safe_store64 ce (b := 5) (j := 1) (by decide) (A := SB.at_ .r10) (r := .rax)
      (by rw [block_setup] <;> rfl) c1 fls (a := cTop L + UInt64.ofNat 0)
      (by rw [eval_at c1 .r10 (by decide), show c1.readReg .r10 = cTop L from h10])
      (m_cTop_write_ok ce (k := 0) (w := .w64) (by decide))
    let c2 : Core := { c1 with memory := c1.memory.write .w64 (cTop L + UInt64.ofNat 0) (c1.readReg .rax) }
    have s3 := m_safe_movI ce (b := 5) (j := 2) (by decide) (r := .r11) (v := L.shellTop) (by rw [block_setup] <;> rfl) c2 fls
    let c3 := c2.setReg .r11 (UInt64.ofNat L.shellTop)
    have s4 := m_safe_movR ce (b := 5) (j := 3) (by decide) (d := .rsp) (r := .r11) (by rw [block_setup] <;> rfl) c3 fls
    let c4 := c3.setReg .rsp (c3.readReg .r11)
    have s5 := m_safe_jmp ce (b := 5) (j := 4) (t := 6) (by decide)
      (by rw [block_setup] <;> rfl) (by rw [block_setup] <;> rfl) (by decide) c4 fls
    exact ⟨c4, s1 ⟫ s2 ⟫ s3 ⟫ s4 ⟫ s5, rfl⟩
  by_cases h0 : argc = 0
  · have hnil : args = [] := by rcases hcase with h | h; exact h.2; omega
    subst hnil
    obtain ⟨f4, e4⟩ := m_safe_cmpI ce (b := 2) (j := 3) (by decide) (by rw [block_args] <;> rfl)
      (r := .rbx) (v := 0) (c := .eq) (t := 3) (f := 4) (by rw [block_args] <;> rfl) k3 fl (taken := true)
      (by simp [Condition.holds, hrbx, h0])
    have e5 := m_safe_store64 ce (b := 3) (j := 0) (by decide) (A := SB.at_ .r10 16) (r := .r12)
      (by rw [block_argsNone] <;> rfl) k3 f4 (a := cTop L + UInt64.ofNat 16) (eval_at k3 .r10 (by decide))
      (m_cTop_write_ok ce (k := 16) (w := .w64) (by decide))
    let k5 : Core := { k3 with memory := k3.memory.write .w64 (cTop L + UInt64.ofNat 16) (k3.readReg .r12) }
    have e6 := m_safe_movI ce (b := 3) (j := 1) (by decide) (r := .rax) (v := 0) (by rw [block_argsNone] <;> rfl) k5 f4
    let k6 := k5.setReg .rax 0
    have e7 := m_safe_store64 ce (b := 3) (j := 2) (by decide) (A := SB.at_ .r10 8) (r := .rax)
      (by rw [block_argsNone] <;> rfl) k6 f4 (a := cTop L + UInt64.ofNat 8) (eval_at k6 .r10 (by decide))
      (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
    let k7 : Core := { k6 with memory := k6.memory.write .w64 (cTop L + UInt64.ofNat 8) (k6.readReg .rax) }
    have e8 := m_safe_jmp ce (b := 3) (j := 3) (t := 5) (by decide)
      (by rw [block_argsNone] <;> rfl) (by rw [block_argsNone] <;> rfl) (by decide) k7 f4
    obtain ⟨k8, e9, hm8⟩ := hsetup k7 f4 rfl
    refine ⟨_, _, hpre ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8 ⟫ e9, ?_⟩
    have hM : ∀ x, OutsideSegments L.segments x → k8.memory.bytes x = core.memory.bytes x := fun x hx => by
      rw [hm8]
      show (((core.memory.write .w64 (cTop L + UInt64.ofNat 16) _).write .w64 (cTop L + UInt64.ofNat 8) _).write .w64
        (cTop L + UInt64.ofNat 0) _).bytes x = _
      rw [out_low ce 0 (by decide) _ hx, out_low ce 8 (by decide) _ hx, cursor_store_out ce (by decide) (by decide) _ hx]
    have hs1 : ∀ b < 8, SafeApart L (core.readReg .rsp + UInt64.ofNat 8 + UInt64.ofNat b) := fun b hb => by
      rw [slot_add]; have h := hwords 1 (by omega) b hb; exact ⟨h.1, h.2.2⟩
    have hk7 : k7.memory = (core.memory.write .w64 (cTop L + UInt64.ofNat 16) (core.readReg .rsp + UInt64.ofNat 8)).write
        .w64 (cTop L + UInt64.ofNat 8) (UInt64.ofNat 0) := by
      show (k3.memory.write .w64 _ (k3.readReg .r12)).write .w64 _ (k6.readReg .rax) = _
      rw [show k3.readReg .r12 = core.readReg .rsp + UInt64.ofNat 8 from hr12]; rfl
    refine ⟨rfl, by decide, ?_, by decide, ?_, fun a ha => by simp [Config.initial] at ha, ?_⟩
    · change (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = UInt64.ofNat 0
      rw [show (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = k8.memory.read64 (cTop L) from
        Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl), hm8, add_zero', write_read64_same]
    · change (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) = UInt64.ofNat 0
      rw [show (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) =
          k8.memory.read64 (cTop L + UInt64.ofNat 8) from Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl),
        hm8, hk7, cword_apart ce (k := 8) (k' := 0) (by decide) (by decide) (.inr (by decide)), write_read64_same]
    · have h16 : (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) =
          core.readReg .rsp + UInt64.ofNat 8 := by
        rw [show (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) =
            k8.memory.read64 (cTop L + UInt64.ofNat 16) from Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl),
          hm8, hk7, cword_apart ce (k := 16) (k' := 0) (by decide) (by decide) (.inr (by decide)),
          cword_apart ce (k := 16) (k' := 8) (by decide) (by decide) (.inr (by decide)), write_read64_same]
      show Cursor (k8.memory.withPerms noHeaderR (inSegsW L.segments)) (SafeApart L)
        ((k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16)) _ []
      rw [h16]; rw [h0] at hnull
      exact .done (by
        rw [show (k8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (core.readReg .rsp + UInt64.ofNat 8) =
            k8.memory.read64 (core.readReg .rsp + UInt64.ofNat 8) from Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl),
          read64_congr (apart := SafeApart L) (fun x hx => hM x hx.1) hs1]
        exact hnull) hs1
  · have hlen : argc = args.length + 1 := by rcases hcase with h | h; exact absurd h.1 h0; exact h
    obtain ⟨f4, e4⟩ := m_safe_cmpI ce (b := 2) (j := 3) (by decide) (by rw [block_args] <;> rfl)
      (r := .rbx) (v := 0) (c := .eq) (t := 3) (f := 4) (by rw [block_args] <;> rfl) k3 fl (taken := false)
      (by simp [Condition.holds, hrbx]
          intro he; exact h0 (by have := congrArg UInt64.toNat he; rw [toNat_small (by omega)] at this; exact this))
    have e5 := m_safe_movR ce (b := 4) (j := 0) (by decide) (d := .rax) (r := .rbx) (by rw [block_argsSome] <;> rfl) k3 f4
    let k5 := k3.setReg .rax (k3.readReg .rbx)
    obtain ⟨f6, e6⟩ := m_safe_alu ce (b := 4) (j := 1) (by decide) (op := .sub) (w := .w64)
      (r := .rax) (src := .imm (UInt32.ofNat 1)) (by rw [block_argsSome] <;> rfl) k5 f4
    let k6 := k5.writeReg .w64 .rax (AluOp.sub.eval (k5.readReg .rax) ((AluSource.imm (UInt32.ofNat 1)).eval k5))
    have hrax6 : k6.readReg .rax = UInt64.ofNat args.length := by
      show k3.readReg .rbx - signExtend32 (UInt32.ofNat 1) = _
      rw [hrbx, show signExtend32 (UInt32.ofNat 1) = UInt64.ofNat 1 by decide, hlen]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega),
        toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]
      omega
    have e7 := m_safe_store64 ce (b := 4) (j := 2) (by decide) (A := SB.at_ .r10 8) (r := .rax)
      (by rw [block_argsSome] <;> rfl) k6 f6 (a := cTop L + UInt64.ofNat 8) (eval_at k6 .r10 (by decide))
      (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
    let k7 : Core := { k6 with memory := k6.memory.write .w64 (cTop L + UInt64.ofNat 8) (k6.readReg .rax) }
    obtain ⟨f8, e8⟩ := m_safe_alu ce (b := 4) (j := 3) (by decide) (op := .add) (w := .w64)
      (r := .r12) (src := .imm (UInt32.ofNat 8)) (by rw [block_argsSome] <;> rfl) k7 f6
    let k8 := k7.writeReg .w64 .r12 (AluOp.add.eval (k7.readReg .r12) ((AluSource.imm (UInt32.ofNat 8)).eval k7))
    have hr8 : k8.readReg .r12 = core.readReg .rsp + UInt64.ofNat (8 * (0 + 2)) := by
      show k2.readReg .r12 + signExtend32 (UInt32.ofNat 8) = _
      rw [hr12, show signExtend32 (UInt32.ofNat 8) = UInt64.ofNat 8 by decide, slot_add]
    have e9 := m_safe_store64 ce (b := 4) (j := 4) (by decide) (A := SB.at_ .r10 16) (r := .r12)
      (by rw [block_argsSome] <;> rfl) k8 f8 (a := cTop L + UInt64.ofNat 16) (eval_at k8 .r10 (by decide))
      (m_cTop_write_ok ce (k := 16) (w := .w64) (by decide))
    let k9 : Core := { k8 with memory := k8.memory.write .w64 (cTop L + UInt64.ofNat 16) (k8.readReg .r12) }
    have hr12_nh : ∀ i < 8, noHeaderR (k9.readReg .r12 + UInt64.ofNat i) = true := fun i hi => by
      rw [show k9.readReg .r12 = core.readReg .rsp + UInt64.ofNat (8 * (0 + 2)) from hr8, slot_add, noHeaderR_true_iff]
      exact (hwords 2 (by omega) i hi).2.2
    have e10 := m_safe_load64 ce (b := 4) (j := 5) (by decide) (r := .rcx) (A := SB.at_ .r12)
      (by rw [block_argsSome] <;> rfl) k9 f8 (a := k9.readReg .r12)
      (by rw [eval_at k9 .r12 (by decide), add_zero']) hr12_nh
    let k10 := k9.setReg .rcx (k9.memory.read64 (k9.readReg .r12))
    have e11 := m_safe_store64 ce (b := 4) (j := 6) (by decide) (A := SB.at_ .r10 24) (r := .rcx)
      (by rw [block_argsSome] <;> rfl) k10 f8 (a := cTop L + UInt64.ofNat 24) (eval_at k10 .r10 (by decide))
      (m_cTop_write_ok ce (k := 24) (w := .w64) (by decide))
    let k11 : Core := { k10 with memory := k10.memory.write .w64 (cTop L + UInt64.ofNat 24) (k10.readReg .rcx) }
    have e12 := m_safe_jmp ce (b := 4) (j := 7) (t := 5) (by decide)
      (by rw [block_argsSome] <;> rfl) (by rw [block_argsSome] <;> rfl) (by decide) k11 f8
    obtain ⟨k12, e13, hm12⟩ := hsetup k11 f8 rfl
    refine ⟨_, _, hpre ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8 ⟫ e9 ⟫ e10 ⟫ e11 ⟫ e12 ⟫ e13, ?_⟩
    let m2 := (core.memory.write .w64 (cTop L + UInt64.ofNat 8) (UInt64.ofNat args.length)).write .w64
      (cTop L + UInt64.ofNat 16) (core.readReg .rsp + UInt64.ofNat (8 * (0 + 2)))
    have hm2 : ∀ x, OutsideSegments L.segments x → m2.bytes x = core.memory.bytes x := fun x hx => by
      show ((core.memory.write .w64 (cTop L + UInt64.ofNat 8) _).write .w64 (cTop L + UInt64.ofNat 16) _).bytes x = _
      rw [cursor_store_out ce (by decide) (by decide) _ hx, out_low ce 8 (by decide) _ hx]
    have hk9 : k9.memory = m2 := by
      show (core.memory.write .w64 (cTop L + UInt64.ofNat 8) (k6.readReg .rax)).write .w64 _ (k8.readReg .r12) = _
      rw [hrax6, hr8]
    have hs2 : ∀ b < 8, OutsideSegments L.segments (core.readReg .rsp + UInt64.ofNat (8 * (0 + 2)) + UInt64.ofNat b) :=
      fun b hb => by rw [slot_add]; exact (hwords 2 (by omega) b hb).1
    have hmem12 : k12.memory = ((m2.write .w64 (cTop L + UInt64.ofNat 24)
        (core.memory.read64 (core.readReg .rsp + UInt64.ofNat (8 * (0 + 2))))).write .w64 (cTop L + UInt64.ofNat 0)
        (UInt64.ofNat 0)) := by
      rw [hm12]
      show ((k9.memory.write .w64 _ (k9.memory.read64 (k9.readReg .r12))).write .w64 _ _) = _
      rw [hk9, show k9.readReg .r12 = core.readReg .rsp + UInt64.ofNat (8 * (0 + 2)) from hr8, read64_congr hm2 hs2]
    have hM : ∀ x, OutsideSegments L.segments x → k12.memory.bytes x = core.memory.bytes x := fun x hx => by
      rw [hmem12, out_low ce 0 (by decide) _ hx, cursor_store_out ce (by decide) (by decide) _ hx]
      exact hm2 x hx
    have hcur := cursor_of_block (m := core.memory) (sp := core.readReg .rsp) (args := args)
      (apart := SafeApart L) (by rw [show 8 * (args.length + 2) = 8 * (argc + 1) by omega]; exact hnull)
      hstr (fun i hi b hb => let h := hwords i (by omega) b hb; ⟨h.1, h.2.2⟩)
      (fun i a ha j hj => let h := hbytes i a ha j hj; ⟨h.1, h.2.2⟩) args.length 0 (by omega)
    rw [List.drop_zero] at hcur
    have hrp : ∀ a, (k12.memory.withPerms noHeaderR (inSegsW L.segments)).read64 a = k12.memory.read64 a := fun a =>
      Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl)
    refine ⟨rfl, by show (0 : Nat) < 2 ^ 64; decide, ?_, by show args.length < 2 ^ 64; omega, ?_, hargs, ?_⟩
    · change (k12.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = UInt64.ofNat 0
      rw [hrp, hmem12, add_zero', write_read64_same]
    · change (k12.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) = UInt64.ofNat args.length
      rw [hrp, hmem12, cword_apart ce (k := 8) (k' := 0) (by decide) (by decide) (.inr (by decide)),
        cword_apart ce (k := 8) (k' := 24) (by decide) (by decide) (.inl (by decide)),
        cword_apart ce (k := 8) (k' := 16) (by decide) (by decide) (.inl (by decide)), write_read64_same]
    · show Cursor (k12.memory.withPerms noHeaderR (inSegsW L.segments)) (SafeApart L)
        ((k12.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16))
        ((k12.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24)) args
      rw [hrp, hrp, hmem12, cword_apart ce (k := 16) (k' := 0) (by decide) (by decide) (.inr (by decide)),
        cword_apart ce (k := 16) (k' := 24) (by decide) (by decide) (.inl (by decide)), write_read64_same,
        cword_apart ce (k := 24) (k' := 0) (by decide) (by decide) (.inr (by decide)), write_read64_same]
      have hc := Cursor.congr (m' := k12.memory.withPerms noHeaderR (inSegsW L.segments))
        (fun x hx => hM x hx.1) hcur
      rw [hmem12] at hc
      exact hc

set_option maxRecDepth 20000 in
include ce in
private theorem m_safe_head {s : ByteEval.State} (hrip : s.rip = maddr ce 6 0) :
    ∃ s₀, SafeByteRun ce.checked.bytes L.segments 11 s s₀ ∧
      64 ≤ (s₀.rip - fetchBase).toNat ∧
      s₀.core.memory.bytes = (s.core.memory.write .w64 (UInt64.ofNat L.regionStart + UInt64.ofNat 16) (UInt64.ofNat L.budget)).bytes ∧
      AtCall ce.checked.bytes object Rt.Procs.initSymbol (initDriverOf L ce s₀)
        [(initDriverOf L ce s₀).size, (initDriverOf L ce s₀).budget] (initDriverOf L ce s₀).initBytes s₀ := by
  obtain ⟨core, rip, fl⟩ := s
  change rip = maddr ce 6 0 at hrip; subst hrip
  let R : Word := UInt64.ofNat L.regionStart
  let B : Word := UInt64.ofNat L.budget
  have e1 := m_safe_movI ce (b := 6) (j := 0) (by decide) (r := .r14) (v := L.regionStart) (by rw [block_loop] <;> rfl) core fl
  let k1 := core.setReg .r14 R
  have e2 := m_safe_movI ce (b := 6) (j := 1) (by decide) (r := .rax) (v := L.budget) (by rw [block_loop] <;> rfl) k1 fl
  let k2 := k1.setReg .rax B
  have e3 := m_safe_store64 ce (b := 6) (j := 2) (by decide) (A := SB.at_ .r14 16) (r := .rax)
    (by rw [block_loop] <;> rfl) k2 fl (a := R + UInt64.ofNat 16) (eval_at k2 .r14 (by decide))
    (m_region16_inRegion_w ce)
  let k3 : Core := { k2 with memory := k2.memory.write .w64 (R + UInt64.ofNat 16) B }
  have e4 := m_safe_movR ce (b := 6) (j := 3) (by decide) (d := .rdi) (r := .r14) (by rw [block_loop] <;> rfl) k3 fl
  let k4 := k3.setReg .rdi (k3.readReg .r14)
  have e5 := m_safe_movI ce (b := 6) (j := 4) (by decide) (r := .rsi) (v := L.region) (by rw [block_loop] <;> rfl) k4 fl
  let k5 := k4.setReg .rsi (UInt64.ofNat L.region)
  have e6 := m_safe_movI ce (b := 6) (j := 5) (by decide) (r := .rdx) (v := L.budget) (by rw [block_loop] <;> rfl) k5 fl
  let k6 := k5.setReg .rdx B
  have e7 := m_safe_movI ce (b := 6) (j := 6) (by decide) (r := .rcx) (v := 0) (by rw [block_loop] <;> rfl) k6 fl
  let k7 := k6.setReg .rcx 0
  have e8 := m_safe_movI ce (b := 6) (j := 7) (by decide) (r := .r8) (v := 0) (by rw [block_loop] <;> rfl) k7 fl
  let k8 := k7.setReg .r8 0
  have e9 := m_safe_movI ce (b := 6) (j := 8) (by decide) (r := .r9) (v := 0) (by rw [block_loop] <;> rfl) k8 fl
  let k9 := k8.setReg .r9 0
  have e10 := m_safe_movI ce (b := 6) (j := 9) (by decide) (r := .r11) (v := L.callTop) (by rw [block_loop] <;> rfl) k9 fl
  let k10 := k9.setReg .r11 (cTop L)
  have e11 := m_safe_movR ce (b := 6) (j := 10) (by decide) (d := .rsp) (r := .r11) (by rw [block_loop] <;> rfl) k10 fl
  let k11 := k10.setReg .rsp (k10.readReg .r11)
  let s₀ : ByteEval.State := ⟨k11.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 11, fl⟩
  have hfit11 : shellAddr L step ce.checked 6 11 < fileBase + ce.checked.bytes.size := by
    have hm := (shell_valid ce).instr 6 _ (shell_get ce.checked (by decide)) 11 (.callExport initSymbol) (by rw [block_loop] <;> rfl)
    simp only [Shell.instrMatches] at hm
    split at hm
    · simp only [Bool.and_eq_true] at hm
      have hlt := decodeAt_lt (decodes_some hm.2)
      unfold shellAddr; omega
    · cases hm
  refine ⟨s₀, e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8 ⟫ e9 ⟫ e10 ⟫ e11, m_addr_ge64 ce hfit11, rfl,
    mcallsTo ce (b := 6) (j := 11) (by decide) (name := initSymbol) (by rw [block_loop] <;> rfl) (s := s₀) rfl,
    ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact (next_addr (p := shellOf ce.checked) (origin := ce.checked.plan.placement.shellOffset) (b := 6)
      (j := 11) (i := .callExport initSymbol)
      (by show (blockAt (shellOf ce.checked) 6).instructions[11]? = _; rw [block_loop]; rfl)).symm
  · intro r hr
    cases r <;> simp [s₀, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, Core.withPerms, Core.readReg, Core.setReg,
      Registers.set, Driver.core, Driver.regs, initDriverOf, Machine.Layout.driverWith, R, B] at hr ⊢
  · exact (sp_add8 ce (shellAddr L step ce.checked Machine.B.loop 12) s₀.core.memory.bytes).symm
  · show s₀.core.memory.bytes = ((⟨s₀.core.memory.bytes, fun _ => true, fun _ => true⟩ : Memory).write .w64
      ((initDriverOf L ce s₀).ctx - 48) (initDriverOf L ce s₀).budget).bytes
    rw [ctx_sub ce s₀]
    exact (write_twice_bytes core.memory _ _ _ _).symm

include ce in
private theorem m_safe_back {b j b' : Nat} (hb : b < 47) (hb' : b' < 47)
    (hi : (blockAt (shellOf ce.checked) b).instructions[j]? = some (SB.mI .r11 L.callTop))
    (hsz : (blockAt (shellOf ce.checked) b).instructions.size = j + 1)
    (ht : (blockAt (shellOf ce.checked) b).terminator = SB.cmpR .rsp .r11 .ne 42 b')
    (hblk : blockAt (shellOf ce.checked) b' = ⟨#[SB.mI .r11 L.shellTop, SB.mR .rsp .r11], SB.ifNz .rax 28 (b' + 1)⟩)
    {s : ByteEval.State} (hrip : s.rip = maddr ce b j) (hrsp : s.core.readReg .rsp = cTop L) :
    ∃ fl', SafeByteRun ce.checked.bytes L.segments 6 s
      ⟨(((s.core.setReg .r11 (cTop L)).setReg .r11 (UInt64.ofNat L.shellTop)).setReg .rsp
          (UInt64.ofNat L.shellTop)).withPerms noHeaderR (inSegsW L.segments),
       maddr ce b' 2, fl'⟩ := by
  obtain ⟨core, rip, fl⟩ := s
  change rip = maddr ce b j at hrip; subst hrip
  have e1 := m_safe_movI ce hb hi core fl
  let k1 := core.setReg .r11 (cTop L)
  obtain ⟨f2, e2⟩ := m_safe_cmpR ce hb hsz (r := .rsp) (s := .r11) (c := .ne) (t := 42) (f := b')
    ht k1 fl (taken := false) (by simp [Condition.holds, show k1.readReg .rsp = cTop L from hrsp, show k1.readReg .r11 = cTop L from rfl])
    (by decide) hb'
  have e3 := m_safe_movI ce hb' (j := 0) (r := .r11) (v := L.shellTop) (by rw [hblk] <;> rfl) k1 f2
  let k3 := k1.setReg .r11 (UInt64.ofNat L.shellTop)
  have e4 := m_safe_movR ce hb' (j := 1) (d := .rsp) (r := .r11) (by rw [hblk] <;> rfl) k3 f2
  exact ⟨f2, e1 ⟫ e2 ⟫ e3 ⟫ e4⟩

set_option maxRecDepth 20000 in
include ce in
private theorem m_safe_glue {state event : Nat} {s₀ : ByteEval.State} {xmms : XMMRegisters}
    (hst : wordOf (initDriverOf L ce s₀).initBytes (cTop L) = UInt64.ofNat state ∧
      wordOf (initDriverOf L ce s₀).initBytes (cTop L + 8) = UInt64.ofNat event)
    (s₁ : ByteEval.State) (hret : Returned (initDriverOf L ce s₀) (initDriverOf L ce s₀).initBytes 0 s₁)
    (hxmms : s₁.core.xmms = xmms) :
    ∃ s₂, SafeByteRun ce.checked.bytes L.segments glueSteps s₁ s₂ ∧
      64 ≤ (s₂.rip - fetchBase).toNat ∧
      AtCall ce.checked.bytes object step ((initDriverOf L ce s₀).withSite (stepSite L ce s₀ xmms))
        ([state, event].map UInt64.ofNat) s₁.core.memory.bytes s₂ := by
  have hC := sp_add8 ce (shellAddr L step ce.checked Machine.B.loop 12) s₀.core.memory.bytes
  have hrsp1 : s₁.core.readReg .rsp = cTop L := hret.rsp.trans hC
  obtain ⟨f1, eb⟩ := m_safe_back ce (b := 6) (j := 12) (b' := 7) (by decide) (by decide)
    (by rw [block_loop] <;> rfl) (by rw [block_loop] <;> rfl) (by rw [block_loop] <;> rfl)
    (block_initBack L step _) hret.rip hrsp1
  let c1 := ((s₁.core.setReg .r11 (cTop L)).setReg .r11 (UInt64.ofNat L.shellTop)).setReg .rsp (UInt64.ofNat L.shellTop)
  let f2 := ByteEval.aluFlags .and .w64 (c1.readReg .rax) (c1.readReg .rax)
  have ez := m_safe_ifNz_exact ce (b := 7) (j := 2) (by decide) (by rw [block_initBack] <;> rfl)
    (r := .rax) (t := 28) (f := 8) (by rw [block_initBack] <;> rfl) c1 f1 (taken := false)
    (by show (s₁.core.readReg .rax != 0) = false; rw [hret.rax]; rfl)
  have e1 := m_safe_movI ce (b := 8) (j := 0) (by decide) (r := .r10) (v := L.callTop) (by rw [block_callStep] <;> rfl) c1 f2
  let k1 := c1.setReg .r10 (cTop L)
  have e2 := m_safe_load64 ce (b := 8) (j := 1) (by decide) (r := .rsi) (A := SB.at_ .r10)
    (by rw [block_callStep] <;> rfl) k1 f2 (a := cTop L + UInt64.ofNat 0) (eval_at k1 .r10 (by decide))
    (m_cTop_read_ok ce (k := 0) (w := .w64) (by decide))
  let k2 := k1.setReg .rsi (k1.memory.read64 (cTop L + UInt64.ofNat 0))
  have e3 := m_safe_load64 ce (b := 8) (j := 2) (by decide) (r := .rdx) (A := SB.at_ .r10 8)
    (by rw [block_callStep] <;> rfl) k2 f2 (a := cTop L + UInt64.ofNat 8) (eval_at k2 .r10 (by decide))
    (m_cTop_read_ok ce (k := 8) (w := .w64) (by decide))
  let k3 := k2.setReg .rdx (k2.memory.read64 (cTop L + UInt64.ofNat 8))
  have e4 := m_safe_movI ce (b := 8) (j := 3) (by decide) (r := .rdi) (v := L.regionStart) (by rw [block_callStep] <;> rfl) k3 f2
  let k4 := k3.setReg .rdi (UInt64.ofNat L.regionStart)
  have e5 := m_safe_movI ce (b := 8) (j := 4) (by decide) (r := .rcx) (v := 0) (by rw [block_callStep] <;> rfl) k4 f2
  let k5 := k4.setReg .rcx 0
  have e6 := m_safe_movI ce (b := 8) (j := 5) (by decide) (r := .r8) (v := 0) (by rw [block_callStep] <;> rfl) k5 f2
  let k6 := k5.setReg .r8 0
  have e7 := m_safe_movI ce (b := 8) (j := 6) (by decide) (r := .r9) (v := 0) (by rw [block_callStep] <;> rfl) k6 f2
  let k7 := k6.setReg .r9 0
  have e8 := m_safe_movI ce (b := 8) (j := 7) (by decide) (r := .r11) (v := L.callTop) (by rw [block_callStep] <;> rfl) k7 f2
  let k8 := k7.setReg .r11 (cTop L)
  have e9 := m_safe_movR ce (b := 8) (j := 8) (by decide) (d := .rsp) (r := .r11) (by rw [block_callStep] <;> rfl) k8 f2
  let k9 := k8.setReg .rsp (k8.readReg .r11)
  let s₂ : ByteEval.State := ⟨k9.withPerms noHeaderR (inSegsW L.segments), maddr ce 8 9, f2⟩
  have hfit9 : shellAddr L step ce.checked 8 9 < fileBase + ce.checked.bytes.size := by
    have hm := (shell_valid ce).instr 8 _ (shell_get ce.checked (by decide)) 9 (.callExport step) (by rw [block_callStep] <;> rfl)
    simp only [Shell.instrMatches] at hm
    split at hm
    · simp only [Bool.and_eq_true] at hm
      have hlt := decodeAt_lt (decodes_some hm.2)
      unfold shellAddr; omega
    · cases hm
  have hv1 : s₁.core.memory.read64 (cTop L) = UInt64.ofNat state := by
    have heqM : s₁.core.memory.read64 (cTop L) = wordOf (initDriverOf L ce s₀).initBytes (cTop L) :=
      Memory.readLittle_congr _ _ _ _ (fun i hi => by
        have hi' : i < 8 := hi
        exact hret.frame (cTop L + UInt64.ofNat i)
          (scratch_unmapped ce (shellAddr L step ce.checked Machine.B.loop 12) s₀.core.memory.bytes (by omega)))
    exact heqM.trans hst.1
  have hv2 : s₁.core.memory.read64 (cTop L + 8) = UInt64.ofNat event := by
    have heqM : s₁.core.memory.read64 (cTop L + 8) = wordOf (initDriverOf L ce s₀).initBytes (cTop L + 8) :=
      Memory.readLittle_congr _ _ _ _ (fun i hi => by
        have hi' : i < 8 := hi
        have h := hret.frame (cTop L + UInt64.ofNat (8 + i))
          (scratch_unmapped ce (shellAddr L step ce.checked Machine.B.loop 12) s₀.core.memory.bytes (by omega))
        show s₁.core.memory.bytes (cTop L + UInt64.ofNat 8 + UInt64.ofNat i) =
            (initDriverOf L ce s₀).initBytes (cTop L + UInt64.ofNat 8 + UInt64.ofNat i)
        rw [UInt64.add_assoc, ← UInt64.ofNat_add]; exact h)
    exact heqM.trans hst.2
  have hf2eq : f2 = ByteEval.aluFlags .and .w64 0 0 := by
    show ByteEval.aluFlags .and .w64 (s₁.core.readReg .rax) (s₁.core.readReg .rax) = _
    rw [hret.rax]
  refine ⟨s₂, eb ⟫ ez ⟫ e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8 ⟫ e9, m_addr_ge64 ce hfit9,
    ?_, ?_, ?_, ?_, rfl, hf2eq, hxmms⟩
  · exact mcallsTo ce (b := 8) (j := 9) (by decide) (name := step) (by rw [block_callStep] <;> rfl) (s := s₂) rfl
  · exact (next_addr (p := shellOf ce.checked) (origin := ce.checked.plan.placement.shellOffset) (b := 8)
      (j := 9) (i := .callExport step)
      (by show (blockAt (shellOf ce.checked) 8).instructions[9]? = _; rw [block_callStep]; rfl)).symm
  · intro r hr'
    have h1 : s₁.core.registers .rbx = s₀.core.registers .rbx := hret.saved .rbx (by simp [SysV.calleeSaved])
    have h2 : s₁.core.registers .rbp = s₀.core.registers .rbp := hret.saved .rbp (by simp [SysV.calleeSaved])
    have h3 : s₁.core.registers .r12 = s₀.core.registers .r12 := hret.saved .r12 (by simp [SysV.calleeSaved])
    have h4 : s₁.core.registers .r13 = s₀.core.registers .r13 := hret.saved .r13 (by simp [SysV.calleeSaved])
    have h5 : s₁.core.registers .r14 = s₀.core.registers .r14 := hret.saved .r14 (by simp [SysV.calleeSaved])
    have h6 : s₁.core.registers .r15 = s₀.core.registers .r15 := hret.saved .r15 (by simp [SysV.calleeSaved])
    have h0 : s₁.core.registers .rax = 0 := hret.rax
    cases r <;> simp [s₂, k9, k8, k7, k6, k5, k4, k3, k2, k1, c1, Core.withPerms, Core.readReg, Core.setReg,
      Registers.set, Driver.core, Driver.regs, Driver.withSite, stepSite, initDriverOf,
      Machine.Layout.driverWith, hv1, hv2, h0, h1, h2, h3, h4, h5, h6] at hr' ⊢
  · simp only [s₂, k9, k8, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite]
    exact hC.symm

include ce in
private theorem m_safe_fail_dispatch {core : Core} {fl : ByteEval.Flags} (k : Nat) (hk : k < 4)
    (hax : core.readReg .rax = UInt64.ofNat (k + 1)) :
    ∃ m fl', SafeByteRun ce.checked.bytes L.segments m ⟨core, maddr ce 28 0, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments), maddr ce (38 + k) 0, fl'⟩ := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 28) (j := 0) (by decide) (by rw [block_fail1] <;> rfl)
      (r := .rax) (v := 1) (c := .eq) (t := 38) (f := 29) (by rw [block_fail1] <;> rfl) core fl (taken := true)
      (by rw [hax]; decide)
    exact ⟨_, f1, e1⟩
  · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 28) (j := 0) (by decide) (by rw [block_fail1] <;> rfl)
      (r := .rax) (v := 1) (c := .eq) (t := 38) (f := 29) (by rw [block_fail1] <;> rfl) core fl (taken := false)
      (by rw [hax]; decide)
    obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 29) (j := 0) (by decide) (by rw [block_fail2] <;> rfl)
      (r := .rax) (v := 2) (c := .eq) (t := 39) (f := 30) (by rw [block_fail2] <;> rfl) core f1 (taken := true)
      (by rw [hax]; decide)
    exact ⟨_, f2, e1 ⟫ e2⟩
  · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 28) (j := 0) (by decide) (by rw [block_fail1] <;> rfl)
      (r := .rax) (v := 1) (c := .eq) (t := 38) (f := 29) (by rw [block_fail1] <;> rfl) core fl (taken := false)
      (by rw [hax]; decide)
    obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 29) (j := 0) (by decide) (by rw [block_fail2] <;> rfl)
      (r := .rax) (v := 2) (c := .eq) (t := 39) (f := 30) (by rw [block_fail2] <;> rfl) core f1 (taken := false)
      (by rw [hax]; decide)
    obtain ⟨f3, e3⟩ := m_safe_cmpI ce (b := 30) (j := 0) (by decide) (by rw [block_fail3] <;> rfl)
      (r := .rax) (v := 3) (c := .eq) (t := 40) (f := 31) (by rw [block_fail3] <;> rfl) core f2 (taken := true)
      (by rw [hax]; decide)
    exact ⟨_, f3, e1 ⟫ e2 ⟫ e3⟩
  · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 28) (j := 0) (by decide) (by rw [block_fail1] <;> rfl)
      (r := .rax) (v := 1) (c := .eq) (t := 38) (f := 29) (by rw [block_fail1] <;> rfl) core fl (taken := false)
      (by rw [hax]; decide)
    obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 29) (j := 0) (by decide) (by rw [block_fail2] <;> rfl)
      (r := .rax) (v := 2) (c := .eq) (t := 39) (f := 30) (by rw [block_fail2] <;> rfl) core f1 (taken := false)
      (by rw [hax]; decide)
    obtain ⟨f3, e3⟩ := m_safe_cmpI ce (b := 30) (j := 0) (by decide) (by rw [block_fail3] <;> rfl)
      (r := .rax) (v := 3) (c := .eq) (t := 40) (f := 31) (by rw [block_fail3] <;> rfl) core f2 (taken := false)
      (by rw [hax]; decide)
    obtain ⟨f4, e4⟩ := m_safe_cmpI ce (b := 31) (j := 0) (by decide) (by rw [block_fail4] <;> rfl)
      (r := .rax) (v := 4) (c := .eq) (t := 41) (f := 42) (by rw [block_fail4] <;> rfl) core f3 (taken := true)
      (by rw [hax]; decide)
    exact ⟨_, f4, e1 ⟫ e2 ⟫ e3 ⟫ e4⟩

include ce in
private theorem m_safe_returned_fail {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    {s₀ s' s_img t_img : ByteEval.State} {kCode : Nat} {xmms : XMMRegisters} (hkCode : kCode < 4)
    {f : Machine.Failure} (hf : Machine.B.message f = 38 + kCode)
    (hret : Returned (initDriverOf L ce s₀) (initDriverOf L ce s₀).initBytes (UInt64.ofNat (kCode + 1)) s' ∨
      Returned ((initDriverOf L ce s₀).withSite (stepSite L ce s₀ xmms)) (initDriverOf L ce s₀).initBytes
        (UInt64.ofNat (kCode + 1)) s')
    {n : Nat} {σ : List Sys} (heq : HeaderEquiv s' s_img) (hr : Cert.RunN img n s_img σ t_img) :
    SafeRunResult ce.checked.bytes img L.segments s' s_img t_img σ := by
  have hC := sp_add8 ce (shellAddr L step ce.checked Machine.B.loop 12) s₀.core.memory.bytes
  have hne : ∀ k : Nat, k < 4 → (UInt64.ofNat (k + 1) != 0) = true := fun k hk => by
    rw [bne_iff_ne]
    intro h
    have := congrArg UInt64.toNat h
    rw [toNat_small (by omega)] at this
    simp at this
  rcases hret with hret | hret
  · obtain ⟨f1, eb⟩ := m_safe_back ce (b := 6) (j := 12) (b' := 7) (by decide) (by decide)
      (by rw [block_loop] <;> rfl) (by rw [block_loop] <;> rfl) (by rw [block_loop] <;> rfl)
      (block_initBack L step _) hret.rip (hret.rsp.trans hC)
    let c1 := ((s'.core.setReg .r11 (cTop L)).setReg .r11 (UInt64.ofNat L.shellTop)).setReg .rsp (UInt64.ofNat L.shellTop)
    have hax1 : c1.readReg .rax = UInt64.ofNat (kCode + 1) := hret.rax
    obtain ⟨f2, enz⟩ := m_safe_ifNz ce (b := 7) (j := 2) (by decide) (by rw [block_initBack] <;> rfl)
      (r := .rax) (t := 28) (f := 8) (by rw [block_initBack] <;> rfl) c1 f1 (taken := true)
      (by rw [hax1]; exact hne kCode hkCode)
    obtain ⟨m3, f3, ef⟩ := m_safe_fail_dispatch ce (core := c1) (fl := f2) kCode hkCode hax1
    have hres : SafeRunResult ce.checked.bytes img L.segments s' s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (eb ⟫ enz ⟫ ef) heq hr fun s_img2 heq2 _ _ hr2 => by
        rw [← hf] at heq2 ⊢
        exact .inl (m_safe_report ce hag f heq2 hr2)
    exact hres.elim id False.elim
  · obtain ⟨f1, eb⟩ := m_safe_back ce (b := 8) (j := 10) (b' := 9) (by decide) (by decide)
      (by rw [block_callStep] <;> rfl) (by rw [block_callStep] <;> rfl) (by rw [block_callStep] <;> rfl)
      (block_stepBack L step _) hret.rip (hret.rsp.trans hC)
    let c1 := ((s'.core.setReg .r11 (cTop L)).setReg .r11 (UInt64.ofNat L.shellTop)).setReg .rsp (UInt64.ofNat L.shellTop)
    have hax1 : c1.readReg .rax = UInt64.ofNat (kCode + 1) := hret.rax
    obtain ⟨f2, enz⟩ := m_safe_ifNz ce (b := 9) (j := 2) (by decide) (by rw [block_stepBack] <;> rfl)
      (r := .rax) (t := 28) (f := 10) (by rw [block_stepBack] <;> rfl) c1 f1 (taken := true)
      (by rw [hax1]; exact hne kCode hkCode)
    obtain ⟨m3, f3, ef⟩ := m_safe_fail_dispatch ce (core := c1) (fl := f2) kCode hkCode hax1
    have hres : SafeRunResult ce.checked.bytes img L.segments s' s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (eb ⟫ enz ⟫ ef) heq hr fun s_img2 heq2 _ _ hr2 => by
        rw [← hf] at heq2 ⊢
        exact .inl (m_safe_report ce hag f heq2 hr2)
    exact hres.elim id False.elim

include ce in
private theorem m_safe_kinds (core : Core) (fl : ByteEval.Flags) :
    ∃ m fl', SafeByteRun ce.checked.bytes L.segments m ⟨core, maddr ce 11 9, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW L.segments),
       maddr ce (kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat) 0, fl'⟩ := by
  by_cases h0 : (core.readReg .rcx).toNat = 0
  · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 11) (j := 9) (by decide) (by rw [block_split] <;> rfl)
      (r := .rcx) (v := 0) (c := .eq) (t := 12) (f := 13) (by rw [block_split] <;> rfl) core fl (taken := true)
      (by rw [holds_eq _ (by decide)]; simp only [decide_eq_true_eq]; omega)
    by_cases hp : (core.readReg .rax).toNat = 0
    · obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 12) (j := 0) (by decide) (by rw [block_kindArg] <;> rfl)
        (r := .rax) (v := 0) (c := .ne) (t := 44) (f := 16) (by rw [block_kindArg] <;> rfl) core f1 (taken := false)
        (by rw [holds_ne _ (by decide)]; simp only [decide_eq_false_iff_not]; omega)
      rw [show kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat = 16 by simp [kindTarget, h0, hp]]
      exact ⟨_, f2, e1 ⟫ e2⟩
    · obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 12) (j := 0) (by decide) (by rw [block_kindArg] <;> rfl)
        (r := .rax) (v := 0) (c := .ne) (t := 44) (f := 16) (by rw [block_kindArg] <;> rfl) core f1 (taken := true)
        (by rw [holds_ne _ (by decide)]; simp only [decide_eq_true_eq]; omega)
      rw [show kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat = 44 by simp [kindTarget, h0, hp]]
      exact ⟨_, f2, e1 ⟫ e2⟩
  · obtain ⟨f1, e1⟩ := m_safe_cmpI ce (b := 11) (j := 9) (by decide) (by rw [block_split] <;> rfl)
      (r := .rcx) (v := 0) (c := .eq) (t := 12) (f := 13) (by rw [block_split] <;> rfl) core fl (taken := false)
      (by rw [holds_eq _ (by decide)]; simp only [decide_eq_false_iff_not]; omega)
    by_cases h1 : (core.readReg .rcx).toNat = 1
    · obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 13) (j := 0) (by decide) (by rw [block_kind1] <;> rfl)
        (r := .rcx) (v := 1) (c := .eq) (t := 21) (f := 14) (by rw [block_kind1] <;> rfl) core f1 (taken := true)
        (by rw [holds_eq _ (by decide)]; simp only [decide_eq_true_eq]; omega)
      rw [show kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat = 21 by simp [kindTarget, h1]]
      exact ⟨_, f2, e1 ⟫ e2⟩
    obtain ⟨f2, e2⟩ := m_safe_cmpI ce (b := 13) (j := 0) (by decide) (by rw [block_kind1] <;> rfl)
      (r := .rcx) (v := 1) (c := .eq) (t := 21) (f := 14) (by rw [block_kind1] <;> rfl) core f1 (taken := false)
      (by rw [holds_eq _ (by decide)]; simp only [decide_eq_false_iff_not]; omega)
    by_cases h2 : (core.readReg .rcx).toNat = 2
    · obtain ⟨f3, e3⟩ := m_safe_cmpI ce (b := 14) (j := 0) (by decide) (by rw [block_kind2] <;> rfl)
        (r := .rcx) (v := 2) (c := .eq) (t := 22) (f := 15) (by rw [block_kind2] <;> rfl) core f2 (taken := true)
        (by rw [holds_eq _ (by decide)]; simp only [decide_eq_true_eq]; omega)
      rw [show kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat = 22 by simp [kindTarget, h2]]
      exact ⟨_, f3, e1 ⟫ e2 ⟫ e3⟩
    obtain ⟨f3, e3⟩ := m_safe_cmpI ce (b := 14) (j := 0) (by decide) (by rw [block_kind2] <;> rfl)
      (r := .rcx) (v := 2) (c := .eq) (t := 22) (f := 15) (by rw [block_kind2] <;> rfl) core f2 (taken := false)
      (by rw [holds_eq _ (by decide)]; simp only [decide_eq_false_iff_not]; omega)
    by_cases h3 : (core.readReg .rcx).toNat = 3
    · obtain ⟨f4, e4⟩ := m_safe_cmpI ce (b := 15) (j := 0) (by decide) (by rw [block_kind3] <;> rfl)
        (r := .rcx) (v := 3) (c := .eq) (t := 26) (f := 44) (by rw [block_kind3] <;> rfl) core f3 (taken := true)
        (by rw [holds_eq _ (by decide)]; simp only [decide_eq_true_eq]; omega)
      rw [show kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat = 26 by simp [kindTarget, h3]]
      exact ⟨_, f4, e1 ⟫ e2 ⟫ e3 ⟫ e4⟩
    · obtain ⟨f4, e4⟩ := m_safe_cmpI ce (b := 15) (j := 0) (by decide) (by rw [block_kind3] <;> rfl)
        (r := .rcx) (v := 3) (c := .eq) (t := 26) (f := 44) (by rw [block_kind3] <;> rfl) core f3 (taken := false)
        (by rw [holds_eq _ (by decide)]; simp only [decide_eq_false_iff_not]; omega)
      rw [show kindTarget (core.readReg .rcx).toNat (core.readReg .rax).toNat = 44 by
        simp [kindTarget, h0, h1, h2, h3]]
      exact ⟨_, f4, e1 ⟫ e2 ⟫ e3 ⟫ e4⟩

set_option maxRecDepth 20000 in
include ce in
private theorem m_safe_split (core : Core) (fl : ByteEval.Flags) :
    ∃ (core' : Core) (fl' : ByteEval.Flags) (z : Word), SafeByteRun ce.checked.bytes L.segments 9 ⟨core, maddr ce 11 0, fl⟩
      ⟨core'.withPerms noHeaderR (inSegsW L.segments), maddr ce 11 9, fl'⟩ ∧
      core'.memory = core.memory.write .w64 (cTop L + UInt64.ofNat 0) z ∧
      z.toNat = (core.readReg .rdx).toNat / 2 / 2048 ∧
      (core'.readReg .rcx).toNat = (core.readReg .rdx).toNat / 2 % 2048 % 8 ∧
      (core'.readReg .rax).toNat = (core.readReg .rdx).toNat / 2 % 2048 / 8 := by
  obtain ⟨f1, e1⟩ := m_safe_shr ce (b := 11) (j := 0) (by decide) (r := .rdx) (v := 1) (by rw [block_split] <;> rfl) core fl
  let x : Word := ⟨(ShiftOp.shr.apply .w64 (core.readReg .rdx) (shiftCount .w64 (UInt64.ofNat 1))).setWidth 64⟩
  have hx : x.toNat = (core.readReg .rdx).toNat / 2 := shr_toNat _ 1 (by decide)
  let k1 := core.setReg .rdx x
  have e2 := m_safe_movR ce (b := 11) (j := 1) (by decide) (d := .rax) (r := .rdx) (by rw [block_split] <;> rfl) k1 f1
  let k2 := k1.setReg .rax (k1.readReg .rdx)
  obtain ⟨f3, e3⟩ := m_safe_alu ce (b := 11) (j := 2) (by decide) (op := .and) (w := .w64)
    (r := .rax) (src := .imm (UInt32.ofNat 2047)) (by rw [block_split] <;> rfl) k2 f1
  let k3 := k2.writeReg .w64 .rax (AluOp.and.eval (k2.readReg .rax) ((AluSource.imm (UInt32.ofNat 2047)).eval k2))
  have hy : (k3.readReg .rax).toNat = x.toNat % 2048 := by
    show (x &&& signExtend32 (UInt32.ofNat 2047)).toNat = _
    rw [show signExtend32 (UInt32.ofNat 2047) = UInt64.ofNat (2 ^ 11 - 1) by decide, and_toNat x 11 (by decide)]
  obtain ⟨f4, e4⟩ := m_safe_shr ce (b := 11) (j := 3) (by decide) (r := .rdx) (v := 11) (by rw [block_split] <;> rfl) k3 f3
  let z : Word := ⟨(ShiftOp.shr.apply .w64 (k3.readReg .rdx) (shiftCount .w64 (UInt64.ofNat 11))).setWidth 64⟩
  let k4 := k3.setReg .rdx z
  have e5 := m_safe_movI ce (b := 11) (j := 4) (by decide) (r := .r10) (v := L.callTop) (by rw [block_split] <;> rfl) k4 f4
  let k5 := k4.setReg .r10 (cTop L)
  have e6 := m_safe_store64 ce (b := 11) (j := 5) (by decide) (A := SB.at_ .r10) (r := .rdx)
    (by rw [block_split] <;> rfl) k5 f4 (a := cTop L + UInt64.ofNat 0) (eval_at k5 .r10 (by decide))
    (m_cTop_write_ok ce (k := 0) (w := .w64) (by decide))
  let k6 : Core := { k5 with memory := k5.memory.write .w64 (cTop L + UInt64.ofNat 0) (k5.readReg .rdx) }
  have e7 := m_safe_movR ce (b := 11) (j := 6) (by decide) (d := .rcx) (r := .rax) (by rw [block_split] <;> rfl) k6 f4
  let k7 := k6.setReg .rcx (k6.readReg .rax)
  obtain ⟨f8, e8⟩ := m_safe_alu ce (b := 11) (j := 7) (by decide) (op := .and) (w := .w64)
    (r := .rcx) (src := .imm (UInt32.ofNat 7)) (by rw [block_split] <;> rfl) k7 f4
  let k8 := k7.writeReg .w64 .rcx (AluOp.and.eval (k7.readReg .rcx) ((AluSource.imm (UInt32.ofNat 7)).eval k7))
  obtain ⟨f9, e9⟩ := m_safe_shr ce (b := 11) (j := 8) (by decide) (r := .rax) (v := 3) (by rw [block_split] <;> rfl) k8 f8
  refine ⟨_, f9, z, e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8 ⟫ e9, rfl, ?_, ?_, ?_⟩
  · show (⟨(ShiftOp.shr.apply .w64 (k3.readReg .rdx) (shiftCount .w64 (UInt64.ofNat 11))).setWidth 64⟩ : Word).toNat = _
    rw [shr_toNat _ 11 (by decide)]; show x.toNat / 2 ^ 11 = _; rw [hx]
  · show ((k3.readReg .rax) &&& signExtend32 (UInt32.ofNat 7)).toNat = _
    rw [show signExtend32 (UInt32.ofNat 7) = UInt64.ofNat (2 ^ 3 - 1) by decide, and_toNat _ 3 (by decide), hy, hx]
  · show (⟨(ShiftOp.shr.apply .w64 (k3.readReg .rax) (shiftCount .w64 (UInt64.ofNat 3))).setWidth 64⟩ : Word).toNat = _
    rw [shr_toNat _ 3 (by decide), hy, hx]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
include ce in
/-- Main strong-induction loop theorem for the Machine shell: every run from
`SafeAtLoop ce cfg s` (with `HeaderEquiv s s_img`) satisfies either
`SafeRunResult` (transfer + `¬ Unspecified` + `OutsideSegments` preservation)
or has passed a `.stuck` object call. -/
private theorem m_safe_loop {roots : List Linked.Root} {sig : Rt.Sig}
    (hroot : roots[0]? = some { symbol := step, params := 2, ty := some (sig, .nat) })
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img) (n : Nat) :
    ∀ {cfg : Config} {s s_img t_img : ByteEval.State} {σ : List Sys},
      SafeAtLoop ce cfg s →
      HeaderEquiv s s_img →
      Cert.RunN img n s_img σ t_img →
      SafeRunResult ce.checked.bytes img L.segments s s_img t_img σ ∨
      ∃ t₀ c' ρ₀, Reaches (objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize) cfg t₀ c' ∧
        objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize c'.state c'.event .stuck ∧
        DenotesAll t₀ ρ₀ ∧ ρ₀ <+: σ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro cfg s s_img t_img σ hat heq hr
    let call := objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize
    obtain ⟨hrip, hst, hsv, hev, hevv, hargs, hcur⟩ := hat
    obtain ⟨s₀, hhead, h64s₀, hmem0, hat0⟩ := m_safe_head ce hrip
    refine safeRun_through_bytes hag hhead heq hr fun s_img0 heq0 _ hle0 hr0 => ?_
    have hinit : s₀.core.memory.bytes = (initDriverOf L ce s₀).initBytes := hat0.bytes
    have hword : ∀ k, k ≤ 248 → wordOf (initDriverOf L ce s₀).initBytes (cTop L + UInt64.ofNat k) =
        s.core.memory.read64 (cTop L + UInt64.ofNat k) := fun k hk => by
      rw [← hinit]
      have h1 : wordOf s₀.core.memory.bytes (cTop L + UInt64.ofNat k) =
          (s.core.memory.write .w64 (UInt64.ofNat L.regionStart + UInt64.ofNat 16) (UInt64.ofNat L.budget)).read64
            (cTop L + UInt64.ofNat k) :=
        Memory.readLittle_congr _ _ _ _ (fun i _ => congrFun hmem0 _)
      rw [h1]
      exact region_store_read ce _ _ hk
    have hst0 : wordOf (initDriverOf L ce s₀).initBytes (cTop L) = UInt64.ofNat cfg.state ∧
        wordOf (initDriverOf L ce s₀).initBytes (cTop L + 8) = UInt64.ofNat cfg.event := by
      constructor
      · have h := hword 0 (by decide); rw [add_zero'] at h; exact h.trans hsv
      · exact (hword 8 (by decide)).trans hevv
    obtain ⟨text, htext, hwt, hfitt⟩ := file_text ce
    have hMap := m_driver_mapped_safe ce s₀
    have hrunEq : Sem.Lang.run (linkedOf object roots (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11)))
        (0, [cfg.state, cfg.event]) (n - 11) =
        (linkedOf object roots (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11))).call
          { symbol := step, params := 2, ty := some (sig, .nat) } [cfg.state, cfg.event] (n - 11) := by
      show LinkedAt.run _ _ _ = _
      simp only [LinkedAt.run, linkedOf, hroot]
      exact Sem.entryRun_exact rfl (n - 11)
    have hcl := two_calls_safe (segs := L.segments) (textOffset := ce.checked.plan.placement.textOffset)
      (L := linkedOf object roots (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11)))
      (r := { symbol := step, params := 2, ty := some (sig, .nat) }) (g := glueSteps)
      (m_offsets_ge64 ce).1 htext hwt hfitt (initDriver_ok ce s₀) (stepDriver_ok ce s₀ _)
      hMap.1 hMap.2 rfl (by simp [hst, hev]) h64s₀ hat0 (n - 11) (m_safe_glue ce hst0)
    rw [← hrunEq] at hcl
    have hcall : call cfg.state cfg.event
        (Sem.Lang.run (linkedOf object roots (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11)))
          (0, [cfg.state, cfg.event]) (n - 11)) :=
      ⟨_, _, n - 11, initDriver_ok ce s₀, stepDriver_ok ce s₀ _, rfl⟩
    generalize Sem.Lang.run (linkedOf object roots (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11)))
        (0, [cfg.state, cfg.event]) (n - 11) = res at hcl hcall
    cases res with
    | timeout =>
      obtain ⟨s', hrun'⟩ := hcl
      exact safeRun_through_bytes hag hrun' heq0 hr0 fun _ _ _ hle' _ => by omega
    | stuck =>
      exact .inr ⟨[], cfg, [], .refl cfg, hcall, .nil, List.nil_prefix⟩
    | resource f =>
      obtain ⟨m, s', -, hrun', hret⟩ := hcl
      refine safeRun_through_bytes hag hrun' heq0 hr0 fun s_img' heq' _ _ hr' => ?_
      cases f with
      | heap => exact .inl (m_safe_returned_fail ce hag (kCode := 0) (by decide) (f := .heap) rfl hret heq' hr')
      | stack => exact .inl (m_safe_returned_fail ce hag (kCode := 1) (by decide) (f := .stack) rfl hret heq' hr')
      | natOverflow => exact .inl (m_safe_returned_fail ce hag (kCode := 2) (by decide) (f := .natOverflow) rfl hret heq' hr')
    | trap =>
      obtain ⟨m, s', -, hrun', hret⟩ := hcl
      exact safeRun_through_bytes hag hrun' heq0 hr0 fun s_img' heq' _ _ hr' =>
        .inl (m_safe_returned_fail ce hag (kCode := 3) (by decide) (f := .trap) rfl hret heq' hr')
    | ok o =>
      obtain ⟨m, s', w, mem, -, hrun', hret, hw, -, ho⟩ := hcl
      rw [← ho, observe_value] at hcall
      refine safeRun_through_bytes hag hrun' heq0 hr0 fun s_img' heq' _ hle' hr' => ?_
      have hkept : Kept L s s'.core.memory := fun a ha => by
        have hmap : ((linkedOf object roots (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11))).rootDriver).mapped a = false :=
          (congrFun (Driver.withSite_mapped (initDriverOf L ce s₀) (stepSiteAt L ce s₀ (n - 11))) a).trans (kept_unmapped ce s₀ ha)
        rw [hret.frame a hmap]
        change (initDriverOf L ce s₀).initBytes a = s.core.memory.bytes a
        rw [← hinit, hmem0]
        exact write_bytes_apart (fun j hj e => store_region ce j hj (e ▸ ha))
      have hC := sp_add8 ce (shellAddr L step ce.checked Machine.B.loop 12) s₀.core.memory.bytes
      obtain ⟨f1, eb⟩ := m_safe_back ce (b := 8) (j := 10) (b' := 9) (by decide) (by decide)
        (by rw [block_callStep] <;> rfl) (by rw [block_callStep] <;> rfl) (by rw [block_callStep] <;> rfl)
        (block_stepBack L step _) hret.rip (hret.rsp.trans hC)
      let c1 := ((s'.core.setReg .r11 (cTop L)).setReg .r11 (UInt64.ofNat L.shellTop)).setReg .rsp (UInt64.ofNat L.shellTop)
      obtain ⟨f2, ez⟩ := m_safe_ifNz ce (b := 9) (j := 2) (by decide) (by rw [block_stepBack] <;> rfl)
        (r := .rax) (t := 28) (f := 10) (by rw [block_stepBack] <;> rfl) c1 f1 (taken := false)
        (by show (s'.core.readReg .rax != 0) = false; rw [hret.rax]; rfl)
      have ed1 := m_safe_movR ce (b := 10) (j := 0) (by decide) (d := .rcx) (r := .rdx)
        (by rw [block_decode] <;> rfl) c1 f2
      let c2 := c1.setReg .rcx (c1.readReg .rdx)
      obtain ⟨f3, ed2⟩ := m_safe_alu ce (b := 10) (j := 1) (by decide) (op := .and) (w := .w32)
        (r := .rcx) (src := .imm 1) (by rw [block_decode] <;> rfl) c2 f2
      let c3 := c2.writeReg .w32 .rcx (AluOp.and.eval (c2.readReg .rcx) ((AluSource.imm 1).eval c2))
      have hrcx3 : (c3.readReg .rcx).toNat = w.toNat % 2 := by
        show (Width.w32.truncate (c1.readReg .rdx &&& signExtend32 1)).toNat = _
        rw [show c1.readReg .rdx = w from hw]; exact odd_test w
      have hand : (w &&& 1).toNat = w.toNat % 2 := by
        rw [show (1 : Word) = UInt64.ofNat (2 ^ 1 - 1) from rfl, and_toNat w 1 (by decide)]
      by_cases hodd : w.toNat % 2 = 1
      · obtain ⟨f4, ed3⟩ := m_safe_cmpI ce (b := 10) (j := 2) (by decide) (by rw [block_decode] <;> rfl)
          (r := .rcx) (v := 0) (c := .eq) (t := 43) (f := 11) (by rw [block_decode] <;> rfl) c3 f3 (taken := false)
          (by rw [holds_eq _ (by decide), hrcx3]; simp only [decide_eq_false_iff_not]; omega)
        obtain ⟨c4, f5, z, esp, hm4, hz, hk4, hp4⟩ := m_safe_split ce c3 f4
        obtain ⟨mk, f6, ek⟩ := m_safe_kinds ce c4 f5
        have hN : (w >>> 1).toNat = w.toNat / 2 := by
          rw [UInt64.toNat_shiftRight]; show w.toNat >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
        have hbit : (w &&& 1 == 1) = true := by
          rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [hand, hodd]; rfl)
        rw [hbit, ite_eq_left rfl, hN] at hcall
        have hrdx3 : c3.readReg .rdx = w := hw
        rw [hrdx3] at hz hk4 hp4
        rw [hk4, hp4] at ek
        refine safeRun_through_bytes hag (eb ⟫ ez ⟫ ed1 ⟫ ed2 ⟫ ed3 ⟫ esp ⟫ ek) heq' hr'
          fun s_img4 heq4 _ hle4 hr4 => ?_
        have hltW : w.toNat / 2 < 2 ^ 63 := by have := w.toNat_lt; omega
        have hkept4 : Kept L s c4.memory := by rw [hm4]; exact hkept.write (store_low ce 0 (by decide))
        have hst4 : c4.memory.read64 (cTop L) = UInt64.ofNat (w.toNat / 2 / 2048) := by
          rw [hm4, add_zero', write_read64_same]
          exact UInt64.toNat_inj.mp (by rw [hz, toNat_small (by omega)])
        have hq2 : (IxCC.Exe.Machine.split (w.toNat / 2)).2 = w.toNat / 2 % 2048 := rfl
        have hst1 : (IxCC.Exe.Machine.split (w.toNat / 2)).1 = w.toNat / 2 / 2048 := rfl
        have hmem_p : ∀ (m' : Memory) (a : Word),
            (m'.withPerms noHeaderR (inSegsW L.segments)).read64 a = m'.read64 a := fun _ _ =>
          Memory.readLittle_congr _ _ _ _ (fun _ _ => rfl)
        by_cases h0 : w.toNat / 2 % 2048 % 8 = 0
        · by_cases hp : w.toNat / 2 % 2048 / 8 = 0
          · -- kind = 0, payload = 0: arg (block 16)
            rw [show kindTarget (w.toNat / 2 % 2048 % 8) (w.toNat / 2 % 2048 / 8) = 16 by
              unfold kindTarget; rw [ite_eq_left h0, ite_eq_left hp]] at heq4 ⊢
            have hq : Request.decode (IxCC.Exe.Machine.split (w.toNat / 2)).2 = some .arg := by
              rw [hq2]; unfold Request.decode; rw [h0]; exact ite_eq_left hp
            have hslot : c4.memory.read64 (cTop L + UInt64.ofNat 16) = s.core.memory.read64 (cTop L + UInt64.ofNat 16) :=
              hkept4.read64 ce (k := 16) (by decide) (by decide)
            have hptr : c4.memory.read64 (cTop L + UInt64.ofNat 24) = s.core.memory.read64 (cTop L + UInt64.ofNat 24) :=
              hkept4.read64 ce (k := 24) (by decide) (by decide)
            have hout4 : ∀ x, OutsideSegments L.segments x → c4.memory.bytes x = s.core.memory.bytes x :=
              fun x hx => hkept4 x (.inl hx)
            have ah1 := m_safe_movI ce (b := 16) (j := 0) (by decide) (r := .r10) (v := L.callTop)
              (by rw [block_arg] <;> rfl) (c4.withPerms noHeaderR (inSegsW L.segments)) f6
            let a1 := (c4.withPerms noHeaderR (inSegsW L.segments)).setReg .r10 (cTop L)
            have ah2 := m_safe_load64 ce (b := 16) (j := 1) (by decide) (r := .r11) (A := SB.at_ .r10 16)
              (by rw [block_arg] <;> rfl) a1 f6 (a := cTop L + UInt64.ofNat 16) (eval_at a1 .r10 (by decide))
              (m_cTop_read_ok ce (k := 16) (w := .w64) (by decide))
            let a2 := a1.setReg .r11 (a1.memory.read64 (cTop L + UInt64.ofNat 16))
            have ha2r11 : a2.readReg .r11 = s.core.memory.read64 (cTop L + UInt64.ofNat 16) := by
              show (c4.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) = _
              rw [hmem_p, hslot]
            have hslot_nh : ∀ i < 8, noHeaderR (a2.readReg .r11 + UInt64.ofNat i) = true := fun i hi => by
              rw [ha2r11, noHeaderR_true_iff]; exact (Cursor.slot_apart hcur i hi).2
            have ah3 := m_safe_load64 ce (b := 16) (j := 2) (by decide) (r := .rsi) (A := SB.at_ .r11)
              (by rw [block_arg] <;> rfl) a2 f6 (a := a2.readReg .r11)
              (by rw [eval_at a2 .r11 (by decide), add_zero']) hslot_nh
            let a3 := a2.setReg .rsi (a2.memory.read64 (a2.readReg .r11))
            have ha3rsi : a3.readReg .rsi = s.core.memory.read64 (s.core.memory.read64 (cTop L + UInt64.ofNat 16)) := by
              show (c4.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (a2.readReg .r11) = _
              rw [hmem_p, ha2r11]
              exact read64_congr (apart := SafeApart L) (fun x hx => hout4 x hx.1) (Cursor.slot_apart hcur)
            have hwrap : ∀ {cfg' : Config},
                cfg' = ⟨(IxCC.Exe.Machine.split (w.toNat / 2)).1, (nextArg cfg.args).1, (nextArg cfg.args).2⟩ →
                ∀ {t₀ c' ρ₀}, Reaches call cfg' t₀ c' → call c'.state c'.event .stuck →
                  DenotesAll t₀ ρ₀ → ρ₀ <+: σ →
                  ∃ t₁ c₁ ρ₁, Reaches call cfg t₁ c₁ ∧ call c₁.state c₁.event .stuck ∧
                    DenotesAll t₁ ρ₁ ∧ ρ₁ <+: σ := by
              intro cfg' hcfg' t₀ c' ρ₀ hr' hs' hd' hp'
              subst hcfg'
              exact ⟨_, _, _, .arg hcall hq hr', hs', .cons (.arg _) hd', hp'⟩
            generalize hsSlot : s.core.memory.read64 (cTop L + UInt64.ofNat 16) = slot at hcur hslot ha2r11 ha3rsi
            generalize hsPtr : s.core.memory.read64 (cTop L + UInt64.ofNat 24) = ptr at hcur hptr
            generalize hcurArgs : cfg.args = curArgs at hcur hargs hwrap
            cases hcur with
            | done hslot0 hsap =>
              obtain ⟨fa1, ea1⟩ := m_safe_cmpI ce (b := 16) (j := 3) (by decide) (by rw [block_arg] <;> rfl)
                (r := .rsi) (v := 0) (c := .eq) (t := 17) (f := 18) (by rw [block_arg] <;> rfl) a3 f6 (taken := true)
                (by rw [holds_eq _ (by decide), ha3rsi, hslot0]; rfl)
              have ea2 := m_safe_movI ce (b := 17) (j := 0) (by decide) (r := .rax) (v := 257)
                (by rw [block_noMore] <;> rfl) a3 fa1
              let a4 := a3.setReg .rax 257
              have ea3 := m_safe_store64 ce (b := 17) (j := 1) (by decide) (A := SB.at_ .r10 8) (r := .rax)
                (by rw [block_noMore] <;> rfl) a4 fa1 (a := cTop L + UInt64.ofNat 8)
                (by rw [eval_at a4 .r10 (by decide)]; rfl) (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
              let a5 : Core := { a4 with memory := a4.memory.write .w64 (cTop L + UInt64.ofNat 8) (a4.readReg .rax) }
              have ea4 := m_safe_jmp ce (b := 17) (j := 2) (t := 6) (by decide)
                (by rw [block_noMore] <;> rfl) (by rw [block_noMore] <;> rfl) (by decide) a5 fa1
              refine safeRun_through_bytes hag (ah1 ⟫ ah2 ⟫ ah3 ⟫ ea1 ⟫ ea2 ⟫ ea3 ⟫ ea4) heq4 hr4
                fun s_img5 heq5 _ hle5 hr5 => ?_
              have hatNext : SafeAtLoop ce ⟨w.toNat / 2 / 2048, 257, []⟩
                  ⟨a5.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 0, fa1⟩ := by
                have hM5 : ∀ x, SafeApart L x → a5.memory.bytes x = s.core.memory.bytes x := fun x hx => by
                  show (c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 257).bytes x = _
                  rw [out_low ce 8 (by decide) _ hx.1]; exact hout4 x hx.1
                refine ⟨rfl, show w.toNat / 2 / 2048 < 2 ^ 64 by omega, ?_, show 257 < 2 ^ 64 by decide, ?_,
                  (fun a ha => by cases ha), ?_⟩
                · change (a5.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = _
                  rw [hmem_p]
                  show (c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 257).read64 (cTop L) = _
                  rw [cword0_apart ce (k' := 8) (by decide) (by decide), hmem_p, hst4]
                · change (a5.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) = _
                  rw [hmem_p]
                  show (c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 257).read64 (cTop L + UInt64.ofNat 8) = _
                  rw [write_read64_same]; rfl
                · have h16 : (a5.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) = slot := by
                    rw [hmem_p]
                    show (c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 257).read64 (cTop L + UInt64.ofNat 16) = _
                    rw [cword_apart ce (k := 16) (k' := 8) (by decide) (by decide) (.inr (by decide)), hmem_p, hslot]
                  show Cursor (a5.memory.withPerms noHeaderR (inSegsW L.segments)) (SafeApart L)
                    ((a5.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16))
                    ((a5.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24)) []
                  rw [h16]
                  exact .done (by rw [hmem_p, read64_congr hM5 hsap]; exact hslot0) hsap
              rcases ih _ (by omega) hatNext heq5 hr5 with hres | ⟨t₀, c', ρ₀, hre, hst', hde, hpr⟩
              · exact .inl hres
              · exact .inr (hwrap (by rfl) hre hst' hde hpr)
            | @arg slot a j more hsp hsap hj hbytes hnul haap hnext =>
              have hnzS : (a3.readReg .rsi).toNat ≠ 0 := by
                rw [ha3rsi]; intro h; exact hsp (UInt64.toNat_inj.mp (by rw [h]; rfl))
              obtain ⟨fa1, ea1⟩ := m_safe_cmpI ce (b := 16) (j := 3) (by decide) (by rw [block_arg] <;> rfl)
                (r := .rsi) (v := 0) (c := .eq) (t := 17) (f := 18) (by rw [block_arg] <;> rfl) a3 f6 (taken := false)
                (by rw [holds_eq _ (by decide)]; simp only [decide_eq_false_iff_not]; exact hnzS)
              have ea2 := m_safe_load64 ce (b := 18) (j := 0) (by decide) (r := .rsi) (A := SB.at_ .r10 24)
                (by rw [block_argByte] <;> rfl) a3 fa1 (a := cTop L + UInt64.ofNat 24)
                (by rw [eval_at a3 .r10 (by decide)]; rfl) (m_cTop_read_ok ce (k := 24) (w := .w64) (by decide))
              let a4 := a3.setReg .rsi (a3.memory.read64 (cTop L + UInt64.ofNat 24))
              have ha4rsi : a4.readReg .rsi = s.core.memory.read64 slot + UInt64.ofNat j := by
                show (c4.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24) = _
                rw [hmem_p, hptr]
              have hbyte_nh : noHeaderR (a4.readReg .rsi) = true := by
                rw [ha4rsi, noHeaderR_true_iff]; exact (haap j hj).2
              have ea3 := m_safe_load8 ce (b := 18) (j := 1) (by decide) (r := .rax) (A := SB.at_ .rsi)
                (by rw [block_argByte] <;> rfl) a4 fa1 (a := a4.readReg .rsi)
                (by rw [eval_at a4 .rsi (by decide), add_zero']) hbyte_nh
              let a5 := a4.setReg .rax (Width.w8.truncate (a4.memory.read .w8 (a4.readReg .rsi)))
              have ha5rax : (a5.readReg .rax).toNat = (s.core.memory.bytes (s.core.memory.read64 slot + UInt64.ofNat j)).toNat := by
                show (Width.w8.truncate ((c4.memory.withPerms noHeaderR (inSegsW L.segments)).read .w8 (a4.readReg .rsi))).toNat = _
                rw [load8_toNat, ha4rsi]; exact congrArg UInt8.toNat (hout4 _ (haap j hj).1)
              rcases Nat.lt_or_ge j a.length with hjlt | hjge
              · -- next byte of current arg (block 19)
                have hbv : (a5.readReg .rax).toNat = a[j] := by
                  rw [ha5rax, hbytes j hjlt, getElem!_pos a j hjlt]
                  have hlt256 : a[j] < 256 := (hargs (a.drop j) List.mem_cons_self a[j]
                    (by rw [List.drop_eq_getElem_cons hjlt]; exact List.mem_cons_self)).2
                  exact UInt8.toNat_ofNat_of_lt (by omega)
                have hbnz : (a5.readReg .rax).toNat ≠ 0 := by
                  rw [hbv]
                  have hgt0 : 0 < a[j] := (hargs (a.drop j) List.mem_cons_self a[j]
                    (by rw [List.drop_eq_getElem_cons hjlt]; exact List.mem_cons_self)).1
                  omega
                obtain ⟨fa2, ea4⟩ := m_safe_cmpI ce (b := 18) (j := 2) (by decide) (by rw [block_argByte] <;> rfl)
                  (r := .rax) (v := 0) (c := .eq) (t := 20) (f := 19) (by rw [block_argByte] <;> rfl) a5 fa1 (taken := false)
                  (by rw [holds_eq _ (by decide)]; simp only [decide_eq_false_iff_not]; exact hbnz)
                obtain ⟨fa3, ea5⟩ := m_safe_alu ce (b := 19) (j := 0) (by decide) (op := .add) (w := .w64)
                  (r := .rsi) (src := .imm (UInt32.ofNat 1)) (by rw [block_argNext] <;> rfl) a5 fa2
                let a6 := a5.writeReg .w64 .rsi (AluOp.add.eval (a5.readReg .rsi) ((AluSource.imm (UInt32.ofNat 1)).eval a5))
                have ha6rsi : a6.readReg .rsi = s.core.memory.read64 slot + UInt64.ofNat (j + 1) := by
                  show a4.readReg .rsi + signExtend32 (UInt32.ofNat 1) = _
                  rw [ha4rsi, show signExtend32 (UInt32.ofNat 1) = UInt64.ofNat 1 by decide,
                    UInt64.add_assoc, ← UInt64.ofNat_add]
                have ea6 := m_safe_store64 ce (b := 19) (j := 1) (by decide) (A := SB.at_ .r10 24) (r := .rsi)
                  (by rw [block_argNext] <;> rfl) a6 fa3 (a := cTop L + UInt64.ofNat 24)
                  (by rw [eval_at a6 .r10 (by decide)]; rfl) (m_cTop_write_ok ce (k := 24) (w := .w64) (by decide))
                let a7 : Core := { a6 with memory := a6.memory.write .w64 (cTop L + UInt64.ofNat 24) (a6.readReg .rsi) }
                have ea7 := m_safe_store64 ce (b := 19) (j := 2) (by decide) (A := SB.at_ .r10 8) (r := .rax)
                  (by rw [block_argNext] <;> rfl) a7 fa3 (a := cTop L + UInt64.ofNat 8)
                  (by rw [eval_at a7 .r10 (by decide)]; rfl) (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
                let a8 : Core := { a7 with memory := a7.memory.write .w64 (cTop L + UInt64.ofNat 8) (a7.readReg .rax) }
                have ea8 := m_safe_jmp ce (b := 19) (j := 3) (t := 6) (by decide)
                  (by rw [block_argNext] <;> rfl) (by rw [block_argNext] <;> rfl) (by decide) a8 fa3
                refine safeRun_through_bytes hag (ah1 ⟫ ah2 ⟫ ah3 ⟫ ea1 ⟫ ea2 ⟫ ea3 ⟫ ea4 ⟫ ea5 ⟫ ea6 ⟫ ea7 ⟫ ea8) heq4 hr4
                  fun s_img5 heq5 _ hle5 hr5 => ?_
                have hatNext : SafeAtLoop ce ⟨w.toNat / 2 / 2048, a[j], a.drop (j + 1) :: more⟩
                    ⟨a8.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 0, fa3⟩ := by
                  have hM8 : ∀ x, SafeApart L x → a8.memory.bytes x = s.core.memory.bytes x := fun x hx => by
                    show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 24) _).write .w64
                      (cTop L + UInt64.ofNat 8) _).bytes x = _
                    rw [out_low ce 8 (by decide) _ hx.1, cursor_store_out ce (by decide) (by decide) _ hx.1]
                    exact hout4 x hx.1
                  have hlt256 : a[j] < 256 := (hargs (a.drop j) List.mem_cons_self a[j]
                    (by rw [List.drop_eq_getElem_cons hjlt]; exact List.mem_cons_self)).2
                  refine ⟨rfl, show w.toNat / 2 / 2048 < 2 ^ 64 by omega, ?_, show a[j] < 2 ^ 64 by omega, ?_, ?_, ?_⟩
                  · change (a8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = _
                    rw [hmem_p]
                    show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 24) _).write .w64
                      (cTop L + UInt64.ofNat 8) _).read64 (cTop L) = _
                    rw [cword0_apart ce (k' := 8) (by decide) (by decide),
                      cword0_apart ce (k' := 24) (by decide) (by decide), hmem_p, hst4]
                  · change (a8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) = _
                    rw [hmem_p]
                    show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 24) _).write .w64
                      (cTop L + UInt64.ofNat 8) _).read64 (cTop L + UInt64.ofNat 8) = _
                    rw [write_read64_same]
                    exact UInt64.toNat_inj.mp (by
                      dsimp only
                      rw [show a7.readReg .rax = a5.readReg .rax from rfl, hbv, toNat_small (by omega)])
                  · intro x hx b hbx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact hargs (a.drop j) List.mem_cons_self b (by rw [List.drop_eq_getElem_cons hjlt]; exact List.mem_cons_of_mem _ hbx)
                    · exact hargs x (List.mem_cons_of_mem _ hx) b hbx
                  · have h16 : (a8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) = slot := by
                      rw [hmem_p]
                      show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 24) _).write .w64
                        (cTop L + UInt64.ofNat 8) _).read64 (cTop L + UInt64.ofNat 16) = _
                      rw [cword_apart ce (k := 16) (k' := 8) (by decide) (by decide) (.inr (by decide)),
                        cword_apart ce (k := 16) (k' := 24) (by decide) (by decide) (.inl (by decide)), hmem_p, hslot]
                    have h24 : (a8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24) =
                        s.core.memory.read64 slot + UInt64.ofNat (j + 1) := by
                      rw [hmem_p]
                      show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 24) _).write .w64
                        (cTop L + UInt64.ofNat 8) _).read64 (cTop L + UInt64.ofNat 24) = _
                      rw [cword_apart ce (k := 24) (k' := 8) (by decide) (by decide) (.inr (by decide)),
                        write_read64_same, ha6rsi]
                    show Cursor (a8.memory.withPerms noHeaderR (inSegsW L.segments)) (SafeApart L)
                      ((a8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16))
                      ((a8.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24)) _
                    rw [h16, h24]
                    exact Cursor.congr hM8 (.arg (j := j + 1) hsp hsap hjlt hbytes hnul haap hnext)
                rcases ih _ (by omega) hatNext heq5 hr5 with hres | ⟨t₀, c', ρ₀, hre, hst', hde, hpr⟩
                · exact .inl hres
                · exact .inr (hwrap (by rw [List.drop_eq_getElem_cons hjlt]; rfl) hre hst' hde hpr)
              · -- end of current arg (block 20)
                have hjeq : j = a.length := by omega
                subst hjeq
                have hbv0 : (a5.readReg .rax).toNat = 0 := by rw [ha5rax, hnul]; rfl
                obtain ⟨fa2, ea4⟩ := m_safe_cmpI ce (b := 18) (j := 2) (by decide) (by rw [block_argByte] <;> rfl)
                  (r := .rax) (v := 0) (c := .eq) (t := 20) (f := 19) (by rw [block_argByte] <;> rfl) a5 fa1 (taken := true)
                  (by rw [holds_eq _ (by decide), hbv0]; rfl)
                have ea5 := m_safe_movI ce (b := 20) (j := 0) (by decide) (r := .rax) (v := 256)
                  (by rw [block_argEnd] <;> rfl) a5 fa2
                let a6 := a5.setReg .rax 256
                have ea6 := m_safe_store64 ce (b := 20) (j := 1) (by decide) (A := SB.at_ .r10 8) (r := .rax)
                  (by rw [block_argEnd] <;> rfl) a6 fa2 (a := cTop L + UInt64.ofNat 8)
                  (by rw [eval_at a6 .r10 (by decide)]; rfl) (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
                let a7 : Core := { a6 with memory := a6.memory.write .w64 (cTop L + UInt64.ofNat 8) 256 }
                obtain ⟨fa3, ea7⟩ := m_safe_alu ce (b := 20) (j := 2) (by decide) (op := .add) (w := .w64)
                  (r := .r11) (src := .imm (UInt32.ofNat 8)) (by rw [block_argEnd] <;> rfl) a7 fa2
                let a8 := a7.writeReg .w64 .r11 (AluOp.add.eval (a7.readReg .r11) ((AluSource.imm (UInt32.ofNat 8)).eval a7))
                have ha8r11 : a8.readReg .r11 = slot + UInt64.ofNat 8 := by
                  show a2.readReg .r11 + signExtend32 (UInt32.ofNat 8) = _
                  rw [ha2r11, show signExtend32 (UInt32.ofNat 8) = UInt64.ofNat 8 by decide]
                have ea8 := m_safe_store64 ce (b := 20) (j := 3) (by decide) (A := SB.at_ .r10 16) (r := .r11)
                  (by rw [block_argEnd] <;> rfl) a8 fa3 (a := cTop L + UInt64.ofNat 16)
                  (by rw [eval_at a8 .r10 (by decide)]; rfl) (m_cTop_write_ok ce (k := 16) (w := .w64) (by decide))
                let a9 : Core := { a8 with memory := a8.memory.write .w64 (cTop L + UInt64.ofNat 16) (a8.readReg .r11) }
                have hs8_nh : ∀ i < 8, noHeaderR (a9.readReg .r11 + UInt64.ofNat i) = true := fun i hi => by
                  rw [show a9.readReg .r11 = slot + UInt64.ofNat 8 from ha8r11, noHeaderR_true_iff]
                  exact (Cursor.slot_apart hnext i hi).2
                have ea9 := m_safe_load64 ce (b := 20) (j := 4) (by decide) (r := .rcx) (A := SB.at_ .r11)
                  (by rw [block_argEnd] <;> rfl) a9 fa3 (a := a9.readReg .r11)
                  (by rw [eval_at a9 .r11 (by decide), add_zero']) hs8_nh
                let a10 := a9.setReg .rcx (a9.memory.read64 (a9.readReg .r11))
                have ea10 := m_safe_store64 ce (b := 20) (j := 5) (by decide) (A := SB.at_ .r10 24) (r := .rcx)
                  (by rw [block_argEnd] <;> rfl) a10 fa3 (a := cTop L + UInt64.ofNat 24)
                  (by rw [eval_at a10 .r10 (by decide)]; rfl) (m_cTop_write_ok ce (k := 24) (w := .w64) (by decide))
                let a11 : Core := { a10 with memory := a10.memory.write .w64 (cTop L + UInt64.ofNat 24) (a10.readReg .rcx) }
                have ea11 := m_safe_jmp ce (b := 20) (j := 6) (t := 6) (by decide)
                  (by rw [block_argEnd] <;> rfl) (by rw [block_argEnd] <;> rfl) (by decide) a11 fa3
                refine safeRun_through_bytes hag (ah1 ⟫ ah2 ⟫ ah3 ⟫ ea1 ⟫ ea2 ⟫ ea3 ⟫ ea4 ⟫ ea5 ⟫ ea6 ⟫ ea7 ⟫ ea8 ⟫ ea9 ⟫ ea10 ⟫ ea11)
                  heq4 hr4 fun s_img5 heq5 _ hle5 hr5 => ?_
                have hatNext : SafeAtLoop ce ⟨w.toNat / 2 / 2048, 256, more⟩
                    ⟨a11.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 0, fa3⟩ := by
                  have hM9 : ∀ x, SafeApart L x → a9.memory.bytes x = s.core.memory.bytes x := fun x hx => by
                    show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 256).write .w64
                      (cTop L + UInt64.ofNat 16) _).bytes x = _
                    rw [cursor_store_out ce (by decide) (by decide) _ hx.1, out_low ce 8 (by decide) _ hx.1]
                    exact hout4 x hx.1
                  have hM11 : ∀ x, SafeApart L x → a11.memory.bytes x = s.core.memory.bytes x := fun x hx => by
                    show (a9.memory.write .w64 (cTop L + UInt64.ofNat 24) _).bytes x = _
                    rw [cursor_store_out ce (by decide) (by decide) _ hx.1]; exact hM9 x hx
                  refine ⟨rfl, show w.toNat / 2 / 2048 < 2 ^ 64 by omega, ?_, show 256 < 2 ^ 64 by decide, ?_,
                    fun x hx => hargs x (List.mem_cons_of_mem _ hx), ?_⟩
                  · change (a11.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = _
                    rw [hmem_p]
                    show (((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 256).write .w64
                      (cTop L + UInt64.ofNat 16) _).write .w64 (cTop L + UInt64.ofNat 24) _).read64 (cTop L) = _
                    rw [cword0_apart ce (k' := 24) (by decide) (by decide),
                      cword0_apart ce (k' := 16) (by decide) (by decide),
                      cword0_apart ce (k' := 8) (by decide) (by decide), hmem_p, hst4]
                  · change (a11.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) = _
                    rw [hmem_p]
                    show (((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 256).write .w64
                      (cTop L + UInt64.ofNat 16) _).write .w64 (cTop L + UInt64.ofNat 24) _).read64 (cTop L + UInt64.ofNat 8) = _
                    rw [cword_apart ce (k := 8) (k' := 24) (by decide) (by decide) (.inl (by decide)),
                      cword_apart ce (k := 8) (k' := 16) (by decide) (by decide) (.inl (by decide)), write_read64_same]; rfl
                  · have h16 : (a11.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) =
                        slot + UInt64.ofNat 8 := by
                      rw [hmem_p]
                      show (((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w64 (cTop L + UInt64.ofNat 8) 256).write .w64
                        (cTop L + UInt64.ofNat 16) _).write .w64 (cTop L + UInt64.ofNat 24) _).read64 (cTop L + UInt64.ofNat 16) = _
                      rw [cword_apart ce (k := 16) (k' := 24) (by decide) (by decide) (.inl (by decide)),
                        write_read64_same, ha8r11]
                    have h24 : (a11.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24) =
                        s.core.memory.read64 (slot + UInt64.ofNat 8) := by
                      rw [hmem_p]
                      show (a9.memory.write .w64 (cTop L + UInt64.ofNat 24) (a9.memory.read64 (a9.readReg .r11))).read64 (cTop L + UInt64.ofNat 24) = _
                      rw [write_read64_same, show a9.readReg .r11 = slot + UInt64.ofNat 8 from ha8r11]
                      exact read64_congr hM9 (Cursor.slot_apart hnext)
                    show Cursor (a11.memory.withPerms noHeaderR (inSegsW L.segments)) (SafeApart L)
                      ((a11.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16))
                      ((a11.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24)) more
                    rw [h16, h24]
                    exact Cursor.congr hM11 hnext
                rcases ih _ (by omega) hatNext heq5 hr5 with hres | ⟨t₀, c', ρ₀, hre, hst', hde, hpr⟩
                · exact .inl hres
                · exact .inr (hwrap (by rw [List.drop_length]; rfl) hre hst' hde hpr)
          · -- kind = 0, payload ≠ 0: bad request (block 44)
            rw [show kindTarget (w.toNat / 2 % 2048 % 8) (w.toNat / 2 % 2048 / 8) = 44 by
              unfold kindTarget; rw [ite_eq_left h0, ite_eq_right hp]] at heq4 ⊢
            exact .inl (m_safe_report ce hag .request heq4 hr4)
        by_cases h12 : w.toNat / 2 % 2048 % 8 = 1 ∨ w.toNat / 2 % 2048 % 8 = 2
        · -- kind = 1 (stdout, block 21) or kind = 2 (stderr, block 22): 1-byte write
          let fd := w.toNat / 2 % 2048 % 8
          have hkt : kindTarget (w.toNat / 2 % 2048 % 8) (w.toNat / 2 % 2048 / 8) = 20 + fd := by
            rcases h12 with h1 | h2
            · unfold kindTarget; rw [ite_eq_right h0, ite_eq_left h1]; omega
            · unfold kindTarget; rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_left h2]; omega
          rw [hkt] at heq4 ⊢
          have hq : Request.decode (IxCC.Exe.Machine.split (w.toNat / 2)).2 =
              some (.write fd (w.toNat / 2 % 2048 / 8)) := by
            rw [hq2]; unfold Request.decode; dsimp only [fd]
            rcases h12 with h1 | h2
            · rw [h1]; rfl
            · rw [h2]; rfl
          have hblkW : blockAt (shellOf ce.checked) (20 + fd) = ⟨#[SB.mI .rdi fd], SB.jmp 23⟩ := by
            dsimp only [fd]
            rcases h12 with h1 | h2
            · rw [h1]; exact block_out L step _
            · rw [h2]; exact block_err L step _
          have hbW : 20 + fd < 47 := by omega
          have w1 := m_safe_movI ce hbW (j := 0) (r := .rdi) (v := fd) (by rw [hblkW] <;> rfl)
            (c4.withPerms noHeaderR (inSegsW L.segments)) f6
          let wc1 := (c4.withPerms noHeaderR (inSegsW L.segments)).setReg .rdi (UInt64.ofNat fd)
          have w2 := m_safe_jmp ce hbW (j := 1) (t := 23) (by rw [hblkW] <;> rfl) (by rw [hblkW] <;> rfl) (by decide) wc1 f6
          have w3 := m_safe_movI ce (b := 23) (j := 0) (by decide) (r := .r10) (v := L.callTop)
            (by rw [block_write1] <;> rfl) wc1 f6
          let wc2 := wc1.setReg .r10 (cTop L)
          have w4 := m_safe_store8 ce (b := 23) (j := 1) (by decide) (A := SB.at_ .r10 32) (r := .rax)
            (by rw [block_write1] <;> rfl) wc2 f6 (a := cTop L + UInt64.ofNat 32) (eval_at wc2 .r10 (by decide))
            (m_cTop_inStack_w ce (k := 32) (by decide))
          let wc3 : Core := { wc2 with memory := wc2.memory.write .w8 (cTop L + UInt64.ofNat 32) (wc2.readReg .rax) }
          have w5 := m_safe_lea ce (b := 23) (j := 2) (by decide) (d := .rsi) (a := SB.at_ .r10 32)
            (by rw [block_write1] <;> rfl) wc3 f6
          let wc4 := wc3.setReg .rsi ((SB.at_ .r10 32).eval wc3)
          have w6 := m_safe_movI ce (b := 23) (j := 3) (by decide) (r := .rdx) (v := 1)
            (by rw [block_write1] <;> rfl) wc4 f6
          let wc5 := wc4.setReg .rdx 1
          have w7 := m_safe_movI ce (b := 23) (j := 4) (by decide) (r := .rax) (v := 1)
            (by rw [block_write1] <;> rfl) wc5 f6
          let wc6 := wc5.setReg .rax 1
          refine safeRun_through_bytes hag (w1 ⟫ w2 ⟫ w3 ⟫ w4 ⟫ w5 ⟫ w6 ⟫ w7) heq4 hr4
            fun s_imgW heqW _ hleW hrW => ?_
          have hwc4rsi : wc4.readReg .rsi = cTop L + UInt64.ofNat 32 := eval_at wc3 .r10 (by decide)
          have hsysW := m_safe_sys ce (b := 23) (j := 5) (by decide) (by rw [block_write1] <;> rfl)
            (s := ⟨wc6.withPerms noHeaderR (inSegsW L.segments), maddr ce 23 5, f6⟩) rfl
            (.inr (.inr (.inl rfl)))
            (fun _ i hi => by
              have hi0 : i = 0 := by
                change i < (wc6.readReg .rdx).toNat at hi
                have h1 : (wc6.readReg .rdx).toNat = 1 := rfl
                omega
              subst hi0
              have hsi : wc6.readReg .rsi = cTop L + UInt64.ofNat 32 := hwc4rsi
              change ¬ HeaderAddr (wc6.readReg .rsi + UInt64.ofNat 0)
              rw [hsi, add_zero']
              exact noHeaderR_true_iff.mp (m_cTop_noHeaderR ce (k := 32) (by decide)))
          refine safeRun_through_sys hag hsysW heqW hrW fun kW evW σW u_coreW u_imgW hkW hσW hscW heqUW _ hrUW => ?_
          obtain ⟨rW, rcxW, r11W, flW, rfl, huW⟩ :
              ∃ rW rcxW r11W flW,
                evW = .write (UInt64.ofNat fd) [UInt8.ofNat (w.toNat / 2 % 2048 / 8)] rW ∧
                u_coreW = returned ⟨wc6.withPerms noHeaderR (inSegsW L.segments), maddr ce 23 5, f6⟩ rW rcxW r11W flW := by
            cases hscW with
            | unknown hu =>
              exact absurd hu (hsysW.not_unspecified (ExecAgree.refl _) ((HeaderEquiv.refl _).withPerms_right _ _))
            | sys _ _ hsy =>
              cases hsy with
              | prctl h _ => change (1 : Word) = 157 at h; cases h
              | seccomp h _ _ => change (1 : Word) = 317 at h; cases h
              | @write rW rcxW r11W flW _ _ =>
                refine ⟨rW, rcxW, r11W, flW, ?_, rfl⟩
                show Sys.write (UInt64.ofNat fd)
                    (slice (wc3.memory.withPerms noHeaderR (inSegsW L.segments)) (wc4.readReg .rsi) (UInt64.ofNat 1).toNat) rW = _
                rw [hwc4rsi, show (UInt64.ofNat 1).toNat = 1 from rfl]
                show Sys.write _ [(c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.writeLittle
                    (cTop L + UInt64.ofNat 32) (c4.readReg .rax) 1).bytes (cTop L + UInt64.ofNat 32 + UInt64.ofNat 0)] rW = _
                rw [Memory.writeLittle_bytes _ _ _ (by decide) (by decide), byte_of, hp4]
              | read h _ _ => change (1 : Word) = 0 at h; cases h
              | other hnd => exact absurd hsysW.2.2.2.1 hnd
          subst huW
          have hripW : (returned ⟨wc6.withPerms noHeaderR (inSegsW L.segments), maddr ce 23 5, f6⟩ rW rcxW r11W flW).rip =
              maddr ce 23 6 :=
            (msyscall_at ce (b := 23) (j := 5) (by decide) (by rw [block_write1] <;> rfl)
              (s := ⟨wc6.withPerms noHeaderR (inSegsW L.segments), maddr ce 23 5, f6⟩) rfl).2.2
          let cW := (returned ⟨wc6.withPerms noHeaderR (inSegsW L.segments), maddr ce 23 5, f6⟩ rW rcxW r11W flW).core
          have hretWEq : returned ⟨wc6.withPerms noHeaderR (inSegsW L.segments), maddr ce 23 5, f6⟩ rW rcxW r11W flW =
              ⟨cW, maddr ce 23 6, flW⟩ := by
            show ByteEval.State.mk cW (maddr ce 23 5 + 2) flW = ⟨cW, maddr ce 23 6, flW⟩
            rw [show maddr ce 23 5 + 2 = maddr ce 23 6 from hripW]
          rw [hretWEq] at heqUW ⊢
          let ok : Bool := decide (rW = 1)
          have hokIff : rW = 1 ↔ ok = true := (decide_eq_true_iff).symm
          have hstepW : ∃ (mW : Nat) (cEnd : Core) (fEnd : ByteEval.Flags),
              SafeByteRun ce.checked.bytes L.segments mW ⟨cW, maddr ce 23 6, flW⟩
                ⟨cEnd.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 0, fEnd⟩ ∧
              cEnd.memory = cW.memory.write .w64 (cTop L + UInt64.ofNat 8)
                (UInt64.ofNat (if ok then 0 else 1)) := by
            by_cases hr1 : rW = 1
            · have hokT : ok = true := hokIff.mp hr1
              obtain ⟨fw1, ew1⟩ := m_safe_cmpI ce (b := 23) (j := 6) (by decide) (by rw [block_write1] <;> rfl)
                (r := .rax) (v := 1) (c := .eq) (t := 24) (f := 25) (by rw [block_write1] <;> rfl) cW flW (taken := true)
                (by rw [holds_eq _ (by decide), show cW.readReg .rax = rW from rfl, hr1]; rfl)
              have ew2 := m_safe_movI ce (b := 24) (j := 0) (by decide) (r := .r10) (v := L.callTop)
                (by rw [block_written] <;> rfl) cW fw1
              let cw1 := cW.setReg .r10 (cTop L)
              have ew3 := m_safe_movI ce (b := 24) (j := 1) (by decide) (r := .rax) (v := 0)
                (by rw [block_written] <;> rfl) cw1 fw1
              let cw2 := cw1.setReg .rax 0
              have ew4 := m_safe_store64 ce (b := 24) (j := 2) (by decide) (A := SB.at_ .r10 8) (r := .rax)
                (by rw [block_written] <;> rfl) cw2 fw1 (a := cTop L + UInt64.ofNat 8) (eval_at cw2 .r10 (by decide))
                (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
              let cw3 : Core := { cw2 with memory := cw2.memory.write .w64 (cTop L + UInt64.ofNat 8) 0 }
              have ew5 := m_safe_jmp ce (b := 24) (j := 3) (t := 6) (by decide)
                (by rw [block_written] <;> rfl) (by rw [block_written] <;> rfl) (by decide) cw3 fw1
              exact ⟨_, cw3, fw1, ew1 ⟫ ew2 ⟫ ew3 ⟫ ew4 ⟫ ew5, by rw [hokT]; rfl⟩
            · have hokF : ok = false := decide_eq_false hr1
              have hr1n : rW.toNat ≠ 1 := fun h => hr1 (UInt64.toNat_inj.mp h)
              obtain ⟨fw1, ew1⟩ := m_safe_cmpI ce (b := 23) (j := 6) (by decide) (by rw [block_write1] <;> rfl)
                (r := .rax) (v := 1) (c := .eq) (t := 24) (f := 25) (by rw [block_write1] <;> rfl) cW flW (taken := false)
                (by rw [holds_eq _ (by decide), show cW.readReg .rax = rW from rfl]; simp only [decide_eq_false_iff_not]; exact hr1n)
              have ew2 := m_safe_movI ce (b := 25) (j := 0) (by decide) (r := .r10) (v := L.callTop)
                (by rw [block_notWritten] <;> rfl) cW fw1
              let cw1 := cW.setReg .r10 (cTop L)
              have ew3 := m_safe_movI ce (b := 25) (j := 1) (by decide) (r := .rax) (v := 1)
                (by rw [block_notWritten] <;> rfl) cw1 fw1
              let cw2 := cw1.setReg .rax 1
              have ew4 := m_safe_store64 ce (b := 25) (j := 2) (by decide) (A := SB.at_ .r10 8) (r := .rax)
                (by rw [block_notWritten] <;> rfl) cw2 fw1 (a := cTop L + UInt64.ofNat 8) (eval_at cw2 .r10 (by decide))
                (m_cTop_write_ok ce (k := 8) (w := .w64) (by decide))
              let cw3 : Core := { cw2 with memory := cw2.memory.write .w64 (cTop L + UInt64.ofNat 8) 1 }
              have ew5 := m_safe_jmp ce (b := 25) (j := 3) (t := 6) (by decide)
                (by rw [block_notWritten] <;> rfl) (by rw [block_notWritten] <;> rfl) (by decide) cw3 fw1
              exact ⟨_, cw3, fw1, ew1 ⟫ ew2 ⟫ ew3 ⟫ ew4 ⟫ ew5, by rw [hokF]; rfl⟩
          obtain ⟨mW, cEnd, fEnd, eW, hmEnd⟩ := hstepW
          refine safeRun_through_bytes hag eW heqUW hrUW fun s_imgEnd heqEnd _ hleEnd hrEnd => ?_
          have hkeptEnd : Kept L s cEnd.memory := by
            rw [hmEnd]
            have hw32 : Kept L s cW.memory := by
              show Kept L s (wc3.memory.withPerms noHeaderR (inSegsW L.segments))
              exact fun a ha => by
                show (c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w8 (cTop L + UInt64.ofNat 32) _).bytes a = _
                rw [write_bytes_apart (fun j hj e => store_out ce j hj (e ▸ ha))]
                exact hkept4 a ha
            exact hw32.write (store_low ce 8 (by decide))
          have hatNext : SafeAtLoop ce
              ⟨w.toNat / 2 / 2048, if ok then IxCC.Exe.Machine.written else IxCC.Exe.Machine.notWritten, cfg.args⟩
              ⟨cEnd.withPerms noHeaderR (inSegsW L.segments), maddr ce 6 0, fEnd⟩ := by
            refine ⟨rfl, show w.toNat / 2 / 2048 < 2 ^ 64 by omega, ?_, ?_, ?_, hargs, ?_⟩
            · change (cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L) = _
              rw [hmem_p, hmEnd]
              show ((c4.memory.withPerms noHeaderR (inSegsW L.segments) |>.write .w8 (cTop L + UInt64.ofNat 32) _).write .w64
                (cTop L + UInt64.ofNat 8) _).read64 (cTop L) = _
              rw [cword0_apart ce (k' := 8) (by decide) (by decide),
                cword0_apart ce (w := .w8) (k' := 32) (by decide) (by decide), hmem_p, hst4]
            · show (if ok then IxCC.Exe.Machine.written else IxCC.Exe.Machine.notWritten) < 2 ^ 64
              cases hok : ok <;> decide
            · change (cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 8) = _
              rw [hmem_p, hmEnd, write_read64_same]
              cases hok : ok <;> rfl
            · have h16 : (cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16) =
                  s.core.memory.read64 (cTop L + UInt64.ofNat 16) := by
                rw [hmem_p]; exact hkeptEnd.read64 ce (k := 16) (by decide) (by decide)
              have h24 : (cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24) =
                  s.core.memory.read64 (cTop L + UInt64.ofNat 24) := by
                rw [hmem_p]; exact hkeptEnd.read64 ce (k := 24) (by decide) (by decide)
              show Cursor (cEnd.memory.withPerms noHeaderR (inSegsW L.segments)) (SafeApart L)
                ((cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 16))
                ((cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).read64 (cTop L + UInt64.ofNat 24)) cfg.args
              rw [h16, h24]
              exact Cursor.congr (fun x hx =>
                show (cEnd.memory.withPerms noHeaderR (inSegsW L.segments)).bytes x = s.core.memory.bytes x from
                  hkeptEnd x (.inl hx.1)) hcur
          rcases ih _ (by omega) hatNext heqEnd hrEnd with hres | ⟨t₀, c', ρ₀, hre, hst', hde, hpr⟩
          · exact .inl hres
          · refine .inr ⟨_, c', _, .write (ok := ok) hcall hq hre, hst', .cons (.write hokIff) hde, ?_⟩
            rw [hσW]
            exact (List.prefix_cons_inj _).mpr hpr
        by_cases h3 : w.toNat / 2 % 2048 % 8 = 3
        · -- kind = 3: exit (block 26 -> 27)
          rw [show kindTarget (w.toNat / 2 % 2048 % 8) (w.toNat / 2 % 2048 / 8) = 26 by
            unfold kindTarget; rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]] at heq4 ⊢
          have ex1 := m_safe_movR ce (b := 26) (j := 0) (by decide) (d := .rdi) (r := .rax)
            (by rw [block_exitCode] <;> rfl) (c4.withPerms noHeaderR (inSegsW L.segments)) f6
          have ex2 := m_safe_jmp ce (b := 26) (j := 1) (t := 27) (by decide)
            (by rw [block_exitCode] <;> rfl) (by rw [block_exitCode] <;> rfl) (by decide)
            ((c4.withPerms noHeaderR (inSegsW L.segments)).setReg .rdi (c4.readReg .rax)) f6
          exact safeRun_through_bytes hag (ex1 ⟫ ex2) heq4 hr4 fun s_img5 heq5 _ _ hr5 =>
            .inl (m_safe_exit ce hag heq5 hr5)
        · -- invalid kind (block 44)
          rw [show kindTarget (w.toNat / 2 % 2048 % 8) (w.toNat / 2 % 2048 / 8) = 44 by
            unfold kindTarget
            rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]] at heq4 ⊢
          exact .inl (m_safe_report ce hag .request heq4 hr4)
      · -- even word: notValue report (block 43)
        obtain ⟨f4, ed3⟩ := m_safe_cmpI ce (b := 10) (j := 2) (by decide) (by rw [block_decode] <;> rfl)
          (r := .rcx) (v := 0) (c := .eq) (t := 43) (f := 11) (by rw [block_decode] <;> rfl) c3 f3 (taken := true)
          (by rw [holds_eq _ (by decide), hrcx3]; simp only [decide_eq_true_eq]; omega)
        exact safeRun_through_bytes hag (eb ⟫ ez ⟫ ed1 ⟫ ed2 ⟫ ed3) heq' hr' fun s_img4 heq4 _ _ hr4 =>
          .inl (m_safe_report ce hag .notValue heq4 hr4)

/-! ### Machine Shell and Executable Headline Theorems (Trailer Transfer + `Kept`) -/

/-- **Combined safe simulation and `Kept` theorem for the machine standalone shell**:
for any fetch image `img` agreeing with `ce.checked.bytes` outside the 64-byte ELF header,
and any `HeaderEquiv` start state `s_img`, every finite run `Run img s_img σ t` either
transfers cleanly to `ce.checked.bytes` (preserving every byte outside `L.segments` and
avoiding `Unspecified`), or has passed a `.stuck` call of the linked object. -/
theorem machine_shell_kept_safe {roots : List Linked.Root} {sig : Rt.Sig}
    (hroot : roots[0]? = some { symbol := step, params := 2, ty := some (sig, .nat) })
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img t : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hr : Run img s_img σ t) :
    SafeRunResult ce.checked.bytes img L.segments s₀ s_img t σ ∨
    ∃ t₀ c' ρ₀, Reaches (objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize)
        (Config.initial args) t₀ c' ∧
      objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize c'.state c'.event .stuck ∧
      DenotesAll t₀ ρ₀ ∧ started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ := by
  obtain ⟨k, hrN⟩ := Cert.Run.toRunN hr
  obtain ⟨core, rip, fl⟩ := s₀
  obtain ⟨hrip, -, -⟩ := hload
  change rip = _ at hrip
  subst hrip
  rw [entry_addr ce] at heq ⊢
  refine m_safe_confine ce hag heq hrN fun c' fl' s_img' k' σ' hσ hmem hrsp heq' _ hr' => ?_
  have hab' : ArgBlock c'.memory (c'.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
    rw [hrsp]
    have hmEq : c'.memory.bytes = core.memory.bytes := hmem
    have hread : ∀ a, c'.memory.read64 a = core.memory.read64 a := fun a =>
      Memory.readLittle_congr _ _ _ _ (fun i _ => congrFun hmEq _)
    obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hnh
    refine ⟨argc, h1, by rw [hread]; exact h2, h3, by rw [hread]; exact h4,
      fun i a ha => by
        obtain ⟨hp, hbs, hnul⟩ := h5 i a ha
        rw [hread]
        exact ⟨hp, fun j hj => (congrFun hmEq _).trans (hbs j hj), (congrFun hmEq _).trans hnul⟩,
      h6, fun i a ha j hj => by rw [hread]; exact h7 i a ha j hj⟩
  obtain ⟨mA, eLoop, hArgs, hatLoop⟩ := m_safe_args ce hargs c' fl' hab'
  refine safeRun_through_bytes hag hArgs heq' hr' fun s_imgL heqL _ _ hrL => ?_
  rcases m_safe_loop ce hroot hag _ hatLoop heqL hrL with hres | ⟨t₀, cLoop, ρ₀, hre, hst, hd, hpre⟩
  · exact .inl hres
  · exact .inr ⟨t₀, cLoop, ρ₀, hre, hst, hd, by rw [hσ]; exact (List.prefix_append_right_inj _).mpr hpre⟩

/-- **Memory envelope (`Kept`) for the machine shell** on any `ExecAgree` image:
no byte outside `L.segments` is modified unless the run has passed a `.stuck` object call. -/
theorem machine_shell_kept {roots : List Linked.Root} {sig : Rt.Sig}
    (hroot : roots[0]? = some { symbol := step, params := 2, ty := some (sig, .nat) })
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img t : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hr : Run img s_img σ t) :
    (∀ a, OutsideSegments L.segments a → t.core.memory.bytes a = s_img.core.memory.bytes a) ∨
    ∃ t₀ c' ρ₀, Reaches (objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize)
        (Config.initial args) t₀ c' ∧
      objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize c'.state c'.event .stuck ∧
      DenotesAll t₀ ρ₀ ∧ started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ :=
  (machine_shell_kept_safe ce hroot hargs hload hnh hag heq hr).imp (fun h => h.2.2) id

/-- **Shipped-file trailer transfer (machine shell)**: for any `ExecAgree` fetch image (in particular,
the mapped page image of any shipped `.ix.cert` trailered file), every finite
trace from any `HeaderEquiv` loader state satisfies the exact same `Shows`
specification as the checked core. -/
theorem machine_shell_trailer_sound {roots : List Linked.Root} {sig : Rt.Sig}
    (hroot : roots[0]? = some { symbol := step, params := 2, ty := some (sig, .nat) })
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hσ : Trace img s_img σ) :
    Shows (objCallAtOf (linkedOf object roots) ce.checked.plan.placement.textSize)
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have htr := SafeRunResult.toTrace
    (hup := fun ⟨t₀, c', ρ₀, hre, hst, hd, hpre⟩ hsub => ⟨t₀, c', ρ₀, hre, hst, hd, hpre.trans hsub⟩)
    (fun hr => machine_shell_kept_safe ce hroot hargs hload hnh hag heq hr) hσ
  rcases htr with hcore | hst
  · exact shell_sound ce hroot hargs (Loaded.withPerms hload _ _) hcore
  · exact .inr (.inl hst)

end MachineSafe

/-- **Machine executable `Kept` (immortal and zero-RC)** on core or shipped `.ix.cert` images. -/
theorem machine_exe_kept {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a) {r : Recheck.Root}
    (hm : IxCC.Exe.machine a = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.object) {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ s_img t : ByteEval.State} (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hr : Run img s_img σ t) :
    (∀ x, OutsideSegments L.segments x → t.core.memory.bytes x = s_img.core.memory.bytes x) ∨
    ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.srcCall a)
        (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
      a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
      started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ := by
  obtain ⟨sig, hroot⟩ := machine_linkedRoot h hm
  rcases machine_shell_kept ce hroot hargs hload hnh hag heq hr with hk | ⟨t₀, c', ρ₀, hre, hst, hd, hpre⟩
  · exact .inl hk
  · have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.object a.linkedRoots)
        ce.checked.plan.placement.textSize = IxCC.Exe.Machine.objCallAt a := by
      rw [textSize_eq h ce]; rfl
    have hshows : Shows (IxCC.Exe.Machine.objCallAt a)
        (fileBase + ce.checked.plan.placement.dataOffset) args (σ ++ [.other 0]) := by
      rw [← hcall]
      exact .inr (.inl ⟨t₀, c', ρ₀, hre, hst, hd, hpre.trans (List.prefix_append _ _)⟩)
    exact .inr (Outcome.wrong_of_other
      (Shows.refines (IxCC.Exe.Machine.callRefines_at h (IxCC.Exe.Machine.machine_root hm)) hshows))

/-- **Shipped-file trailer transfer for machine executables (immortal and zero-RC)**: any shipped `.ix.cert`
file passing `checkTrailer ce.checked.bytes payload shipped = true` satisfies the exact
same `Process.Outcome` as `ce.checked.bytes`. -/
theorem machine_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a) {r : Recheck.Root}
    (hm : IxCC.Exe.machine a = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys}
    (hσ : Trace (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ) :
    Outcome (IxCC.Exe.Machine.srcCall a) (fun s e => a.front.GoesWrong (0, [s, e]))
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨sig, hroot⟩ := machine_linkedRoot h hm
  have hs := machine_shell_trailer_sound ce hroot hargs hload hnh (execAgree_trailer hchk) heq hσ
  have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.object a.linkedRoots)
      ce.checked.plan.placement.textSize = IxCC.Exe.Machine.objCallAt a := by
    rw [textSize_eq h ce]; rfl
  rw [hcall] at hs
  exact Shows.refines (IxCC.Exe.Machine.callRefines_at h (IxCC.Exe.Machine.machine_root hm)) hs

/-- **Shipped-file `Unspecified` exclusion for machine executables (immortal and zero-RC)**. -/
theorem machine_exe_trailer_unspecified {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a) {r : Recheck.Root}
    (hm : IxCC.Exe.machine a = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img s : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys}
    (hr : Run (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ s)
    (hu : Unspecified (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s) :
    ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.srcCall a)
        (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
      a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
      started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ :=
  Outcome.wrong_of_other
    (machine_exe_trailer_sound h hm ce hchk hargs hload hnh heq (Run.other_of_unspecified hr hu 0))

/-- **Machine executable `Kept` (plain-RC)** on core or shipped `.ix.cert` images. -/
theorem Rc.machine_exe_kept {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {r : Recheck.Root} (hm : IxCC.Exe.machine a' = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a'.object) {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ s_img t : ByteEval.State} (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hr : Run img s_img σ t) :
    (∀ x, OutsideSegments L.segments x → t.core.memory.bytes x = s_img.core.memory.bytes x) ∨
    ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.Rc.srcCall a)
        (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
      a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
      started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨hhead, hp, sig, hty⟩ := machine_spec hm
  have hhead' : a.roots.head? = some r := hhead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have h0 := head_linkedRoot hfst hhead'
  have hroot : a.linkedRoots[0]? = some { symbol := r.symbol, params := 2, ty := some (sig, .nat) } := by
    rw [← hp, ← hty]; exact h0
  rcases machine_shell_kept ce hroot hargs hload hnh hag heq hr with hk | ⟨t₀, c', ρ₀, hre, hst, hd, hpre⟩
  · exact .inl hk
  · obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
    have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.backend.object a.linkedRoots)
        ce.checked.plan.placement.textSize = IxCC.Exe.Machine.Rc.objCallAt a := by
      rw [textSize_of_emit hemit ce]; rfl
    have hshows : Shows (IxCC.Exe.Machine.Rc.objCallAt a)
        (fileBase + ce.checked.plan.placement.dataOffset) args (σ ++ [.other 0]) := by
      rw [← hcall]
      exact .inr (.inl ⟨t₀, c', ρ₀, hre, hst, hd, hpre.trans (List.prefix_append _ _)⟩)
    have hmr : IxCC.Exe.Machine.MachineRoot a.front.src := IxCC.Exe.Machine.machine_root hm
    exact .inr (Outcome.wrong_of_other (Shows.refines (IxCC.Exe.Machine.Rc.callRefines_at h hmr) hshows))

/-- **Shipped-file trailer transfer for machine executables (plain-RC)**: any shipped `.ix.cert` file passing
`checkTrailer ce.checked.bytes payload shipped = true` satisfies the exact same
`Process.Outcome` as `ce.checked.bytes`. -/
theorem Rc.machine_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {r : Recheck.Root} (hm : IxCC.Exe.machine a' = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a'.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys}
    (hσ : Trace (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ) :
    Outcome (IxCC.Exe.Machine.Rc.srcCall a) (fun s e => a.front.GoesWrong (0, [s, e]))
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨hhead, hp, sig, hty⟩ := machine_spec hm
  have hhead' : a.roots.head? = some r := hhead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have h0 := head_linkedRoot hfst hhead'
  have hroot : a.linkedRoots[0]? = some { symbol := r.symbol, params := 2, ty := some (sig, .nat) } := by
    rw [← hp, ← hty]; exact h0
  have hs := machine_shell_trailer_sound ce hroot hargs hload hnh (execAgree_trailer hchk) heq hσ
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.backend.object a.linkedRoots)
      ce.checked.plan.placement.textSize = IxCC.Exe.Machine.Rc.objCallAt a := by
    rw [textSize_of_emit hemit ce]; rfl
  have hs' : Shows (IxCC.Exe.Machine.Rc.objCallAt a)
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    rw [← hcall]; exact hs
  exact Shows.refines (IxCC.Exe.Machine.Rc.callRefines_at h (IxCC.Exe.Machine.machine_root hm)) hs'

/-- **Shipped-file `Unspecified` exclusion for machine executables (plain-RC)**. -/
theorem Rc.machine_exe_trailer_unspecified {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {r : Recheck.Root} (hm : IxCC.Exe.machine a' = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a'.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img s : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys}
    (hr : Run (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ s)
    (hu : Unspecified (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s) :
    ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.Rc.srcCall a)
        (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
      a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
      started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ :=
  Outcome.wrong_of_other
    (Rc.machine_exe_trailer_sound h h' hm ce hchk hargs hload hnh heq (Run.other_of_unspecified hr hu 0))

/-- **Machine executable `Kept` (certified `--opt` zero-RC / immortal)** on core or shipped images. -/
theorem Opt.machine_exe_kept {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {r : Recheck.Root} (hm : IxCC.Exe.machine a.toRecheckArtifact = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.toRecheckArtifact.object) {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ s_img t : ByteEval.State} (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hr : Run img s_img σ t) :
    (∀ x, OutsideSegments L.segments x → t.core.memory.bytes x = s_img.core.memory.bytes x) ∨
    ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.Opt.srcCall a)
        (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
      a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
      started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ := by
  obtain ⟨hhead, hp, sig, hty⟩ := machine_spec hm
  have hhead' : a.roots.head? = some r := hhead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have h0 := head_linkedRoot hfst hhead'
  have hroot : a.linkedRoots[0]? = some { symbol := r.symbol, params := 2, ty := some (sig, .nat) } := by
    rw [← hp, ← hty]; exact h0
  rcases machine_shell_kept ce hroot hargs hload hnh hag heq hr with hk | ⟨t₀, c', ρ₀, hre, hst, hd, hpre⟩
  · exact .inl hk
  · obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOpt_parts h
    have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.backend.object a.linkedRoots)
        ce.checked.plan.placement.textSize = IxCC.Exe.Machine.Opt.objCallAt a := by
      rw [textSize_of_emit hemit ce]; rfl
    have hshows : Shows (IxCC.Exe.Machine.Opt.objCallAt a)
        (fileBase + ce.checked.plan.placement.dataOffset) args (σ ++ [.other 0]) := by
      rw [← hcall]
      exact .inr (.inl ⟨t₀, c', ρ₀, hre, hst, hd, hpre.trans (List.prefix_append _ _)⟩)
    have hmr : IxCC.Exe.Machine.MachineRoot a.front.src := IxCC.Exe.Machine.machine_root hm
    exact .inr (Outcome.wrong_of_other (Shows.refines (IxCC.Exe.Machine.Opt.callRefines_at h hmr) hshows))

/-- **Shipped-file trailer transfer for machine executables (certified `--opt` zero-RC / immortal)**. -/
theorem Opt.machine_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {r : Recheck.Root} (hm : IxCC.Exe.machine a.toRecheckArtifact = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.toRecheckArtifact.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys}
    (hσ : Trace (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ) :
    Outcome (IxCC.Exe.Machine.Opt.srcCall a) (fun s e => a.front.GoesWrong (0, [s, e]))
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨hhead, hp, sig, hty⟩ := machine_spec hm
  have hhead' : a.roots.head? = some r := hhead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have h0 := head_linkedRoot hfst hhead'
  have hroot : a.linkedRoots[0]? = some { symbol := r.symbol, params := 2, ty := some (sig, .nat) } := by
    rw [← hp, ← hty]; exact h0
  have hs := machine_shell_trailer_sound ce hroot hargs hload hnh (execAgree_trailer hchk) heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOpt_parts h
  have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.backend.object a.linkedRoots)
      ce.checked.plan.placement.textSize = IxCC.Exe.Machine.Opt.objCallAt a := by
    rw [textSize_of_emit hemit ce]; rfl
  have hs' : Shows (IxCC.Exe.Machine.Opt.objCallAt a)
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    rw [← hcall]; exact hs
  exact Shows.refines (IxCC.Exe.Machine.Opt.callRefines_at h (IxCC.Exe.Machine.machine_root hm)) hs'

/-- **Machine executable `Kept` (certified `--opt` plain-RC)** on core or shipped images. -/
theorem RcOpt.machine_exe_kept {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {r : Recheck.Root} (hm : IxCC.Exe.machine a.toRecheckArtifact = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.toRecheckArtifact.object) {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ s_img t : ByteEval.State} (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys} (hr : Run img s_img σ t) :
    (∀ x, OutsideSegments L.segments x → t.core.memory.bytes x = s_img.core.memory.bytes x) ∨
    ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.RcOpt.srcCall a)
        (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
      a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
      started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ := by
  obtain ⟨hhead, hp, sig, hty⟩ := machine_spec hm
  have hhead' : a.roots.head? = some r := hhead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have h0 := head_linkedRoot hfst hhead'
  have hroot : a.linkedRoots[0]? = some { symbol := r.symbol, params := 2, ty := some (sig, .nat) } := by
    rw [← hp, ← hty]; exact h0
  rcases machine_shell_kept ce hroot hargs hload hnh hag heq hr with hk | ⟨t₀, c', ρ₀, hre, hst, hd, hpre⟩
  · exact .inl hk
  · obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
    have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.backend.object a.linkedRoots)
        ce.checked.plan.placement.textSize = IxCC.Exe.Machine.RcOpt.objCallAt a := by
      rw [textSize_of_emit hemit ce]; rfl
    have hshows : Shows (IxCC.Exe.Machine.RcOpt.objCallAt a)
        (fileBase + ce.checked.plan.placement.dataOffset) args (σ ++ [.other 0]) := by
      rw [← hcall]
      exact .inr (.inl ⟨t₀, c', ρ₀, hre, hst, hd, hpre.trans (List.prefix_append _ _)⟩)
    have hmr : IxCC.Exe.Machine.MachineRoot a.front.src := IxCC.Exe.Machine.machine_root hm
    exact .inr (Outcome.wrong_of_other (Shows.refines (IxCC.Exe.Machine.RcOpt.callRefines_at h hmr) hshows))

/-- **Shipped-file trailer transfer for machine executables (certified `--opt` plain-RC)**. -/
theorem RcOpt.machine_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {r : Recheck.Root} (hm : IxCC.Exe.machine a.toRecheckArtifact = .ok r) {L : Machine.Layout}
    (ce : Machine.Certified L r.symbol a.toRecheckArtifact.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ s_img : ByteEval.State}
    (hload : Loaded ce.checked args s₀)
    (hnh : ArgBlock s₀.core.memory (s₀.core.readReg .rsp) args
      (fun a => OutsideSegments L.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s₀ s_img) {σ : List Sys}
    (hσ : Trace (shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ) :
    Outcome (IxCC.Exe.Machine.RcOpt.srcCall a) (fun s e => a.front.GoesWrong (0, [s, e]))
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨hhead, hp, sig, hty⟩ := machine_spec hm
  have hhead' : a.roots.head? = some r := hhead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have h0 := head_linkedRoot hfst hhead'
  have hroot : a.linkedRoots[0]? = some { symbol := r.symbol, params := 2, ty := some (sig, .nat) } := by
    rw [← hp, ← hty]; exact h0
  have hs := machine_shell_trailer_sound ce hroot hargs hload hnh (execAgree_trailer hchk) heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hcall : IxCC.Exe.Machine.objCallAtOf (linkedOf a.backend.object a.linkedRoots)
      ce.checked.plan.placement.textSize = IxCC.Exe.Machine.RcOpt.objCallAt a := by
    rw [textSize_of_emit hemit ce]; rfl
  have hs' : Shows (IxCC.Exe.Machine.RcOpt.objCallAt a)
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    rw [← hcall]; exact hs
  exact Shows.refines (IxCC.Exe.Machine.RcOpt.callRefines_at h (IxCC.Exe.Machine.machine_root hm)) hs'

end IxCC.X86.Exe.Cert
