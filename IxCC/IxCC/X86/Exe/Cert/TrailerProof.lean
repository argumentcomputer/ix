import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Process
import IxCC.X86.Exe.Machine.Proof.Call
import IxCC.X86.Exe.Machine.Proof.Placement
import IxCC.X86.Exe.Machine.Proof.Steps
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
  simp only [Read.mul56_eq] at hp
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
    simp only [Read.mul56_eq]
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
  simp only [alignUp4096_eq, alignUp8_eq]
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
    simp only [alignUp4096_eq, alignUp8_eq]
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
    simp only [alignUp4096_eq, alignUp8_eq]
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
      simp only [alignUp4096_eq, alignUp8_eq]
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
  zmms : s₁.core.zmms = s₂.core.zmms
  bytes : ∀ a, ¬ HeaderAddr a → s₁.core.memory.bytes a = s₂.core.memory.bytes a

theorem HeaderEquiv.refl (s : ByteEval.State) : HeaderEquiv s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem HeaderEquiv.symm {s₁ s₂ : ByteEval.State} (h : HeaderEquiv s₁ s₂) : HeaderEquiv s₂ s₁ :=
  ⟨h.rip.symm, h.flags.symm, h.regs.symm, h.xmms.symm, h.zmms.symm, fun a ha => (h.bytes a ha).symm⟩

theorem HeaderEquiv.trans {s₁ s₂ s₃ : ByteEval.State} (h₁ : HeaderEquiv s₁ s₂) (h₂ : HeaderEquiv s₂ s₃) :
    HeaderEquiv s₁ s₃ :=
  ⟨h₁.rip.trans h₂.rip, h₁.flags.trans h₂.flags, h₁.regs.trans h₂.regs, h₁.xmms.trans h₂.xmms,
    h₁.zmms.trans h₂.zmms, fun a ha => (h₁.bytes a ha).trans (h₂.bytes a ha)⟩

theorem HeaderEquiv.withPerms_left {s₁ s₂ : ByteEval.State} (h : HeaderEquiv s₁ s₂) (R W : Word → Bool) :
    HeaderEquiv (s₁.withPerms R W) s₂ :=
  ⟨h.rip, h.flags, h.regs, h.xmms, h.zmms, h.bytes⟩

theorem HeaderEquiv.withPerms_right {s₁ s₂ : ByteEval.State} (h : HeaderEquiv s₁ s₂) (R W : Word → Bool) :
    HeaderEquiv s₁ (s₂.withPerms R W) :=
  ⟨h.rip, h.flags, h.regs, h.xmms, h.zmms, h.bytes⟩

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
  ⟨rfl, rfl, rfl, rfl, rfl, fun a ha => by simp [restoreHeaderState, ha]⟩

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

theorem decodeAvx512At_transfer {core img : ByteArray} (hag : ExecAgree core img)
    {pos : Nat} (h64 : 64 ≤ pos) {d : ByteEval.DecodedAvx512}
    (hd : ByteEval.decodeAvx512At core pos = some d) :
    ByteEval.decodeAvx512At img pos = some d := by
  have hlt : pos < core.size := ByteEval.decodeAvx512At_lt hd
  have htail : ∀ (tail : ByteArray), tail = core.extract 64 core.size →
      ByteEval.decodeAvx512At img pos = some d := by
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
    have htailExtract : tail.extract (pos - 64) tail.size = core.extract pos core.size := by
      apply ByteArray.ext
      apply Array.ext
      · rw [← ByteArray.size, ← ByteArray.size, ByteArray.size_extract, ByteArray.size_extract]; omega
      · intro i hi1 hi2
        have hi : i < core.size - pos := by
          rw [← ByteArray.size, ByteArray.size_extract] at hi2; omega
        have he1 : (tail.extract (pos - 64) tail.size).data[i]? = tail.data[(pos - 64) + i]? := by
          rw [ByteArray.data_extract, Array.getElem?_extract,
            ite_eq_left (by change i < min tail.size tail.size - (pos - 64); omega)]
        have he2 : (core.extract pos core.size).data[i]? = core.data[pos + i]? := by
          rw [ByteArray.data_extract, Array.getElem?_extract,
            ite_eq_left (by change i < min core.size core.size - pos; omega)]
        have hEq := hcoreW (pos - 64 + i) (by omega)
        rw [show 64 + (pos - 64 + i) = pos + i by omega,
          byteArray_getElem?_eq_data, byteArray_getElem?_eq_data] at hEq
        rw [Array.getElem?_eq_getElem hi1] at he1
        rw [Array.getElem?_eq_getElem hi2] at he2
        exact Option.some.inj (he1.trans (hEq.symm.trans he2.symm))
    have htailDec : ByteEval.decodeAvx512At tail (pos - 64) = some d := by
      have h1 : pos ≤ core.size := Nat.le_of_lt hlt
      have h2 : pos - 64 ≤ tail.size := by omega
      have hdec1 : Avx2.Avx512.decodeAt tail (pos - 64) = Avx2.Avx512.decodeAt core pos := by
        unfold Avx2.Avx512.decodeAt
        rw [ite_eq_left h1, ite_eq_left h2, htailExtract]
      have hdec2 : Avx2.Avx512.Ext.decodeExtAt tail (pos - 64) = Avx2.Avx512.Ext.decodeExtAt core pos := by
        unfold Avx2.Avx512.Ext.decodeExtAt
        rw [ite_eq_left h1, ite_eq_left h2, htailExtract]
      unfold ByteEval.decodeAvx512At at hd ⊢
      rw [hdec1, hdec2]
      exact hd
    have hwin := ByteEval.decodeAvx512At_window (drop_window himgW) htailDec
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
      have heval : ad.eval { registers := before.registers, memory := before.memory.withPerms R₂ W₂, xmms := before.xmms, zmms := before.zmms } =
          ad.eval { registers := before.registers, memory := before.memory.withPerms R₁ W₁, xmms := before.xmms, zmms := before.zmms } := rfl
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
            cases c₁ with | mk regs mem xmms zmms =>
              cases mem with | mk b r w =>
                simp only [Core.withPerms, Memory.withPerms]
                have hr' : r = R₁ := hfr.readable; have hw' : w = W₁ := hfr.writable
                subst hr'; subst hw'; rfl
          rw [except_bind_eq (hsv h₁)]
          exact ih c₁ args res.tail (by rw [← h1eq]; exact hw)
        · obtain ⟨c₁, h₁, hw⟩ := ByteAgree.bind_ok hw
          have h1eq : c₁ = c₁.withPerms R₁ W₁ := by
            have hfr := ByteAgree.storeVec_frame h₁
            cases c₁ with | mk regs mem xmms zmms =>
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
            cases c₁ with | mk regs mem xmms zmms =>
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
            cases c₁ with | mk regs mem xmms zmms =>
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
        (({ registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms, zmms := s.core.zmms } : Core).readReg .rsp - 8)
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
        (({ registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms, zmms := s.core.zmms } : Core).readReg .rsp)).mapError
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
      have hexec' : (o.exec args { registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms, zmms := s.core.zmms } s.flags).mapError ByteEval.Fault.ofExec =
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
        cases st with | mk regs mem xmms zmms =>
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
      have hexec' : (o.exec args { registers := s.core.registers, memory := s.core.memory.withPerms R₂ W₂, xmms := s.core.xmms, zmms := s.core.zmms } s.flags).mapError ByteEval.Fault.ofExec =
          .ok ((writeImplicits fin' (desc o).implicit out.implicit).withPerms R₂ W₂,
               s.flags.merge (desc o).flagsOut out.flags) := by
        unfold Op.exec
        dsimp only [Core.withPerms] at hrun'
        rw [except_bind_eq hrun']; rfl
      rw [except_bind_eq hexec']; rfl

theorem executeAvx512_mono_perms {R₁ W₁ R₂ W₂ : Word → Bool}
    (hR : ∀ a, R₁ a = true → R₂ a = true) (hW : ∀ a, W₁ a = true → W₂ a = true)
    {d : ByteEval.DecodedAvx512} {s u : ByteEval.State}
    (h : ByteEval.executeAvx512 d (s.withPerms R₁ W₁) = .ok u) :
    ByteEval.executeAvx512 d (s.withPerms R₂ W₂) = .ok (u.withPerms R₂ W₂) := by
  have read512_mono : ∀ {m : Memory} {a : Word} {v : BitVec 512},
      Avx2.Avx512.read512? (m.withPerms R₁ W₁) a = .ok v →
      Avx2.Avx512.read512? (m.withPerms R₂ W₂) a = .ok v := by
    intro m a v hr
    unfold Avx2.Avx512.read512? at hr ⊢
    simp only [Memory.withPerms] at hr ⊢
    by_cases hra : Memory.rangeAllowed R₁ a 64 = true
    · simp only [hra, ↓reduceIte] at hr
      simp only [rangeAllowed_mono hR a 64 hra, ↓reduceIte]
      exact hr
    · simp only [hra] at hr; cases hr
  have write512_mono : ∀ {m m' : Memory} {a : Word} {v : BitVec 512},
      Avx2.Avx512.write512? (m.withPerms R₁ W₁) a v = .ok m' →
      Avx2.Avx512.write512? (m.withPerms R₂ W₂) a v = .ok (m'.withPerms R₂ W₂) := by
    intro m m' a v hw
    unfold Avx2.Avx512.write512? at hw ⊢
    simp only [Memory.withPerms] at hw ⊢
    by_cases hwa : Memory.rangeAllowed W₁ a 64 = true
    · simp only [hwa, ↓reduceIte] at hw
      simp only [rangeAllowed_mono hW a 64 hwa, ↓reduceIte]
      cases hw
      change Except.ok (Avx2.Avx512.writeBytes64 (m.withPerms R₂ W₂) a v) =
        Except.ok ((Avx2.Avx512.writeBytes64 (m.withPerms R₁ W₁) a v).withPerms R₂ W₂)
      rw [ByteAgree.writeBytes64_withPerms, ByteAgree.writeBytes64_withPerms]; rfl
    · simp only [hwa] at hw; cases hw
  have read_mono : ∀ {m : Memory} {w : Width} {a v : Word},
      (m.withPerms R₁ W₁).read? w a = .ok v → (m.withPerms R₂ W₂).read? w a = .ok v := by
    intro m w a v hr
    unfold Memory.read? at hr ⊢
    simp only [Memory.withPerms] at hr ⊢
    by_cases hra : Memory.rangeAllowed R₁ a w.bytes = true
    · simp only [hra, ↓reduceIte] at hr
      simp only [rangeAllowed_mono hR a _ hra, ↓reduceIte]
      cases hr; unfold Memory.read
      change Except.ok ((m.withPerms R₂ W₂).readLittle a w.bytes) = Except.ok ((m.withPerms R₁ W₁).readLittle a w.bytes)
      rw [ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms]
    · simp only [hra] at hr; cases hr
  have read128_mono : ∀ {m : Memory} {a : Word} {v : Vec128},
      (m.withPerms R₁ W₁).read128? a = .ok v → (m.withPerms R₂ W₂).read128? a = .ok v := by
    intro m a v hr
    unfold Memory.read128? at hr ⊢
    simp only [Memory.withPerms] at hr ⊢
    by_cases hra : Memory.rangeAllowed R₁ a 16 = true
    · simp only [hra, ↓reduceIte] at hr
      simp only [rangeAllowed_mono hR a 16 hra, ↓reduceIte]
      cases hr; unfold Memory.read128 Memory.read64 Memory.read
      change Except.ok (Vec128.ofWords ((m.withPerms R₂ W₂).readLittle a 8) ((m.withPerms R₂ W₂).readLittle (a + 8) 8)) =
        Except.ok (Vec128.ofWords ((m.withPerms R₁ W₁).readLittle a 8) ((m.withPerms R₁ W₁).readLittle (a + 8) 8))
      rw [ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms,
        ByteAgree.readLittle_withPerms, ByteAgree.readLittle_withPerms]
    · simp only [hra] at hr; cases hr
  let st1 : Avx2.Avx512.Avx512State :=
    { core := s.core.withPerms R₁ W₁, zmms := ByteEval.zmmOfCore s.core.zmms, rip := s.rip, flags := s.flags }
  let st2 : Avx2.Avx512.Avx512State :=
    { core := s.core.withPerms R₂ W₂, zmms := ByteEval.zmmOfCore s.core.zmms, rip := s.rip, flags := s.flags }
  have hsetZmm : ∀ (dst : Avx2.Avx512.Zmm) (v : BitVec 512),
      st2.setZmm dst v = { (st1.setZmm dst v) with core := (st1.setZmm dst v).core.withPerms R₂ W₂ } := by
    intro dst v; unfold Avx2.Avx512.Avx512State.setZmm; cases dst.toXmm? <;> rfl
  have hcore_mono : ∀ (i : Avx2.Avx512.Avx512Instr) (st' : Avx2.Avx512.Avx512State),
      Avx2.Avx512.Avx512State.execInstr i st1 = .ok st' →
      Avx2.Avx512.Avx512State.execInstr i st2 = .ok { st' with core := st'.core.withPerms R₂ W₂ } := by
    intro i st' hx
    cases i with
    | vmovdqu64Load dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        change ((Avx2.Avx512.read512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core)).mapError _ >>= _) = _ at hx
        cases hr : Avx2.Avx512.read512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
        | ok v =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            change ((Avx2.Avx512.read512? (s.core.memory.withPerms R₂ W₂) (addr.eval s.core)).mapError _ >>= _) = _
            rw [read512_mono hr]
            simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            exact hsetZmm dst v
    | vmovdqu64Store addr src =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        change ((Avx2.Avx512.write512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core) (st1.readZmm src)).mapError _ >>= _) = _ at hx
        cases hw : Avx2.Avx512.write512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core) (st1.readZmm src) with
        | error _ => simp [hw, Except.mapError, bind, Except.bind] at hx
        | ok m' =>
            simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            change ((Avx2.Avx512.write512? (s.core.memory.withPerms R₂ W₂) (addr.eval s.core) (st1.readZmm src)).mapError _ >>= _) = _
            rw [write512_mono hw]; rfl
    | vmovdqa64Load dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        dsimp only at hx ⊢
        split at hx
        · cases hx
        · rename_i hal
          have hal2 : ¬((addr.eval st2.core).toNat % 64 != 0) = true := hal
          simp only [hal2]
          change ((Avx2.Avx512.read512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core)).mapError _ >>= _) = _ at hx
          cases hr : Avx2.Avx512.read512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core) with
          | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
          | ok v =>
              simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
              subst hx
              change ((Avx2.Avx512.read512? (s.core.memory.withPerms R₂ W₂) (addr.eval s.core)).mapError _ >>= _) = _
              rw [read512_mono hr]
              simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
              exact hsetZmm dst v
    | vmovdqa64Store addr src =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        dsimp only at hx ⊢
        split at hx
        · cases hx
        · rename_i hal
          have hal2 : ¬((addr.eval st2.core).toNat % 64 != 0) = true := hal
          simp only [hal2]
          change ((Avx2.Avx512.write512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core) (st1.readZmm src)).mapError _ >>= _) = _ at hx
          cases hw : Avx2.Avx512.write512? (s.core.memory.withPerms R₁ W₁) (addr.eval s.core) (st1.readZmm src) with
          | error _ => simp [hw, Except.mapError, bind, Except.bind] at hx
          | ok m' =>
              simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
              subst hx
              change ((Avx2.Avx512.write512? (s.core.memory.withPerms R₂ W₂) (addr.eval s.core) (st1.readZmm src)).mapError _ >>= _) = _
              rw [write512_mono hw]; rfl
    | vpbroadcastqMem dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U? at hx ⊢
        change (((s.core.memory.withPerms R₁ W₁).read? .w64 (addr.eval s.core)).mapError _ >>= _) = _ at hx
        cases hr : (s.core.memory.withPerms R₁ W₁).read? .w64 (addr.eval s.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
        | ok w =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            change (((s.core.memory.withPerms R₂ W₂).read? .w64 (addr.eval s.core)).mapError _ >>= _) = _
            rw [read_mono hr]
            simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            exact hsetZmm dst _
    | vpbroadcastdMem dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.read32U? at hx ⊢
        change ((((s.core.memory.withPerms R₁ W₁).read? .w32 (addr.eval s.core)).map _).mapError _ >>= _) = _ at hx
        cases hr : (s.core.memory.withPerms R₁ W₁).read? .w32 (addr.eval s.core) with
        | error _ => simp [hr, Except.map, Except.mapError, bind, Except.bind] at hx
        | ok w =>
            simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            change ((((s.core.memory.withPerms R₂ W₂).read? .w32 (addr.eval s.core)).map _).mapError _ >>= _) = _
            rw [read_mono hr]
            simp only [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            exact hsetZmm dst _
    | vpbroadcastbMem dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.read8U? at hx ⊢
        change ((((s.core.memory.withPerms R₁ W₁).read? .w8 (addr.eval s.core)).map _).mapError _ >>= _) = _ at hx
        cases hr : (s.core.memory.withPerms R₁ W₁).read? .w8 (addr.eval s.core) with
        | error _ => simp [hr, Except.map, Except.mapError, bind, Except.bind] at hx
        | ok w =>
            simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            change ((((s.core.memory.withPerms R₂ W₂).read? .w8 (addr.eval s.core)).map _).mapError _ >>= _) = _
            rw [read_mono hr]
            simp only [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            exact hsetZmm dst _
    | vzeroupper =>
        simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at hx ⊢; subst hx; rfl
    | _ =>
        simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at hx ⊢
        subst hx; exact hsetZmm _ _
  have hext_mono : ∀ (i : Avx2.Avx512.Ext.Avx512ExtInstr) (st' : Avx2.Avx512.Avx512State),
      Avx2.Avx512.Ext.execExtInstr i st1 = .ok st' →
      Avx2.Avx512.Ext.execExtInstr i st2 = .ok { st' with core := st'.core.withPerms R₂ W₂ } := by
    intro i st' hx
    cases i with
    | vinserti64x2Mem dst s1 addr imm =>
        unfold Avx2.Avx512.Ext.execExtInstr at hx ⊢
        change (((s.core.memory.withPerms R₁ W₁).read128? (addr.eval s.core)).mapError _ >>= _) = _ at hx
        cases hr : (s.core.memory.withPerms R₁ W₁).read128? (addr.eval s.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
        | ok v =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            change (((s.core.memory.withPerms R₂ W₂).read128? (addr.eval s.core)).mapError _ >>= _) = _
            rw [read128_mono hr]
            simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            exact hsetZmm dst _
    | _ =>
        simp only [Avx2.Avx512.Ext.execExtInstr, Except.ok.injEq] at hx ⊢
        subst hx; exact hsetZmm _ _
  unfold ByteEval.executeAvx512 at h ⊢
  dsimp only at h ⊢
  cases d with
  | core i len =>
      dsimp only at h ⊢
      cases hx : Avx2.Avx512.Avx512State.execInstr i st1 with
      | error e => rw [show (⟨(s.withPerms R₁ W₁).core, ByteEval.zmmOfCore (s.withPerms R₁ W₁).core.zmms,
          (s.withPerms R₁ W₁).rip, (s.withPerms R₁ W₁).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at h; cases e <;> cases h
      | ok st' =>
          rw [show (⟨(s.withPerms R₁ W₁).core, ByteEval.zmmOfCore (s.withPerms R₁ W₁).core.zmms,
            (s.withPerms R₁ W₁).rip, (s.withPerms R₁ W₁).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at h
          cases h
          rw [show (⟨(s.withPerms R₂ W₂).core, ByteEval.zmmOfCore (s.withPerms R₂ W₂).core.zmms,
            (s.withPerms R₂ W₂).rip, (s.withPerms R₂ W₂).flags⟩ : Avx2.Avx512.Avx512State) = st2 from rfl,
            hcore_mono i st' hx]; rfl
  | ext i len =>
      dsimp only at h ⊢
      cases hx : Avx2.Avx512.Ext.execExtInstr i st1 with
      | error e => rw [show (⟨(s.withPerms R₁ W₁).core, ByteEval.zmmOfCore (s.withPerms R₁ W₁).core.zmms,
          (s.withPerms R₁ W₁).rip, (s.withPerms R₁ W₁).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at h; cases e <;> cases h
      | ok st' =>
          rw [show (⟨(s.withPerms R₁ W₁).core, ByteEval.zmmOfCore (s.withPerms R₁ W₁).core.zmms,
            (s.withPerms R₁ W₁).rip, (s.withPerms R₁ W₁).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at h
          cases h
          rw [show (⟨(s.withPerms R₂ W₂).core, ByteEval.zmmOfCore (s.withPerms R₂ W₂).core.zmms,
            (s.withPerms R₂ W₂).rip, (s.withPerms R₂ W₂).flags⟩ : Avx2.Avx512.Avx512State) = st2 from rfl,
            hext_mono i st' hx]; rfl

/-! ### `HeaderEquiv` Congruence + `W`-Frame on `ByteEval.execute` -/

private theorem op_exec_zmms {o : Op} {args : List Arg} {c c' : Core} {fl fl' : ByteEval.Flags}
    (h : o.exec args c fl = .ok (c', fl')) : c'.zmms = c.zmms := by
  have hst : ∀ {b c1 c2 : Core} {w : Width} {v : Word} {a : Arg},
      a.store b w v c1 = .ok c2 → c2.zmms = c1.zmms := by
    intro b c1 c2 w v a hs; cases a with
    | reg _ => cases hs; cases w <;> rfl
    | xmm _ => cases hs; rfl
    | imm _ => cases hs; rfl
    | mem _ => obtain ⟨m', _, hc⟩ := ByteAgree.bind_ok hs; cases hc; rfl
  have hstv : ∀ {b c1 c2 : Core} {sl : Slot} {v : RegVal} {a : Arg},
      a.storeVec b sl v c1 = .ok c2 → c2.zmms = c1.zmms := by
    intro b c1 c2 sl v a hs; cases a with
    | xmm _ => cases hs; rfl
    | reg _ => cases hs; cases sl.width <;> rfl
    | imm _ => cases hs; rfl
    | mem _ =>
        unfold Arg.storeVec at hs; dsimp only at hs
        cases hvc : sl.vec <;> simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs
        · obtain ⟨m', _, hc⟩ := ByteAgree.bind_ok hs; cases hc; rfl
        · obtain ⟨m', _, hc⟩ := ByteAgree.bind_ok hs; cases hc; rfl
  have hws : ∀ (sls : List Slot) {b c1 c2 : Core} (as : List Arg) (rs : List Word),
      writeSlots b c1 sls as rs = .ok c2 → c2.zmms = c1.zmms := by
    intro sls; induction sls with
    | nil => intro b c1 c2 as rs h; cases as <;> (cases h; rfl)
    | cons sl sls ih =>
        intro b c1 c2 as rs h; cases as with
        | nil => cases h; rfl
        | cons a as =>
            unfold writeSlots at h
            cases hrole : sl.role <;> simp only [hrole] at h
            · exact ih as rs h
            · obtain ⟨m, h1, h2⟩ := ByteAgree.bind_ok h; exact (ih as rs.tail h2).trans (hst h1)
            · obtain ⟨m, h1, h2⟩ := ByteAgree.bind_ok h; exact (ih as rs.tail h2).trans (hst h1)
            · exact ih as rs h
  have hwvs : ∀ (sls : List Slot) {b c1 c2 : Core} (as : List Arg) (rs : List RegVal),
      writeVecSlots b c1 sls as rs = .ok c2 → c2.zmms = c1.zmms := by
    intro sls; induction sls with
    | nil => intro b c1 c2 as rs h; cases as <;> (cases h; rfl)
    | cons sl sls ih =>
        intro b c1 c2 as rs h; cases as with
        | nil => cases h; rfl
        | cons a as =>
            unfold writeVecSlots at h
            cases hrole : sl.role <;> simp only [hrole] at h
            · exact ih as rs h
            · obtain ⟨m, h1, h2⟩ := ByteAgree.bind_ok h; exact (ih as rs.tail h2).trans (hstv h1)
            · obtain ⟨m, h1, h2⟩ := ByteAgree.bind_ok h; exact (ih as rs.tail h2).trans (hstv h1)
            · exact ih as rs h
  have hwi : ∀ (is : List Implicit) (c1 : Core) (rs : List Word),
      (writeImplicits c1 is rs).zmms = c1.zmms := by
    intro is; induction is with
    | nil => intro _ _; rfl
    | cons i is ih =>
        intro c1 rs; unfold writeImplicits; split
        · rw [ih]; cases i.width <;> rfl
        · exact ih _ _
  have hstg : ∀ {c1 c2 : Core} {out : SemOut}, o.stage c1 out = .ok c2 → c2.zmms = c1.zmms := by
    intro c1 c2 out hs; unfold Op.stage at hs
    cases hsk : (desc o).stack <;> simp only [hsk] at hs
    · cases hs; rfl
    · obtain ⟨m', _, hc⟩ := ByteAgree.bind_ok hs; cases hc; rfl
    · cases hs; rfl
  unfold Op.exec at h
  obtain ⟨⟨fin, out⟩, hrun, hex⟩ := ByteAgree.bind_ok h; cases hex
  unfold Op.run at hrun
  cases hvec : (desc o).vecSem with
  | some f =>
      simp only [hvec] at hrun
      obtain ⟨_, _, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨fin', hf, hrun⟩ := ByteAgree.bind_ok hrun; cases hrun
      exact hwvs _ _ _ (ByteAgree.mapError_ok hf)
  | none =>
      simp only [hvec] at hrun
      obtain ⟨_, _, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨_, _, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨st1, hs, hrun⟩ := ByteAgree.bind_ok hrun
      obtain ⟨fin', hf, hrun⟩ := ByteAgree.bind_ok hrun; cases hrun
      rw [hwi]
      exact (hws _ _ _ (ByteAgree.mapError_ok hf)).trans (hstg (ByteAgree.mapError_ok hs))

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
            cases mid with | mk regs mem xmms zmms =>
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
            cases mid with | mk regs mem xmms zmms =>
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
            cases mid with | mk regs mem xmms zmms =>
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
            cases mid with | mk regs mem xmms zmms =>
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
      refine ⟨⟨by rw [hEq.rip], hEq.flags, by simp [Core.setReg, Core.readReg, hEq.regs], hEq.xmms, hEq.zmms, hm₂'.1⟩, hm₂'.2⟩
  · intro hOk
    cases hOk
    exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, hEq.xmms, hEq.zmms, hEq.bytes⟩, fun _ _ => rfl⟩
  · intro hOk
    obtain ⟨out, ho, hOk⟩ := ByteAgree.bind_ok hOk
    cases hOk
    rw [← hEq.flags, except_bind_eq ho]
    exact ⟨⟨by rw [hEq.rip], rfl, hEq.regs, hEq.xmms, hEq.zmms, hEq.bytes⟩, fun _ _ => rfl⟩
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
      exact ⟨⟨rfl, hEq.flags, by simp [Core.setReg, Core.readReg, hEq.regs], hEq.xmms, hEq.zmms, hEq.bytes⟩, fun _ _ => rfl⟩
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
      cases hx : o.exec args s₂.core s₂.flags with
      | error f =>
          rw [hx] at hexec_ok
          cases f with | memory _ => trivial | semantic _ => exact hexec_ok.elim
      | ok p =>
          rw [hx] at hexec_ok
          rcases p with ⟨c₂, f₂⟩; rcases hexec_ok with ⟨hc₂, hf₂⟩; subst hf₂
          exact ⟨⟨by rw [hEq.rip], rfl, hc₂.1.1, hc₂.1.2.1,
            (op_exec_zmms he0).trans (hEq.zmms.trans (op_exec_zmms hx).symm), hc₂.1.2.2⟩, hc₂.2⟩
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
        cases st₁ with | mk regs mem xmms zmms =>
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
      cases hx : o.exec args s₂.core s₂.flags with
      | error f =>
          rw [hx] at hexec_ok
          cases f with | memory _ => trivial | semantic _ => exact hexec_ok.elim
      | ok p =>
          rw [hx] at hexec_ok
          rcases p with ⟨c₂, f₂⟩
          rcases hexec_ok with ⟨hc₂, hf₂⟩
          subst hf₂
          exact ⟨⟨by rw [hEq.rip], rfl, hc₂.1.1, hc₂.1.2.1,
            (op_exec_zmms he0).trans (hEq.zmms.trans (op_exec_zmms hx).symm), hc₂.1.2.2⟩, hc₂.2⟩

theorem executeAvx512_equiv_of_strict {W : Word → Bool} {d : ByteEval.DecodedAvx512}
    {s₁ s₂ u₁ : ByteEval.State} (hEq : HeaderEquiv s₁ s₂)
    (hOk : ByteEval.executeAvx512 d (s₁.withPerms noHeaderR W) = .ok u₁) :
    OkRelF (fun u₂ u₁ => HeaderEquiv u₁ u₂ ∧
      ∀ a, W a = false → u₂.core.memory.bytes a = s₂.core.memory.bytes a)
      (ByteEval.executeAvx512 d s₂) u₁ := by
  have eval_eq : ∀ (ad : MemAddr), ad.eval s₂.core = ad.eval s₁.core := fun ad => by
    unfold MemAddr.eval Core.readReg; rw [hEq.regs]
  have read512_eq : ∀ {a : Word} {v : BitVec 512},
      Avx2.Avx512.read512? (s₁.core.memory.withPerms noHeaderR W) a = .ok v →
      OkRel Eq (Avx2.Avx512.read512? s₂.core.memory a) v := by
    intro a v hr
    unfold Avx2.Avx512.read512? at hr ⊢
    simp only [Memory.withPerms] at hr
    by_cases hra : Memory.rangeAllowed noHeaderR a 64 = true
    · simp only [hra, ↓reduceIte] at hr; cases hr
      by_cases hra2 : Memory.rangeAllowed s₂.core.memory.readable a 64 = true
      · simp only [hra2, ↓reduceIte, OkRel]
        congr 1; funext i
        have hnh : noHeaderR (a + UInt64.ofNat i.val) = true := rangeAllowed_forall 64 hra i.val i.isLt
        exact (hEq.bytes _ (noHeaderR_true_iff.mp hnh)).symm
      · simp only [hra2]; trivial
    · simp only [hra] at hr; cases hr
  have write512_eq : ∀ {a : Word} {v : BitVec 512} {m₁' : Memory},
      Avx2.Avx512.write512? (s₁.core.memory.withPerms noHeaderR W) a v = .ok m₁' →
      OkRel (fun m₂' m₁' => (∀ x, ¬ HeaderAddr x → m₁'.bytes x = m₂'.bytes x) ∧
        ∀ x, W x = false → m₂'.bytes x = s₂.core.memory.bytes x)
        (Avx2.Avx512.write512? s₂.core.memory a v) m₁' := by
    intro a v m₁' hw
    unfold Avx2.Avx512.write512? at hw ⊢
    simp only [Memory.withPerms] at hw
    by_cases hwa : Memory.rangeAllowed W a 64 = true
    · simp only [hwa, ↓reduceIte] at hw; cases hw
      by_cases hwa2 : Memory.rangeAllowed s₂.core.memory.writable a 64 = true
      · simp only [hwa2, ↓reduceIte, OkRel]
        have hfold_eq : ∀ (xs : List (Fin 64)) (acc₁ acc₂ : Memory),
            (∀ x, ¬ HeaderAddr x → acc₁.bytes x = acc₂.bytes x) →
            ∀ x, ¬ HeaderAddr x →
              (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc₁).bytes x =
              (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc₂).bytes x := by
          intro xs; induction xs with
          | nil => intro _ _ hb x hx; exact hb x hx
          | cons i xs ih =>
              intro acc₁ acc₂ hb x hx
              simp only [List.foldl_cons]
              apply ih _ _ _ x hx
              intro y hy
              simp only [Memory.writeByte]
              split
              · rfl
              · exact hb y hy
        have hfold_out : ∀ (xs : List (Fin 64)) (acc : Memory) (x : Word), W x = false →
            acc.bytes x = s₂.core.memory.bytes x →
            (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc).bytes x =
              s₂.core.memory.bytes x := by
          intro xs; induction xs with
          | nil => intro _ _ _ hb; exact hb
          | cons i xs ih =>
              intro acc x hx hb
              simp only [List.foldl_cons]
              apply ih _ x hx
              have hne : x ≠ a + UInt64.ofNat i.val := by
                intro heq; have ht := rangeAllowed_forall 64 hwa i.val i.isLt
                rw [heq] at hx; rw [ht] at hx; cases hx
              simp only [Memory.writeByte, beq_iff_eq, hne, ↓reduceIte]; exact hb
        exact ⟨fun x hx => hfold_eq (List.finRange 64) _ _ hEq.bytes x hx,
               fun x hx => hfold_out (List.finRange 64) s₂.core.memory x hx rfl⟩
      · simp only [hwa2]; trivial
    · simp only [hwa] at hw; cases hw
  have read_eq : ∀ {w : Width} {a v : Word},
      (s₁.core.memory.withPerms noHeaderR W).read? w a = .ok v →
      OkRel Eq (s₂.core.memory.read? w a) v := by
    intro w a v hr
    unfold Memory.read? at hr ⊢
    simp only [Memory.withPerms] at hr
    by_cases hra : Memory.rangeAllowed noHeaderR a w.bytes = true
    · simp only [hra, ↓reduceIte] at hr; cases hr
      by_cases hra2 : Memory.rangeAllowed s₂.core.memory.readable a w.bytes = true
      · simp only [hra2, ↓reduceIte, OkRel]
        unfold Memory.read
        change s₂.core.memory.readLittle a w.bytes = (s₁.core.memory.withPerms noHeaderR W).readLittle a w.bytes
        rw [ByteAgree.readLittle_withPerms]
        exact (Memory.readLittle_congr _ _ a w.bytes fun j hj =>
          hEq.bytes _ (noHeaderR_true_iff.mp (rangeAllowed_forall w.bytes hra j hj))).symm
      · simp only [hra2]; trivial
    · simp only [hra] at hr; cases hr
  have read128_eq : ∀ {a : Word} {v : Vec128},
      (s₁.core.memory.withPerms noHeaderR W).read128? a = .ok v →
      OkRel Eq (s₂.core.memory.read128? a) v := by
    intro a v hr
    unfold Memory.read128? at hr ⊢
    simp only [Memory.withPerms] at hr
    by_cases hra : Memory.rangeAllowed noHeaderR a 16 = true
    · simp only [hra, ↓reduceIte] at hr; cases hr
      by_cases hra2 : Memory.rangeAllowed s₂.core.memory.readable a 16 = true
      · simp only [hra2, ↓reduceIte, OkRel, Memory.read128, Memory.read64, Memory.read]
        congr 1
        · exact (Memory.readLittle_congr _ _ a 8 fun j hj =>
            hEq.bytes _ (noHeaderR_true_iff.mp (rangeAllowed_forall 16 hra j (by omega)))).symm
        · exact (Memory.readLittle_congr _ _ (a + 8) 8 fun j hj => by
            have hadd : a + 8 + UInt64.ofNat j = a + UInt64.ofNat (8 + j) := by
              rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
            rw [hadd]; exact hEq.bytes _ (noHeaderR_true_iff.mp (rangeAllowed_forall 16 hra (8 + j) (by omega)))).symm
      · simp only [hra2]; trivial
    · simp only [hra] at hr; cases hr
  have hsetZmm : ∀ (dst : Avx2.Avx512.Zmm) (v : BitVec 512) (len : Nat),
      HeaderEquiv
        { core := { (Avx2.Avx512.Avx512State.setZmm
            { core := s₁.core.withPerms noHeaderR W, zmms := ByteEval.zmmOfCore s₁.core.zmms,
              rip := s₁.rip, flags := s₁.flags } dst v).core with
            zmms := ByteEval.coreOfZmm ((ByteEval.zmmOfCore s₁.core.zmms).set dst v) }
          rip := s₁.rip + UInt64.ofNat len, flags := s₁.flags }
        { core := { (Avx2.Avx512.Avx512State.setZmm
            { core := s₂.core, zmms := ByteEval.zmmOfCore s₂.core.zmms,
              rip := s₂.rip, flags := s₂.flags } dst v).core with
            zmms := ByteEval.coreOfZmm ((ByteEval.zmmOfCore s₂.core.zmms).set dst v) }
          rip := s₂.rip + UInt64.ofNat len, flags := s₂.flags } ∧
      ∀ a, W a = false →
        (Avx2.Avx512.Avx512State.setZmm
          { core := s₂.core, zmms := ByteEval.zmmOfCore s₂.core.zmms,
            rip := s₂.rip, flags := s₂.flags } dst v).core.memory.bytes a = s₂.core.memory.bytes a := by
    intro dst v len
    simp only [Avx2.Avx512.Avx512State.setZmm]
    cases dst.toXmm? with
    | none =>
        exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, hEq.xmms, by rw [hEq.zmms], hEq.bytes⟩, fun _ _ => rfl⟩
    | some x =>
        exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, by simp [Core.setXmm, Core.withPerms, hEq.xmms],
                by rw [hEq.zmms], hEq.bytes⟩, fun _ _ => rfl⟩
  let st1 : Avx2.Avx512.Avx512State :=
    { core := s₁.core.withPerms noHeaderR W, zmms := ByteEval.zmmOfCore s₁.core.zmms, rip := s₁.rip, flags := s₁.flags }
  let st2 : Avx2.Avx512.Avx512State :=
    { core := s₂.core, zmms := ByteEval.zmmOfCore s₂.core.zmms, rip := s₂.rip, flags := s₂.flags }
  have hzmmsEq : st2.zmms = st1.zmms := by simp [st1, st2, hEq.zmms]
  have hrzEq : ∀ src, st2.readZmm src = st1.readZmm src := fun src => by
    simp [Avx2.Avx512.Avx512State.readZmm, hzmmsEq]
  have hlift : ∀ (len : Nat) (res₂ : Except Avx2.Avx512.Avx512Fault Avx2.Avx512.Avx512State) (st₁' : Avx2.Avx512.Avx512State),
      (match res₂ with
        | .ok st₂' =>
            HeaderEquiv
              { core := { st₁'.core with zmms := ByteEval.coreOfZmm st₁'.zmms }, rip := s₁.rip + UInt64.ofNat len, flags := s₁.flags }
              { core := { st₂'.core with zmms := ByteEval.coreOfZmm st₂'.zmms }, rip := s₂.rip + UInt64.ofNat len, flags := s₂.flags } ∧
            ∀ a, W a = false → st₂'.core.memory.bytes a = s₂.core.memory.bytes a
        | .error (.memory _) => True
        | .error _ => False) →
      OkRelF (fun u₂ u₁ => HeaderEquiv u₁ u₂ ∧ ∀ a, W a = false → u₂.core.memory.bytes a = s₂.core.memory.bytes a)
        (match res₂ with
          | .ok st₂' => .ok { core := { st₂'.core with zmms := ByteEval.coreOfZmm st₂'.zmms }, rip := s₂.rip + UInt64.ofNat len, flags := s₂.flags }
          | .error (.memory f) => .error (.memory f)
          | .error (.unaligned64 a) => .error (.unaligned64 a)
          | .error (.decode rip) => .error (.decode rip))
        { core := { st₁'.core with zmms := ByteEval.coreOfZmm st₁'.zmms }, rip := s₁.rip + UInt64.ofNat len, flags := s₁.flags } := by
    intro len res₂ st₁' hres
    cases res₂ with
    | ok st₂' => exact hres
    | error e =>
        cases e with
        | memory _ => trivial
        | unaligned64 _ => exact hres.elim
        | decode _ => exact hres.elim
  have hcore_eq : ∀ (len : Nat) (i : Avx2.Avx512.Avx512Instr) (st₁' : Avx2.Avx512.Avx512State),
      Avx2.Avx512.Avx512State.execInstr i st1 = .ok st₁' →
      match Avx2.Avx512.Avx512State.execInstr i st2 with
      | .ok st₂' =>
          HeaderEquiv
            { core := { st₁'.core with zmms := ByteEval.coreOfZmm st₁'.zmms }, rip := s₁.rip + UInt64.ofNat len, flags := s₁.flags }
            { core := { st₂'.core with zmms := ByteEval.coreOfZmm st₂'.zmms }, rip := s₂.rip + UInt64.ofNat len, flags := s₂.flags } ∧
          ∀ a, W a = false → st₂'.core.memory.bytes a = s₂.core.memory.bytes a
      | .error (.memory _) => True
      | .error _ => False := by
    intro len i st₁' hx
    cases i with
    | vmovdqu64Load dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        change ((Avx2.Avx512.read512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core)).mapError _ >>= _) = _ at hx
        cases hr : Avx2.Avx512.read512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
        | ok v =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            dsimp only
            rw [show st2.core.memory = s₂.core.memory from rfl, show addr.eval st2.core = addr.eval s₁.core from eval_eq addr]
            have hre := read512_eq hr
            cases hr2 : Avx2.Avx512.read512? s₂.core.memory (addr.eval s₁.core) with
            | error _ => trivial
            | ok v2 => rw [hr2] at hre; subst hre; exact hsetZmm dst v2 len
    | vmovdqu64Store addr src =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        change ((Avx2.Avx512.write512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core) (st1.readZmm src)).mapError _ >>= _) = _ at hx
        cases hw : Avx2.Avx512.write512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core) (st1.readZmm src) with
        | error _ => simp [hw, Except.mapError, bind, Except.bind] at hx
        | ok m₁' =>
            simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            dsimp only
            rw [show st2.core.memory = s₂.core.memory from rfl,
              show addr.eval st2.core = addr.eval s₁.core from eval_eq addr, hrzEq src]
            have hwe := write512_eq hw
            cases hw2 : Avx2.Avx512.write512? s₂.core.memory (addr.eval s₁.core) (st1.readZmm src) with
            | error _ => trivial
            | ok m₂' =>
                rw [hw2] at hwe
                exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, hEq.xmms,
                  by simp [st1, st2, hEq.zmms], hwe.1⟩, hwe.2⟩
    | vmovdqa64Load dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        dsimp only at hx ⊢
        split at hx
        · cases hx
        · rename_i hal
          have hal2 : ¬((addr.eval st2.core).toNat % 64 != 0) = true := by
            rw [show addr.eval st2.core = addr.eval st1.core from eval_eq addr]
            exact hal
          simp only [hal2]
          change ((Avx2.Avx512.read512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core)).mapError _ >>= _) = _ at hx
          cases hr : Avx2.Avx512.read512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core) with
          | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
          | ok v =>
              simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
              subst hx
              rw [show st2.core.memory = s₂.core.memory from rfl,
                show addr.eval st2.core = addr.eval s₁.core from eval_eq addr]
              have hre := read512_eq hr
              cases hr2 : Avx2.Avx512.read512? s₂.core.memory (addr.eval s₁.core) with
              | error _ => trivial
              | ok v2 => rw [hr2] at hre; subst hre; exact hsetZmm dst v2 len
    | vmovdqa64Store addr src =>
        unfold Avx2.Avx512.Avx512State.execInstr at hx ⊢
        dsimp only at hx ⊢
        split at hx
        · cases hx
        · rename_i hal
          have hal2 : ¬((addr.eval st2.core).toNat % 64 != 0) = true := by
            rw [show addr.eval st2.core = addr.eval st1.core from eval_eq addr]
            exact hal
          simp only [hal2]
          change ((Avx2.Avx512.write512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core) (st1.readZmm src)).mapError _ >>= _) = _ at hx
          cases hw : Avx2.Avx512.write512? (s₁.core.memory.withPerms noHeaderR W) (addr.eval s₁.core) (st1.readZmm src) with
          | error _ => simp [hw, Except.mapError, bind, Except.bind] at hx
          | ok m₁' =>
              simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
              subst hx
              rw [show st2.core.memory = s₂.core.memory from rfl,
                show addr.eval st2.core = addr.eval s₁.core from eval_eq addr, hrzEq src]
              have hwe := write512_eq hw
              cases hw2 : Avx2.Avx512.write512? s₂.core.memory (addr.eval s₁.core) (st1.readZmm src) with
              | error _ => trivial
              | ok m₂' =>
                  rw [hw2] at hwe
                  exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, hEq.xmms,
                    by simp [st1, st2, hEq.zmms], hwe.1⟩, hwe.2⟩
    | vpbroadcastqMem dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U? at hx ⊢
        change (((s₁.core.memory.withPerms noHeaderR W).read? .w64 (addr.eval s₁.core)).mapError _ >>= _) = _ at hx
        cases hr : (s₁.core.memory.withPerms noHeaderR W).read? .w64 (addr.eval s₁.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
        | ok w =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            dsimp only
            rw [show st2.core.memory = s₂.core.memory from rfl,
              show addr.eval st2.core = addr.eval s₁.core from eval_eq addr]
            have hre := read_eq hr
            cases hr2 : s₂.core.memory.read? .w64 (addr.eval s₁.core) with
            | error _ => trivial
            | ok w2 => rw [hr2] at hre; subst hre; exact hsetZmm dst _ len
    | vpbroadcastdMem dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.read32U? at hx ⊢
        change ((((s₁.core.memory.withPerms noHeaderR W).read? .w32 (addr.eval s₁.core)).map _).mapError _ >>= _) = _ at hx
        cases hr : (s₁.core.memory.withPerms noHeaderR W).read? .w32 (addr.eval s₁.core) with
        | error _ => simp [hr, Except.map, Except.mapError, bind, Except.bind] at hx
        | ok w =>
            simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            dsimp only
            rw [show st2.core.memory = s₂.core.memory from rfl,
              show addr.eval st2.core = addr.eval s₁.core from eval_eq addr]
            have hre := read_eq hr
            cases hr2 : s₂.core.memory.read? .w32 (addr.eval s₁.core) with
            | error _ => trivial
            | ok w2 => rw [hr2] at hre; subst hre; exact hsetZmm dst _ len
    | vpbroadcastbMem dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.read8U? at hx ⊢
        change ((((s₁.core.memory.withPerms noHeaderR W).read? .w8 (addr.eval s₁.core)).map _).mapError _ >>= _) = _ at hx
        cases hr : (s₁.core.memory.withPerms noHeaderR W).read? .w8 (addr.eval s₁.core) with
        | error _ => simp [hr, Except.map, Except.mapError, bind, Except.bind] at hx
        | ok w =>
            simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            dsimp only
            rw [show st2.core.memory = s₂.core.memory from rfl,
              show addr.eval st2.core = addr.eval s₁.core from eval_eq addr]
            have hre := read_eq hr
            cases hr2 : s₂.core.memory.read? .w8 (addr.eval s₁.core) with
            | error _ => trivial
            | ok w2 => rw [hr2] at hre; subst hre; exact hsetZmm dst _ len
    | vzeroupper =>
        simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at hx ⊢
        subst hx
        exact ⟨⟨by rw [hEq.rip], hEq.flags, hEq.regs, hEq.xmms, by simp [st1, st2, hEq.zmms], hEq.bytes⟩, fun _ _ => rfl⟩
    | _ =>
        simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at hx ⊢
        subst hx
        simp only [hrzEq]
        exact hsetZmm _ _ len
  have hext_eq : ∀ (len : Nat) (i : Avx2.Avx512.Ext.Avx512ExtInstr) (st₁' : Avx2.Avx512.Avx512State),
      Avx2.Avx512.Ext.execExtInstr i st1 = .ok st₁' →
      match Avx2.Avx512.Ext.execExtInstr i st2 with
      | .ok st₂' =>
          HeaderEquiv
            { core := { st₁'.core with zmms := ByteEval.coreOfZmm st₁'.zmms }, rip := s₁.rip + UInt64.ofNat len, flags := s₁.flags }
            { core := { st₂'.core with zmms := ByteEval.coreOfZmm st₂'.zmms }, rip := s₂.rip + UInt64.ofNat len, flags := s₂.flags } ∧
          ∀ a, W a = false → st₂'.core.memory.bytes a = s₂.core.memory.bytes a
      | .error (.memory _) => True
      | .error _ => False := by
    intro len i st₁' hx
    cases i with
    | vinserti64x2Mem dst s1 addr imm =>
        unfold Avx2.Avx512.Ext.execExtInstr at hx ⊢
        change (((s₁.core.memory.withPerms noHeaderR W).read128? (addr.eval s₁.core)).mapError _ >>= _) = _ at hx
        cases hr : (s₁.core.memory.withPerms noHeaderR W).read128? (addr.eval s₁.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at hx
        | ok v =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
            subst hx
            dsimp only
            rw [show st2.core.memory = s₂.core.memory from rfl,
              show addr.eval st2.core = addr.eval s₁.core from eval_eq addr, hrzEq s1]
            have hre := read128_eq hr
            cases hr2 : s₂.core.memory.read128? (addr.eval s₁.core) with
            | error _ => trivial
            | ok v2 => rw [hr2] at hre; subst hre; exact hsetZmm dst _ len
    | vpbroadcastqGPR dst src =>
        simp only [Avx2.Avx512.Ext.execExtInstr, Except.ok.injEq] at hx ⊢
        subst hx
        rw [show st2.core.readReg src = st1.core.readReg src from by simp [st1, st2, Core.readReg, Core.withPerms, hEq.regs]]
        exact hsetZmm dst _ len
    | _ =>
        simp only [Avx2.Avx512.Ext.execExtInstr, Except.ok.injEq] at hx ⊢
        subst hx
        simp only [hrzEq]
        exact hsetZmm _ _ len
  unfold ByteEval.executeAvx512 at hOk ⊢
  dsimp only at hOk ⊢
  cases d with
  | core i len =>
      dsimp only at hOk ⊢
      cases hx : Avx2.Avx512.Avx512State.execInstr i st1 with
      | error e => rw [show (⟨(s₁.withPerms noHeaderR W).core, ByteEval.zmmOfCore (s₁.withPerms noHeaderR W).core.zmms,
          (s₁.withPerms noHeaderR W).rip, (s₁.withPerms noHeaderR W).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at hOk; cases e <;> cases hOk
      | ok st₁' =>
          rw [show (⟨(s₁.withPerms noHeaderR W).core, ByteEval.zmmOfCore (s₁.withPerms noHeaderR W).core.zmms,
            (s₁.withPerms noHeaderR W).rip, (s₁.withPerms noHeaderR W).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at hOk
          cases hOk
          exact hlift len (Avx2.Avx512.Avx512State.execInstr i st2) st₁' (hcore_eq len i st₁' hx)
  | ext i len =>
      dsimp only at hOk ⊢
      cases hx : Avx2.Avx512.Ext.execExtInstr i st1 with
      | error e => rw [show (⟨(s₁.withPerms noHeaderR W).core, ByteEval.zmmOfCore (s₁.withPerms noHeaderR W).core.zmms,
          (s₁.withPerms noHeaderR W).rip, (s₁.withPerms noHeaderR W).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at hOk; cases e <;> cases hOk
      | ok st₁' =>
          rw [show (⟨(s₁.withPerms noHeaderR W).core, ByteEval.zmmOfCore (s₁.withPerms noHeaderR W).core.zmms,
            (s₁.withPerms noHeaderR W).rip, (s₁.withPerms noHeaderR W).flags⟩ : Avx2.Avx512.Avx512State) = st1 from rfl, hx] at hOk
          cases hOk
          exact hlift len (Avx2.Avx512.Ext.execExtInstr i st2) st₁' (hext_eq len i st₁' hx)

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

theorem executeAvx512_ne_memory_of_allPerms {d : ByteEval.DecodedAvx512} {s : ByteEval.State}
    (hR : s.core.memory.readable = fun _ => true) (hW : s.core.memory.writable = fun _ => true)
    (f : MemoryFault) : ByteEval.executeAvx512 d s ≠ .error (.memory f) := by
  have hread512 : ∀ a, ∃ v, Avx2.Avx512.read512? s.core.memory a = .ok v := fun a => by
    unfold Avx2.Avx512.read512?; rw [hR, rangeAllowed_true]; exact ⟨_, rfl⟩
  have hwrite512 : ∀ a v, ∃ m', Avx2.Avx512.write512? s.core.memory a v = .ok m' := fun a v => by
    unfold Avx2.Avx512.write512?; rw [hW, rangeAllowed_true]; exact ⟨_, rfl⟩
  have hread : ∀ w a, ∃ v, s.core.memory.read? w a = .ok v := fun w a => by
    unfold Memory.read?; rw [hR, rangeAllowed_true]; exact ⟨_, rfl⟩
  have hread128 : ∀ a, ∃ v, s.core.memory.read128? a = .ok v := fun a => by
    unfold Memory.read128?; rw [hR, rangeAllowed_true]; exact ⟨_, rfl⟩
  let st0 : Avx2.Avx512.Avx512State :=
    { core := s.core, zmms := ByteEval.zmmOfCore s.core.zmms, rip := s.rip, flags := s.flags }
  have hcore_nf : ∀ (i : Avx2.Avx512.Avx512Instr) (f : MemoryFault),
      Avx2.Avx512.Avx512State.execInstr i st0 ≠ .error (.memory f) := by
    intro i f
    cases i with
    | vmovdqu64Load dst addr =>
        obtain ⟨v, hv⟩ := hread512 (addr.eval s.core)
        unfold Avx2.Avx512.Avx512State.execInstr; dsimp only [st0]; rw [hv]; simp [Except.mapError, bind, Except.bind, pure, Except.pure]
    | vmovdqu64Store addr src =>
        obtain ⟨m', hm'⟩ := hwrite512 (addr.eval s.core) (st0.readZmm src)
        unfold Avx2.Avx512.Avx512State.execInstr; dsimp only; rw [show st0.core.memory = s.core.memory from rfl, show addr.eval st0.core = addr.eval s.core from rfl, hm']
        simp [Except.mapError, bind, Except.bind, pure, Except.pure]
    | vmovdqa64Load dst addr =>
        unfold Avx2.Avx512.Avx512State.execInstr; dsimp only
        split
        · simp
        · obtain ⟨v, hv⟩ := hread512 (addr.eval s.core)
          rw [show st0.core.memory = s.core.memory from rfl, show addr.eval st0.core = addr.eval s.core from rfl, hv]
          simp [Except.mapError, bind, Except.bind, pure, Except.pure]
    | vmovdqa64Store addr src =>
        unfold Avx2.Avx512.Avx512State.execInstr; dsimp only
        split
        · simp
        · obtain ⟨m', hm'⟩ := hwrite512 (addr.eval s.core) (st0.readZmm src)
          rw [show st0.core.memory = s.core.memory from rfl, show addr.eval st0.core = addr.eval s.core from rfl, hm']
          simp [Except.mapError, bind, Except.bind, pure, Except.pure]
    | vpbroadcastqMem dst addr =>
        obtain ⟨v, hv⟩ := hread .w64 (addr.eval s.core)
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U?; dsimp only [st0]; rw [hv]
        simp [Except.mapError, bind, Except.bind, pure, Except.pure]
    | vpbroadcastdMem dst addr =>
        obtain ⟨v, hv⟩ := hread .w32 (addr.eval s.core)
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.read32U?; dsimp only [st0]; rw [hv]
        simp [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
    | vpbroadcastbMem dst addr =>
        obtain ⟨v, hv⟩ := hread .w8 (addr.eval s.core)
        unfold Avx2.Avx512.Avx512State.execInstr Avx2.read8U?; dsimp only [st0]; rw [hv]
        simp [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
    | _ => simp [Avx2.Avx512.Avx512State.execInstr]
  have hext_nf : ∀ (i : Avx2.Avx512.Ext.Avx512ExtInstr) (f : MemoryFault),
      Avx2.Avx512.Ext.execExtInstr i st0 ≠ .error (.memory f) := by
    intro i f
    cases i with
    | vinserti64x2Mem dst s1 addr imm =>
        obtain ⟨v, hv⟩ := hread128 (addr.eval s.core)
        unfold Avx2.Avx512.Ext.execExtInstr; dsimp only [st0]; rw [hv]
        simp [Except.mapError, bind, Except.bind, pure, Except.pure]
    | _ => simp [Avx2.Avx512.Ext.execExtInstr]
  unfold ByteEval.executeAvx512
  dsimp only
  cases d with
  | core i len =>
      dsimp only
      cases hx : Avx2.Avx512.Avx512State.execInstr i st0 with
      | ok _ => simp
      | error e =>
          cases e with
          | memory f => exact absurd hx (hcore_nf i f)
          | unaligned64 _ => simp
          | decode _ => simp
  | ext i len =>
      dsimp only
      cases hx : Avx2.Avx512.Ext.execExtInstr i st0 with
      | ok _ => simp
      | error e =>
          cases e with
          | memory f => exact absurd hx (hext_nf i f)
          | unaligned64 _ => simp
          | decode _ => simp

theorem not_faultsWithin_allPerms {img : ByteArray} {s : ByteEval.State}
    (hR : s.core.memory.readable = fun _ => true) (hW : s.core.memory.writable = fun _ => true)
    (n : Nat) : ¬ FaultsWithin img s n := by
  rintro ⟨m, -, s', f, hrun, hstep⟩
  have hfr := ByteAgree.run_frame m hrun
  have hR' : s'.core.memory.readable = fun _ => true := hfr.readable.trans hR
  have hW' : s'.core.memory.writable = fun _ => true := hfr.writable.trans hW
  unfold ByteEval.step at hstep
  dsimp only at hstep
  cases hd : Decode.decodeAt img (s'.rip - fetchBase).toNat with
  | some d => rw [hd] at hstep; exact execute_ne_memory_of_allPerms hR' hW' f hstep
  | none =>
      rw [hd] at hstep
      cases h512 : ByteEval.decodeAvx512At img (s'.rip - fetchBase).toNat with
      | none => rw [h512] at hstep; cases hstep
      | some d512 => rw [h512] at hstep; exact executeAvx512_ne_memory_of_allPerms hR' hW' f hstep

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
  dsimp only at hst
  have hripEq : (s_core.withPerms noHeaderR (inSegsW segs)).rip = s_core.rip := rfl
  rw [hripEq] at hst
  cases hd : Decode.decodeAt core (s_core.rip - fetchBase).toNat with
  | some d =>
    rw [hd] at hst
    have hdImg : Decode.decodeAt img (s_img.rip - fetchBase).toNat = some d := by
      rw [← heq.rip]; exact decodeAt_transfer hag h64 hd
    rintro (⟨hnone, -, -⟩ | ⟨c, hundef⟩)
    · rw [hdImg] at hnone; cases hnone
    · unfold ByteEval.step at hundef; dsimp only at hundef
      rw [hdImg] at hundef; dsimp only at hundef
      have hrel := execute_equiv_of_strict heq hst
      rw [hundef] at hrel
      exact hrel
  | none =>
    rw [hd] at hst
    cases h512 : ByteEval.decodeAvx512At core (s_core.rip - fetchBase).toNat with
    | none => rw [h512] at hst; cases hst
    | some d512 =>
      rw [h512] at hst
      have hdImg512 : ByteEval.decodeAvx512At img (s_img.rip - fetchBase).toNat = some d512 := by
        rw [← heq.rip]; exact decodeAvx512At_transfer hag h64 h512
      have hdImgSc : Decode.decodeAt img (s_img.rip - fetchBase).toNat = none :=
        ByteEval.decodeAt_none_of_avx512 hdImg512
      rintro (⟨-, hnone512, -⟩ | ⟨c, hundef⟩)
      · rw [hdImg512] at hnone512; cases hnone512
      · unfold ByteEval.step at hundef; dsimp only at hundef
        rw [hdImgSc, hdImg512] at hundef; dsimp only at hundef
        have hrel := executeAvx512_equiv_of_strict heq hst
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
  dsimp only at hst
  have hripEq : (s_core.withPerms noHeaderR (inSegsW segs)).rip = s_core.rip := rfl
  rw [hripEq] at hst
  cases hd : Decode.decodeAt core (s_core.rip - fetchBase).toNat with
  | some d =>
    rw [hd] at hst
    have hdImg : Decode.decodeAt img (s_img.rip - fetchBase).toNat = some d := by
      rw [← heq.rip]; exact decodeAt_transfer hag h64 hd
    have hrel := execute_equiv_of_strict heq hst
    have hneUndef : ∀ c, ByteEval.step img fetchBase s_img ≠ .error (.undefinedCondition c) := by
      intro c hc
      unfold ByteEval.step at hc; dsimp only at hc; rw [hdImg] at hc; dsimp only at hc; rw [hc] at hrel; exact hrel
    obtain ⟨rfl, u_img, hu_img, rfl⟩ := Step.of_decodes (.inl (by rw [hdImg]; simp)) hneUndef hstep
    unfold ByteEval.step at hu_img; dsimp only at hu_img; rw [hdImg] at hu_img; dsimp only at hu_img
    rw [hu_img] at hrel
    exact ⟨rfl, u_img, rfl, hrel.1, fun a ha => hrel.2 a (inSegsW_false_iff.mpr ha)⟩
  | none =>
    rw [hd] at hst
    cases h512 : ByteEval.decodeAvx512At core (s_core.rip - fetchBase).toNat with
    | none => rw [h512] at hst; cases hst
    | some d512 =>
      rw [h512] at hst
      have hdImg512 : ByteEval.decodeAvx512At img (s_img.rip - fetchBase).toNat = some d512 := by
        rw [← heq.rip]; exact decodeAvx512At_transfer hag h64 h512
      have hdImgSc : Decode.decodeAt img (s_img.rip - fetchBase).toNat = none :=
        ByteEval.decodeAt_none_of_avx512 hdImg512
      have hrel := executeAvx512_equiv_of_strict heq hst
      have hneUndef : ∀ c, ByteEval.step img fetchBase s_img ≠ .error (.undefinedCondition c) := by
        intro c hc
        unfold ByteEval.step at hc; dsimp only at hc; rw [hdImgSc, hdImg512] at hc; dsimp only at hc; rw [hc] at hrel; exact hrel
      obtain ⟨rfl, u_img, hu_img, rfl⟩ := Step.of_decodes (.inr (by rw [hdImg512]; simp)) hneUndef hstep
      unfold ByteEval.step at hu_img; dsimp only at hu_img; rw [hdImgSc, hdImg512] at hu_img; dsimp only at hu_img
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
  have hnone512 : ByteEval.decodeAvx512At img (s_img.rip - fetchBase).toNat = none :=
    ByteEval.decodeAvx512At_none_of_head hsysImg.1 (by decide) (by decide)
  rintro (⟨-, -, hns⟩ | ⟨c, hundef⟩)
  · exact hns hsysImg
  · unfold ByteEval.step at hundef; dsimp only at hundef; rw [hnone, hnone512] at hundef; cases hundef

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
  have hnoneImg512 : ByteEval.decodeAvx512At img (s_img.rip - fetchBase).toNat = none :=
    ByteEval.decodeAvx512At_none_of_head hsysImg.1 (by decide) (by decide)
  have hnoneCore : Decode.decodeAt core (s_core.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hsys.2.2.1
  cases hstep with
  | byte hb =>
    unfold ByteEval.step at hb; dsimp only at hb; rw [hnoneImg, hnoneImg512] at hb; cases hb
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
       by simp [returned, Core.setReg, heq.zmms],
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
    (s : ByteEval.State) (k : Nat) (exitXmms : XMMRegisters) (exitZmms : ZMMRegisters := D.otherZmm) :
    Result (Word × Memory) → Prop
  | .timeout => ∃ s', SafeByteRun core segs (k + 1) s s'
  | .stuck => True
  | .ok (w, mem) => ∃ m s', m ≤ k + 1 ∧ SafeByteRun core segs m s s' ∧ Returned D bytes 0 s' ∧
      s'.core.readReg .rdx = w ∧ s'.core.memory.bytes = mem.bytes ∧ s'.core.xmms = exitXmms ∧
      s'.core.zmms = exitZmms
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
        cases c with | mk regs mem xmms zmms =>
          cases mem with | mk b r w =>
            simp only [ByteEval.State.withPerms, Core.withPerms, Memory.withPerms]
            subst hRs; subst hWs; rfl
    have hstStep : ByteEval.step core fetchBase (st.withPerms R W) = .ok s₁ :=
      step_window hw hfit hbase (by rw [← hstEq]; exact h₁)
    have hrip64 : 64 ≤ (st.rip - fetchBase).toNat := by
      have hlt : (st.rip - base).toNat < text.size := by
        unfold ByteEval.step at h₁; dsimp only at h₁
        cases hd : Decode.decodeAt text (st.rip - base).toNat with
        | some d => exact decodeAt_lt hd
        | none =>
            rw [hd] at h₁
            cases h512 : ByteEval.decodeAvx512At text (st.rip - base).toNat with
            | none => rw [h512] at h₁; cases h₁
            | some d512 => exact ByteEval.decodeAvx512At_lt h512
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
      unfold ByteEval.step at hstStep ⊢; dsimp only at hstStep ⊢
      have hr1 : (st.withPerms R W).rip = st.rip := rfl
      have hr2 : (st.withPerms noHeaderR (inSegsW segs)).rip = st.rip := rfl
      rw [hr1] at hstStep
      rw [hr2]
      cases hd : Decode.decodeAt core (st.rip - fetchBase).toNat with
      | some d =>
        rw [hd] at hstStep
        exact execute_mono_perms hR hW hstStep
      | none =>
        rw [hd] at hstStep
        cases h512 : ByteEval.decodeAvx512At core (st.rip - fetchBase).toNat with
        | none => rw [h512] at hstStep; cases hstStep
        | some d512 =>
          rw [h512] at hstStep
          exact executeAvx512_mono_perms hR hW hstStep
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
    (hflags : s.flags = D.flags) (hxmms : s.core.xmms = D.otherXmm) (hzmms : s.core.zmms = D.otherZmm) (k : Nat) :
    SafeLifts core segs D bytes s k (callExitXmms object name D args bytes k) (callExitZmms object name D args bytes k)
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
    rw [hregs', hflags, hxmms, hzmms]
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
          have hzmmsEq : (st.withPerms noHeaderR (inSegsW segs)).core.zmms =
              callExitZmms object name D args bytes k := by
            simp only [callExitZmms, htext, hsym, hslot, hrun]
            rfl
          exact ⟨j + 1, st.withPerms noHeaderR (inSegsW segs), by omega, hsafeAll, ⟨hret', hsp, h0, hframe, hsaved⟩, rfl, rfl, hxmmsEq, hzmmsEq⟩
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
      s₁.core.zmms = callExitZmms L.linked.object L.linked.init L.linked.driver
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.initBytes k →
      ∃ s₂, SafeByteRun core segs g s₁ s₂ ∧ 64 ≤ (s₂.rip - fetchBase).toNat ∧
        AtCall core L.linked.object r.symbol L.rootDriver (ns.map UInt64.ofNat) s₁.core.memory.bytes s₂) :
    SafeCallsLift core segs L r s₀ (k + 1 + g + (k + 1)) k (L.call r ns k) := by
  obtain ⟨off₁, hsym₁, hcall₁⟩ := hinit.lands
  have h₁ := call_lifts_safe h64Text htext hw hfit hsym₁ hD hMapR hMapW hbase h64Init
    hcall₁ hinit.ret hinit.regs hinit.rsp hinit.bytes hinit.flags hinit.xmms hinit.zmms k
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
    obtain ⟨m₁, s₁, hm₁, hr₁, hret₁, -, hb₁, hxmms₁, hzmms₁⟩ := h₁
    obtain ⟨s₂, hr₂, h64Root, hat⟩ := hglue s₁ hret₁ hxmms₁ hzmms₁
    rw [hb₁] at hat
    obtain ⟨off₂, hsym₂, hcall₂⟩ := hat.lands
    have hMapR' : ∀ a, L.rootDriver.mapped a = true → noHeaderR a = true := fun a ha =>
      hMapR a (by unfold LinkedAt.rootDriver at ha; simpa [Driver.withSite_mapped] using ha)
    have hMapW' : ∀ a, L.rootDriver.mapped a = true → inSegsW segs a = true := fun a ha =>
      hMapW a (by unfold LinkedAt.rootDriver at ha; simpa [Driver.withSite_mapped] using ha)
    have h₂ := call_lifts_safe h64Text htext hw hfit hsym₂ hD' hMapR' hMapW' hbase h64Root
      hcall₂ hat.ret hat.regs hat.rsp hat.bytes hat.flags hat.xmms hat.zmms k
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
      obtain ⟨m₃, s₃, hm₃, hr₃, hret₃, hrdx, hbytes, -, -⟩ := h₂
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
      unfold ByteEval.step at h2 ⊢; dsimp only at h2 ⊢
      have hr1 : (s.withPerms noHeaderR (inSegsW segs)).rip = s.rip := rfl
      have hr2 : (s.withPerms (fun _ => true) (fun _ => true)).rip = s.rip := rfl
      rw [hr1] at h2; rw [hr2]
      cases hd : Decode.decodeAt core (s.rip - fetchBase).toNat with
      | some d =>
        rw [hd] at h2
        exact execute_mono_perms (fun _ _ => rfl) (fun _ _ => rfl) h2
      | none =>
        rw [hd] at h2
        cases h512 : ByteEval.decodeAvx512At core (s.rip - fetchBase).toNat with
        | none => rw [h512] at h2; cases h2
        | some d512 =>
          rw [h512] at h2
          exact executeAvx512_mono_perms (fun _ _ => rfl) (fun _ _ => rfl) h2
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
    (h512₁ : ByteEval.decodeAvx512At img (u₁.rip - fetchBase).toNat = none)
    (hd₂ : Decode.decodeAt img (u₂.rip - fetchBase).toNat = none)
    (h512₂ : ByteEval.decodeAvx512At img (u₂.rip - fetchBase).toNat = none) :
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
      unfold ByteEval.step at hst; dsimp only at hst; rw [hd₁, h512₁] at hst; cases hst
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, m₁ = m₂ + (k + 1) := ⟨m₁ - m₂ - 1, by omega⟩
      rw [hk] at h₁
      obtain ⟨mid, hm, hrem⟩ := byteRun_add m₂ (k + 1) h₁
      rw [h₂] at hm; cases hm
      obtain ⟨s', hst, -⟩ := ByteAgree.bind_ok hrem
      unfold ByteEval.step at hst; dsimp only at hst; rw [hd₂, h512₂] at hst; cases hst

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
    dsimp only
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

end IxCC.X86.Exe.Cert
