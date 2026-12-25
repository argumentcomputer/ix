import IxCC.Rt.Rc.Array.Proof.OpsAlloc

/-! # The element copy (`Ops.copy`), specified

`copy_returns`: in any program holding `Ops.copy k` at `fn`, copying `n` elements of a source
range to a destination range (writable, without wrap, apart from the source) returns after
`copyCharges k n` charges (one per 64-bit word of `k.perWord` elements, then one per remaining
element), with the elements at the destination and memory changed only there.

The source is any run of elements in memory (`ElemsAt`): of a live cell, of a static cell, or a
prefix or suffix of either. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok read?_ok)
open IxCC.Rt.Rc.Procs (v i to cellAddr)
open IxCC.X86 (Memory)
open Ops

/-- The elements `ys` at positions `off, off + 1, …` of the cell at `addr`. -/
def ElemsAt (mem : Memory) (addr : Word) (k : ElemKind) (off : Nat) (ys : List Word) : Prop :=
  ∀ (j : Nat) (hj : j < ys.length), ValAt mem (elemAddr addr k (off + j)) k.width ys[j]

/-- The bytes of positions `lo ..< hi` of the cell at `addr`. -/
def ElemRange (addr : Word) (k : ElemKind) (lo hi : Nat) : Nat → Prop :=
  fun x => addr.toNat + (arrayPayloadOffset + k.bytes * lo) ≤ x ∧
    x < addr.toNat + (arrayPayloadOffset + k.bytes * hi)

/-- The charges of `copy k` over `n` elements: for `.packed .w64`, one per 8-word (64-byte) block
then one per remaining word (`n / 8 + n % 8`); for other kinds, one per whole word of `k.perWord`
elements, then one per element of the tail. -/
def copyCharges (k : ElemKind) (n : Nat) : Nat :=
  match k with
  | .packed .w64 => n / 8 + n % 8
  | _ => n / k.perWord + n % k.perWord

/-- A boxed copy moves one element per word: `n` charges. -/
@[simp] theorem copyCharges_boxed (n : Nat) : copyCharges .boxed n = n := by
  simp [copyCharges, ElemKind.perWord, ElemKind.shift, Nat.mod_one]

@[simp] theorem copyCharges_u64 (n : Nat) : copyCharges (.packed .w64) n = n / 8 + n % 8 := rfl

theorem copyCharges_le (k : ElemKind) (n : Nat) : copyCharges k n ≤ n := by
  cases k with
  | boxed => simp [copyCharges_boxed]
  | packed pw =>
    cases pw with
    | w64 => simp [copyCharges]; omega
    | w8 => unfold copyCharges; simp [ElemKind.perWord, ElemKind.shift]; omega
    | w16 => unfold copyCharges; simp [ElemKind.perWord, ElemKind.shift]; omega
    | w32 => unfold copyCharges; simp [ElemKind.perWord, ElemKind.shift]; omega

theorem Elems.elemsAt {mem : Memory} {addr : Word} {k : ElemKind} {xs : List Word}
    (h : Elems mem addr k xs) : ElemsAt mem addr k 0 xs := by
  intro j hj; rw [Nat.zero_add]; exact h j hj

theorem ElemsAt.elems {mem : Memory} {addr : Word} {k : ElemKind} {xs : List Word}
    (h : ElemsAt mem addr k 0 xs) : Elems mem addr k xs := by
  intro j hj; have := h j hj; rwa [Nat.zero_add] at this

/-- The elements from position `s` on. -/
theorem Elems.drop {mem : Memory} {addr : Word} {k : ElemKind} {xs : List Word}
    (h : Elems mem addr k xs) (s : Nat) : ElemsAt mem addr k s (xs.drop s) := by
  intro j hj
  rw [List.getElem_drop]
  exact h (s + j) (by simp at hj; omega)

/-- The bytes of element `p` lie in its range. -/
private theorem elem_bytes_in {addr : Word} {k : ElemKind} {p : Nat}
    (hfit : addr.toNat + (arrayPayloadOffset + k.bytes * (p + 1)) < 2 ^ 63) :
    (elemAddr addr k p).toNat = addr.toNat + (arrayPayloadOffset + k.bytes * p) ∧
      arrayPayloadOffset + k.bytes * p + k.bytes = arrayPayloadOffset + k.bytes * (p + 1) := by
  rw [Nat.mul_succ] at hfit ⊢
  exact ⟨addr_toNat (by omega), by omega⟩

/-- Element `x + p` is `p` elements past element `x`. -/
private theorem elemAddr_add (a : Word) (k : ElemKind) (x p : Nat) :
    elemAddr a k (x + p) = elemAddr a k x + UInt64.ofNat (k.bytes * p) := by
  unfold elemAddr
  rw [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.mul_add, Nat.add_assoc]

private theorem add_ofNat_add (a : Word) (x y : Nat) :
    a + UInt64.ofNat x + UInt64.ofNat y = a + UInt64.ofNat (x + y) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

/-- Byte `i` of a 64-bit read is the byte at offset `i`. -/
private theorem read64_byte (m : Memory) (a : Word) {i : Nat} (hi : i < 8) :
    ((m.read .w64 a) >>> UInt64.ofNat (8 * i)).toUInt8 = m.bytes (a + UInt64.ofNat i) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hshift : ((UInt64.ofNat (8 * i)).toBitVec % 64).toNat = 8 * i := by
    rw [BitVec.toNat_umod]
    change (UInt64.ofNat (8 * i)).toNat % 64 = 8 * i
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * i < UInt64.size by simp [UInt64.size]; omega),
      Nat.mod_eq_of_lt (by omega : 8 * i < 64)]
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth, hb,
    decide_true, Bool.true_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hshift]
  rw [X86.Memory.read, Xv.Select.Proof.readLittle_bit _ _ _ _ (by decide)]
  have h1 : (8 * i + b) / 8 = i := by omega
  have h2 : (8 * i + b) % 8 = b := by omega
  have h3 : 8 * i + b < 8 * X86.Width.bytes .w64 := by simp [X86.Width.bytes]; omega
  simp only [h1, h2, h3, decide_true, Bool.true_and]

/-- Offset `i < 8` as element `i / k.bytes`, byte `i % k.bytes`. -/
private theorem word_split (k : ElemKind) {i : Nat} (hi : i < 8) :
    i / k.bytes < k.perWord ∧ i % k.bytes < k.bytes ∧ k.bytes * (i / k.bytes) + i % k.bytes = i := by
  have hB := k.bytes_pos
  have hBP := k.bytes_mul_perWord
  refine ⟨?_, Nat.mod_lt _ hB, Nat.div_add_mod i k.bytes⟩
  apply Nat.lt_of_mul_lt_mul_left (a := k.bytes)
  have := Nat.div_add_mod i k.bytes
  omega

/-- Element `p < k.perWord`, byte `b < k.bytes` lies inside one word. -/
private theorem word_off_lt (k : ElemKind) {p b : Nat} (hp : p < k.perWord) (hb : b < k.bytes) :
    k.bytes * p + b < 8 := by
  have hBP := k.bytes_mul_perWord
  have h1 : k.bytes * (p + 1) ≤ k.bytes * k.perWord := Nat.mul_le_mul_left _ hp
  rw [Nat.mul_succ] at h1
  omega

/-- **One word.** A 64-bit load of `k.perWord` elements at `sa` and its store at `da` put each of
the elements at its place in `da`. The bytes stored are the bytes read, so the two ranges may
even overlap. -/
private theorem copyWord {m : Memory} {sa da : Word} {k : ElemKind} {f : Nat → Word}
    (hsrc : ∀ p < k.perWord, ValAt m (sa + UInt64.ofNat (k.bytes * p)) k.width (f p))
    (hacc : ∀ i < 8, m.readable (da + UInt64.ofNat i) = true ∧
      m.writable (da + UInt64.ofNat i) = true) :
    loadWord m .w64 .zero sa = some (m.read .w64 sa) ∧
    m.write? .w64 da (m.read .w64 sa) = .ok (m.write .w64 da (m.read .w64 sa)) ∧
    ∀ p < k.perWord, ValAt (m.write .w64 da (m.read .w64 sa))
      (da + UInt64.ofNat (k.bytes * p)) k.width (f p) := by
  have hbw : k.width.bytes = k.bytes := rfl
  have hrd : ∀ i < X86.Width.bytes .w64, m.readable (sa + UInt64.ofNat i) = true := by
    intro i hi
    have hi8 : i < 8 := by simpa [X86.Width.bytes] using hi
    obtain ⟨hp, hb, hsplit⟩ := word_split k hi8
    have := (hsrc _ hp).readable (i % k.bytes) (by rw [hbw]; exact hb)
    rwa [add_ofNat_add, hsplit] at this
  refine ⟨by simp [loadWord, read?_ok hrd], write?_ok (fun i hi => (hacc i (by simpa [X86.Width.bytes] using hi)).2),
    fun p hp => ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · have hb' : b < k.bytes := by rw [← hbw]; exact hb
    have hlt := word_off_lt k hp hb'
    rw [add_ofNat_add]
    refine (X86.Memory.writeLittle_bytes m da (m.read .w64 sa) (count := 8) (by decide) hlt).trans ?_
    rw [read64_byte m sa hlt, ← add_ofNat_add]
    exact (hsrc p hp).bytes b hb
  · have hb' : b < k.bytes := by rw [← hbw]; exact hb
    rw [add_ofNat_add]
    simp only [Memory.write, IxCC.Rt.Proof.writeLittle_readable]
    exact (hacc _ (word_off_lt k hp hb')).1

/-- The registers of `copy` at its entry. -/
def copyEnv (src : Word) (srcOff : Nat) (dst : Word) (dstOff n : Nat) : Env :=
  (((((({} : Env).insert 0 src).insert 1 (UInt64.ofNat srcOff)).insert 2 dst).insert 3
    (UInt64.ofNat dstOff)).insert 4 (UInt64.ofNat n))

section loops

variable {P : Program} {fn : FunId} {k : ElemKind} {mem : Memory} {ctx src dst : Word}
  {xs : List Word} {srcOff dstOff n : Nat}

/-- A source element is still in place while only the destination range has been written. -/
private theorem src_kept {m : Memory} {j q : Nat} (hq : q < n) (hqx : q < xs.length) (hjn : j ≤ n)
    (hsb : src.toNat + (arrayPayloadOffset + k.bytes * (srcOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src k srcOff xs)
    (hapart : ∀ x, ElemRange dst k dstOff (dstOff + n) x → ¬ ElemRange src k srcOff (srcOff + n) x)
    (hfr : MemFrame mem m (ElemRange dst k dstOff (dstOff + j))) :
    ValAt m (elemAddr src k (srcOff + q)) k.width xs[q] := by
  have hbp := k.bytes_pos
  have hmono : ∀ {a c : Nat}, a ≤ c → k.bytes * a ≤ k.bytes * c := fun h => Nat.mul_le_mul_left _ h
  have hsm := hmono (show srcOff + q + 1 ≤ srcOff + n by omega)
  have hsl := hmono (show srcOff ≤ srcOff + q by omega)
  have hdl := hmono (show dstOff + j ≤ dstOff + n by omega)
  rw [Nat.mul_succ] at hsm
  unfold arrayPayloadOffset at hsb
  have hbw : k.width.bytes = k.bytes := rfl
  have hsa : (elemAddr src k (srcOff + q)).toNat = src.toNat + (24 + k.bytes * (srcOff + q)) :=
    addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
  exact hfr.valAt (hsrc q hqx) (by rw [hsa, hbw]; omega) (fun x x1 x2 hx => by
    rw [hsa] at x1 x2; rw [hbw] at x2
    obtain ⟨hx1, hx2⟩ := hx
    unfold arrayPayloadOffset at hx1 hx2
    exact hapart x ⟨by unfold arrayPayloadOffset; omega, by unfold arrayPayloadOffset; omega⟩
      ⟨by unfold arrayPayloadOffset; omega, by unfold arrayPayloadOffset; omega⟩)

/-- The tail loop (labels 3–5), from position `j` with the first `j` elements copied. -/
private theorem copy_tail (hfn : P.funcs[fn]? = some (copyGeneral k)) (hfit : ElemsFit k xs)
    (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + k.bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + k.bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src k srcOff xs)
    (hacc : ∀ j < n, ∀ b < k.bytes,
      mem.readable (elemAddr dst k (dstOff + j) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst k (dstOff + j) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst k dstOff (dstOff + n) x → ¬ ElemRange src k srcOff (srcOff + n) x) :
    ∀ r j (m : Memory) (e : Env), j + r = n →
      e[0]? = some src → e[1]? = some (UInt64.ofNat srcOff) → e[2]? = some dst →
      e[3]? = some (UInt64.ofNat dstOff) → e[4]? = some (UInt64.ofNat n) →
      e[11]? = some (UInt64.ofNat j) →
      MemFrame mem m (ElemRange dst k dstOff (dstOff + j)) →
      ElemsAt m dst k dstOff (xs.take j) →
      ∃ m' e', MemFrame mem m' (ElemRange dst k dstOff (dstOff + n)) ∧
        ElemsAt m' dst k dstOff (xs.take n) ∧
        ∀ rest : List Frame, Sem.Star (semStep P) (State.mk m ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) r
          (State.mk m' ctx ({ fn, label := 5, pos := 0, env := e' } :: rest)) := by
  have hb8 := k.bytes_le
  have hbp := k.bytes_pos
  have hbw : k.width.bytes = k.bytes := rfl
  have hn64 : n < 2 ^ 63 := by
    have : n ≤ k.bytes * (dstOff + n) := by
      calc n ≤ dstOff + n := by omega
        _ ≤ k.bytes * (dstOff + n) := Nat.le_mul_of_pos_left _ hbp
    unfold arrayPayloadOffset at hdb; omega
  intro r
  induction r with
  | zero =>
    intro j m e hj h0 h1 h2 h3 h4 h5 hfr hel
    have hjn : j = n := by omega
    subst hjn
    refine ⟨m, e, hfr, hel, fun rest => ?_⟩
    have hge : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat j) = false := by
      rw [cond_ult_w64]; simp
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl (.refl _)
  | succ r ih =>
    intro j m e hj h0 h1 h2 h3 h4 h5 hfr hel
    have hjn : j < n := by omega
    have hjx : j < xs.length := by omega
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat n) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjn
    have hmono : ∀ {a c : Nat}, a ≤ c → k.bytes * a ≤ k.bytes * c := fun h => Nat.mul_le_mul_left _ h
    have hsucc : ∀ a, k.bytes * (a + 1) = k.bytes * a + k.bytes := fun a => Nat.mul_succ _ _
    have hsm := hmono (show srcOff + j + 1 ≤ srcOff + n by omega)
    have hdm := hmono (show dstOff + j + 1 ≤ dstOff + n by omega)
    have hdj1 : k.bytes * (dstOff + (j + 1)) = k.bytes * (dstOff + j) + k.bytes := by
      rw [show dstOff + (j + 1) = dstOff + j + 1 by omega, hsucc]
    have hsl := hmono (show srcOff ≤ srcOff + j by omega)
    have hdl := hmono (show dstOff ≤ dstOff + j by omega)
    rw [hsucc] at hsm hdm
    have hsrcm := src_kept hjn hjx (Nat.le_of_lt hjn) hsb hsrc hapart hfr
    unfold arrayPayloadOffset at hsb hdb
    have hsle : srcOff + j ≤ k.bytes * (srcOff + j) := Nat.le_mul_of_pos_left _ hbp
    have hdle : dstOff + j ≤ k.bytes * (dstOff + j) := Nat.le_mul_of_pos_left _ hbp
    have hda : (elemAddr dst k (dstOff + j)).toNat = dst.toNat + (24 + k.bytes * (dstOff + j)) :=
      addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
    have hload : loadWord m k.width .zero (elemAddr src k (srcOff + j)) = some xs[j] :=
      hsrcm.load (hfit _ (List.getElem_mem hjx))
    have hwr : m.write? k.width (elemAddr dst k (dstOff + j)) xs[j] =
        .ok (m.write k.width (elemAddr dst k (dstOff + j)) xs[j]) :=
      write?_ok (fun b hb => by rw [hfr.writable]; exact (hacc j hjn b (by rw [← hbw]; exact hb)).2)
    let m' := m.write k.width (elemAddr dst k (dstOff + j)) xs[j]
    have hfw := MemFrame.write m k.width (elemAddr dst k (dstOff + j)) xs[j] (by rw [hda]; omega)
    have hfr' : MemFrame mem m' (ElemRange dst k dstOff (dstOff + (j + 1))) :=
      (hfr.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        unfold arrayPayloadOffset at hx1 hx2
        unfold ElemRange arrayPayloadOffset; rw [hdj1]; omega)).trans
      (hfw.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2
        unfold ElemRange arrayPayloadOffset; rw [hdj1]; omega))
    have hel' : ElemsAt m' dst k dstOff (xs.take (j + 1)) := by
      intro p hp
      have hp' : p < j + 1 := by simp at hp; omega
      rw [List.getElem_take]
      by_cases hpj : p = j
      · subst hpj
        apply valAt_write
        intro b hb
        rw [hfr.readable]; exact (hacc p hjn b (by rw [← hbw]; exact hb)).1
      · have hpj' : p < j := by omega
        have hold := hel p (by simp; omega)
        rw [List.getElem_take] at hold
        have hpm := hmono (show dstOff + p + 1 ≤ dstOff + j by omega)
        rw [hsucc] at hpm
        have hdp : (elemAddr dst k (dstOff + p)).toNat = dst.toNat + (24 + k.bytes * (dstOff + p)) :=
          addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
        exact hfw.valAt hold (by rw [hdp]; omega) (fun x x1 x2 hx => by
          obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2; rw [hdp] at x1 x2; omega)
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := ih (j + 1) m'
      (((((e.insert 12 (UInt64.ofNat (srcOff + j))).insert 13 xs[j]).insert 14
        (UInt64.ofNat (dstOff + j))).insert 15 (UInt64.ofNat (j + 1))).insert 11 (UInt64.ofNat (j + 1)))
      (by omega) (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup)
      (by env_lookup) hfr' hel'
    refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 srcOff j (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega)) hload) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 dstOff j (by omega))) ?_
    refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega))
      (by arg_eval) hwr ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 j 1 (by omega))) ?_
    refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
    exact star_cast (hstar rest) (by omega)

/-- The word loop (labels 1–2) then the tail, from position `j` with the first `j` elements
copied and `r` whole words left. -/
private theorem copy_words (hfn : P.funcs[fn]? = some (copyGeneral k)) (hfit : ElemsFit k xs)
    (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + k.bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + k.bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src k srcOff xs)
    (hacc : ∀ j < n, ∀ b < k.bytes,
      mem.readable (elemAddr dst k (dstOff + j) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst k (dstOff + j) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst k dstOff (dstOff + n) x → ¬ ElemRange src k srcOff (srcOff + n) x) :
    ∀ r j (m : Memory) (e : Env), j + k.perWord * r + n % k.perWord = n →
      e[0]? = some src → e[1]? = some (UInt64.ofNat srcOff) → e[2]? = some dst →
      e[3]? = some (UInt64.ofNat dstOff) → e[4]? = some (UInt64.ofNat n) →
      e[5]? = some (UInt64.ofNat j) →
      MemFrame mem m (ElemRange dst k dstOff (dstOff + j)) →
      ElemsAt m dst k dstOff (xs.take j) →
      ∃ m' e', MemFrame mem m' (ElemRange dst k dstOff (dstOff + n)) ∧
        ElemsAt m' dst k dstOff (xs.take n) ∧
        ∀ rest : List Frame, Sem.Star (semStep P) (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest))
          (r + n % k.perWord) (State.mk m' ctx ({ fn, label := 5, pos := 0, env := e' } :: rest)) := by
  have hb8 := k.bytes_le
  have hbp := k.bytes_pos
  have hBP := k.bytes_mul_perWord
  have hPp := k.perWord_pos
  have hP8 := k.perWord_le
  have hbw : k.width.bytes = k.bytes := rfl
  have hmodlt : n % k.perWord < k.perWord := Nat.mod_lt _ hPp
  have hn64 : n < 2 ^ 63 := by
    have : n ≤ k.bytes * (dstOff + n) := by
      calc n ≤ dstOff + n := by omega
        _ ≤ k.bytes * (dstOff + n) := Nat.le_mul_of_pos_left _ hbp
    unfold arrayPayloadOffset at hdb; omega
  intro r
  induction r with
  | zero =>
    intro j m e hj h0 h1 h2 h3 h4 h5 hfr hel
    have hj' : j + n % k.perWord = n := by simpa using hj
    have hjn : j ≤ n := by omega
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := copy_tail hfn hfit hn hsb hdb hsrc hacc hapart
      (n % k.perWord) j m ((e.insert 10 (UInt64.ofNat (n - j))).insert 11 (UInt64.ofNat j))
      hj' (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup)
      (by env_lookup) hfr hel
    refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat (n - j)) (UInt64.ofNat k.perWord) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true (by omega)
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_sub64 n j hjn (by omega))) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs1 (by arg_eval)) rfl rfl ?_
    exact star_cast (hstar rest) (by omega)
  | succ r ih =>
    intro j m e hj h0 h1 h2 h3 h4 h5 hfr hel
    have hPr : k.perWord * (r + 1) = k.perWord * r + k.perWord := Nat.mul_succ _ _
    have hjP : j + k.perWord ≤ n := by omega
    have hjn : j ≤ n := by omega
    have hmono : ∀ {a c : Nat}, a ≤ c → k.bytes * a ≤ k.bytes * c := fun h => Nat.mul_le_mul_left _ h
    have hword : ∀ a, k.bytes * (a + k.perWord) = k.bytes * a + 8 := fun a => by
      rw [Nat.mul_add, hBP]
    have hsm := hmono (show srcOff + j + k.perWord ≤ srcOff + n by omega)
    have hdm := hmono (show dstOff + j + k.perWord ≤ dstOff + n by omega)
    rw [hword] at hsm hdm
    have hsl := hmono (show srcOff ≤ srcOff + j by omega)
    have hdl := hmono (show dstOff ≤ dstOff + j by omega)
    have hsrcm : ∀ q, j ≤ q → q < j + k.perWord →
        ValAt m (elemAddr src k (srcOff + q)) k.width (xs[q]?.getD 0) := fun q h1 h2 => by
      have hqx : q < xs.length := by omega
      rw [List.getElem?_eq_getElem hqx, Option.getD_some]
      exact src_kept (by omega) hqx hjn hsb hsrc hapart hfr
    unfold arrayPayloadOffset at hsb hdb
    have hsle : srcOff + j ≤ k.bytes * (srcOff + j) := Nat.le_mul_of_pos_left _ hbp
    have hdle : dstOff + j ≤ k.bytes * (dstOff + j) := Nat.le_mul_of_pos_left _ hbp
    have hda : (elemAddr dst k (dstOff + j)).toNat = dst.toNat + (24 + k.bytes * (dstOff + j)) :=
      addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
    -- the word: elements `j ..< j + k.perWord`
    let f : Nat → Word := fun p => xs[j + p]?.getD 0
    have hwsrc : ∀ p < k.perWord, ValAt m (elemAddr src k (srcOff + j) + UInt64.ofNat (k.bytes * p))
        k.width (f p) := fun p hp => by
      have := hsrcm (j + p) (by omega) (by omega)
      rwa [show srcOff + (j + p) = srcOff + j + p by omega, elemAddr_add] at this
    have hwacc : ∀ i < 8, m.readable (elemAddr dst k (dstOff + j) + UInt64.ofNat i) = true ∧
        m.writable (elemAddr dst k (dstOff + j) + UInt64.ofNat i) = true := fun i hi => by
      obtain ⟨hp, hb, hsplit⟩ := word_split k hi
      have := hacc (j + i / k.bytes) (by omega) (i % k.bytes) hb
      rw [show dstOff + (j + i / k.bytes) = dstOff + j + i / k.bytes by omega, elemAddr_add,
        add_ofNat_add, hsplit] at this
      rw [hfr.readable, hfr.writable]; exact this
    obtain ⟨hload, hwr, hval⟩ := copyWord hwsrc hwacc
    let V := m.read .w64 (elemAddr src k (srcOff + j))
    let m' := m.write .w64 (elemAddr dst k (dstOff + j)) V
    have hfw := MemFrame.write m .w64 (elemAddr dst k (dstOff + j)) V
      (by rw [hda]; show _ + 8 ≤ _; omega)
    have hfr' : MemFrame mem m' (ElemRange dst k dstOff (dstOff + (j + k.perWord))) :=
      (hfr.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        unfold arrayPayloadOffset at hx1 hx2
        unfold ElemRange arrayPayloadOffset
        rw [show dstOff + (j + k.perWord) = dstOff + j + k.perWord by omega, hword]; omega)).trans
      (hfw.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2
        change x < _ + 8 at hx2
        unfold ElemRange arrayPayloadOffset
        rw [show dstOff + (j + k.perWord) = dstOff + j + k.perWord by omega, hword]; omega))
    have hel' : ElemsAt m' dst k dstOff (xs.take (j + k.perWord)) := by
      intro p hp
      have hp' : p < j + k.perWord := by simp at hp; omega
      rw [List.getElem_take]
      by_cases hpj : j ≤ p
      · have hv := hval (p - j) (by omega)
        rw [← elemAddr_add, show dstOff + j + (p - j) = dstOff + p by omega] at hv
        have hfp : f (p - j) = xs[p] := by
          show xs[j + (p - j)]?.getD 0 = xs[p]
          rw [show j + (p - j) = p by omega, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rwa [hfp] at hv
      · have hpj' : p < j := by omega
        have hold := hel p (by simp; omega)
        rw [List.getElem_take] at hold
        have hpm := hmono (show dstOff + p + 1 ≤ dstOff + j by omega)
        rw [Nat.mul_succ] at hpm
        have hdp : (elemAddr dst k (dstOff + p)).toNat = dst.toNat + (24 + k.bytes * (dstOff + p)) :=
          addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
        exact hfw.valAt hold (by rw [hdp]; omega) (fun x x1 x2 hx => by
          obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2; rw [hdp] at x1 x2; rw [hbw] at x2
          change x < _ + 8 at hx2; omega)
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := ih (j + k.perWord) m'
      (((((((e.insert 10 (UInt64.ofNat (n - j))).insert 6 (UInt64.ofNat (srcOff + j))).insert 7 V).insert 8
        (UInt64.ofNat (dstOff + j))).insert 9 (UInt64.ofNat (j + k.perWord))).insert 5
        (UInt64.ofNat (j + k.perWord))))
      (by omega) (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup)
      (by env_lookup) hfr' hel'
    refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
    have hge : Cond.holds .ult .w64 (UInt64.ofNat (n - j)) (UInt64.ofNat k.perWord) = false := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_false (by omega)
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_sub64 n j hjn (by omega))) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 srcOff j (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega)) hload) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 dstOff j (by omega))) ?_
    refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega))
      (by arg_eval) hwr ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 j k.perWord (by omega))) ?_
    refine star_cast (c := r + n % k.perWord + 1) ?_ (by omega)
    refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
    exact hstar rest

private theorem u64_bytes : (ElemKind.packed .w64).bytes = 8 := rfl

private theorem binOp_add64_word (a b : Word) :
    BinOp.eval .add .w64 a b = some (a + b) := by
  simp only [BinOp.eval, w64_trunc]

private theorem elemAddr_u64_add (a : Word) (base j t : Nat) :
    elemAddr a (.packed .w64) (base + j) + UInt64.ofNat (8 * t) =
      elemAddr a (.packed .w64) (base + (j + t)) := by
  rw [show base + (j + t) = (base + j) + t by omega, elemAddr_add a (.packed .w64) (base + j) t, u64_bytes]

private theorem cellAddr_u64_eval {ρ : Env} {ctx a : Word} {r : VReg} {base j t : Nat}
    (hr : ρ[r]? = some (elemAddr a (.packed .w64) (base + j))) :
    (cellAddr r (Int.ofNat (8 * t))).eval ρ ctx =
      some (elemAddr a (.packed .w64) (base + (j + t))) := by
  rw [cellAddr_eval hr, elemAddr_u64_add]

private theorem elemAddr_u64_zero (a : Word) (off : Nat) :
    a + UInt64.ofNat (off <<< 3) + UInt64.ofNat 24 = elemAddr a (.packed .w64) off := by
  unfold elemAddr arrayPayloadOffset
  rw [u64_bytes, UInt64.add_assoc, ← UInt64.ofNat_add, Nat.shiftLeft_eq]
  congr 1; congr 1; omega

/-- One 64-bit word copy step at index `j < n` for `copyU64`. -/
private theorem copy64_step {m : Memory} {j : Nat} (hjn : j < n) (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src (.packed .w64) srcOff xs)
    (hacc : ∀ q < n, ∀ b < (ElemKind.packed .w64).bytes,
      mem.readable (elemAddr dst (.packed .w64) (dstOff + q) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst (.packed .w64) (dstOff + q) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst (.packed .w64) dstOff (dstOff + n) x →
      ¬ ElemRange src (.packed .w64) srcOff (srcOff + n) x)
    (hfr : MemFrame mem m (ElemRange dst (.packed .w64) dstOff (dstOff + j)))
    (hel : ElemsAt m dst (.packed .w64) dstOff (xs.take j)) :
    let v := xs[j]'(by omega)
    let m' := m.write .w64 (elemAddr dst (.packed .w64) (dstOff + j)) v
    loadWord m .w64 .zero (elemAddr src (.packed .w64) (srcOff + j)) = some v ∧
    m.write? .w64 (elemAddr dst (.packed .w64) (dstOff + j)) v = .ok m' ∧
    MemFrame mem m' (ElemRange dst (.packed .w64) dstOff (dstOff + (j + 1))) ∧
    ElemsAt m' dst (.packed .w64) dstOff (xs.take (j + 1)) := by
  have hjx : j < xs.length := by omega
  have hsrcm := src_kept (k := .packed .w64) hjn hjx (Nat.le_of_lt hjn) hsb hsrc hapart hfr
  have hdb8 : dst.toNat + (24 + 8 * (dstOff + n)) < 2 ^ 63 := by
    rw [u64_bytes] at hdb; unfold arrayPayloadOffset at hdb; exact hdb
  have hload : loadWord m .w64 .zero (elemAddr src (.packed .w64) (srcOff + j)) = some xs[j] :=
    hsrcm.load (xs[j]'hjx).toNat_lt_size
  have hda : (elemAddr dst (.packed .w64) (dstOff + j)).toNat =
      dst.toNat + (24 + 8 * (dstOff + j)) := by
    unfold elemAddr arrayPayloadOffset; rw [u64_bytes]; exact addr_toNat (by omega)
  have hwr : m.write? .w64 (elemAddr dst (.packed .w64) (dstOff + j)) xs[j] =
      .ok (m.write .w64 (elemAddr dst (.packed .w64) (dstOff + j)) xs[j]) :=
    write?_ok (fun b hb => by rw [hfr.writable]; exact (hacc j hjn b hb).2)
  have hfw := MemFrame.write m .w64 (elemAddr dst (.packed .w64) (dstOff + j)) xs[j]
    (by rw [hda]; show _ + 8 ≤ _; omega)
  have hfr' : MemFrame mem (m.write .w64 (elemAddr dst (.packed .w64) (dstOff + j)) xs[j])
      (ElemRange dst (.packed .w64) dstOff (dstOff + (j + 1))) :=
    (hfr.mono (fun x hx => by
      obtain ⟨hx1, hx2⟩ := hx
      unfold arrayPayloadOffset at hx1 hx2; rw [u64_bytes] at hx1 hx2
      unfold ElemRange arrayPayloadOffset; rw [u64_bytes]; omega)).trans
    (hfw.mono (fun x hx => by
      obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2
      change x < _ + 8 at hx2
      unfold ElemRange arrayPayloadOffset; rw [u64_bytes]; omega))
  have hel' : ElemsAt (m.write .w64 (elemAddr dst (.packed .w64) (dstOff + j)) xs[j])
      dst (.packed .w64) dstOff (xs.take (j + 1)) := by
    intro p hp
    have hp' : p < j + 1 := by simp at hp; omega
    rw [List.getElem_take]
    by_cases hpj : p = j
    · subst hpj
      apply valAt_write
      intro b hb
      rw [hfr.readable]; exact (hacc p hjn b hb).1
    · have hpj' : p < j := by omega
      have hold := hel p (by simp; omega)
      rw [List.getElem_take] at hold
      have hdp : (elemAddr dst (.packed .w64) (dstOff + p)).toNat =
          dst.toNat + (24 + 8 * (dstOff + p)) := by
        unfold elemAddr arrayPayloadOffset; rw [u64_bytes]; exact addr_toNat (by omega)
      exact hfw.valAt hold (by rw [hdp]; show _ + 8 ≤ _; omega)
        (fun x x1 x2 hx => by
          obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2; rw [hdp] at x1 x2
          change x < _ + 8 at hx2; change x < _ + 8 at x2; omega)
  exact ⟨hload, hwr, hfr', hel'⟩

/-- The 1-word tail loop (labels 3–5) of `copyU64`. -/
private theorem copyU64_tail (hfn : P.funcs[fn]? = some copyU64)
    (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src (.packed .w64) srcOff xs)
    (hacc : ∀ q < n, ∀ b < (ElemKind.packed .w64).bytes,
      mem.readable (elemAddr dst (.packed .w64) (dstOff + q) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst (.packed .w64) (dstOff + q) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst (.packed .w64) dstOff (dstOff + n) x →
      ¬ ElemRange src (.packed .w64) srcOff (srcOff + n) x) :
    ∀ r j (m : Memory) (e : Env), j + r = n →
      e[25]? = some (elemAddr src (.packed .w64) (srcOff + j)) →
      e[26]? = some (elemAddr dst (.packed .w64) (dstOff + j)) →
      e[27]? = some (UInt64.ofNat r) →
      MemFrame mem m (ElemRange dst (.packed .w64) dstOff (dstOff + j)) →
      ElemsAt m dst (.packed .w64) dstOff (xs.take j) →
      ∃ m' e', MemFrame mem m' (ElemRange dst (.packed .w64) dstOff (dstOff + n)) ∧
        ElemsAt m' dst (.packed .w64) dstOff (xs.take n) ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) r
          (State.mk m' ctx ({ fn, label := 5, pos := 0, env := e' } :: rest)) := by
  have hn64 : n < 2 ^ 63 := by rw [u64_bytes] at hdb; unfold arrayPayloadOffset at hdb; omega
  intro r
  induction r with
  | zero =>
    intro j m e hj h25 h26 h27 hfr hel
    have hjn : j = n := by omega
    subst hjn
    refine ⟨m, e, hfr, hel, fun rest => ?_⟩
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      (by rw [cond_eq_w64]; rfl) (evalArgs_nil _) rfl rfl (.refl _)
  | succ r ih =>
    intro j m e hj h25 h26 h27 hfr hel
    have hjn : j < n := by omega
    have hne : Cond.holds .eq .w64 (UInt64.ofNat (r + 1)) (UInt64.ofNat 0) = false := by
      rw [cond_eq_w64]
      exact beq_false_of_ne (fun h => by
        have := congrArg UInt64.toNat h
        rw [u64_toNat_ofNat_lt (by omega)] at this; simp at this)
    obtain ⟨hload, hwr, hfr', hel'⟩ := copy64_step hjn hn hsb hdb hsrc hacc hapart hfr hel
    let v0 := xs[j]'(by omega)
    let m' := m.write .w64 (elemAddr dst (.packed .w64) (dstOff + j)) v0
    let sp' := elemAddr src (.packed .w64) (srcOff + (j + 1))
    let dp' := elemAddr dst (.packed .w64) (dstOff + (j + 1))
    have hsp' : elemAddr src (.packed .w64) (srcOff + j) + UInt64.ofNat 8 = sp' :=
      elemAddr_u64_add src srcOff j 1
    have hdp' : elemAddr dst (.packed .w64) (dstOff + j) + UInt64.ofNat 8 = dp' :=
      elemAddr_u64_add dst dstOff j 1
    let e1 := (((((e.insert 28 v0).insert 29 sp').insert 30 dp').insert 31 (UInt64.ofNat r)).insert
      25 sp').insert 26 dp' |>.insert 27 (UInt64.ofNat r)
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := ih (j + 1) m' e1 (by omega)
      (by env_lookup) (by env_lookup) (by env_lookup) hfr' hel'
    refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr0_eval (by env_lookup)) hload) ?_
    refine star_store hfn rfl (by body_pos) rfl (cellAddr0_eval (by env_lookup)) (by arg_eval) hwr ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (by rw [binOp_add64_word, hsp'])) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (by rw [binOp_add64_word, hdp'])) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (by simpa using binOp_sub64 (r + 1) 1 (by omega) (by omega))) ?_
    refine star_jump_back hfn rfl rfl rfl rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact star_cast (hstar rest) (by omega)

/-- The 8-word cache-line loop (labels 1–2) then the tail of `copyU64`. -/
private theorem copyU64_loop8 (hfn : P.funcs[fn]? = some copyU64)
    (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src (.packed .w64) srcOff xs)
    (hacc : ∀ q < n, ∀ b < (ElemKind.packed .w64).bytes,
      mem.readable (elemAddr dst (.packed .w64) (dstOff + q) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst (.packed .w64) (dstOff + q) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst (.packed .w64) dstOff (dstOff + n) x →
      ¬ ElemRange src (.packed .w64) srcOff (srcOff + n) x) :
    ∀ r j (m : Memory) (e : Env), j + 8 * r + n % 8 = n →
      e[11]? = some (elemAddr src (.packed .w64) (srcOff + j)) →
      e[12]? = some (elemAddr dst (.packed .w64) (dstOff + j)) →
      e[13]? = some (UInt64.ofNat (n - j)) →
      MemFrame mem m (ElemRange dst (.packed .w64) dstOff (dstOff + j)) →
      ElemsAt m dst (.packed .w64) dstOff (xs.take j) →
      ∃ m' e', MemFrame mem m' (ElemRange dst (.packed .w64) dstOff (dstOff + n)) ∧
        ElemsAt m' dst (.packed .w64) dstOff (xs.take n) ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) (r + n % 8)
          (State.mk m' ctx ({ fn, label := 5, pos := 0, env := e' } :: rest)) := by
  have hn64 : n < 2 ^ 63 := by rw [u64_bytes] at hdb; unfold arrayPayloadOffset at hdb; omega
  intro r
  induction r with
  | zero =>
    intro j m e hj h11 h12 h13 hfr hel
    have hrem : n - j = n % 8 := by omega
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat (n - j)) (UInt64.ofNat 8) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true (by omega)
    let e3 := ((e.insert 25 (elemAddr src (.packed .w64) (srcOff + j))).insert 26
      (elemAddr dst (.packed .w64) (dstOff + j))).insert 27 (UInt64.ofNat (n % 8))
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := copyU64_tail hfn hn hsb hdb hsrc hacc hapart
      (n % 8) j m e3 (by omega) (by env_lookup) (by env_lookup) (by env_lookup) hfr hel
    refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
    rw [hrem] at h13 hlt
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact star_cast (hstar rest) (by omega)
  | succ r ih =>
    intro j m e hj h11 h12 h13 hfr hel
    have hge : Cond.holds .ult .w64 (UInt64.ofNat (n - j)) (UInt64.ofNat 8) = false := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨hl0, hw0, hfr1, hel1⟩ := copy64_step (j := j) (by omega) hn hsb hdb hsrc hacc hapart hfr hel
    obtain ⟨hl1, hw1, hfr2, hel2⟩ := copy64_step (j := j + 1) (by omega) hn hsb hdb hsrc hacc hapart hfr1 hel1
    obtain ⟨hl2, hw2, hfr3, hel3⟩ := copy64_step (j := j + 2) (by omega) hn hsb hdb hsrc hacc hapart hfr2 hel2
    obtain ⟨hl3, hw3, hfr4, hel4⟩ := copy64_step (j := j + 3) (by omega) hn hsb hdb hsrc hacc hapart hfr3 hel3
    obtain ⟨hl4, hw4, hfr5, hel5⟩ := copy64_step (j := j + 4) (by omega) hn hsb hdb hsrc hacc hapart hfr4 hel4
    obtain ⟨hl5, hw5, hfr6, hel6⟩ := copy64_step (j := j + 5) (by omega) hn hsb hdb hsrc hacc hapart hfr5 hel5
    obtain ⟨hl6, hw6, hfr7, hel7⟩ := copy64_step (j := j + 6) (by omega) hn hsb hdb hsrc hacc hapart hfr6 hel6
    obtain ⟨hl7, hw7, hfr8, hel8⟩ := copy64_step (j := j + 7) (by omega) hn hsb hdb hsrc hacc hapart hfr7 hel7
    let sp' := elemAddr src (.packed .w64) (srcOff + (j + 8))
    let dp' := elemAddr dst (.packed .w64) (dstOff + (j + 8))
    let m8 := (((((((m.write .w64 (elemAddr dst (.packed .w64) (dstOff + j)) (xs[j]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 1))) (xs[j + 1]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 2))) (xs[j + 2]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 3))) (xs[j + 3]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 4))) (xs[j + 4]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 5))) (xs[j + 5]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 6))) (xs[j + 6]'(by omega)))
      |>.write .w64 (elemAddr dst (.packed .w64) (dstOff + (j + 7))) (xs[j + 7]'(by omega))
    let eNext := ((((((((((((((e.insert 14 (xs[j]'(by omega))).insert 15 (xs[j + 1]'(by omega)))
      |>.insert 16 (xs[j + 2]'(by omega))).insert 17 (xs[j + 3]'(by omega)))
      |>.insert 18 (xs[j + 4]'(by omega))).insert 19 (xs[j + 5]'(by omega)))
      |>.insert 20 (xs[j + 6]'(by omega))).insert 21 (xs[j + 7]'(by omega)))
      |>.insert 22 sp').insert 23 dp').insert 24 (UInt64.ofNat (n - (j + 8))))
      |>.insert 11 sp').insert 12 dp').insert 13 (UInt64.ofNat (n - (j + 8))))
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := ih (j + 8) m8 eNext (by omega)
      (by env_lookup) (by env_lookup) (by env_lookup) hfr8 hel8
    refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr0_eval (by env_lookup)) hl0) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr0_eval (by env_lookup)) (by arg_eval) hw0 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 1) (by env_lookup)) hl1) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 1) (by env_lookup)) (by arg_eval) hw1 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 2) (by env_lookup)) hl2) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 2) (by env_lookup)) (by arg_eval) hw2 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 3) (by env_lookup)) hl3) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 3) (by env_lookup)) (by arg_eval) hw3 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 4) (by env_lookup)) hl4) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 4) (by env_lookup)) (by arg_eval) hw4 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 5) (by env_lookup)) hl5) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 5) (by env_lookup)) (by arg_eval) hw5 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 6) (by env_lookup)) hl6) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 6) (by env_lookup)) (by arg_eval) hw6 ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_u64_eval (t := 7) (by env_lookup)) hl7) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (cellAddr_u64_eval (t := 7) (by env_lookup)) (by arg_eval) hw7 ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (by rw [binOp_add64_word, elemAddr_u64_add src srcOff j 8])) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (by rw [binOp_add64_word, elemAddr_u64_add dst dstOff j 8])) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (by rw [binOp_sub64 (n - j) 8 (by omega) (by omega), show n - j - 8 = n - (j + 8) by omega])) ?_
    refine star_cast (c := r + n % 8 + 1) ?_ (by omega)
    refine star_jump_back hfn rfl rfl rfl rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact hstar rest

end loops

/-- **`copyU64` returns** in `n / 8 + n % 8` charges. -/
private theorem copyU64_returns {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some copyU64) {mem : Memory} {ctx src dst : Word} {xs : List Word}
    {srcOff dstOff n : Nat} (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + (ElemKind.packed .w64).bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src (.packed .w64) srcOff xs)
    (hacc : ∀ j < n, ∀ b < (ElemKind.packed .w64).bytes,
      mem.readable (elemAddr dst (.packed .w64) (dstOff + j) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst (.packed .w64) (dstOff + j) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst (.packed .w64) dstOff (dstOff + n) x →
      ¬ ElemRange src (.packed .w64) srcOff (srcOff + n) x) :
    ∃ mem', Returns0 P fn (copyEnv src srcOff dst dstOff n) mem ctx (n / 8 + n % 8) mem' ∧
      ElemsAt mem' dst (.packed .w64) dstOff (xs.take n) ∧
      MemFrame mem mem' (ElemRange dst (.packed .w64) dstOff (dstOff + n)) := by
  have hsb8 : src.toNat + (24 + 8 * (srcOff + n)) < 2 ^ 63 := by
    rw [u64_bytes] at hsb; unfold arrayPayloadOffset at hsb; exact hsb
  have hdb8 : dst.toNat + (24 + 8 * (dstOff + n)) < 2 ^ 63 := by
    rw [u64_bytes] at hdb; unfold arrayPayloadOffset at hdb; exact hdb
  have h0 : MemFrame mem mem (ElemRange dst (.packed .w64) dstOff (dstOff + 0)) := MemFrame.refl _ _
  have hel0 : ElemsAt mem dst (.packed .w64) dstOff (xs.take 0) := fun j hj => by simp at hj
  let sp0 := elemAddr src (.packed .w64) srcOff
  let dp0 := elemAddr dst (.packed .w64) dstOff
  let e1 := (((((((((copyEnv src srcOff dst dstOff n).insert 5 (UInt64.ofNat (srcOff <<< 3)))
    |>.insert 6 (src + UInt64.ofNat (srcOff <<< 3))).insert 7 sp0)
    |>.insert 8 (UInt64.ofNat (dstOff <<< 3)))
    |>.insert 9 (dst + UInt64.ofNat (dstOff <<< 3))).insert 10 dp0)
    |>.insert 11 sp0).insert 12 dp0).insert 13 (UInt64.ofNat n)
  obtain ⟨mf, ef, hfrf, helf, hstar⟩ := copyU64_loop8 hfn hn hsb hdb hsrc hacc hapart
    (n / 8) 0 mem e1 (by omega)
    (by simp only [e1, Nat.add_zero]; env_lookup)
    (by simp only [e1, Nat.add_zero]; env_lookup)
    (by simp only [e1, Nat.sub_zero]; env_lookup) h0 hel0
  refine ⟨mf, fun caller callers hd => ?_, helf, hfrf⟩
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by unfold copyEnv; arg_eval) (by arg_eval)
    (binOp_shl64 srcOff 3 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega))) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by unfold copyEnv; arg_eval) (by arg_eval)
    (binOp_add64_word _ _)) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
    (by rw [binOp_add64_word, elemAddr_u64_zero])) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by unfold copyEnv; arg_eval) (by arg_eval)
    (binOp_shl64 dstOff 3 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega))) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by unfold copyEnv; arg_eval) (by arg_eval)
    (binOp_add64_word _ _)) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
    (by rw [binOp_add64_word, elemAddr_u64_zero])) ?_
  refine star_jump_fwd hfn rfl rfl rfl rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by unfold copyEnv; arg_eval)) rfl rfl ?_
  exact star_cast ((hstar (caller :: callers)).trans (star_ret_zero hfn rfl rfl rfl hd)) (by omega)

/-- **The copy.** `n` elements from `src` at `srcOff` to `dst` at `dstOff`, in
`copyCharges k n` charges. -/
theorem copy_returns {P : Program} {fn : FunId} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (copy k)) {mem : Memory} {ctx src dst : Word} {xs : List Word}
    {srcOff dstOff n : Nat} (hfit : ElemsFit k xs) (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + k.bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + k.bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src k srcOff xs)
    (hacc : ∀ j < n, ∀ b < k.bytes,
      mem.readable (elemAddr dst k (dstOff + j) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst k (dstOff + j) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst k dstOff (dstOff + n) x → ¬ ElemRange src k srcOff (srcOff + n) x) :
    ∃ mem', Returns0 P fn (copyEnv src srcOff dst dstOff n) mem ctx (copyCharges k n) mem' ∧
      ElemsAt mem' dst k dstOff (xs.take n) ∧
      MemFrame mem mem' (ElemRange dst k dstOff (dstOff + n)) := by
  have general (hg : P.funcs[fn]? = some (copyGeneral k))
      (hc : copyCharges k n = n / k.perWord + n % k.perWord) :
      ∃ mem', Returns0 P fn (copyEnv src srcOff dst dstOff n) mem ctx (copyCharges k n) mem' ∧
        ElemsAt mem' dst k dstOff (xs.take n) ∧
        MemFrame mem mem' (ElemRange dst k dstOff (dstOff + n)) := by
    have h0 : MemFrame mem mem (ElemRange dst k dstOff (dstOff + 0)) := MemFrame.refl _ _
    have hel0 : ElemsAt mem dst k dstOff (xs.take 0) := fun j hj => by simp at hj
    obtain ⟨mf, ef, hfrf, helf, hstar⟩ := copy_words hg hfit hn hsb hdb hsrc hacc hapart
      (n / k.perWord) 0 mem ((copyEnv src srcOff dst dstOff n).insert 5 (UInt64.ofNat 0))
      (by have := Nat.div_add_mod n k.perWord; omega)
      (by unfold copyEnv; env_lookup) (by unfold copyEnv; env_lookup) (by unfold copyEnv; env_lookup)
      (by unfold copyEnv; env_lookup) (by unfold copyEnv; env_lookup) (by env_lookup) h0 hel0
    refine ⟨mf, fun caller callers hd => ?_, helf, hfrf⟩
    refine star_jump_fwd hg rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
    exact star_cast ((hstar (caller :: callers)).trans (star_ret_zero hg rfl rfl rfl hd)) (by omega)
  cases k with
  | boxed => exact general hfn rfl
  | packed pw =>
    cases pw with
    | w64 => exact copyU64_returns hfn hn hsb hdb hsrc hacc hapart
    | w8 | w16 | w32 => exact general hfn rfl

end IxCC.Rt.Rc.Array
