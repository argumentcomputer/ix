import IxCC.Rt.Rc.Array.Proof.OpsRefuse
import IxCC.Rt.Rc.Array.Proof.OpsExtract

/-! # The copying paths on a static array, specified

A static (`.rodata`, immortal) array is never written: its count word is negative, so `set`,
`push` and `pop` take the copying path. The copy is made as for a shared array (`fresh_copy_static`, the static
counterpart of `fresh_copy`), and the release of the source by the one release does nothing
(`StaticArrCell.decArr_returns`).

The static cell is apart from the allocator (`StaticApart`): wholly below the context block or at
or above the arena's limit, so neither an allocation nor a store into a fresh cell touches it.

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `set (.packed w)` | static source | `set_static_packed` | `copyCharges (.packed w) n + 5` |
| `set .boxed` | static source | `set_static_boxed` | `3n + 6` |
| `push (.packed w)` | static source | `push_static_packed` | `copyCharges (.packed w) n + 5` |
| `pop (.packed w)` | static source, non-empty | `pop_static_packed` | `copyCharges (.packed w) (n - 1) + 5` |
| `set` (packed / boxed) | static source, refused | `set_static_packed_refuses`, `set_static_boxed_refuses` | clock `3` / `2n + 4` |

A static array may be longer than the largest capacity of a cell; the statements assume the copy
fits (`xs.length ≤ k.maxCap`), as the allocation they make requires; when it does not, the
allocation refuses (`Refused`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr storeCount)
open IxCC.X86 (Memory)
open Ops

/-- The static cell at `a` (capacity `cap`, kind `k`) lies apart from the allocator: wholly below
its context block, or at or above the arena's limit. -/
def StaticApart (ctx limit a : Word) (k : ElemKind) (cap : Nat) : Prop :=
  a.toNat + (arrayPayloadOffset + k.bytes * cap) ≤ ctx.toNat - 40 ∨ limit.toNat ≤ a.toNat

/-- The bytes of the static cell at `a`. -/
def StaticBytes (a : Word) (k : ElemKind) (cap : Nat) : Nat → Prop :=
  fun x => a.toNat ≤ x ∧ x < a.toNat + (arrayPayloadOffset + k.bytes * cap)

private theorem classBytes_ge_8 {c : Nat} (h : 1 ≤ c) : 8 ≤ classBytes c := by
  have := IxCC.Rt.Rc.classWords_pos h; unfold classBytes; omega

/-- A static cell apart from the allocator holds none of its bytes. -/
theorem StaticApart.not_allocBytes {mem : Memory} {ctx base bump limit : Word}
    {lists : Nat → List Word} (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {k : ElemKind} {cap : Nat} (hs : StaticApart ctx limit a k cap) :
    ∀ x, StaticBytes a k cap x → ¬ AllocBytes ctx lists x := by
  intro x hx hal
  obtain ⟨h1, h2⟩ := hx
  have hcb := halloc.context_before
  have hbb := halloc.base_le_bump
  have hbl := halloc.bump_le_limit
  have hcl := halloc.context_lower
  rcases hal with ⟨hx1, hx2⟩ | ⟨c, a', hmem, hx1, hx2⟩
  · unfold StaticApart at hs; rcases hs with hs | hs <;> omega
  · have hin := halloc.free_in_arena c a' hmem
    have h8 := classBytes_ge_8 (halloc.free_cls_pos c a' hmem).1
    unfold StaticApart at hs; rcases hs with hs | hs <;> omega

/-- A static cell apart from the allocator is apart from every allocated cell. -/
theorem StaticApart.apart_allocated {mem : Memory} {ctx base bump limit : Word}
    {lists : Nat → List Word} (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {k : ElemKind} {cap : Nat} (hs : StaticApart ctx limit a k cap) {b : Word} {n : Nat}
    (hb : Allocated base bump lists b n) :
    a.toNat + (arrayPayloadOffset + k.bytes * cap) ≤ b.toNat ∨ b.toNat + n ≤ a.toNat := by
  have hcb := halloc.context_before
  have hbl := halloc.bump_le_limit
  have hcl := halloc.context_lower
  obtain ⟨hb1, hb2, _⟩ := hb
  unfold StaticApart at hs
  rcases hs with hs | hs
  · left; omega
  · right; omega

theorem StaticArrCell.elem_toNat {mem : Memory} {a : Word} {cap : Nat} {k : ElemKind}
    {xs : List Word} (h : StaticArrCell mem a cap k xs) {j : Nat} (hj : j < cap) :
    (elemAddr a k j).toNat = a.toNat + (arrayPayloadOffset + k.bytes * j) ∧
      arrayPayloadOffset + k.bytes * j + k.bytes ≤ arrayPayloadOffset + k.bytes * cap := by
  have hfit := h.fit
  have hm : k.bytes * (j + 1) ≤ k.bytes * cap := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at hm
  exact ⟨addr_toNat (by omega), by omega⟩

/-- A static cell none of whose bytes is touched. -/
theorem MemFrame.staticArrCell {m m' : Memory} {t : Nat → Prop} (h : MemFrame m m' t) {a : Word}
    {cap : Nat} {k : ElemKind} {xs : List Word} (hc : StaticArrCell m a cap k xs)
    (hout : ∀ x, StaticBytes a k cap x → ¬ t x) : StaticArrCell m' a cap k xs := by
  have hfit := hc.fit
  have hsz := hc.size_le
  have hbw : k.width.bytes = k.bytes := rfl
  unfold arrayPayloadOffset at hfit
  have h8 : (a + 8).toNat = a.toNat + 8 := addr_toNat (a := a) (i := 8) (by omega)
  have h16 : (a + 16).toNat = a.toNat + 16 := addr_toNat (a := a) (i := 16) (by omega)
  refine ⟨hc.aligned, hc.nonzero, hc.size_le, hc.fit, ?_, ?_, ?_, ?_, hc.fits⟩
  · exact h.wordAt hc.header_word (by omega) (fun x h1 h2 => hout x ⟨h1, by
      unfold arrayPayloadOffset; omega⟩)
  · exact h.wordAt hc.size_word (by rw [h8]; omega) (fun x h1 h2 => hout x ⟨by rw [h8] at h1; omega,
      by rw [h8] at h2; unfold arrayPayloadOffset; omega⟩)
  · exact h.wordAt hc.cap_word (by rw [h16]; omega) (fun x h1 h2 => hout x ⟨by rw [h16] at h1; omega,
      by rw [h16] at h2; unfold arrayPayloadOffset; omega⟩)
  · intro j hj
    obtain ⟨hja, hjb⟩ := hc.elem_toNat (j := j) (by omega)
    unfold arrayPayloadOffset at hja hjb
    exact h.valAt (hc.elems j hj) (by rw [hja, hbw]; omega)
      (fun x h1 h2 => hout x ⟨by rw [hja] at h1; omega, by
        rw [hja, hbw] at h2; unfold arrayPayloadOffset; omega⟩)

/-- **A fresh copy of a static array's run.** As `fresh_copy`, for a static source apart from
the allocator. -/
theorem fresh_copy_static {mem m1 : Memory} {ctx base bump limit : Word}
    {lists lists' : Nat → List Word} {k : ElemKind} {cls' : Nat} {b bump' : Word}
    (hd : AllocDone mem m1 ctx base bump limit lists k cls' b bump' lists')
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {cap : Nat} {xs : List Word} (h : StaticArrCell mem a cap k xs)
    (hap : StaticApart ctx limit a k cap) {off n : Nat} (hn : off + n ≤ xs.length)
    (hcap : n ≤ k.capOfClass cls') :
    (n ≤ (xs.drop off).length) ∧
    (a.toNat + (arrayPayloadOffset + k.bytes * (off + n)) < 2 ^ 63) ∧
    (b.toNat + (arrayPayloadOffset + k.bytes * (0 + n)) < 2 ^ 63) ∧
    ElemsAt m1 a k off (xs.drop off) ∧ ElemsFit k (xs.drop off) ∧
    (∀ j < n, ∀ c < k.bytes,
      m1.readable (elemAddr b k (0 + j) + UInt64.ofNat c) = true ∧
        m1.writable (elemAddr b k (0 + j) + UInt64.ofNat c) = true) ∧
    (∀ x, ElemRange b k 0 (0 + n) x → ¬ ElemRange a k off (off + n) x) ∧
    ∀ m2, ElemsAt m2 b k 0 ((xs.drop off).take n) → MemFrame m1 m2 (ElemRange b k 0 (0 + n)) →
      m2.write? .w64 (b + 8) (UInt64.ofNat n) = .ok (m2.write .w64 (b + 8) (UInt64.ofNat n)) ∧
      ArrCell (m2.write .w64 (b + 8) (UInt64.ofNat n)) b 1 cls' (k.capOfClass cls') k
        ((xs.drop off).take n) ∧
      StaticArrCell (m2.write .w64 (b + 8) (UInt64.ofNat n)) a cap k xs ∧
      ArrayAllocator (m2.write .w64 (b + 8) (UInt64.ofNat n)) ctx base bump' limit lists' ∧
      (a.toNat + (arrayPayloadOffset + k.bytes * cap) ≤ b.toNat ∨
        b.toNat + classBytes cls' ≤ a.toNat) ∧
      MemFrame mem (m2.write .w64 (b + 8) (UInt64.ofNat n))
        (fun x => AllocBytes ctx lists x ∨ CellBytes b cls' x) := by
  have hsep := hap.apart_allocated hd.alloc hd.allocated
  have h1 : StaticArrCell m1 a cap k xs := hd.frame.staticArrCell h (fun x hx ht => by
    rcases ht with ht | ht
    · exact hap.not_allocBytes halloc x hx ht
    · obtain ⟨hx1, hx2⟩ := hx; obtain ⟨ht1, ht2⟩ := ht; rcases hsep with hs | hs <;> omega)
  have hb := hd.cell.shell
  have hbp := hb.payload_le
  have hsfit := h.fit
  have hbfit := hb.fit
  have hb24 := hb.classBytes_ge_24
  have hbw : k.width.bytes = k.bytes := rfl
  have hmn : k.bytes * n ≤ k.bytes * k.capOfClass cls' := Nat.mul_le_mul_left _ hcap
  have hmon : k.bytes * (off + n) ≤ k.bytes * cap :=
    Nat.mul_le_mul_left _ (by have := h.size_le; omega)
  have hlo' : k.bytes * off ≤ k.bytes * (off + n) := Nat.mul_le_mul_left _ (by omega)
  unfold arrayPayloadOffset at hbp hsfit
  have hdrop : n ≤ (xs.drop off).length := by simp; omega
  refine ⟨hdrop, by unfold arrayPayloadOffset; omega,
    by rw [Nat.zero_add]; unfold arrayPayloadOffset; omega, h1.elems.drop off, ?_, ?_, ?_, ?_⟩
  · intro y hy; exact h1.fits y (List.mem_of_mem_drop hy)
  · intro j hj c hc
    rw [Nat.zero_add]
    obtain ⟨hja, hjb⟩ := hb.elem_toNat (j := j) (by omega)
    have := hb.access (arrayPayloadOffset + k.bytes * j + c) (by
      unfold arrayPayloadOffset at hjb ⊢; omega)
    have hadd : elemAddr b k j + UInt64.ofNat c =
        b + UInt64.ofNat (arrayPayloadOffset + k.bytes * j + c) := by
      apply UInt64.toNat_inj.mp
      rw [addr_toNat (by rw [hja]; unfold arrayPayloadOffset at hjb ⊢; omega), hja,
        addr_toNat (by unfold arrayPayloadOffset at hjb ⊢; omega)]; omega
    rw [hadd]; exact this
  · intro x hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hx'
    unfold arrayPayloadOffset at hx1 hx2 hy1 hy2 hsep
    rw [Nat.zero_add] at hx2
    rcases hsep with hs' | hs' <;> omega
  · intro m2 hel2 hfr2
    have hfr2' : MemFrame m1 m2 (fun x => b.toNat + 24 ≤ x ∧ x < b.toNat + classBytes cls') :=
      hfr2.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx; unfold arrayPayloadOffset at hx1 hx2; rw [Nat.zero_add] at hx2
        exact ⟨by omega, by omega⟩)
    have hb2 : ArrShell m2 b 1 cls' (k.capOfClass cls') k 0 := by
      have := hfr2'.arrShell hb (fun x h1 h2 hx => by omega)
      simpa using this
    have h2 : StaticArrCell m2 a cap k xs :=
      hfr2'.staticArrCell h1 (fun x hx ht => by
        obtain ⟨hx1, hx2⟩ := hx; obtain ⟨ht1, ht2⟩ := ht
        rcases hsep with hs' | hs' <;> omega)
    have h8 := hb2.off8
    have hw := hb2.write_ok (off := 8) (w := .w64) (by simp [X86.Width.bytes]; omega)
      (UInt64.ofNat n)
    have hfw := MemFrame.write m2 .w64 (b + 8) (UInt64.ofNat n)
      (by rw [h8]; simp [X86.Width.bytes]; omega)
    have hlen : ((xs.drop off).take n).length = n := by simp; omega
    refine ⟨hw, ⟨⟨hb2.aligned, hb2.nonzero, hb2.cls_lo, hb2.cls_hi, hb2.refs_pos, hb2.refs_le,
      hb2.fit, by rw [hlen]; exact hcap, hb2.cap_fit, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, hsep, ?_⟩
    · intro j hj; simpa [Memory.write] using hb2.access j hj
    · exact hfw.wordAt hb2.header_word (by omega) (fun x x1 x2 hx => by
        unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx; omega)
    · rw [hlen]; exact wordAt_write64 (fun c hc => hb2.size_word.readable c hc)
    · exact hfw.wordAt hb2.cap_word (by rw [hb2.off16]; omega) (fun x x1 x2 hx => by
        unfold Span at hx; rw [h8] at hx; rw [hb2.off16] at x1 x2; simp [X86.Width.bytes] at hx
        omega)
    · have := hel2.elems
      exact hfw.elems hb2 this (by rw [hlen]; exact hcap) (fun x x1 x2 hx => by
        unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
        unfold arrayPayloadOffset at x1
        omega)
    · intro y hy; exact h1.fits y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    · exact hfw.staticArrCell h2 (fun x hx ht => by
        obtain ⟨hx1, hx2⟩ := hx
        unfold Span at ht; rw [h8] at ht; simp [X86.Width.bytes] at ht
        rcases hsep with hs' | hs' <;> omega)
    · have halloc1 := hd.alloc
      exact (halloc1.frame hfr2' (fun x hx => hd.allocated.not_allocBytes halloc1 x
        (by omega) hx.2)).frame hfw (fun x hx => by
          unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
          exact hd.allocated.not_allocBytes halloc1 x (by omega) (by omega))
    · refine (hd.frame.trans (hfr2'.mono (fun x hx => Or.inr ⟨by omega, hx.2⟩))).trans
        (hfw.mono (fun x hx => Or.inr ?_))
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      exact ⟨by omega, by omega⟩

/-- **`set`, copying**: a static packed array, in range, whose copy fits a cell. The source is
left as it is. -/
theorem set_static_packed {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (set t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs)
    (hap : StaticApart ctx limit a (.packed w) cap) {j : Nat} (hj : j < xs.length)
    (hx : (ElemKind.packed w).Fits x) (hn : xs.length ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) xs.length) :
    ∃ b mem' bump' lists',
      Returns1 P fn (setEnv a j x) mem ctx (copyCharges (.packed w) xs.length + 5) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) xs.length)
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) xs.length)) (.packed w)
        (xs.set j x) ∧
      StaticArrCell mem' a cap (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed w) xs.length)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) xs.length) y) := by
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed w) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc h hap (off := 0) (n := xs.length) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  -- the store into the copy
  have hbs := hb3.shell
  have hbfit := hbs.fit
  obtain ⟨hja, hjb⟩ := hbs.elem_toNat (j := j) (by have := hbs.size_le; omega)
  have hbw2 : w.bytes = (ElemKind.packed w).bytes := rfl
  have hpl := hbs.payload_le
  have hcp := Nat.mul_le_mul_left (ElemKind.packed w).bytes hbs.size_le
  have hwj : m3.write? w (elemAddr b (.packed w) j) x =
      .ok (m3.write w (elemAddr b (.packed w) j) x) :=
    write?_ok (fun c hc => by
      have := hbs.access (arrayPayloadOffset + (ElemKind.packed w).bytes * j + c) (by
        omega)
      have hadd : elemAddr b (.packed w) j + UInt64.ofNat c =
          b + UInt64.ofNat (arrayPayloadOffset + (ElemKind.packed w).bytes * j + c) := by
        apply UInt64.toNat_inj.mp
        rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
      rw [hadd]; exact this.2)
  let m4 := m3.write w (elemAddr b (.packed w) j) x
  have hfw4 := MemFrame.write m3 w (elemAddr b (.packed w) j) x (by rw [hja]; omega)
  have hb4 : ArrCell m4 b 1 _ _ (.packed w) (xs.set j x) := hb3.setElem hj hx
  have ha4 : StaticArrCell m4 a cap (.packed w) xs := hfw4.staticArrCell ha3 (fun y hy ht => by
    obtain ⟨y1, y2⟩ := hy
    unfold Span at ht; rw [hja] at ht; rcases hsep with hs | hs <;> omega)
  have hal4 : ArrayAllocator m4 ctx base bump' limit lists' :=
    hal3.frame hfw4 (fun y hy => by
      unfold Span at hy; rw [hja] at hy
      exact hd.allocated.not_allocBytes hal3 y (by omega) (by omega))
  -- the release of the source does nothing
  have hdec := ha4.decArr_returns hf.dec ctx
  refine ⟨b, m4, bump', lists', ?_, hb4, ha4, hal4, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, ?_⟩
  · have hlen := h.arrRead.len_lt
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hj
    have hbj := hb3.arrRead.elem_bound hj
    refine returns1_of_star (lbl := 4) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      unfold setEnv
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        h.size_load) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
        h.count_load) ?_
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
        (evalArgs_nil _) rfl rfl ?_
      refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
      refine star_call1_eq (c' := copyCharges (.packed w) xs.length + 2) hfn rfl (by body_pos) rfl
        (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
      refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
        (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
        rfl hcopy ?_ (by omega)
      refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
        hw3 ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
        (by env_lookup) hbj) (hb3.elem_load hj)) ?_
      refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) hbj)
        (by arg_eval) hwj ?_
      refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
        hdec ?_ rfl
      exact .refl _
    case ha => arg_eval
  · refine hfr3.trans (hfw4.mono (fun y hy => Or.inr ?_))
    unfold Span at hy; rw [hja] at hy
    exact ⟨by omega, by omega⟩

/-- The increments of the elements of a static boxed array: the allocator and the cell kept, the
call specified. -/
theorem incs_keep_static {P : Program} {t : Fns} (hf : FnsOk P t .boxed)
    {mem mem0 : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap .boxed xs) (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ StaticBytes a .boxed cap y) :
    MemFrame mem mem0 (CountWords xs) ∧ StaticArrCell mem0 a cap .boxed xs ∧
      ArrayAllocator mem0 ctx base bump limit lists ∧
      Returns0 P t.incs (incsEnv a 0 xs.length) mem ctx (2 * xs.length) mem0 := by
  have hfit : a.toNat + (arrayPayloadOffset + 8 * cap) < 2 ^ 63 := h.fit
  have hm := Nat.mul_le_mul_left 8 h.size_le
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  have hfr0 : MemFrame mem mem0 (CountWords xs) := hincs.frame hptr
  refine ⟨hfr0, hfr0.staticArrCell h (fun y hy ht => (hcw y ht).2 hy),
    halloc.frame hfr0 (fun y hy => (hcw y hy).1), ?_⟩
  have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := 0) (ys := xs)
    (by rw [Nat.zero_add]; omega) h.elems.elemsAt hincs hptr
    (fun y hy hr => (hcw y hy).2 (by
      obtain ⟨r1, r2⟩ := hr
      unfold StaticBytes
      rw [hb8] at r1 r2 ⊢; rw [Nat.zero_add] at r2
      exact ⟨by omega, by omega⟩))
  simpa only [Nat.zero_add] using this

/-- **`set`, copying**: a static boxed array, in range, whose copy fits a cell; the elements kept
are incremented first. The element replaced is returned as the second result (the copy's
increment paid for it), to be released by the caller. -/
theorem set_static_boxed {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (set t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap .boxed xs)
    (hap : StaticApart ctx limit a .boxed cap) {j : Nat} (hj : j < xs.length)
    (hn : xs.length ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ StaticBytes a .boxed cap y) :
    ∃ b mem' bump' lists',
      Returns2 P fn (setEnv a j x) mem ctx (3 * xs.length + 6) b xs[j] mem' ∧
      ArrCell mem' b 1 (allocClass .boxed xs.length)
        (ElemKind.boxed.capOfClass (allocClass .boxed xs.length)) .boxed (xs.set j x) ∧
      StaticArrCell mem' a cap .boxed xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass .boxed xs.length)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass .boxed xs.length) y ∨ CountWords xs y) := by
  obtain ⟨hfr0, h0, halloc0, hincsR⟩ := incs_keep_static hf halloc h hincs hptr hcw
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec .boxed hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc0 hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc0 h0 hap (off := 0) (n := xs.length) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  simp only [copyCharges_boxed] at hcopy
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  -- the store into the copy
  have hbs := hb3.shell
  have hbfit := hbs.fit
  obtain ⟨hja, hjb⟩ := hbs.elem_toNat (j := j) (by have := hbs.size_le; omega)
  have hbw2 : X86.Width.w64.bytes = ElemKind.boxed.bytes := rfl
  have hpl := hbs.payload_le
  have hcp := Nat.mul_le_mul_left ElemKind.boxed.bytes hbs.size_le
  have hwj : m3.write? .w64 (elemAddr b .boxed j) x = .ok (m3.write .w64 (elemAddr b .boxed j) x) :=
    write?_ok (fun c hc => by
      have := hbs.access (arrayPayloadOffset + ElemKind.boxed.bytes * j + c) (by
        omega)
      have hadd : elemAddr b .boxed j + UInt64.ofNat c =
          b + UInt64.ofNat (arrayPayloadOffset + ElemKind.boxed.bytes * j + c) := by
        apply UInt64.toNat_inj.mp
        rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
      rw [hadd]; exact this.2)
  let m4 := m3.write .w64 (elemAddr b .boxed j) x
  have hfw4 := MemFrame.write m3 .w64 (elemAddr b .boxed j) x (by rw [hja]; omega)
  have hb4 : ArrCell m4 b 1 _ _ .boxed (xs.set j x) := hb3.setElem hj (ElemKind.boxed_fits x)
  have ha4 : StaticArrCell m4 a cap .boxed xs := hfw4.staticArrCell ha3 (fun y hy ht => by
    obtain ⟨y1, y2⟩ := hy
    unfold Span at ht; rw [hja] at ht; rcases hsep with hs | hs <;> omega)
  have hal4 : ArrayAllocator m4 ctx base bump' limit lists' :=
    hal3.frame hfw4 (fun y hy => by
      unfold Span at hy; rw [hja] at hy
      exact hd.allocated.not_allocBytes hal3 y (by omega) (by omega))
  -- the release of the source does nothing
  have hdec := ha4.decArr_returns hf.dec ctx
  refine ⟨b, m4, bump', lists', ?_, hb4, ha4, hal4, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, ?_⟩
  · have hlen := h.arrRead.len_lt
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hj
    have hbj := hb3.arrRead.elem_bound hj
    refine returns2_of_star (lbl := 4) (env' := ?env) hfn rfl rfl ?ha ?hb (fun rest => ?run)
    case run =>
      unfold setEnv
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        h.size_load) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
        h.count_load) ?_
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
        (evalArgs_nil _) rfl rfl ?_
      refine star_call0_eq (c' := xs.length + 5) hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
      refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
      refine star_call1_eq (c' := xs.length + 2) hfn rfl (by body_pos) rfl
        (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
      refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
        (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
        rfl hcopy ?_ (by omega)
      refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
        hw3 ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
        (by env_lookup) hbj) (hb3.elem_load hj)) ?_
      refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) hbj)
        (by arg_eval) hwj ?_
      refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
        hdec ?_ rfl
      exact .refl _
    case ha => arg_eval
    case hb => arg_eval
  · refine (hfr0.mono (fun y hy => Or.inr (Or.inr hy))).trans ?_
    refine (hfr3.mono (fun y hy => by
      rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy))).trans
      (hfw4.mono (fun y hy => Or.inr (Or.inl ?_)))
    unfold Span at hy; rw [hja] at hy
    exact ⟨by omega, by omega⟩

/-- **`set`, copying, refused**: a static packed array whose copy the arena cannot hold (or which
is longer than the largest capacity). -/
theorem set_static_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (set t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs) {j : Nat} (hj : j < xs.length)
    (hno : Refused bump limit lists (.packed w) xs.length) (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  unfold setEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`set`, copying, refused**: a static boxed array whose copy the arena cannot hold (or which
is longer than the largest capacity), after the elements are incremented. -/
theorem set_static_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (set t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap .boxed xs) {j : Nat} (hj : j < xs.length)
    (hno : Refused bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ StaticBytes a .boxed cap y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } ::
      rest)) (clock + 2 * xs.length + 4) (.resource .heap) := by
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep_static hf halloc h hincs hptr hcw
  have hlen := h.arrRead.len_lt
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  unfold setEnv
  rw [show clock + 2 * xs.length + 4 = (clock + 2 + 1) + (2 * xs.length + 1) by omega]
  refine Sem.Reaches.star (c := 2 * xs.length + 1) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc0 (by omega) hno _ clock)

/-- **`push`, copying**: a static packed array below the largest capacity. The source is left as
it is. -/
theorem push_static_packed {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (push t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs)
    (hap : StaticApart ctx limit a (.packed w) cap) (hlt : xs.length < (ElemKind.packed w).maxCap)
    (hx : (ElemKind.packed w).Fits x)
    (hroom : AllocRoom bump limit lists (.packed w) (xs.length + 1)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (pushEnv a x) mem ctx (copyCharges (.packed w) xs.length + 5) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) (xs.length + 1))
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) (xs.length + 1))) (.packed w)
        (xs ++ [x]) ∧
      StaticArrCell mem' a cap (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed w) (xs.length + 1))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) (xs.length + 1)) y) := by
  have hn : xs.length + 1 ≤ (ElemKind.packed w).maxCap := by omega
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed w) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc h hap (off := 0) (n := xs.length) (by omega) (by omega)
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  have hroom' : xs.length < (ElemKind.packed w).capOfClass (allocClass (.packed w) (xs.length + 1)) := by
    omega
  obtain ⟨hw4, hw5, hbnd⟩ := hb3.push_writes hroom' x
  have hb5 := hb3.pushElem hroom' hx
  let m5 := (m3.write w (elemAddr b (.packed w) xs.length) x).write .w64 (b + 8)
    (UInt64.ofNat (xs.length + 1))
  have hbs := hb3.shell
  have hbfit := hbs.fit
  have hb24 := hbs.classBytes_ge_24
  have hbw2 : w.bytes = (ElemKind.packed w).bytes := rfl
  obtain ⟨hja, hjb⟩ := hbs.elem_toNat hroom'
  have h8 := hbs.off8
  have hfr5a : MemFrame m3 (m3.write w (elemAddr b (.packed w) xs.length) x)
      (CellBytes b (allocClass (.packed w) (xs.length + 1))) := by
    refine (MemFrame.write m3 w (elemAddr b (.packed w) xs.length) x (by rw [hja]; omega)).mono ?_
    intro y hy
    unfold Span at hy; rw [hja] at hy
    exact ⟨by omega, by omega⟩
  have hfr5b : MemFrame (m3.write w (elemAddr b (.packed w) xs.length) x) m5
      (CellBytes b (allocClass (.packed w) (xs.length + 1))) := by
    refine (MemFrame.write _ .w64 (b + 8) (UInt64.ofNat (xs.length + 1))
      (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
    intro y hy
    unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
    exact ⟨by omega, by omega⟩
  have hfr5 := hfr5a.trans hfr5b
  have ha5 : StaticArrCell m5 a cap (.packed w) xs := hfr5.staticArrCell ha3 (fun y hy ht => by
    obtain ⟨y1, y2⟩ := hy; obtain ⟨t1, t2⟩ := ht; rcases hsep with hs | hs <;> omega)
  have hal5 : ArrayAllocator m5 ctx base bump' limit lists' :=
    hal3.frame hfr5 (fun y hy => hd.allocated.not_allocBytes hal3 y hy.1 hy.2)
  have hdec := ha5.decArr_returns hf.dec ctx
  refine ⟨b, m5, bump', lists', ?_, hb5, ha5, hal5, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, hfr3.trans (hfr5.mono (fun y hy => Or.inr hy))⟩
  have hlen := h.arrRead.len_lt
  refine returns1_of_star (lbl := 5) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    unfold pushEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      (wordAt_load64 h.cap_word)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 xs.length 1 (by omega))) ?_
    refine star_call1_eq (c' := copyCharges (.packed w) xs.length + 2) hfn rfl (by body_pos) rfl
      (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
    refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
      hcopy ?_ (by omega)
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw3 ?_
    refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) hbnd)
      (by arg_eval) hw4 ?_
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw5 ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
      hdec ?_ rfl
    exact .refl _
  case ha => arg_eval

/-- **`pop`, copying**: a static non-empty packed array whose copy fits a cell; the copy keeps all
but the last. The source is left as it is. -/
theorem pop_static_packed {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (pop t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs)
    (hap : StaticApart ctx limit a (.packed w) cap) (hne : xs ≠ [])
    (hn : xs.length - 1 ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (xs.length - 1)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (copyCharges (.packed w) (xs.length - 1) + 5) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) (xs.length - 1))
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) (xs.length - 1))) (.packed w)
        xs.dropLast ∧
      StaticArrCell mem' a cap (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed w) (xs.length - 1))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) (xs.length - 1)) y) := by
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed w) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc h hap (off := 0) (n := xs.length - 1) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, ← List.dropLast_eq_take] at hb3
  have hdec := ha3.decArr_returns hf.dec ctx
  refine ⟨b, _, bump', lists', ?_, hb3, ha3, hal3, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, hfr3⟩
  have hlen := h.arrRead.len_lt
  have hnz : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  refine returns1_of_star (lbl := 5) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_sub64 xs.length 1 (by omega) (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_call1_eq (c' := copyCharges (.packed w) (xs.length - 1) + 2) hfn rfl (by body_pos) rfl
      (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
    refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
      hcopy ?_ (by omega)
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw3 ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
      hdec ?_ rfl
    exact .refl _
  case ha => arg_eval

/-- **`push`, copying, refused**: a static packed array whose copy the arena cannot hold (or which
is at the largest capacity). -/
theorem push_static_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (push t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs)
    (hno : Refused bump limit lists (.packed w) (xs.length + 1)) (rest : List Frame)
    (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := pushEnv a x } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  unfold pushEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      (wordAt_load64 h.cap_word)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 xs.length 1 (by omega))) ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`pop`, copying, refused**: a static non-empty packed array whose copy the arena cannot
hold (or which is longer than the largest capacity). -/
theorem pop_static_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (pop t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs) (hne : xs ≠ [])
    (hno : Refused bump limit lists (.packed w) (xs.length - 1)) (rest : List Frame)
    (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := ({} : Env).insert 0 a } :: rest)) (clock + 2 + 1)
      (.resource .heap) := by
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hlen := h.arrRead.len_lt
  have hnz : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_sub64 xs.length 1 (by omega) (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`extract`** of a static packed array apart from the allocator (exposing `AllocStep`):
copies `start ..< stop` into a fresh dynamic unique `ArrCell` (`refs = 1`) while leaving the
static cell untouched. -/
theorem extract_static_packed_step {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (extract t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs)
    (hap : StaticApart ctx limit a (.packed w) cap) {start stop : Nat}
    (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hn : extractLen xs.length start stop ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (extractLen xs.length start stop)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (extractEnv a start stop) mem ctx
        (copyCharges (.packed w) (extractLen xs.length start stop) + 4) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) (extractLen xs.length start stop))
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) (extractLen xs.length start stop)))
        (.packed w) (IxCC.Src.ArraySpec.extractList xs start stop) ∧
      StaticArrCell mem' a cap (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed w) (extractLen xs.length start stop))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) (extractLen xs.length start stop)) y) ∧
      AllocStep bump lists (allocClass (.packed w) (extractLen xs.length start stop)) b bump' lists' := by
  have hlen := h.arrRead.len_lt
  have hle : extractStart xs.length start stop + extractLen xs.length start stop ≤ xs.length := by
    unfold extractStart extractLen; split <;> omega
  obtain ⟨_, _, hcap⟩ := allocClass_spec (.packed w) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc h hap (off := extractStart xs.length start stop)
      (n := extractLen xs.length start stop) hle hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, _, hfr3⟩ := hafter m2 hel2 hfr2
  rw [← extractList_eq] at hb3
  refine ⟨b, _, bump', lists', ?_, hb3, ha3, hal3, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, hfr3, hd.step⟩
  have hm : (if Cond.holds .ult .w64 (UInt64.ofNat stop) (UInt64.ofNat xs.length) then
      UInt64.ofNat stop else UInt64.ofNat xs.length) = UInt64.ofNat (min stop xs.length) := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt ht64, u64_toNat_ofNat_lt (by omega)]
    by_cases hc : stop < xs.length
    · simp only [decide_eq_true_eq, hc, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hc)]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt hc)]
  have hmlt : min stop xs.length < 2 ^ 64 := by omega
  have hsub : BinOp.eval .sub .w64 (UInt64.ofNat (min stop xs.length)) (UInt64.ofNat start) =
      some (UInt64.ofNat (min stop xs.length) - UInt64.ofNat start) := by
    simp only [BinOp.eval, w64_trunc]
  have hl : (if Cond.holds .ult .w64 (UInt64.ofNat start) (UInt64.ofNat (min stop xs.length)) then
      UInt64.ofNat (min stop xs.length) - UInt64.ofNat start else UInt64.ofNat 0) =
      UInt64.ofNat (extractLen xs.length start stop) := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt hmlt]
    unfold extractLen
    by_cases hc : start < min stop xs.length
    · simp only [decide_eq_true_eq, hc, ↓reduceIte, u64_sub_ofNat (Nat.le_of_lt hc) hmlt]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
  have hst : (if Cond.holds .ult .w64 (UInt64.ofNat start) (UInt64.ofNat (min stop xs.length)) then
      UInt64.ofNat start else UInt64.ofNat 0) = UInt64.ofNat (extractStart xs.length start stop) := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt hmlt]
    unfold extractStart
    by_cases hc : start < min stop xs.length
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
  refine returns1_of_star (lbl := 2) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    unfold extractEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_assign (val := UInt64.ofNat (min stop xs.length)) hfn rfl (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some hm) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub) ?_
    refine star_assign (val := UInt64.ofNat (extractLen xs.length start stop)) hfn rfl (by body_pos)
      rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some hl) ?_
    refine star_assign (val := UInt64.ofNat (extractStart xs.length start stop)) hfn rfl
      (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some hst) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 (extractStart xs.length start stop) (extractLen xs.length start stop)
        (by omega))) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_call1_eq (c' := copyCharges (.packed w) (extractLen xs.length start stop) + 1) hfn rfl
      (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
      hcopy ?_ (by omega)
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw3 ?_
    exact .refl _
  case ha => arg_eval

/-- **`extract`, refused**: a static packed array whose extracted slice the arena cannot hold (or
which exceeds the largest capacity) reaches `.resource .heap`. -/
theorem extract_static_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (extract t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs) {start stop : Nat}
    (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hno : Refused bump limit lists (.packed w) (extractLen xs.length start stop))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := extractEnv a start stop } :: rest))
      (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hle : extractStart xs.length start stop + extractLen xs.length start stop ≤ xs.length := by
    unfold extractStart extractLen; split <;> omega
  have hm : (if Cond.holds .ult .w64 (UInt64.ofNat stop) (UInt64.ofNat xs.length) then
      UInt64.ofNat stop else UInt64.ofNat xs.length) = UInt64.ofNat (min stop xs.length) := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt ht64, u64_toNat_ofNat_lt (by omega)]
    by_cases hc : stop < xs.length
    · simp only [decide_eq_true_eq, hc, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hc)]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt hc)]
  have hmlt : min stop xs.length < 2 ^ 64 := by omega
  have hsub : BinOp.eval .sub .w64 (UInt64.ofNat (min stop xs.length)) (UInt64.ofNat start) =
      some (UInt64.ofNat (min stop xs.length) - UInt64.ofNat start) := by
    simp only [BinOp.eval, w64_trunc]
  have hl : (if Cond.holds .ult .w64 (UInt64.ofNat start) (UInt64.ofNat (min stop xs.length)) then
      UInt64.ofNat (min stop xs.length) - UInt64.ofNat start else UInt64.ofNat 0) =
      UInt64.ofNat (extractLen xs.length start stop) := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt hmlt]
    unfold extractLen
    by_cases hc : start < min stop xs.length
    · simp only [decide_eq_true_eq, hc, ↓reduceIte, u64_sub_ofNat (Nat.le_of_lt hc) hmlt]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
  have hst : (if Cond.holds .ult .w64 (UInt64.ofNat start) (UInt64.ofNat (min stop xs.length)) then
      UInt64.ofNat start else UInt64.ofNat 0) = UInt64.ofNat (extractStart xs.length start stop) := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt hmlt]
    unfold extractStart
    by_cases hc : start < min stop xs.length
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
  unfold extractEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_assign (val := UInt64.ofNat (min stop xs.length)) hfn rfl (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some hm) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub) ?_
    refine star_assign (val := UInt64.ofNat (extractLen xs.length start stop)) hfn rfl (by body_pos)
      rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some hl) ?_
    refine star_assign (val := UInt64.ofNat (extractStart xs.length start stop)) hfn rfl
      (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some hst) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 (extractStart xs.length start stop) (extractLen xs.length start stop)
        (by omega))) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

end IxCC.Rt.Rc.Array
