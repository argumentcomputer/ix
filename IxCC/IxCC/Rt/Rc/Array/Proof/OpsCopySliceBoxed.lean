import IxCC.Rt.Rc.Array.Proof.OpsCopySlice
import IxCC.Rt.Rc.Array.Proof.OpsIncs

/-! # `copySlice` of boxed arrays, specified

The boxed `copySlice` increments the elements it copies (three `incs` runs: the destination's
prefix, the source's run, the destination's suffix; together the elements of the result) and
then makes the copies as for a packed kind. `copySlice_tail` is the path from the allocation on,
for any kind; `copySlice_boxed_run` the whole path up to the release, for every specification of
it; the release then closes it:

| destination | theorem | charges |
| --- | --- | --- |
| shared live cell | `copySlice_boxed_shared` | `3N + 10` |
| static cell | `copySlice_boxed_static` | `3N + 10` |
| any, refused | `copySlice_boxed_refuses` | clock `2N + 6` |

A unique boxed destination is released by the one release on a boxed array of cells, whose
proof waits for the abstract heap's array cells (item (a)).

The increments return (`IncAll` over the result's elements, as the other boxed paths assume),
and the count words they write lie outside the allocator's bytes and outside both arrays'
cells. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr storeCount)
open IxCC.X86 (Memory)
open Ops

theorem IncAll.split {m m'' : Memory} {xs ys : List Word} (h : IncAll m (xs ++ ys) m'') :
    ∃ m', IncAll m xs m' ∧ IncAll m' ys m'' := by
  induction xs generalizing m with
  | nil => exact ⟨m, .nil m, h⟩
  | cons x xs ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨m', h1, h2⟩ := ih hr
      exact ⟨m', .cons hs h1, h2⟩

theorem CountWords.mono {xs ys : List Word} (h : ∀ y ∈ xs, y ∈ ys) {x : Nat}
    (hx : CountWords xs x) : CountWords ys x := by
  obtain ⟨y, hy, h1, h2, h3⟩ := hx
  exact ⟨y, h y hy, h1, h2, h3⟩

theorem ElemsAt.take {m : Memory} {a : Word} {k : ElemKind} {off : Nat} {xs : List Word}
    (h : ElemsAt m a k off xs) (n : Nat) : ElemsAt m a k off (xs.take n) := by
  intro j hj
  rw [List.getElem_take]
  exact h j (by simp at hj; omega)

/-- **`copySlice` from the allocation on** with `AllocStep` transition. -/
theorem copySlice_tail_step {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (copySlice t k)) (hf : FnsOk P t k)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS k ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : RunSrc mem d spanD k zs) (hdA : SrcApart ctx base bump limit lists d spanD)
    {n s0 d0 s3 N : Nat} (hn0 : s0 + n ≤ ys.length) (hd0 : d0 ≤ zs.length) (hd0s3 : d0 ≤ s3)
    (hs3L : s3 ≤ zs.length) (hsum : d0 + n + (zs.length - s3) = N)
    (hc3 : zs.length - s3 = 0 ∨ s3 = d0 + n) (hLN : zs.length ≤ N) (hDN : d0 + n ≤ N)
    (hN : N ≤ k.maxCap) (hroom : AllocRoom bump limit lists k N)
    {e : Env} (h0 : e[0]? = some s) (h2 : e[2]? = some d) (h9 : e[9]? = some (UInt64.ofNat n))
    (h10 : e[10]? = some (UInt64.ofNat d0)) (h12 : e[12]? = some (UInt64.ofNat N))
    (h13 : e[13]? = some (UInt64.ofNat (zs.length - s3))) (h15 : e[15]? = some (UInt64.ofNat s0))
    (h16 : e[16]? = some (UInt64.ofNat s3)) :
    ∃ b mem3 bump' lists',
      ArrCell mem3 b 1 (allocClass k N) (k.capOfClass (allocClass k N)) k
        (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) ∧
      ArrayAllocator mem3 ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass k N)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨ b.toNat + classBytes (allocClass k N) ≤ c.toNat)) ∧
      (s.toNat + spanS ≤ b.toNat ∨ b.toNat + classBytes (allocClass k N) ≤ s.toNat) ∧
      (d.toNat + spanD ≤ b.toNat ∨ b.toNat + classBytes (allocClass k N) ≤ d.toNat) ∧
      MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b (allocClass k N) x) ∧
      AllocStep bump lists (allocClass k N) b bump' lists' ∧
      ∀ (cd : Nat) (mem4 : Memory), Returns0 P t.dec (decArrEnv d) mem3 ctx cd mem4 →
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 2, pos := 0, env := e } :: rest))
            (copyCharges k d0 + copyCharges k n + copyCharges k (zs.length - s3) + 7 + cd)
          (State.mk mem4 ctx ({ fn, label := 2, pos := 6, env := e.insert 18 b } :: rest)) := by
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec k hN
  obtain ⟨b, m1, bump', lists', hret, hD⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hN hroom
  generalize allocClass k N = cls' at *
  have hsepS := hsA.after hD
  have hsepD := hdA.after hD
  have hb1 : ArrShell m1 b 1 cls' (k.capOfClass cls') k 0 := by
    simpa using hD.cell.shell
  have hbfit := hb1.fit
  have hbpl := hb1.payload_le
  have hb24 := hb1.classBytes_ge_24
  have hssg := hs.span_ge
  have hdsg := hd.span_ge
  have hsfit := hs.fit
  have hdfit := hd.fit
  have hal1 := hD.alloc
  -- the bytes of the fresh cell are apart from both sources' bytes
  have hoS : ∀ x, s.toNat + 8 ≤ x → x < s.toNat + spanS → ¬ CellBytes b cls' x := by
    intro x h1 h2 hc; obtain ⟨h3, h4⟩ := hc; rcases hsepS with h | h <;> omega
  have hoD : ∀ x, d.toNat + 8 ≤ x → x < d.toNat + spanD → ¬ CellBytes b cls' x := by
    intro x h1 h2 hc; obtain ⟨h3, h4⟩ := hc; rcases hsepD with h | h <;> omega
  have hs1 : RunSrc m1 s spanS k ys := hD.frame.runSrc hs (fun x h1 h2 ht => by
    rcases ht with ht | ht
    · exact hsA.not_alloc x (by omega) h2 ht
    · exact hoS x h1 h2 ht)
  have hd1 : RunSrc m1 d spanD k zs := hD.frame.runSrc hd (fun x h1 h2 ht => by
    rcases ht with ht | ht
    · exact hdA.not_alloc x (by omega) h2 ht
    · exact hoD x h1 h2 ht)
  -- monotone facts about the payload offsets
  have mono : ∀ p q : Nat, p ≤ q →
      k.bytes * p ≤ k.bytes * q :=
    fun p q h => Nat.mul_le_mul_left _ h
  have hRb : ∀ lo hi, hi ≤ N → ∀ x, ElemRange b k lo hi x → CellBytes b cls' x := by
    intro lo hi hh x hx
    obtain ⟨h1, h2⟩ := hx
    have := mono _ _ (Nat.le_trans hh hcap)
    unfold arrayPayloadOffset at h1 h2 hbpl
    exact ⟨by omega, by omega⟩
  have hRb8 : ∀ lo hi, hi ≤ N → ∀ x, ElemRange b k lo hi x → b.toNat + 24 ≤ x := by
    intro lo hi _ x hx
    obtain ⟨h1, _⟩ := hx
    unfold arrayPayloadOffset at h1; omega
  have hpay : ∀ q, q ≤ N →
      b.toNat + (arrayPayloadOffset + k.bytes * q) < 2 ^ 63 :=
    fun q hq => by have := mono q _ (Nat.le_trans hq hcap); omega
  have hpayle : ∀ q, q ≤ N →
      arrayPayloadOffset + k.bytes * q ≤ classBytes cls' :=
    fun q hq => by have := mono q _ (Nat.le_trans hq hcap); omega
  -- a frame inside the fresh cell's elements keeps the shell, the sources and the allocator
  have keepShell : ∀ {m m' : Memory} {lo hi : Nat}, hi ≤ N →
      ArrShell m b 1 cls' (k.capOfClass cls') k 0 →
      MemFrame m m' (ElemRange b k lo hi) →
      ArrShell m' b 1 cls' (k.capOfClass cls') k 0 :=
    fun hh hsh hfr => hfr.arrShell hsh (fun x _ h2 hx => by have := hRb8 _ _ hh x hx; omega)
  have keepSrc : ∀ {m m' : Memory} {lo hi : Nat} {a : Word} {span : Nat} {xs : List Word},
      hi ≤ N → (∀ x, a.toNat + 8 ≤ x → x < a.toNat + span → ¬ CellBytes b cls' x) →
      RunSrc m a span k xs → MemFrame m m' (ElemRange b k lo hi) →
      RunSrc m' a span k xs :=
    fun hh ho hsrc hfr => hfr.runSrc hsrc (fun x h1 h2 hx => ho x h1 h2 (hRb _ _ hh x hx))
  have keepAlloc : ∀ {m m' : Memory} {lo hi : Nat}, hi ≤ N →
      ArrayAllocator m ctx base bump' limit lists' →
      MemFrame m m' (ElemRange b k lo hi) →
      ArrayAllocator m' ctx base bump' limit lists' :=
    fun hh hal hfr => hal.frame hfr (fun x hx => by
      have := hRb _ _ hh x hx
      exact hD.allocated.not_allocBytes hal x this.1 this.2)
  -- copy 1: the destination's prefix
  obtain ⟨m2, hcopy1, hel1, hfr1⟩ := copy_returns (srcOff := 0) (dstOff := 0) (n := d0)
    hf.copy hd1.fits hd0 (by have := mono (0 + d0) zs.length (by omega); omega)
    (hpay _ (by omega)) hd1.elems.elemsAt (hb1.elem_access (by omega))
    (elemRange_apart (hpayle _ (by omega))
      (by have := mono (0 + d0) zs.length (by omega); omega) hsepD)
  have hb2 := keepShell (by omega) hb1 hfr1
  have hs2 := keepSrc (by omega) hoS hs1 hfr1
  have hd2 := keepSrc (by omega) hoD hd1 hfr1
  have hal2 := keepAlloc (by omega) hal1 hfr1
  -- copy 2: the source's run
  obtain ⟨m3, hcopy2, hel2, hfr2⟩ := copy_returns (srcOff := s0) (dstOff := d0) (n := n)
    (xs := ys.drop s0) hf.copy (fun y hy => hs2.fits y (List.mem_of_mem_drop hy))
    (by simp; omega) (by have := mono (s0 + n) ys.length hn0; omega)
    (hpay _ (by omega)) (hs2.elems.drop s0) (hb2.elem_access (by omega))
    (elemRange_apart (hpayle _ (by omega))
      (by have := mono (s0 + n) ys.length hn0; omega) hsepS)
  have hb3 := keepShell (by omega) hb2 hfr2
  have hd3 := keepSrc (by omega) hoD hd2 hfr2
  have hal3 := keepAlloc (by omega) hal2 hfr2
  -- copy 3: the destination's suffix
  obtain ⟨m4, hcopy3, hel3, hfr3⟩ := copy_returns (srcOff := s3) (dstOff := s3)
    (n := zs.length - s3) (xs := zs.drop s3) hf.copy
    (fun y hy => hd3.fits y (List.mem_of_mem_drop hy)) (by simp)
    (by have := mono (s3 + (zs.length - s3)) zs.length (by omega); omega)
    (hpay _ (by omega)) (hd3.elems.drop s3) (hb3.elem_access (by omega))
    (elemRange_apart (hpayle _ (by omega))
      (by have := mono (s3 + (zs.length - s3)) zs.length (by omega); omega) hsepD)
  have hb4 := keepShell (by omega) hb3 hfr3
  have hal4 := keepAlloc (by omega) hal3 hfr3
  -- the three runs, in place
  have hl1 : (zs.take d0).length = d0 := by simp; omega
  have hl2 : ((ys.drop s0).take n).length = n := by simp; omega
  have hl3 : ((zs.drop s3).take (zs.length - s3)).length = zs.length - s3 := by simp
  have e1 : ElemsAt m4 b k 0 (zs.take d0) := by
    refine hfr3.elemsAt (hfr2.elemsAt hel1 (by rw [hl1]; exact hpay _ (by omega)) ?_)
      (by rw [hl1]; exact hpay _ (by omega)) ?_
    · intro x hx hx'
      obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
      rw [hl1, Nat.zero_add] at h2; omega
    · intro x hx hx'
      obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
      rw [hl1, Nat.zero_add] at h2
      have := mono _ _ hd0s3; omega
  have e2 : ElemsAt m4 b k d0 ((ys.drop s0).take n) := by
    refine hfr3.elemsAt hel2 (by rw [hl2]; exact hpay _ (by omega)) ?_
    intro x hx hx'
    obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
    rw [hl2] at h2
    rcases hc3 with h0 | h0
    · rw [h0, Nat.add_zero] at h4; omega
    · rw [h0] at h3; omega
  have e3 : ElemsAt m4 b k (d0 + n) ((zs.drop s3).take (zs.length - s3)) := by
    rcases hc3 with h0 | h0
    · intro j hj; rw [hl3, h0] at hj; omega
    · rw [← h0]; exact hel3
  have hall : ElemsAt m4 b k 0
      (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) := by
    refine ElemsAt.append (ElemsAt.append e1 (by rw [hl1, Nat.zero_add]; exact e2)) ?_
    rw [List.length_append, hl1, hl2, Nat.zero_add]; exact e3
  have hlen : (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)).length =
      N := by
    simp only [List.length_append, hl1, hl2, hl3]; omega
  have hfits : ElemsFit k
      (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) := by
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hd1.fits y (List.mem_of_mem_take hy)
    · exact hs1.fits y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    · exact hd1.fits y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  obtain ⟨hw5, hcell5, hfw5⟩ := hb4.fill hall.elems hfits (by omega) hlen
  have h8 := hb4.off8
  have hal5 : ArrayAllocator (m4.write .w64 (b + 8) (UInt64.ofNat N)) ctx base bump' limit lists' :=
    hal4.frame hfw5 (fun x hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      exact hD.allocated.not_allocBytes hal4 x (by omega) (by omega))
  have hframe : MemFrame mem (m4.write .w64 (b + 8) (UInt64.ofNat N))
      (fun x => AllocBytes ctx lists x ∨ CellBytes b cls' x) :=
    (((hD.frame.trans (hfr1.mono (fun x hx => Or.inr (hRb _ _ (by omega) x hx)))).trans
      (hfr2.mono (fun x hx => Or.inr (hRb _ _ (by omega) x hx)))).trans
      (hfr3.mono (fun x hx => Or.inr (hRb _ _ (by omega) x hx)))).trans
      (hfw5.mono (fun x hx => Or.inr (by
        unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
        exact ⟨by omega, by omega⟩)))
  refine ⟨b, m4.write .w64 (b + 8) (UInt64.ofNat N), bump', lists', hcell5, hal5, hD.allocated,
    hD.keeps, hsepS, hsepD, hframe, hD.step, fun cd m6 hdec rest => ?_⟩
  refine star_call1_eq
    (c' := copyCharges k d0 + copyCharges k n + copyCharges k (zs.length - s3) + 4 + cd)
    hfn rfl (by body_pos) rfl
    (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
  refine star_call0_eq (c' := copyCharges k n + copyCharges k (zs.length - s3) + 3 + cd) hfn rfl
    (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
    rfl hcopy1 ?_ (by omega)
  refine star_call0_eq (c' := copyCharges k (zs.length - s3) + 2 + cd) hfn rfl (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
    rfl hcopy2 ?_ (by omega)
  refine star_call0_eq (c' := cd + 1) hfn rfl (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
    rfl hcopy3 ?_ (by omega)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw5 ?_
  refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
    hdec ?_ (by omega)
  exact .refl _

/-- **`copySlice` from the allocation on** (any kind): the fresh cell holds the three runs, and
for every run of the release of the destination, block 2 runs to its end. -/
theorem copySlice_tail {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (copySlice t k)) (hf : FnsOk P t k)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS k ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : RunSrc mem d spanD k zs) (hdA : SrcApart ctx base bump limit lists d spanD)
    {n s0 d0 s3 N : Nat} (hn0 : s0 + n ≤ ys.length) (hd0 : d0 ≤ zs.length) (hd0s3 : d0 ≤ s3)
    (hs3L : s3 ≤ zs.length) (hsum : d0 + n + (zs.length - s3) = N)
    (hc3 : zs.length - s3 = 0 ∨ s3 = d0 + n) (hLN : zs.length ≤ N) (hDN : d0 + n ≤ N)
    (hN : N ≤ k.maxCap) (hroom : AllocRoom bump limit lists k N)
    {e : Env} (h0 : e[0]? = some s) (h2 : e[2]? = some d) (h9 : e[9]? = some (UInt64.ofNat n))
    (h10 : e[10]? = some (UInt64.ofNat d0)) (h12 : e[12]? = some (UInt64.ofNat N))
    (h13 : e[13]? = some (UInt64.ofNat (zs.length - s3))) (h15 : e[15]? = some (UInt64.ofNat s0))
    (h16 : e[16]? = some (UInt64.ofNat s3)) :
    ∃ b mem3 bump' lists',
      ArrCell mem3 b 1 (allocClass k N) (k.capOfClass (allocClass k N)) k
        (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) ∧
      ArrayAllocator mem3 ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass k N)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨ b.toNat + classBytes (allocClass k N) ≤ c.toNat)) ∧
      (s.toNat + spanS ≤ b.toNat ∨ b.toNat + classBytes (allocClass k N) ≤ s.toNat) ∧
      (d.toNat + spanD ≤ b.toNat ∨ b.toNat + classBytes (allocClass k N) ≤ d.toNat) ∧
      MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b (allocClass k N) x) ∧
      ∀ (cd : Nat) (mem4 : Memory), Returns0 P t.dec (decArrEnv d) mem3 ctx cd mem4 →
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 2, pos := 0, env := e } :: rest))
            (copyCharges k d0 + copyCharges k n + copyCharges k (zs.length - s3) + 7 + cd)
          (State.mk mem4 ctx ({ fn, label := 2, pos := 6, env := e.insert 18 b } :: rest)) := by
  obtain ⟨b, mem3, bump', lists', h1, h2', h3, h4, h5, h6, h7, _, h8⟩ :=
    copySlice_tail_step hfn hf halloc hs hsA hd hdA hn0 hd0 hd0s3 hs3L hsum hc3 hLN hDN hN hroom
      h0 h2 h9 h10 h12 h13 h15 h16
  exact ⟨b, mem3, bump', lists', h1, h2', h3, h4, h5, h6, h7, h8⟩

/-- **`copySlice`, boxed, up to the release** with post-increment frame and `AllocStep`. -/
theorem copySlice_boxed_run_step {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS .boxed ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : RunSrc mem d spanD .boxed zs) (hdA : SrcApart ctx base bump limit lists d spanD)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed (csNew ys.length zs.length srcOff destOff len))
    {memI : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) memI)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len,
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x →
      ¬ AllocBytes ctx lists x ∧ ¬ (s.toNat + 8 ≤ x ∧ x < s.toNat + spanS) ∧
        ¬ (d.toNat + 8 ≤ x ∧ x < d.toNat + spanD)) :
    ∃ b mem3 bump' lists',
      ArrCell mem3 b 1 (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))
        (ElemKind.boxed.capOfClass
          (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) .boxed
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrayAllocator mem3 ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨ b.toNat + classBytes (allocClass .boxed
          (csNew ys.length zs.length srcOff destOff len)) ≤ c.toNat)) ∧
      (d.toNat + spanD ≤ b.toNat ∨ b.toNat + classBytes (allocClass .boxed
          (csNew ys.length zs.length srcOff destOff len)) ≤ d.toNat) ∧
      MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b
        (allocClass .boxed (csNew ys.length zs.length srcOff destOff len)) x ∨
        CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x) ∧
      MemFrame memI mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b
        (allocClass .boxed (csNew ys.length zs.length srcOff destOff len)) x) ∧
      AllocStep bump lists (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))
        b bump' lists' ∧
      ∀ (cd : Nat) (mem4 : Memory), Returns0 P t.dec (decArrEnv d) mem3 ctx cd mem4 →
        Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
          (3 * csNew ys.length zs.length srcOff destOff len + 10 + cd) b mem4 := by
  have hSlt := hs.len_lt
  have hLlt := hd.len_lt
  obtain ⟨e, h0, h2, h6, h9, h10, h12, h13, h15, h16, h17, hhead⟩ :=
    copySlice_head (ctx := ctx) hfn hs.size_word hd.size_word hSlt hLlt ho1 ho3 ho4
  rw [copySliceList_pieces] at hincs hptr hcw ⊢
  have hn0 : csS0 ys.length srcOff + csN ys.length srcOff len ≤ ys.length := by
    unfold csS0 csN; split <;> omega
  have hd0 : csD0 zs.length destOff ≤ zs.length := by unfold csD0; omega
  have hd0s3 : csD0 zs.length destOff ≤ csS3 ys.length zs.length srcOff destOff len := by
    unfold csS3; omega
  have hs3L : csS3 ys.length zs.length srcOff destOff len ≤ zs.length := by unfold csS3; omega
  have hsum : csD0 zs.length destOff + csN ys.length srcOff len +
      (zs.length - csS3 ys.length zs.length srcOff destOff len) =
      csNew ys.length zs.length srcOff destOff len := by
    unfold csS3 csNew; omega
  have hc3 : zs.length - csS3 ys.length zs.length srcOff destOff len = 0 ∨
      csS3 ys.length zs.length srcOff destOff len =
        csD0 zs.length destOff + csN ys.length srcOff len := by
    unfold csS3; omega
  have hLN : zs.length ≤ csNew ys.length zs.length srcOff destOff len := by unfold csNew; omega
  have hDN : csD0 zs.length destOff + csN ys.length srcOff len ≤
      csNew ys.length zs.length srcOff destOff len := by unfold csNew; omega
  generalize csNew ys.length zs.length srcOff destOff len = N at *
  generalize csS3 ys.length zs.length srcOff destOff len = s3 at *
  generalize csN ys.length srcOff len = n at *
  generalize csD0 zs.length destOff = d0 at *
  generalize csS0 ys.length srcOff = s0 at *
  -- the three runs of increments
  obtain ⟨mAB, hAB, hC⟩ := IncAll.split hincs
  obtain ⟨mA, hA, hB⟩ := IncAll.split hAB
  have hsubA : ∀ y ∈ zs.take d0, y ∈ zs.take d0 ++ (ys.drop s0).take n ++
      (zs.drop s3).take (zs.length - s3) := fun y hy => by simp [hy]
  have hsubB : ∀ y ∈ (ys.drop s0).take n, y ∈ zs.take d0 ++ (ys.drop s0).take n ++
      (zs.drop s3).take (zs.length - s3) := fun y hy => by simp [hy]
  have hsubC : ∀ y ∈ (zs.drop s3).take (zs.length - s3), y ∈ zs.take d0 ++ (ys.drop s0).take n ++
      (zs.drop s3).take (zs.length - s3) := fun y hy => by simp [hy]
  have hfrA := hA.frame (fun y hy => hptr y (hsubA y hy))
  have hfrB := hB.frame (fun y hy => hptr y (hsubB y hy))
  have hfrC := hC.frame (fun y hy => hptr y (hsubC y hy))
  have hssg := hs.span_ge
  have hdsg := hd.span_ge
  have hsfit := hs.fit
  have hdfit := hd.fit
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  rw [hb8] at hssg hdsg
  have hl1 : (zs.take d0).length = d0 := by simp; omega
  have hl2 : ((ys.drop s0).take n).length = n := by simp; omega
  have hl3 : ((zs.drop s3).take (zs.length - s3)).length = zs.length - s3 := by simp
  have keepS : ∀ {m m' : Memory} {X : List Word},
      (∀ y ∈ X, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) →
      MemFrame m m' (CountWords X) → RunSrc m s spanS .boxed ys → RunSrc m' s spanS .boxed ys :=
    fun hX hfr hr => hfr.runSrc hr (fun x h1 h2 hx => (hcw x (CountWords.mono hX hx)).2.1
      ⟨by omega, h2⟩)
  have keepD : ∀ {m m' : Memory} {X : List Word},
      (∀ y ∈ X, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) →
      MemFrame m m' (CountWords X) → RunSrc m d spanD .boxed zs → RunSrc m' d spanD .boxed zs :=
    fun hX hfr hr => hfr.runSrc hr (fun x h1 h2 hx => (hcw x (CountWords.mono hX hx)).2.2
      ⟨by omega, h2⟩)
  have keepAl : ∀ {m m' : Memory} {X : List Word},
      (∀ y ∈ X, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) →
      MemFrame m m' (CountWords X) → ArrayAllocator m ctx base bump limit lists →
      ArrayAllocator m' ctx base bump limit lists :=
    fun hX hfr hal => hal.frame hfr (fun x hx => (hcw x (CountWords.mono hX hx)).1)
  have hsA' := keepS hsubA hfrA hs
  have hdA' := keepD hsubA hfrA hd
  have hsAB := keepS hsubB hfrB hsA'
  have hdAB := keepD hsubB hfrB hdA'
  have hsI := keepS hsubC hfrC hsAB
  have hdI := keepD hsubC hfrC hdAB
  have halI := keepAl hsubC hfrC (keepAl hsubB hfrB (keepAl hsubA hfrA halloc))
  -- the increments as calls
  have hm1 := Nat.mul_le_mul_left 8 hd0
  have hm2 := Nat.mul_le_mul_left 8 hn0
  have hRA : Returns0 P t.incs (incsEnv d 0 d0) mem ctx (2 * d0) mA := by
    have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := 0) (ys := zs.take d0)
      (by rw [hl1]; unfold arrayPayloadOffset at hdsg ⊢; omega) (hd.elems.elemsAt.take d0) hA
      (fun y hy => hptr y (hsubA y hy))
      (fun x hx hr => by
        obtain ⟨r1, r2⟩ := hr
        exact (hcw x (CountWords.mono hsubA hx)).2.2 ⟨by unfold arrayPayloadOffset at r1; omega, by
          rw [hl1, hb8] at r2; unfold arrayPayloadOffset at hdsg r2; omega⟩)
    simpa only [hl1, Nat.zero_add] using this
  have hRB : Returns0 P t.incs (incsEnv s s0 (s0 + n)) mA ctx (2 * n) mAB := by
    have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := s0) (ys := (ys.drop s0).take n)
      (by rw [hl2]; unfold arrayPayloadOffset at hssg ⊢; omega) ((hsA'.elems.drop s0).take n) hB
      (fun y hy => hptr y (hsubB y hy))
      (fun x hx hr => by
        obtain ⟨r1, r2⟩ := hr
        exact (hcw x (CountWords.mono hsubB hx)).2.1 ⟨by
          rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega, by
          rw [hl2, hb8] at r2; unfold arrayPayloadOffset at hssg r2; omega⟩)
    simpa only [hl2] using this
  have hRC : Returns0 P t.incs (incsEnv d s3 zs.length) mAB ctx (2 * (zs.length - s3)) memI := by
    have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := s3)
      (ys := (zs.drop s3).take (zs.length - s3))
      (by rw [hl3, show s3 + (zs.length - s3) = zs.length by omega]
          unfold arrayPayloadOffset at hdsg ⊢; omega)
      ((hdAB.elems.drop s3).take (zs.length - s3)) hC
      (fun y hy => hptr y (hsubC y hy))
      (fun x hx hr => by
        obtain ⟨r1, r2⟩ := hr
        exact (hcw x (CountWords.mono hsubC hx)).2.2 ⟨by
          rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega, by
          rw [hl3, hb8, show s3 + (zs.length - s3) = zs.length by omega] at r2
          unfold arrayPayloadOffset at hdsg r2; omega⟩)
    rwa [hl3, show s3 + (zs.length - s3) = zs.length by omega] at this
  -- from the allocation on
  obtain ⟨b, mem3, bump', lists', hcell, hal3, hAl, hkeep, _, hsepD, hfr3, hstep, htail⟩ :=
    copySlice_tail_step hfn hf halI hsI hsA hdI hdA hn0 hd0 hd0s3 hs3L hsum hc3 hLN hDN hN hroom
      h0 h2 h9 h10 h12 h13 h15 h16
  simp only [copyCharges_boxed] at htail
  have hframe : MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b
      (allocClass .boxed N) x ∨ CountWords (zs.take d0 ++ (ys.drop s0).take n ++
        (zs.drop s3).take (zs.length - s3)) x) :=
    (((hfrA.mono (fun x hx => Or.inr (Or.inr (CountWords.mono hsubA hx)))).trans
      (hfrB.mono (fun x hx => Or.inr (Or.inr (CountWords.mono hsubB hx))))).trans
      (hfrC.mono (fun x hx => Or.inr (Or.inr (CountWords.mono hsubC hx))))).trans
      (hfr3.mono (fun x hx => by
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)))
  refine ⟨b, mem3, bump', lists', hcell, hal3, hAl, hkeep, hsepD, hframe, hfr3, hstep, fun cd m4 hdec => ?_⟩
  refine returns1_of_star (lbl := 2) (env' := e.insert 18 b) hfn rfl rfl (by arg_eval)
    (fun rest => ?_)
  refine star_trans0 (hhead rest) ?_
  refine star_call0_eq (c' := 2 * n + 2 * (zs.length - s3) + N + 9 + cd) hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRA ?_ (by omega)
  refine star_call0_eq (c' := 2 * (zs.length - s3) + N + 8 + cd) hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRB ?_ (by omega)
  refine star_call0_eq (c' := d0 + n + (zs.length - s3) + 7 + cd) hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRC ?_ (by omega)
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
  exact htail cd m4 hdec rest

/-- **`copySlice`, boxed, up to the release.** The result's elements are incremented first (three
`incs` runs); then as `copySlice_tail`. -/
theorem copySlice_boxed_run {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS .boxed ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : RunSrc mem d spanD .boxed zs) (hdA : SrcApart ctx base bump limit lists d spanD)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed (csNew ys.length zs.length srcOff destOff len))
    {memI : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) memI)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len,
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x →
      ¬ AllocBytes ctx lists x ∧ ¬ (s.toNat ≤ x ∧ x < s.toNat + spanS) ∧
        ¬ (d.toNat ≤ x ∧ x < d.toNat + spanD)) :
    ∃ b mem3 bump' lists',
      ArrCell mem3 b 1 (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))
        (ElemKind.boxed.capOfClass
          (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) .boxed
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrayAllocator mem3 ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨ b.toNat + classBytes (allocClass .boxed
          (csNew ys.length zs.length srcOff destOff len)) ≤ c.toNat)) ∧
      (d.toNat + spanD ≤ b.toNat ∨ b.toNat + classBytes (allocClass .boxed
          (csNew ys.length zs.length srcOff destOff len)) ≤ d.toNat) ∧
      MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b
        (allocClass .boxed (csNew ys.length zs.length srcOff destOff len)) x ∨
        CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x) ∧
      ∀ (cd : Nat) (mem4 : Memory), Returns0 P t.dec (decArrEnv d) mem3 ctx cd mem4 →
        Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
          (3 * csNew ys.length zs.length srcOff destOff len + 10 + cd) b mem4 := by
  obtain ⟨b, mem3, bump', lists', h1, h2, h3, h4, h5, h6, _, _, h7⟩ :=
    copySlice_boxed_run_step hfn hf halloc hs hsA hd hdA ho1 ho3 ho4 hN hroom hincs hptr
      (fun x hx => let ⟨h1, h2, h3⟩ := hcw x hx
        ⟨h1, fun ⟨a, b⟩ => h2 ⟨by omega, b⟩, fun ⟨a, b⟩ => h3 ⟨by omega, b⟩⟩)
  exact ⟨b, mem3, bump', lists', h1, h2, h3, h4, h5, h6, h7⟩

private theorem countFrameB {mem : Memory} {a : Word} (hfit : a.toNat + 8 ≤ 2 ^ 64) (c : Word) :
    MemFrame mem (storeCount mem a c) (CountWord a) := by
  have hf := IxCC.Rt.Rc.Procs.storeCount_frame mem a c hfit
  exact ⟨hf.readable, hf.writable, fun x hx => hf.outside x (by unfold CountWord at hx; omega)⟩

/-- **`copySlice`, boxed, shared destination**: the fresh cell holds `copySliceList` (its
elements incremented); the destination keeps its elements with one reference fewer. -/
theorem copySlice_boxed_shared {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS : Nat} {ys zs : List Word} {refs cls cap : Nat}
    (hs : RunSrc mem s spanS .boxed ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : ArrCell mem d refs cls cap .boxed zs) (hsh : 1 < refs)
    (ha : Allocated base bump lists d (classBytes cls))
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed (csNew ys.length zs.length srcOff destOff len))
    {memI : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) memI)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len,
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x →
      ¬ AllocBytes ctx lists x ∧ ¬ (s.toNat ≤ x ∧ x < s.toNat + spanS) ∧
        ¬ (d.toNat ≤ x ∧ x < d.toNat + classBytes cls)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
        (3 * csNew ys.length zs.length srcOff destOff len + 10) b mem' ∧
      ArrCell mem' b 1 (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))
        (ElemKind.boxed.capOfClass
          (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) .boxed
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrCell mem' d (refs - 1) cls cap .boxed zs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes b
        (allocClass .boxed (csNew ys.length zs.length srcOff destOff len)) y ∨
        CountWord d y ∨ CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) y) := by
  obtain ⟨b, m3, bump', lists', hb3, hal3, hA, hkeep, hsepD, hfr3, hrun⟩ :=
    copySlice_boxed_run hfn hf halloc hs hsA hd.runSrc (ha.srcApart halloc) ho1 ho3 ho4 hN hroom
      hincs hptr hcw
  have h24 := hd.shell.classBytes_ge_24
  have hdfit := hd.shell.fit
  have hd3 : ArrCell m3 d refs cls cap .boxed zs := hfr3.arrCell hd (fun y y1 y2 hy => by
    rcases hy with hy | hy | hy
    · exact ha.not_allocBytes halloc y y1 y2 hy
    · obtain ⟨h1, h2⟩ := hy; rcases hsepD with h | h <;> omega
    · exact (hcw y hy).2.2 ⟨y1, y2⟩)
  obtain ⟨hdec, _⟩ := hd3.shell.decArr_returns_shared hf.dec hsh ctx
  have hfr4 : MemFrame m3 (storeCount m3 d (UInt64.ofNat (refs - 2))) (CountWord d) :=
    countFrameB (by omega) _
  have hd4 : ArrCell (storeCount m3 d (UInt64.ofNat (refs - 2))) d (refs - 1) cls cap .boxed zs := by
    have := hd3.withCount (refs' := refs - 1) (by omega) (by have := hd3.shell.refs_le; omega)
    rwa [show refs - 1 - 1 = refs - 2 by omega] at this
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    unfold CountWord at hy; rcases hsepD with h | h <;> omega)
  have hal4 : ArrayAllocator (storeCount m3 d (UInt64.ofNat (refs - 2))) ctx base bump' limit
      lists' := hal3.frame hfr4 (fun y hy => by
    unfold CountWord at hy
    exact (hkeep d _ ha).1.not_allocBytes hal3 y (by omega) (by omega))
  refine ⟨b, _, bump', lists', hrun 0 _ hdec, hb4, hd4, hal4, hA, fun c m hc => (hkeep c m hc).1,
    ?_⟩
  exact (hfr3.mono (fun y hy => by
      rcases hy with hy | hy | hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (Or.inr hy)))).trans
    (hfr4.mono (fun y hy => Or.inr (Or.inr (Or.inl hy))))

/-- **`copySlice`, boxed, static destination**: the fresh cell holds `copySliceList` (its
elements incremented); the destination is left as it is. -/
theorem copySlice_boxed_static {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS : Nat} {ys zs : List Word} {cap : Nat}
    (hs : RunSrc mem s spanS .boxed ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : StaticArrCell mem d cap .boxed zs) (hap : StaticApart ctx limit d .boxed cap)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed (csNew ys.length zs.length srcOff destOff len))
    {memI : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) memI)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len,
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x →
      ¬ AllocBytes ctx lists x ∧ ¬ (s.toNat ≤ x ∧ x < s.toNat + spanS) ∧
        ¬ (d.toNat ≤ x ∧ x < d.toNat + (arrayPayloadOffset + ElemKind.boxed.bytes * cap))) :
    ∃ b mem' bump' lists',
      Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
        (3 * csNew ys.length zs.length srcOff destOff len + 10) b mem' ∧
      ArrCell mem' b 1 (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))
        (ElemKind.boxed.capOfClass
          (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) .boxed
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      StaticArrCell mem' d cap .boxed zs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass .boxed (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes b
        (allocClass .boxed (csNew ys.length zs.length srcOff destOff len)) y ∨
        CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) y) := by
  obtain ⟨b, m3, bump', lists', hb3, hal3, hA, hkeep, hsepD, hfr3, hrun⟩ :=
    copySlice_boxed_run hfn hf halloc hs hsA hd.runSrc (hap.srcApart halloc) ho1 ho3 ho4 hN hroom
      hincs hptr hcw
  have hd3 : StaticArrCell m3 d cap .boxed zs := hfr3.staticArrCell hd (fun y hy ht => by
    rcases ht with ht | ht | ht
    · exact hap.not_allocBytes halloc y hy ht
    · obtain ⟨h1, h2⟩ := hy; obtain ⟨h3, h4⟩ := ht; rcases hsepD with h | h <;> omega
    · exact (hcw y ht).2.2 hy)
  exact ⟨b, m3, bump', lists', hrun 0 m3 (hd3.decArr_returns hf.dec ctx), hb3, hd3, hal3, hA,
    fun c m hc => (hkeep c m hc).1, hfr3⟩

/-- **`copySlice`, boxed, refused** (any destination, allowing nested self-counts at `+4`). -/
theorem copySlice_boxed_refuses_step {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS .boxed ys) (hd : RunSrc mem d spanD .boxed zs)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hno : Refused bump limit lists .boxed (csNew ys.length zs.length srcOff destOff len))
    {memI : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) memI)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len,
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x →
      ¬ AllocBytes ctx lists x ∧ ¬ (s.toNat + 8 ≤ x ∧ x < s.toNat + spanS) ∧
        ¬ (d.toNat + 8 ≤ x ∧ x < d.toNat + spanD))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest))
      (clock + 2 * csNew ys.length zs.length srcOff destOff len + 6) (.resource .heap) := by
  have hSlt := hs.len_lt
  have hLlt := hd.len_lt
  obtain ⟨e, h0, h2, h6, _, h10, h12, _, h15, h16, h17, hhead⟩ :=
    copySlice_head (ctx := ctx) hfn hs.size_word hd.size_word hSlt hLlt ho1 ho3 ho4
  have hN64 : csNew ys.length zs.length srcOff destOff len < 2 ^ 64 := by
    unfold csNew csD0 csN; omega
  rw [copySliceList_pieces] at hincs hptr hcw
  have hn0 : csS0 ys.length srcOff + csN ys.length srcOff len ≤ ys.length := by
    unfold csS0 csN; split <;> omega
  have hd0 : csD0 zs.length destOff ≤ zs.length := by unfold csD0; omega
  have hs3L : csS3 ys.length zs.length srcOff destOff len ≤ zs.length := by unfold csS3; omega
  have hsum : csD0 zs.length destOff + csN ys.length srcOff len +
      (zs.length - csS3 ys.length zs.length srcOff destOff len) =
      csNew ys.length zs.length srcOff destOff len := by
    unfold csS3 csNew; omega
  generalize csNew ys.length zs.length srcOff destOff len = N at *
  generalize csS3 ys.length zs.length srcOff destOff len = s3 at *
  generalize csN ys.length srcOff len = n at *
  generalize csD0 zs.length destOff = d0 at *
  generalize csS0 ys.length srcOff = s0 at *
  -- the three runs of increments
  obtain ⟨mAB, hAB, hC⟩ := IncAll.split hincs
  obtain ⟨mA, hA, hB⟩ := IncAll.split hAB
  have hsubA : ∀ y ∈ zs.take d0, y ∈ zs.take d0 ++ (ys.drop s0).take n ++
      (zs.drop s3).take (zs.length - s3) := fun y hy => by simp [hy]
  have hsubB : ∀ y ∈ (ys.drop s0).take n, y ∈ zs.take d0 ++ (ys.drop s0).take n ++
      (zs.drop s3).take (zs.length - s3) := fun y hy => by simp [hy]
  have hsubC : ∀ y ∈ (zs.drop s3).take (zs.length - s3), y ∈ zs.take d0 ++ (ys.drop s0).take n ++
      (zs.drop s3).take (zs.length - s3) := fun y hy => by simp [hy]
  have hfrA := hA.frame (fun y hy => hptr y (hsubA y hy))
  have hfrB := hB.frame (fun y hy => hptr y (hsubB y hy))
  have hfrC := hC.frame (fun y hy => hptr y (hsubC y hy))
  have hssg := hs.span_ge
  have hdsg := hd.span_ge
  have hsfit := hs.fit
  have hdfit := hd.fit
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  rw [hb8] at hssg hdsg
  have hl1 : (zs.take d0).length = d0 := by simp; omega
  have hl2 : ((ys.drop s0).take n).length = n := by simp; omega
  have hl3 : ((zs.drop s3).take (zs.length - s3)).length = zs.length - s3 := by simp
  have keepS : ∀ {m m' : Memory} {X : List Word},
      (∀ y ∈ X, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) →
      MemFrame m m' (CountWords X) → RunSrc m s spanS .boxed ys → RunSrc m' s spanS .boxed ys :=
    fun hX hfr hr => hfr.runSrc hr (fun x h1 h2 hx => (hcw x (CountWords.mono hX hx)).2.1
      ⟨by omega, h2⟩)
  have keepD : ∀ {m m' : Memory} {X : List Word},
      (∀ y ∈ X, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) →
      MemFrame m m' (CountWords X) → RunSrc m d spanD .boxed zs → RunSrc m' d spanD .boxed zs :=
    fun hX hfr hr => hfr.runSrc hr (fun x h1 h2 hx => (hcw x (CountWords.mono hX hx)).2.2
      ⟨by omega, h2⟩)
  have keepAl : ∀ {m m' : Memory} {X : List Word},
      (∀ y ∈ X, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) →
      MemFrame m m' (CountWords X) → ArrayAllocator m ctx base bump limit lists →
      ArrayAllocator m' ctx base bump limit lists :=
    fun hX hfr hal => hal.frame hfr (fun x hx => (hcw x (CountWords.mono hX hx)).1)
  have hsA' := keepS hsubA hfrA hs
  have hdA' := keepD hsubA hfrA hd
  have hdAB := keepD hsubB hfrB hdA'
  have halI := keepAl hsubC hfrC (keepAl hsubB hfrB (keepAl hsubA hfrA halloc))
  -- the increments as calls
  have hm1 := Nat.mul_le_mul_left 8 hd0
  have hm2 := Nat.mul_le_mul_left 8 hn0
  have hRA : Returns0 P t.incs (incsEnv d 0 d0) mem ctx (2 * d0) mA := by
    have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := 0) (ys := zs.take d0)
      (by rw [hl1]; unfold arrayPayloadOffset at hdsg ⊢; omega) (hd.elems.elemsAt.take d0) hA
      (fun y hy => hptr y (hsubA y hy))
      (fun x hx hr => by
        obtain ⟨r1, r2⟩ := hr
        exact (hcw x (CountWords.mono hsubA hx)).2.2 ⟨by unfold arrayPayloadOffset at r1; omega, by
          rw [hl1, hb8] at r2; unfold arrayPayloadOffset at hdsg r2; omega⟩)
    simpa only [hl1, Nat.zero_add] using this
  have hRB : Returns0 P t.incs (incsEnv s s0 (s0 + n)) mA ctx (2 * n) mAB := by
    have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := s0) (ys := (ys.drop s0).take n)
      (by rw [hl2]; unfold arrayPayloadOffset at hssg ⊢; omega) ((hsA'.elems.drop s0).take n) hB
      (fun y hy => hptr y (hsubB y hy))
      (fun x hx hr => by
        obtain ⟨r1, r2⟩ := hr
        exact (hcw x (CountWords.mono hsubB hx)).2.1 ⟨by
          rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega, by
          rw [hl2, hb8] at r2; unfold arrayPayloadOffset at hssg r2; omega⟩)
    simpa only [hl2] using this
  have hRC : Returns0 P t.incs (incsEnv d s3 zs.length) mAB ctx (2 * (zs.length - s3)) memI := by
    have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := s3)
      (ys := (zs.drop s3).take (zs.length - s3))
      (by rw [hl3, show s3 + (zs.length - s3) = zs.length by omega]
          unfold arrayPayloadOffset at hdsg ⊢; omega)
      ((hdAB.elems.drop s3).take (zs.length - s3)) hC
      (fun y hy => hptr y (hsubC y hy))
      (fun x hx hr => by
        obtain ⟨r1, r2⟩ := hr
        exact (hcw x (CountWords.mono hsubC hx)).2.2 ⟨by
          rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega, by
          rw [hl3, hb8, show s3 + (zs.length - s3) = zs.length by omega] at r2
          unfold arrayPayloadOffset at hdsg r2; omega⟩)
    rwa [hl3, show s3 + (zs.length - s3) = zs.length by omega] at this
  rw [show clock + 2 * N + 6 = (clock + 2 + 1) + (2 * N + 3) by omega]
  refine Sem.Reaches.star (c := 2 * N + 3) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_trans0 (hhead rest) ?_
    refine star_call0_eq (c' := 2 * n + 2 * (zs.length - s3) + 2) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRA ?_ (by omega)
    refine star_call0_eq (c' := 2 * (zs.length - s3) + 1) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRB ?_ (by omega)
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRC ?_ (by omega)
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halI hN64 hno _ clock)

/-- **`copySlice`, boxed, refused** (any destination: the refusal comes before the destination
is released): the three runs of increments (they return, as `copySlice_boxed_run` assumes), then
an allocation the arena cannot hold (or above the largest capacity). -/
theorem copySlice_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS .boxed ys) (hd : RunSrc mem d spanD .boxed zs)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hno : Refused bump limit lists .boxed (csNew ys.length zs.length srcOff destOff len))
    {memI : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) memI)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len,
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) x →
      ¬ AllocBytes ctx lists x ∧ ¬ (s.toNat ≤ x ∧ x < s.toNat + spanS) ∧
        ¬ (d.toNat ≤ x ∧ x < d.toNat + spanD))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest))
      (clock + 2 * csNew ys.length zs.length srcOff destOff len + 6) (.resource .heap) :=
  copySlice_boxed_refuses_step hfn hf halloc hs hd ho1 ho3 ho4 hno hincs hptr
    (fun x hx => let ⟨h1, h2, h3⟩ := hcw x hx
      ⟨h1, fun ⟨a, b⟩ => h2 ⟨by omega, b⟩, fun ⟨a, b⟩ => h3 ⟨by omega, b⟩⟩)
    rest clock

end IxCC.Rt.Rc.Array
