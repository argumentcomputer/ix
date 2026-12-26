import IxCC.Rt.Rc.Array.Proof.OpsToList
import IxCC.Rt.Rc.Array.Proof.OpsCopySliceBoxed
import IxCC.Rt.Rc.Array.Proof.OpsStatic

/-! # List conversion of boxed arrays, specified

A boxed array's elements are value words, and so are a list's heads: `ofList .boxed` copies each
head into the fresh array, `toList .boxed` each element into a fresh `cons` cell, and both
increment what they copy (the one increment `Procs.inc`), in the order the procedure meets it:
`ofList` from the list's first cell on, `toList` from the array's last element down.

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `ofList .boxed` | the two passes | `ofList_boxed` | `3n + 3` |
| `ofList .boxed` | refused | `ofList_refuses` (any kind) | clock `n + 3` |
| `toList .boxed` | the loop | `toList_boxed` | `3n` |
| `toList .boxed` | refused | `toList_boxed_refuses` | clock `3a + 2` (`a` cells available) |

The increments return (`IncAll`, as the other boxed paths assume). An increment runs after the
allocation it follows, so what it writes, a pointer element's count word (the upper half of its
header word), must lie apart from the allocator's bytes and from every cell the allocator can
hand out: `SrcApart … (y + 4) 4`, the same apartness the sources of a copy have (`SrcApart`;
from `Allocated.srcApart` or `StaticApart.srcApart` of the cell holding the element, restricted
to its count word). It must also lie apart from what is still to be read: the list's head and
tail words (`ofList`) and the array's bytes past its header word (`toList`).

The proofs carry the memory the increments alone make (`IncAll` over an abstract memory `M`)
next to the run's memory, which matches it outside the allocator's bytes and the fresh cells
(`IncStep.transport`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr)
open IxCC.X86 (Memory)
open Ops

/-! ## Increments next to other stores -/

/-- Two memories that agree outside `T` still agree outside `T` after the same store. -/
theorem MemFrame.writeLittle_both {M m : Memory} {T : Nat → Prop} (h : MemFrame M m T)
    (a v : Word) : ∀ n, MemFrame (M.writeLittle a v n) (m.writeLittle a v n) T := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · simp only [Memory.writeLittle, Memory.writeByte]; exact ih.readable
    · simp only [Memory.writeLittle, Memory.writeByte]; exact ih.writable
    · simp only [Memory.writeLittle, Memory.writeByte]
      by_cases hca : (c == a + UInt64.ofNat n) = true
      · simp only [hca, ↓reduceIte]
      · simp only [hca, Bool.false_eq_true, ↓reduceIte]; exact ih.bytes c hc

theorem MemFrame.write_both {M m : Memory} {T : Nat → Prop} (h : MemFrame M m T)
    (w : X86.Width) (a v : Word) : MemFrame (M.write w a v) (m.write w a v) T :=
  h.writeLittle_both a v w.bytes

/-- An increment touches only the count word of its argument. -/
theorem IncStep.frame {m m' : Memory} {x : Word} (h : IncStep m x m')
    (hfit : Cond.holds .tnz .w64 x 1 = false → x.toNat + 8 ≤ 2 ^ 64) :
    MemFrame m m' (CountWords [x]) :=
  (IncAll.cons h (IncAll.nil m')).frame (fun y hy hp => by
    simp only [List.mem_singleton] at hy; subst hy; exact hfit hp)

/-- **Transport.** An increment from `M` is matched by one from any `m` that agrees with `M`
outside `T`, when `T` misses the count word it writes; the results agree outside `T`. -/
theorem IncStep.transport {M M' m : Memory} {x : Word} {T : Nat → Prop}
    (hs : IncStep M x M') (hf : MemFrame M m T)
    (hfit : Cond.holds .tnz .w64 x 1 = false → x.toNat + 8 ≤ 2 ^ 64)
    (hout : ∀ k, CountWords [x] k → ¬ T k) :
    ∃ m', IncStep m x m' ∧ MemFrame M' m' T := by
  rcases hs with ⟨himm, rfl⟩ | ⟨cnt, hptr, hcnt, hneg, rfl⟩ |
    ⟨cnt, cnt', hptr, hcnt, hpos, hne, hadd, hwr⟩
  · exact ⟨m, Or.inl ⟨himm, rfl⟩, hf⟩
  · have hx := hfit hptr
    have h4 : (x + 4).toNat = x.toNat + 4 := IxCC.Rt.Rc.Procs.countAddress hx
    have hcnt' : loadWord m .w32 .zero (x + 4) = some cnt :=
      hf.load hcnt (by rw [h4]; simp [X86.Width.bytes]; omega)
        (fun k h1 h2 => hout k ⟨x, by simp, hptr, by rw [h4] at h1; omega,
          by rw [h4] at h2; simp [X86.Width.bytes] at h2; omega⟩)
    exact ⟨m, Or.inr (Or.inl ⟨cnt, hptr, hcnt', hneg, rfl⟩), hf⟩
  · have hx := hfit hptr
    have h4 : (x + 4).toNat = x.toNat + 4 := IxCC.Rt.Rc.Procs.countAddress hx
    have hcnt' : loadWord m .w32 .zero (x + 4) = some cnt :=
      hf.load hcnt (by rw [h4]; simp [X86.Width.bytes]; omega)
        (fun k h1 h2 => hout k ⟨x, by simp, hptr, by rw [h4] at h1; omega,
          by rw [h4] at h2; simp [X86.Width.bytes] at h2; omega⟩)
    have hwr' : m.write? .w32 (x + 4) cnt' = .ok (m.write .w32 (x + 4) cnt') := hf.write?_ok hwr
    refine ⟨_, Or.inr (Or.inr ⟨cnt, cnt', hptr, hcnt', hpos, hne, hadd, hwr'⟩), ?_⟩
    rw [write?_eq hwr]
    exact hf.write_both .w32 (x + 4) cnt'

/-- The count word of a pointer `y` whose count word is apart from the allocator (`SrcApart`) is
apart from the allocator's bytes and from every cell apart from all cells allocated before. -/
theorem countWord_apart {ctx base bump limit : Word} {lists : Nat → List Word} {y : Word}
    (hfit : Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hS : Cond.holds .tnz .w64 y 1 = false → SrcApart ctx base bump limit lists (y + 4) 4)
    {x : Nat} (hx : CountWords [y] x) :
    ¬ AllocBytes ctx lists x ∧ ∀ (c : Word) (n : Nat), (∀ c' d, Allocated base bump lists c' d →
      c'.toNat + d ≤ c.toNat ∨ c.toNat + n ≤ c'.toNat) → base.toNat ≤ c.toNat →
      c.toNat + n ≤ limit.toNat → ¬ (c.toNat ≤ x ∧ x < c.toNat + n) := by
  obtain ⟨y', hy', hp, h1, h2⟩ := hx
  simp only [List.mem_singleton] at hy'
  subst hy'
  have h4 : (y' + 4).toNat = y'.toNat + 4 := IxCC.Rt.Rc.Procs.countAddress (hfit hp)
  have hSy := hS hp
  refine ⟨hSy.not_alloc x (by rw [h4]; omega) (by rw [h4]; omega), fun c n hk hb hl hc => ?_⟩
  obtain ⟨c1, c2⟩ := hc
  rcases hSy.fresh c n hk hb hl with h | h <;> rw [h4] at h <;> omega

/-- Bytes inside a source's bytes are a source. -/
theorem SrcApart.sub {ctx base bump limit : Word} {lists : Nat → List Word} {a a' : Word}
    {n n' : Nat} (h : SrcApart ctx base bump limit lists a n) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) : SrcApart ctx base bump limit lists a' n' :=
  ⟨fun x x1 x2 => h.not_alloc x (by omega) (by omega),
    fun b m hk hb hl => by rcases h.fresh b m hk hb hl with hh | hh <;> omega⟩

/-- **Discharging the count-word hypothesis.** The count word of a cell apart from the allocator
(an allocated cell: `Allocated.srcApart`; a static one: `StaticApart.srcApart`) is apart from
it. -/
theorem SrcApart.countWord {ctx base bump limit : Word} {lists : Nat → List Word} {y : Word}
    {n : Nat} (h : SrcApart ctx base bump limit lists y n) (hn : 8 ≤ n)
    (hfit : y.toNat + 8 ≤ 2 ^ 64) : SrcApart ctx base bump limit lists (y + 4) 4 := by
  have h4 : (y + 4).toNat = y.toNat + 4 := IxCC.Rt.Rc.Procs.countAddress hfit
  exact h.sub (by rw [h4]; omega) (by rw [h4]; omega)

private theorem elemRange_boxed {b : Word} {lo hi x : Nat} :
    ElemRange b .boxed lo hi x ↔ b.toNat + (24 + 8 * lo) ≤ x ∧ x < b.toNat + (24 + 8 * hi) :=
  Iff.rfl

/-! ## `ofList` -/

/-- Pass 2 of `ofList` on the boxed kind: element `j` is the head of the cell at `cur`,
incremented. `M` is the memory the increments alone make; the run's memory matches it outside
`T` (the allocator's bytes and the fresh cell). -/
private theorem ofList_fill_boxed {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofList t .boxed))
    (hinc : P.funcs[t.inc]? = some IxCC.Rt.Rc.Procs.inc) {m1 : Memory} {ctx b : Word}
    {cls cap : Nat} (hb : ArrShell m1 b 1 cls cap .boxed 0) {xs : List Word}
    (hcap : xs.length ≤ cap) {T : Nat → Prop} {memI : Memory}
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcT : ∀ x, CountWords xs x → ¬ T x) (hbT : ∀ x, CellBytes b cls x → T x) :
    ∀ (zs : List Word) (j : Nat) (cur : Word) (cs : List Word) (m M : Memory) (e : Env),
      j + zs.length = xs.length → xs.drop j = zs → ListAt m cur zs cs →
      (∀ c ∈ cs, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat) →
      (∀ x, CountWords xs x → ∀ c ∈ cs, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24)) →
      e[2]? = some (UInt64.ofNat xs.length) → e[5]? = some b → e[6]? = some cur →
      e[7]? = some (UInt64.ofNat j) →
      MemFrame m1 m (fun x => ElemRange b .boxed 0 j x ∨ CountWords xs x) →
      ElemsAt m b .boxed 0 (xs.take j) → IncAll M zs memI → MemFrame M m T →
      ∃ m' e', MemFrame m1 m' (fun x => ElemRange b .boxed 0 xs.length x ∨ CountWords xs x) ∧
        ElemsAt m' b .boxed 0 xs ∧ MemFrame memI m' T ∧ e'[5]? = some b ∧
        e'[2]? = some (UInt64.ofNat xs.length) ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 4, pos := 0, env := e } :: rest)) (2 * zs.length)
          (State.mk m' ctx ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  have hbfit := hb.fit
  have hpl : 24 + 8 * cap ≤ classBytes cls := hb.payload_le
  have hcapm := Nat.mul_le_mul_left 8 hcap
  have hn63 : xs.length < 2 ^ 63 := by omega
  have hRb : ∀ hi, hi ≤ cap → ∀ x, ElemRange b .boxed 0 hi x → CellBytes b cls x := by
    intro hi hh x hx
    obtain ⟨h1, h2⟩ := elemRange_boxed.1 hx
    have := Nat.mul_le_mul_left 8 hh
    exact ⟨by omega, by omega⟩
  have hcwB : ∀ x, CountWords xs x → ¬ CellBytes b cls x := fun x hx hc => hcT x hx (hbT x hc)
  intro zs
  induction zs with
  | nil =>
    intro j cur cs m M e hj _ _ _ _ h2 h5 _ h7 hfr hel hall hMm
    obtain rfl : M = memI := by cases hall; rfl
    have hjn : j = xs.length := by simp at hj; omega
    subst hjn
    refine ⟨m, e, hfr, by rwa [List.take_length] at hel, hMm, h5, h2, fun rest => ?_⟩
    have hge : Cond.holds .ult .w64 (UInt64.ofNat xs.length) (UInt64.ofNat xs.length) = false := by
      rw [cond_ult_w64]; simp
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl (.refl _)
  | cons z zs ih =>
    intro j cur cs m M e hj hdrop hl hcs hcl h2 h5 h6 h7 hfr hel hall hMm
    have hjx : j < xs.length := by simp at hj; omega
    obtain ⟨hz, hzs⟩ : xs[j] = z ∧ xs.drop (j + 1) = zs := by
      have := List.drop_eq_getElem_cons hjx
      rw [hdrop] at this
      exact ⟨(List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩
    subst hz
    have hzx : xs[j] ∈ xs := List.getElem_mem hjx
    cases hl with
    | cons hw hfitc he hn hrest =>
    rename_i next cells
    cases hall with
    | cons hstep hall' =>
    rename_i M1
    have hcur := hcs cur List.mem_cons_self
    have hcs' : ∀ c ∈ cells, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat :=
      fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    have hcl' : ∀ x, CountWords xs x → ∀ c ∈ cells, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24) :=
      fun x hx c hc => hcl x hx c (List.mem_cons_of_mem _ hc)
    have hsing : ∀ x, CountWords [xs[j]] x → CountWords xs x := fun x hx =>
      CountWords.mono (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hzx) hx
    -- the increment, matched in the run's memory
    obtain ⟨mA, hstepA, hfA⟩ := hstep.transport hMm (hptr _ hzx) (fun x hx => hcT x (hsing x hx))
    have hfrA : MemFrame m mA (CountWords [xs[j]]) := hstepA.frame (hptr _ hzx)
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjx
    have hjm := Nat.mul_le_mul_left 8 (show j + 1 ≤ xs.length by omega)
    have hda : (elemAddr b .boxed j).toNat = b.toNat + (24 + 8 * j) :=
      addr_toNat (by unfold arrayPayloadOffset; simp only [ElemKind.boxed_bytes]; omega)
    have hhead : loadWord m .w64 .zero (cur + 8) = some xs[j] := wordAt_load64 he
    have h16 : (cur + 16).toNat = cur.toNat + 16 := addr_toNat (a := cur) (i := 16) (by omega)
    have hacc : ∀ c < 8, mA.readable (elemAddr b .boxed j + UInt64.ofNat c) = true ∧
        mA.writable (elemAddr b .boxed j + UInt64.ofNat c) = true := by
      intro c hc
      have := hb.elem_access (lo := 0) (n := j + 1) (by omega) j (by omega) c (by simpa using hc)
      rw [Nat.zero_add] at this
      rw [hfrA.readable, hfrA.writable, hfr.readable, hfr.writable]; exact this
    have hwr : mA.write? .w64 (elemAddr b .boxed j) xs[j] =
        .ok (mA.write .w64 (elemAddr b .boxed j) xs[j]) :=
      write?_ok (fun c hc => (hacc c (by simpa [X86.Width.bytes] using hc)).2)
    let m' := mA.write .w64 (elemAddr b .boxed j) xs[j]
    have hfw : MemFrame mA m' (Span (elemAddr b .boxed j).toNat X86.Width.w64.bytes) :=
      MemFrame.write mA .w64 (elemAddr b .boxed j) xs[j] (by rw [hda]; simp [X86.Width.bytes]; omega)
    have hspan : ∀ x, Span (elemAddr b .boxed j).toNat X86.Width.w64.bytes x →
        b.toNat + (24 + 8 * j) ≤ x ∧ x < b.toNat + (24 + 8 * j) + 8 := by
      intro x hx; unfold Span at hx; rw [hda] at hx; simp [X86.Width.bytes] at hx; omega
    have hnext' : loadWord m' .w64 .zero (cur + 16) = some next := by
      have hA : WordAt mA (cur + 16) next :=
        hfrA.wordAt hn (by rw [h16]; omega) (fun x h1 h2 hx => by
          rw [h16] at h1 h2
          exact hcl x (hsing x hx) cur List.mem_cons_self ⟨by omega, by omega⟩)
      exact wordAt_load64 (hfw.wordAt hA (by rw [h16]; omega) (fun x h1 h2 hx => by
        have := hspan x hx; rw [h16] at h1 h2
        rcases hcur with h | h <;> omega))
    have hfr' : MemFrame m1 m' (fun x => ElemRange b .boxed 0 (j + 1) x ∨ CountWords xs x) :=
      ((hfr.mono (fun x hx => by
        rcases hx with hx | hx
        · obtain ⟨hx1, hx2⟩ := elemRange_boxed.1 hx
          exact Or.inl (elemRange_boxed.2 ⟨hx1, by omega⟩)
        · exact Or.inr hx)).trans
        (hfrA.mono (fun x hx => Or.inr (hsing x hx)))).trans
        (hfw.mono (fun x hx => by
          have := hspan x hx
          exact Or.inl (elemRange_boxed.2 ⟨by omega, by omega⟩)))
    have helA : ElemsAt mA b .boxed 0 (xs.take j) :=
      hfrA.elemsAt hel
        (by show b.toNat + (24 + 8 * (0 + (xs.take j).length)) < 2 ^ 63
            rw [List.length_take]; omega)
        (fun x hx hc => hcwB x (hsing x hc) (hRb _ (by rw [List.length_take]; omega) x hx))
    have hel' : ElemsAt m' b .boxed 0 (xs.take (j + 1)) := by
      intro p hp
      have hp' : p < j + 1 := by simp at hp; omega
      rw [List.getElem_take]
      by_cases hpj : p = j
      · subst hpj
        rw [Nat.zero_add]
        exact valAt_write (fun c hc => (hacc c (by simpa [X86.Width.bytes] using hc)).1)
      · have hpj' : p < j := by omega
        have hold := helA p (by simp; omega)
        rw [List.getElem_take] at hold
        have hdp : (elemAddr b .boxed (0 + p)).toNat = b.toNat + (24 + 8 * p) := by
          rw [Nat.zero_add]
          exact addr_toNat (by unfold arrayPayloadOffset; simp only [ElemKind.boxed_bytes]; omega)
        have hbw : (ElemKind.boxed.width).bytes = 8 := rfl
        have hpm := Nat.mul_le_mul_left 8 (show p + 1 ≤ j by omega)
        exact hfw.valAt hold (by rw [hdp, hbw]; omega) (fun x x1 x2 hx => by
          have := hspan x hx; rw [hdp] at x1; rw [hdp, hbw] at x2; omega)
    have hl' : ListAt m' next zs cells :=
      hfw.listAt (hfrA.listAt hrest (fun c hc x h1 h2 hx => hcl' x (hsing x hx) c hc ⟨h1, h2⟩))
        (fun c hc x h1 h2 hx => by
          have := hspan x hx
          rcases hcs' c hc with h | h <;> omega)
    have hMm' : MemFrame M1 m' T :=
      hfA.trans (hfw.mono (fun x hx => hbT x (by have := hspan x hx; exact ⟨by omega, by omega⟩)))
    obtain ⟨mf, ef, hfrf, helf, hMf, h5f, h2f, hstar⟩ := ih (j + 1) next cells m' M1
      ((((((e.insert 8 xs[j]).insert 9 xs[j]).insert 10 next).insert 11
        (UInt64.ofNat (j + 1))).insert 6 next).insert 7 (UInt64.ofNat (j + 1)))
      (by simp at hj; omega) hzs hl' hcs' hcl' (by env_lookup) (by env_lookup) (by env_lookup)
      (by env_lookup) hfr' hel' hall' hMm'
    refine ⟨mf, ef, hfrf, helf, hMf, h5f, h2f, fun rest => ?_⟩
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      hhead) ?_
    refine star_call0_eq (c' := 2 * zs.length + 1) hfn rfl (by body_pos) rfl
      (evalArgs1 (by arg_eval)) hinc rfl (inc_returns hinc hstepA) ?_
      (by simp only [List.length_cons]; omega)
    refine star_assign hfn rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (elemAt_eval (by env_lookup) (by env_lookup) (by show 24 + 8 * j < 2 ^ 64; omega))
      (by arg_eval) hwr ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      hnext') ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 j 1 (by omega))) ?_
    refine star_jump_back hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact hstar rest

/-- **`ofList`, boxed** with explicit `AllocStep` transition (for unified slot tracking). -/
theorem ofList_boxed_step {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofList t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {l : Word} {xs cells : List Word}
    (hl : ListAt mem l xs cells)
    (hap : ∀ c ∈ cells, SrcApart ctx base bump limit lists c 24)
    (hn : xs.length ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed xs.length) {memI : Memory}
    (hincs : IncAll mem xs memI)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hhd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false →
      SrcApart ctx base bump limit lists (y + 4) 4)
    (hcl : ∀ x, CountWords xs x → ∀ c ∈ cells, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (ofListEnv l) mem ctx (3 * xs.length + 3) b mem' ∧
      ArrCell mem' b 1 (allocClass .boxed xs.length)
        (ElemKind.boxed.capOfClass (allocClass .boxed xs.length)) .boxed xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass .boxed xs.length)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨
          b.toNat + classBytes (allocClass .boxed xs.length) ≤ c.toNat)) ∧
      MemFrame memI mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass .boxed xs.length) y) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass .boxed xs.length) y ∨ CountWords xs y) ∧
      AllocStep bump lists (allocClass .boxed xs.length) b bump' lists' := by
  have hmc := ElemKind.boxed.maxCap_lt
  obtain ⟨e3, h0c, h2c, hcount⟩ := ofList_count (ctx := ctx) (l := l) hfn xs cells l 0
    (((({} : Env).insert 0 l).insert 1 l).insert 2 (UInt64.ofNat 0)) hl (by omega)
    (by env_lookup) (by env_lookup) (by env_lookup)
  rw [Nat.zero_add] at h2c
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec .boxed hn
  obtain ⟨b, m1, bump', lists', hret, hD⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  generalize allocClass .boxed xs.length = cls at *
  have hb1 : ArrShell m1 b 1 cls (ElemKind.boxed.capOfClass cls) .boxed 0 := by
    have := hD.cell.shell; rwa [List.length_nil] at this
  have hb24 := hb1.classBytes_ge_24
  have hbfit := hb1.fit
  have hpl : 24 + 8 * ElemKind.boxed.capOfClass cls ≤ classBytes cls := hb1.payload_le
  have hcapm := Nat.mul_le_mul_left 8 hcap
  have hsep : ∀ c ∈ cells, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat :=
    fun c hc => (hap c hc).after hD
  have hl1 : ListAt m1 l xs cells := hD.frame.listAt hl (fun c hc x h1 h2 ht => by
    rcases ht with ht | ht
    · exact (hap c hc).not_alloc x (by omega) h2 ht
    · obtain ⟨t1, t2⟩ := ht; rcases hsep c hc with h | h <;> omega)
  -- the count words the increments write lie outside the allocator's bytes and the fresh cell
  have hcT : ∀ x, CountWords xs x → ¬ (AllocBytes ctx lists x ∨ CellBytes b cls x) := by
    intro x hx ht
    obtain ⟨y, hy, hp, h1, h2⟩ := hx
    have hcw := countWord_apart (hptr y hy) (hhd y hy) (x := x) ⟨y, by simp, hp, h1, h2⟩
    rcases ht with ht | ht
    · exact hcw.1 ht
    · exact hcw.2 b (classBytes cls) (fun c m hc => (hD.keeps c m hc).2) hD.allocated.1
        (by have := hD.allocated.2.1; have := hD.alloc.bump_le_limit; omega) ht
  obtain ⟨m2, e6, hfr2, hel2, hMI, h5f, h2f, hfill⟩ := ofList_fill_boxed hfn hf.inc hb1
    (xs := xs) hcap (T := fun x => AllocBytes ctx lists x ∨ CellBytes b cls x) (memI := memI)
    hptr hcT (fun x hx => Or.inr hx)
    xs 0 l cells m1 mem (((e3.insert 5 b).insert 6 l).insert 7 (UInt64.ofNat 0)) (by omega) rfl hl1
    hsep hcl (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup) (MemFrame.refl _ _)
    (fun j hj => by simp at hj) hincs (hD.frame.mono (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr hx))
  have hRb : ∀ x, ElemRange b .boxed 0 xs.length x → CellBytes b cls x := by
    intro x hx
    obtain ⟨h1, h2⟩ := elemRange_boxed.1 hx
    exact ⟨by omega, by omega⟩
  have hcB : ∀ x, CountWords xs x → ¬ CellBytes b cls x := fun x hx hc => hcT x hx (Or.inr hc)
  have hb2 : ArrShell m2 b 1 cls (ElemKind.boxed.capOfClass cls) .boxed 0 :=
    hfr2.arrShell hb1 (fun x h1 h2 hx => by
      rcases hx with hx | hx
      · obtain ⟨hx1, _⟩ := elemRange_boxed.1 hx; omega
      · exact hcB x hx ⟨h1, by omega⟩)
  obtain ⟨hw3, hcell, hfw3⟩ := hb2.fill hel2.elems (fun x _ => ElemKind.boxed_fits x) hcap rfl
  have h8 := hb2.off8
  have hal2 : ArrayAllocator m2 ctx base bump' limit lists' :=
    hD.alloc.frame hfr2 (fun x hx => by
      rcases hx with hx | hx
      · have := hRb x hx
        exact hD.allocated.not_allocBytes hD.alloc x this.1 this.2
      · intro ha
        exact hcT x hx (Or.inl (allocBytes_sub hD.sub x ha)))
  have hal3 : ArrayAllocator (m2.write .w64 (b + 8) (UInt64.ofNat xs.length)) ctx base bump' limit
      lists' :=
    hal2.frame hfw3 (fun x hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      exact hD.allocated.not_allocBytes hal2 x (by omega) (by omega))
  have hfw3' : MemFrame m2 (m2.write .w64 (b + 8) (UInt64.ofNat xs.length)) (CellBytes b cls) :=
    hfw3.mono (fun x hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      exact ⟨by omega, by omega⟩)
  have hfrI : MemFrame mem memI (CountWords xs) := hincs.frame hptr
  have hMI3 := hMI.trans (hfw3'.mono (fun x hx => Or.inr hx))
  refine ⟨b, _, bump', lists', ?_, hcell, hal3, hD.allocated, hD.keeps, hMI3,
    (hfrI.mono (fun x hx => Or.inr (Or.inr hx))).trans (hMI3.mono (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx))), hD.step⟩
  refine returns1_of_star (lbl := 6) (env' := e6) hfn rfl rfl (by arg_eval) (fun rest => ?_)
  unfold ofListEnv
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
  refine star_cast ((hcount rest).trans (c' := 2 * xs.length + 3) ?_) (by omega)
  refine star_call1_eq (c' := 2 * xs.length) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
    hf.alloc rfl hret ?_ (by omega)
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
  refine star_cast ((hfill rest).trans (c' := 0) ?_) (by simp)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw3 ?_
  exact .refl _

/-- **`ofList`, boxed**: a fresh cell holding the list's heads, each incremented (in the list's
order, `IncAll`); the list is read, not released. Memory after it is the increments' memory
changed only in the allocator's bytes and the fresh cell. -/
theorem ofList_boxed {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofList t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {l : Word} {xs cells : List Word}
    (hl : ListAt mem l xs cells)
    (hap : ∀ c ∈ cells, SrcApart ctx base bump limit lists c 24)
    (hn : xs.length ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed xs.length) {memI : Memory}
    (hincs : IncAll mem xs memI)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hhd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false →
      SrcApart ctx base bump limit lists (y + 4) 4)
    (hcl : ∀ x, CountWords xs x → ∀ c ∈ cells, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (ofListEnv l) mem ctx (3 * xs.length + 3) b mem' ∧
      ArrCell mem' b 1 (allocClass .boxed xs.length)
        (ElemKind.boxed.capOfClass (allocClass .boxed xs.length)) .boxed xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass .boxed xs.length)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨
          b.toNat + classBytes (allocClass .boxed xs.length) ≤ c.toNat)) ∧
      MemFrame memI mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass .boxed xs.length) y) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass .boxed xs.length) y ∨ CountWords xs y) := by
  obtain ⟨b, mem', bump', lists', h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    ofList_boxed_step hfn hf halloc hl hap hn hroom hincs hptr hhd hcl
  exact ⟨b, mem', bump', lists', h1, h2, h3, h4, h5, h6, h7⟩

/-- Pass 2 of `ofList .boxed` halts with `.resource .heap` if an element's increment fails
(e.g. refcount saturation). -/
private theorem ofList_fill_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofList t .boxed))
    (hinc : P.funcs[t.inc]? = some IxCC.Rt.Rc.Procs.inc) {m1 : Memory} {ctx b : Word}
    {cls cap : Nat} (hb : ArrShell m1 b 1 cls cap .boxed 0) {xs : List Word}
    (hcap : xs.length ≤ cap) {T : Nat → Prop} {mem1 : Memory} {z : Word} {suf : List Word}
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcT : ∀ x, CountWords xs x → ¬ T x) (hbT : ∀ x, CellBytes b cls x → T x)
    (hfail : ∀ m', MemFrame mem1 m' T → ∀ rest clock,
      Sem.Reaches (semStep P)
        (State.mk m' ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap)) :
    ∀ (pre : List Word) (j : Nat) (cur : Word) (cs : List Word) (m M : Memory) (e : Env),
      j + (pre ++ z :: suf).length = xs.length →
      xs.drop j = pre ++ z :: suf →
      ListAt m cur (pre ++ z :: suf) cs →
      (∀ c ∈ cs, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat) →
      (∀ x, CountWords xs x → ∀ c ∈ cs, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24)) →
      e[2]? = some (UInt64.ofNat xs.length) → e[5]? = some b → e[6]? = some cur →
      e[7]? = some (UInt64.ofNat j) →
      MemFrame m1 m (fun x => ElemRange b .boxed 0 j x ∨ CountWords xs x) →
      IncAll M pre mem1 → MemFrame M m T →
      ∀ (rest : List Frame) (clock : Nat),
        Sem.Reaches (semStep P)
          (State.mk m ctx ({ fn, label := 4, pos := 0, env := e } :: rest))
          (clock + 2 * pre.length + 1) (.resource .heap) := by
  have hbfit := hb.fit
  have hpl : 24 + 8 * cap ≤ classBytes cls := hb.payload_le
  have hcapm := Nat.mul_le_mul_left 8 hcap
  have hn63 : xs.length < 2 ^ 63 := by omega
  intro pre
  induction pre with
  | nil =>
    intro j cur cs m M e hj hdrop hl _ _ h2 _ h6 h7 _ hall hMm rest clock
    cases hall
    have hjx : j < xs.length := by simp at hj; omega
    simp only [List.nil_append] at hl hdrop
    cases hl with
    | cons hw hfitc he hn hrest =>
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjx
    have hhead : loadWord m .w64 .zero (cur + 8) = some z := wordAt_load64 he
    have hpre : Sem.Star (semStep P)
        (State.mk m ctx ({ fn, label := 4, pos := 0, env := e } :: rest)) 0
        (State.mk m ctx ({ fn, label := 5, pos := 1, env := e.insert 8 z } :: rest)) := by
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      exact star_assign hfn rfl (by body_pos) rfl
        (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hhead) (.refl _)
    have hcall := reaches_call (lbl := 5) (pos := 1) (env := e.insert 8 z) (rest := rest) (k := clock)
      hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hinc rfl (hfail m hMm _ clock)
    simpa using Sem.Reaches.star hpre hcall
  | cons p ps ih =>
    intro j cur cs m M e hj hdrop hl hcs hcl h2 h5 h6 h7 hfr hall hMm rest clock
    have hjx : j < xs.length := by simp at hj; omega
    obtain ⟨hp, hps⟩ : xs[j] = p ∧ xs.drop (j + 1) = ps ++ z :: suf := by
      have := List.drop_eq_getElem_cons hjx
      rw [hdrop] at this
      exact ⟨(List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩
    subst hp
    have hzx : xs[j] ∈ xs := List.getElem_mem hjx
    simp only [List.cons_append] at hl
    cases hl with
    | cons hw hfitc he hn hrest =>
    rename_i next cells
    cases hall with
    | cons hstep hall' =>
    rename_i M1
    have hcur := hcs cur List.mem_cons_self
    have hcs' : ∀ c ∈ cells, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat :=
      fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    have hcl' : ∀ x, CountWords xs x → ∀ c ∈ cells, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24) :=
      fun x hx c hc => hcl x hx c (List.mem_cons_of_mem _ hc)
    have hsing : ∀ x, CountWords [xs[j]] x → CountWords xs x := fun x hx =>
      CountWords.mono (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hzx) hx
    obtain ⟨mA, hstepA, hfA⟩ := hstep.transport hMm (hptr _ hzx) (fun x hx => hcT x (hsing x hx))
    have hfrA : MemFrame m mA (CountWords [xs[j]]) := hstepA.frame (hptr _ hzx)
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjx
    have hjm := Nat.mul_le_mul_left 8 (show j + 1 ≤ xs.length by omega)
    have hda : (elemAddr b .boxed j).toNat = b.toNat + (24 + 8 * j) :=
      addr_toNat (by unfold arrayPayloadOffset; simp only [ElemKind.boxed_bytes]; omega)
    have hhead : loadWord m .w64 .zero (cur + 8) = some xs[j] := wordAt_load64 he
    have h16 : (cur + 16).toNat = cur.toNat + 16 := addr_toNat (a := cur) (i := 16) (by omega)
    have hacc : ∀ c < 8, mA.readable (elemAddr b .boxed j + UInt64.ofNat c) = true ∧
        mA.writable (elemAddr b .boxed j + UInt64.ofNat c) = true := by
      intro c hc
      have := hb.elem_access (lo := 0) (n := j + 1) (by omega) j (by omega) c (by simpa using hc)
      rw [Nat.zero_add] at this
      rw [hfrA.readable, hfrA.writable, hfr.readable, hfr.writable]; exact this
    have hwr : mA.write? .w64 (elemAddr b .boxed j) xs[j] =
        .ok (mA.write .w64 (elemAddr b .boxed j) xs[j]) :=
      write?_ok (fun c hc => (hacc c (by simpa [X86.Width.bytes] using hc)).2)
    let m' := mA.write .w64 (elemAddr b .boxed j) xs[j]
    have hfw : MemFrame mA m' (Span (elemAddr b .boxed j).toNat X86.Width.w64.bytes) :=
      MemFrame.write mA .w64 (elemAddr b .boxed j) xs[j] (by rw [hda]; simp [X86.Width.bytes]; omega)
    have hspan : ∀ x, Span (elemAddr b .boxed j).toNat X86.Width.w64.bytes x →
        b.toNat + (24 + 8 * j) ≤ x ∧ x < b.toNat + (24 + 8 * j) + 8 := by
      intro x hx; unfold Span at hx; rw [hda] at hx; simp [X86.Width.bytes] at hx; omega
    have hnext' : loadWord m' .w64 .zero (cur + 16) = some next := by
      have hA : WordAt mA (cur + 16) next :=
        hfrA.wordAt hn (by rw [h16]; omega) (fun x h1 h2 hx => by
          rw [h16] at h1 h2
          exact hcl x (hsing x hx) cur List.mem_cons_self ⟨by omega, by omega⟩)
      exact wordAt_load64 (hfw.wordAt hA (by rw [h16]; omega) (fun x h1 h2 hx => by
        have := hspan x hx; rw [h16] at h1 h2
        rcases hcur with h | h <;> omega))
    have hfr' : MemFrame m1 m' (fun x => ElemRange b .boxed 0 (j + 1) x ∨ CountWords xs x) :=
      ((hfr.mono (fun x hx => by
        rcases hx with hx | hx
        · obtain ⟨hx1, hx2⟩ := elemRange_boxed.1 hx
          exact Or.inl (elemRange_boxed.2 ⟨hx1, by omega⟩)
        · exact Or.inr hx)).trans
        (hfrA.mono (fun x hx => Or.inr (hsing x hx)))).trans
        (hfw.mono (fun x hx => by
          have := hspan x hx
          exact Or.inl (elemRange_boxed.2 ⟨by omega, by omega⟩)))
    have hl' : ListAt m' next (ps ++ z :: suf) cells :=
      hfw.listAt (hfrA.listAt hrest (fun c hc x h1 h2 hx => hcl' x (hsing x hx) c hc ⟨h1, h2⟩))
        (fun c hc x h1 h2 hx => by
          have := hspan x hx
          rcases hcs' c hc with h | h <;> omega)
    have hMm' : MemFrame M1 m' T :=
      hfA.trans (hfw.mono (fun x hx => hbT x (by have := hspan x hx; exact ⟨by omega, by omega⟩)))
    have hiter : Sem.Star (semStep P)
        (State.mk m ctx ({ fn, label := 4, pos := 0, env := e } :: rest)) 2
        (State.mk m' ctx (Frame.mk fn 4 0
          ((((((e.insert 8 xs[j]).insert 9 xs[j]).insert 10 next).insert 11
            (UInt64.ofNat (j + 1))).insert 6 next).insert 7 (UInt64.ofNat (j + 1))) [] :: rest)) := by
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        hhead) ?_
      refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
        (evalArgs1 (by arg_eval)) hinc rfl (inc_returns hinc hstepA) ?_ (by omega)
      refine star_assign hfn rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) ?_
      refine star_store hfn rfl (by body_pos) rfl
        (elemAt_eval (by env_lookup) (by env_lookup) (by show 24 + 8 * j < 2 ^ 64; omega))
        (by arg_eval) hwr ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
        hnext') ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
        (binOp_add64 j 1 (by omega))) ?_
      exact star_jump_back hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl (.refl _)
    have htail := ih (j + 1) next cells m' M1
      ((((((e.insert 8 xs[j]).insert 9 xs[j]).insert 10 next).insert 11
        (UInt64.ofNat (j + 1))).insert 6 next).insert 7 (UInt64.ofNat (j + 1)))
      (by simp at hj ⊢; omega) hps hl' hcs' hcl' (by env_lookup) (by env_lookup) (by env_lookup)
      (by env_lookup) hfr' hall' hMm' rest clock
    have hcomb := Sem.Reaches.star hiter htail
    simpa [List.length_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- **`ofList`, boxed, increment fails** (refcount saturation during pass 2): halts with
`.resource .heap`. -/
theorem ofList_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofList t .boxed)) (hf : FnsOk P t .boxed)
    {mem mem1 : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {l : Word}
    {xs cells pre suf : List Word} {z : Word}
    (hl : ListAt mem l xs cells)
    (hap : ∀ c ∈ cells, SrcApart ctx base bump limit lists c 24)
    (hn : xs.length ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed xs.length)
    (hsplit : xs = pre ++ z :: suf)
    (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hhd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false →
      SrcApart ctx base bump limit lists (y + 4) 4)
    (hcl : ∀ x, CountWords xs x → ∀ c ∈ cells, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24))
    (hfail : ∀ (m' : Memory) (b : Word) (cls : Nat),
      MemFrame mem1 m' (fun y => AllocBytes ctx lists y ∨ CellBytes b cls y) →
      (∀ x, CountWords [z] x → ¬ (AllocBytes ctx lists x ∨ CellBytes b cls x)) →
      ∀ rest clock, Sem.Reaches (semStep P)
        (State.mk m' ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := ofListEnv l } :: rest))
      (clock + xs.length + 2 * pre.length + 4) (.resource .heap) := by
  have hmc := ElemKind.boxed.maxCap_lt
  obtain ⟨e3, h0c, h2c, hcount⟩ := ofList_count (ctx := ctx) (l := l) hfn xs cells l 0
    (((({} : Env).insert 0 l).insert 1 l).insert 2 (UInt64.ofNat 0)) hl (by omega)
    (by env_lookup) (by env_lookup) (by env_lookup)
  rw [Nat.zero_add] at h2c
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec .boxed hn
  obtain ⟨b, m1, bump', lists', hret, hD⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  generalize allocClass .boxed xs.length = cls at *
  have hb1 : ArrShell m1 b 1 cls (ElemKind.boxed.capOfClass cls) .boxed 0 := by
    have := hD.cell.shell; rwa [List.length_nil] at this
  have hsep : ∀ c ∈ cells, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat :=
    fun c hc => (hap c hc).after hD
  have hl1 : ListAt m1 l xs cells := hD.frame.listAt hl (fun c hc x h1 h2 ht => by
    rcases ht with ht | ht
    · exact (hap c hc).not_alloc x (by omega) h2 ht
    · obtain ⟨t1, t2⟩ := ht; rcases hsep c hc with h | h <;> omega)
  have hcT : ∀ x, CountWords xs x → ¬ (AllocBytes ctx lists x ∨ CellBytes b cls x) := by
    intro x hx ht
    obtain ⟨y, hy, hp, h1, h2⟩ := hx
    have hcw := countWord_apart (hptr y hy) (hhd y hy) (x := x) ⟨y, by simp, hp, h1, h2⟩
    rcases ht with ht | ht
    · exact hcw.1 ht
    · exact hcw.2 b (classBytes cls) (fun c m hc => (hD.keeps c m hc).2) hD.allocated.1
        (by have := hD.allocated.2.1; have := hD.alloc.bump_le_limit; omega) ht
  have hzIn : z ∈ xs := by rw [hsplit]; simp
  have hczT : ∀ x, CountWords [z] x → ¬ (AllocBytes ctx lists x ∨ CellBytes b cls x) :=
    fun x hx => hcT x (CountWords.mono (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hzIn) hx)
  have hpreRun : Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := ofListEnv l } :: rest))
      (xs.length + 3)
      (State.mk m1 ctx (Frame.mk fn 4 0
        (((e3.insert 5 b).insert 6 l).insert 7 (UInt64.ofNat 0)) [] :: rest)) := by
    unfold ofListEnv
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    refine star_cast ((hcount rest).trans (c' := 3) ?_) (by omega)
    refine star_call1_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
      hf.alloc rfl hret ?_ (by omega)
    exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl (.refl _)
  have hloopFail := ofList_fill_boxed_inc_fails hfn hf.inc hb1 hcap
    (T := fun x => AllocBytes ctx lists x ∨ CellBytes b cls x) (mem1 := mem1) (z := z) (suf := suf)
    hptr hcT (fun x hx => Or.inr hx)
    (fun m' hmf => hfail m' b cls hmf hczT)
    pre 0 l cells m1 mem (((e3.insert 5 b).insert 6 l).insert 7 (UInt64.ofNat 0))
    (by simp [← hsplit]) (by simp [hsplit]) (by rwa [← hsplit]) hsep hcl
    (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup)
    (MemFrame.refl _ _) hpre (hD.frame.mono (fun x hx => hx)) rest clock
  have hcomb := Sem.Reaches.star hpreRun hloopFail
  rwa [show clock + 2 * pre.length + 1 + (xs.length + 3) = clock + xs.length + 2 * pre.length + 4 by omega] at hcomb

/-! ## `toList` -/

/-- The state of the boxed `toList`'s loop with `j` elements left: as `ToListInv` (the heads are
the elements themselves), and the memory `M` the increments so far alone make, which the run's
memory matches outside the allocator's bytes and the fresh cells. -/
structure ToListInvB (M m : Memory) (ctx base bump limit : Word) (lists : Nat → List Word)
    (a : Word) (span : Nat) (xs : List Word) (cls : Nat) (hdr : Word)
    (j : Nat) (acc : Word) (cs : List Word) (bj : Word) (lj : Nat → List Word) : Prop where
  alloc : ArrayAllocator m ctx base bj limit lj
  mono : ∀ c d, Allocated base bump lists c d → Allocated base bj lj c d
  sub : ∀ c b, b ∈ lj c → b ∈ lists c
  list : ListAt m acc (xs.drop j) cs
  cells : FreshCells m base bj lj cls hdr cs
  older : ∀ c ∈ cs, ∀ c' d, Allocated base bump lists c' d →
    c'.toNat + d ≤ c.toNat ∨ c.toNat + classBytes cls ≤ c'.toNat
  apart : cs.Pairwise (CellApart cls)
  src : RunSrc m a span .boxed xs
  incs : MemFrame M m (fun y => AllocBytes ctx lists y ∨ ∃ c ∈ cs, CellBytes c cls y)

private theorem classBytes_ge_24'' {cls : Nat} (hlo : minArrayClass ≤ cls) (hhi : cls ≤ maxClass) :
    24 ≤ classBytes cls := by
  have := classWords_ge_three hlo hhi; unfold classBytes; omega

/-- The first half of a turn of the boxed `toList`: element `j` loaded and incremented. -/
private theorem toList_boxed_inc {P : Program} {fn cellFn : FunId} {t : Fns}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t .boxed cellFn nilW))
    (hinc : P.funcs[t.inc]? = some IxCC.Rt.Rc.Procs.inc) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass)
    {ctx base bump limit : Word} {lists : Nat → List Word} {a : Word} {span : Nat}
    {xs : List Word} {j : Nat} (hj : j < xs.length)
    (hpj : Cond.holds .tnz .w64 xs[j] 1 = false → xs[j].toNat + 8 ≤ 2 ^ 64)
    (hhj : Cond.holds .tnz .w64 xs[j] 1 = false →
      SrcApart ctx base bump limit lists (xs[j] + 4) 4)
    (hcj : ∀ x, CountWords [xs[j]] x → ¬ (a.toNat + 8 ≤ x ∧ x < a.toNat + span))
    {acc : Word} {cs : List Word} {M M1 m : Memory} {bj : Word} {lj : Nat → List Word}
    {e : Env}
    (hinv : ToListInvB M m ctx base bump limit lists a span xs cls hdr (j + 1) acc cs bj lj)
    (hstep : IncStep M xs[j] M1)
    (h0 : e[0]? = some a) (h2 : e[2]? = some (UInt64.ofNat (j + 1))) :
    ∃ m1, ToListInvB M1 m1 ctx base bump limit lists a span xs cls hdr (j + 1) acc cs bj lj ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 1
        (State.mk m1 ctx
          ({ fn, label := 2, pos := 4,
             env := ((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 7 xs[j] } :: rest)) := by
  have h24 := classBytes_ge_24'' hlo hhi
  have hsrc := hinv.src
  have hsg : 24 + 8 * xs.length ≤ span := hsrc.span_ge
  have hsfit := hsrc.fit
  have hlen := hsrc.len_lt
  have hbm := Nat.mul_le_mul_left 8 (Nat.le_of_lt hj)
  have hbl := hinv.alloc.bump_le_limit
  have hlf := hinv.alloc.limit_fit
  have hload : loadWord m .w64 .zero (elemAddr a .boxed j) = some xs[j] :=
    (hsrc.elems j hj).load (ElemKind.boxed_fits _)
  have hne : Cond.holds .eq .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  have hsub1 : BinOp.eval .sub .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 1) =
      some (UInt64.ofNat j) := by
    rw [binOp_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel]
  -- the count word is apart from the allocator, every fresh cell, and the array
  have hcw := fun x (hx : CountWords [xs[j]] x) => countWord_apart hpj hhj hx
  have hcell : ∀ c ∈ cs, ∀ x, CountWords [xs[j]] x → ¬ (c.toNat ≤ x ∧ x < c.toNat + classBytes cls) :=
    fun c hc x hx => by
      obtain ⟨_, hA, _⟩ := hinv.cells c hc
      exact (hcw x hx).2 c (classBytes cls) (hinv.older c hc) hA.1
        (by have := hA.2.1; omega)
  obtain ⟨m1, hstepA, hfA⟩ := hstep.transport hinv.incs hpj (fun x hx ht => by
    rcases ht with ht | ⟨c, hc, ht⟩
    · exact (hcw x hx).1 ht
    · exact hcell c hc x hx ht)
  have hfrA : MemFrame m m1 (CountWords [xs[j]]) := hstepA.frame hpj
  refine ⟨m1, ⟨hinv.alloc.frame hfrA (fun x hx ha => (hcw x hx).1 (allocBytes_sub hinv.sub x ha)),
    hinv.mono, hinv.sub, ?_, ?_, hinv.older, hinv.apart,
    hfrA.runSrc hsrc (fun x h1 h2 hx => hcj x hx ⟨h1, h2⟩), hfA⟩, fun rest => ?_⟩
  · exact hfrA.listAt hinv.list (fun c hc x h1 h2 hx => hcell c hc x hx ⟨by omega, by omega⟩)
  · intro c hc
    obtain ⟨hh, hA, hacc⟩ := hinv.cells c hc
    have hA2 := hA.2.1
    refine ⟨hfrA.wordAt hh (by omega) (fun x x1 x2 hx => hcell c hc x hx ⟨x1, by omega⟩), hA,
      fun i hi => ?_⟩
    rw [hfrA.readable, hfrA.writable]; exact hacc i hi
  · refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub1) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) (by show 24 + 8 * j < 2 ^ 64; omega)) hload) ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hinc rfl
      (inc_returns hinc hstepA) ?_ (by omega)
    refine star_assign hfn rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) ?_
    exact .refl _

/-- The second half of a turn of the boxed `toList`: a cell from `allocCell` holding element `j`
in front of the list so far. -/
private theorem toList_boxed_cell {P : Program} {fn cellFn : FunId} {t : Fns}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t .boxed cellFn nilW))
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass)
    {ctx base bump limit : Word} {lists : Nat → List Word}
    {a : Word} {span : Nat} {xs : List Word}
    (haA : SrcApart ctx base bump limit lists a span)
    {j : Nat} {acc : Word} {cs : List Word} {M m : Memory} {bj : Word} {lj : Nat → List Word}
    {e : Env} (hj : j < xs.length)
    (hinv : ToListInvB M m ctx base bump limit lists a span xs cls hdr (j + 1) acc cs bj lj)
    (hav : 0 < cellAvail lj bj limit cls)
    (h3 : e[3]? = some acc) (h4 : e[4]? = some (UInt64.ofNat j)) (h7 : e[7]? = some xs[j]) :
    ∃ c m' bj' lj',
      ToListInvB M m' ctx base bump limit lists a span xs cls hdr j c (c :: cs) bj' lj' ∧
      cellAvail lj' bj' limit cls + 1 = cellAvail lj bj limit cls ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk m ctx ({ fn, label := 2, pos := 4, env := e } :: rest)) 2
        (State.mk m' ctx
          ({ fn, label := 1, pos := 0,
             env := ((e.insert 8 c).insert 2 (UInt64.ofNat j)).insert 3 c } :: rest)) := by
  have h24 := classBytes_ge_24'' hlo hhi
  have hsrc := hinv.src
  -- the cell
  obtain ⟨c, m1, bj', lj', hret, hD⟩ := allocCell_returns hcf hinv.alloc hlo hhi hav
  have hcfit := hD.fit
  have h8 : (c + 8).toNat = c.toNat + 8 := addr_toNat (a := c) (i := 8) (by omega)
  have h16 : (c + 16).toNat = c.toNat + 16 := addr_toNat (a := c) (i := 16) (by omega)
  have hoff8 : ∀ i, i < 8 → c + 8 + UInt64.ofNat i = c + UInt64.ofNat (8 + i) := by
    intro i hi
    apply UInt64.toNat_inj.mp
    rw [addr_toNat (by rw [h8]; omega), h8, addr_toNat (by omega)]; omega
  have hoff16 : ∀ i, i < 8 → c + 16 + UInt64.ofNat i = c + UInt64.ofNat (16 + i) := by
    intro i hi
    apply UInt64.toNat_inj.mp
    rw [addr_toNat (by rw [h16]; omega), h16, addr_toNat (by omega)]; omega
  have hw1 : m1.write? .w64 (c + 8) xs[j] = .ok (m1.write .w64 (c + 8) xs[j]) :=
    write?_ok_of_access (off := 8) (n := classBytes cls) (base := c) _
      (fun i hi => (hD.access i hi).2) (by omega) (by simp [X86.Width.bytes]; omega)
  let m2 := m1.write .w64 (c + 8) xs[j]
  have hw2 : m2.write? .w64 (c + 16) acc = .ok (m2.write .w64 (c + 16) acc) :=
    write?_ok_of_access (off := 16) (n := classBytes cls) (base := c) _
      (fun i hi => by simpa [m2, Memory.write] using (hD.access i hi).2) (by omega)
      (by simp [X86.Width.bytes]; omega)
  let m3 := m2.write .w64 (c + 16) acc
  have f2 := MemFrame.write m1 .w64 (c + 8) xs[j] (by rw [h8]; simp [X86.Width.bytes]; omega)
  have f3 := MemFrame.write m2 .w64 (c + 16) acc (by rw [h16]; simp [X86.Width.bytes]; omega)
  have G2 : MemFrame m1 m3 (fun x => c.toNat + 8 ≤ x ∧ x < c.toNat + 24) :=
    (f2.mono (fun x hx => by unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx; omega)).trans
      (f3.mono (fun x hx => by unfold Span at hx; rw [h16] at hx; simp [X86.Width.bytes] at hx; omega))
  have G : MemFrame m1 m3 (CellBytes c cls) := G2.mono (fun x hx => ⟨by omega, by omega⟩)
  have hF : MemFrame m m3 (fun x => AllocBytes ctx lj x ∨ CellBytes c cls x) :=
    (hD.frame.mono (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx.1, by omega⟩)).trans (G.mono (fun x hx => Or.inr hx))
  -- the cells built before are apart from the new one and from the allocator
  have hold : ∀ c' ∈ cs, ∀ x, c'.toNat ≤ x → x < c'.toNat + classBytes cls →
      ¬ (AllocBytes ctx lj x ∨ CellBytes c cls x) := by
    intro c' hc' x h1 h2 hx
    obtain ⟨_, hA', _⟩ := hinv.cells c' hc'
    rcases hx with hx | hx
    · exact hA'.not_allocBytes hinv.alloc x h1 h2 hx
    · obtain ⟨x1, x2⟩ := hx
      rcases (hD.keeps c' _ hA').2 with h | h <;> omega
  have hpremise : ∀ c'' d, Allocated base bump lists c'' d →
      c''.toNat + d ≤ c.toNat ∨ c.toNat + classBytes cls ≤ c''.toNat :=
    fun c'' d h => (hD.keeps c'' d (hinv.mono c'' d h)).2
  have hsepA := haA.fresh c (classBytes cls) hpremise hD.allocated.1
    (by have := hD.allocated.2.1; have := hD.alloc.bump_le_limit; omega)
  -- the new list
  have hcons : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hrest : ListAt m3 acc (xs.drop (j + 1)) cs :=
    hF.listAt hinv.list (fun c' hc' x h1 h2 => hold c' hc' x (by omega) (by omega))
  have hhead : WordAt m3 (c + 8) xs[j] :=
    f3.wordAt (wordAt_write64 (fun i hi => by
      have hi8 : i < 8 := by simpa using hi
      rw [hoff8 i hi8]; exact (hD.access (8 + i) (by omega)).1))
      (by rw [h8]; omega)
      (fun x x1 x2 hx => by unfold Span at hx; rw [h16] at hx; rw [h8] at x1 x2
                            simp [X86.Width.bytes] at hx; omega)
  have htail : WordAt m3 (c + 16) acc :=
    wordAt_write64 (fun i hi => by
      have hi8 : i < 8 := by simpa using hi
      rw [hoff16 i hi8]
      simpa [m2, Memory.write] using (hD.access (16 + i) (by omega)).1)
  have hlist : ListAt m3 c (xs.drop j) (c :: cs) := by
    rw [hcons]
    exact .cons (tnz_of_aligned hD.aligned) (by omega) hhead htail hrest
  have hcells : FreshCells m3 base bj' lj' cls hdr (c :: cs) := by
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · refine ⟨G2.wordAt hD.header (by omega) (fun x x1 x2 hx => by omega), hD.allocated,
        fun i hi => ?_⟩
      rw [G.readable, G.writable]; exact hD.access i hi
    · obtain ⟨hh', hA', hacc'⟩ := hinv.cells c' hc'
      have hA2 := hA'.2.1
      have hbl' := hinv.alloc.bump_le_limit
      have hlf' := hinv.alloc.limit_fit
      refine ⟨hF.wordAt hh' (by omega) (fun x x1 x2 => hold c' hc' x x1 (by omega)),
        (hD.keeps c' _ hA').1, fun i hi => ?_⟩
      rw [hF.readable, hF.writable]; exact hacc' i hi
  refine ⟨c, m3, bj', lj', ⟨hD.alloc.frame G (fun x hx =>
      hD.allocated.not_allocBytes hD.alloc x hx.1 hx.2),
    fun c'' d h => (hD.keeps c'' d (hinv.mono c'' d h)).1,
    fun c'' b hb => hinv.sub c'' b (hD.sub c'' b hb), hlist, hcells, ?older, ?apart, ?src, ?frm⟩,
    hD.avail, fun rest => ?run⟩
  case run =>
    refine star_call1_eq (c' := 1) hfn rfl (by body_pos) rfl (evalArgs_nil _) hcf rfl hret ?_
      (by omega)
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw1 ?_
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_16 (by env_lookup)) (by arg_eval)
      hw2 ?_
    exact star_jump_back hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl (.refl _)
  case older =>
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hpremise
    · exact hinv.older c' hc'
  case apart =>
    refine List.pairwise_cons.mpr ⟨fun c' hc' => ?_, hinv.apart⟩
    obtain ⟨_, hA', _⟩ := hinv.cells c' hc'
    rcases (hD.keeps c' _ hA').2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  case src =>
    exact hF.runSrc hsrc (fun x x1 x2 hx => by
      rcases hx with hx | hx
      · exact haA.not_alloc x (by omega) x2 (allocBytes_sub hinv.sub x hx)
      · obtain ⟨y1, y2⟩ := hx; rcases hsepA with h | h <;> omega)
  case frm =>
    refine (hinv.incs.mono (fun y hy => ?_)).trans (hF.mono (fun y hy => ?_))
    · rcases hy with hy | ⟨c', hc', hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hy⟩
    · rcases hy with hy | hy
      · exact Or.inl (allocBytes_sub hinv.sub y hy)
      · exact Or.inr ⟨c, List.mem_cons_self, hy⟩

private theorem take_reverse_succ {xs R : List Word} {j q : Nat} (hj : j < xs.length) :
    (xs.take (j + 1)).reverse.take (q + 1) ++ R = xs[j] :: ((xs.take j).reverse.take q ++ R) := by
  have h1 : (xs.take (j + 1)).reverse = xs[j] :: (xs.take j).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp
  rw [h1]; simp

/-- `q` turns of the boxed `toList`'s loop; the increments they make are the first `q` of the
elements below `j`, last first. -/
private theorem toList_boxed_steps {P : Program} {fn cellFn : FunId} {t : Fns}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t .boxed cellFn nilW))
    (hinc : P.funcs[t.inc]? = some IxCC.Rt.Rc.Procs.inc)
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass)
    {ctx base bump limit : Word} {lists : Nat → List Word}
    {a : Word} {span : Nat} {xs : List Word}
    (haA : SrcApart ctx base bump limit lists a span) {memI : Memory} :
    ∀ (q j : Nat) (acc : Word) (cs : List Word) (M m : Memory) (bj : Word)
      (lj : Nat → List Word) (e : Env) (R : List Word),
      q ≤ j → j ≤ xs.length → q ≤ cellAvail lj bj limit cls →
      IncAll M ((xs.take j).reverse.take q ++ R) memI →
      (∀ y ∈ (xs.take j).reverse.take q, Cond.holds .tnz .w64 y 1 = false →
        y.toNat + 8 ≤ 2 ^ 64) →
      (∀ y ∈ (xs.take j).reverse.take q, Cond.holds .tnz .w64 y 1 = false →
        SrcApart ctx base bump limit lists (y + 4) 4) →
      (∀ x, CountWords ((xs.take j).reverse.take q) x →
        ¬ (a.toNat + 8 ≤ x ∧ x < a.toNat + span)) →
      ToListInvB M m ctx base bump limit lists a span xs cls hdr j acc cs bj lj →
      e[0]? = some a → e[2]? = some (UInt64.ofNat j) → e[3]? = some acc →
      ∃ acc' cs' M' m' bj' lj' e', IncAll M' R memI ∧
        ToListInvB M' m' ctx base bump limit lists a span xs cls hdr (j - q) acc' cs' bj' lj' ∧
        cellAvail lj' bj' limit cls + q = cellAvail lj bj limit cls ∧
        e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat (j - q)) ∧ e'[3]? = some acc' ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) (3 * q)
          (State.mk m' ctx ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  intro q
  induction q with
  | zero =>
    intro j acc cs M m bj lj e R _ _ _ hI _ _ _ hinv h0 h2 h3
    refine ⟨acc, cs, M, m, bj, lj, e, by simpa using hI, by simpa using hinv, by simp, h0,
      by simpa using h2, h3, fun rest => .refl _⟩
  | succ q ih =>
    intro j acc cs M m bj lj e R hq hj hav hI hP hH hC hinv h0 h2 h3
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hjx : j' < xs.length := by omega
    rw [take_reverse_succ hjx] at hI
    have hL := take_reverse_succ (R := []) (q := q) hjx
    simp only [List.append_nil] at hL
    rw [hL] at hP hH hC
    cases hI with
    | cons hstep hI' =>
    rename_i M1
    have hpj := hP xs[j'] List.mem_cons_self
    have hhj := hH xs[j'] List.mem_cons_self
    have hcj : ∀ x, CountWords [xs[j']] x → ¬ (a.toNat + 8 ≤ x ∧ x < a.toNat + span) :=
      fun x hx => hC x (CountWords.mono (fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self) hx)
    obtain ⟨m1, hinv1, hrun1⟩ :=
      toList_boxed_inc hfn hinc hlo hhi hjx hpj hhj hcj hinv hstep h0 h2
    obtain ⟨c, m2, bj1, lj1, hinv2, hav2, hrun2⟩ :=
      toList_boxed_cell (e := ((e.insert 4 (UInt64.ofNat j')).insert 5 xs[j']).insert 7 xs[j'])
        hfn hcf hlo hhi haA hjx hinv1 (by omega) (by env_lookup) (by env_lookup) (by env_lookup)
    obtain ⟨acc', cs', M', m', bj', lj', e', hI'', hinv', hav', h0', h2', h3', hrun⟩ :=
      ih j' c (c :: cs) M1 m2 bj1 lj1
        ((((((e.insert 4 (UInt64.ofNat j')).insert 5 xs[j']).insert 7 xs[j']).insert 8 c).insert 2
          (UInt64.ofNat j')).insert 3 c) R (by omega) (by omega) (by omega) hI'
        (fun y hy => hP y (List.mem_cons_of_mem _ hy))
        (fun y hy => hH y (List.mem_cons_of_mem _ hy))
        (fun x hx => hC x (CountWords.mono (fun y hy => List.mem_cons_of_mem _ hy) hx))
        hinv2 (by env_lookup) (by env_lookup) (by env_lookup)
    refine ⟨acc', cs', M', m', bj', lj', e', hI'', by rwa [show j' + 1 - (q + 1) = j' - q by omega],
      by omega, h0', by rwa [show j' + 1 - (q + 1) = j' - q by omega], h3', fun rest => ?_⟩
    exact star_cast ((hrun1 rest).trans ((hrun2 rest).trans (hrun rest))) (by omega)

/-- **`toList`, boxed**: a fresh list of the array's elements in fresh `cons` cells from
`allocCell`, each element incremented (from the last to the first: `IncAll` over the reversed
elements); the array is read, not released. Memory after it is the increments' memory changed
only in the allocator's bytes and the fresh cells. -/
theorem toList_boxed {P : Program} {fn cellFn : FunId} {t : Fns}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t .boxed cellFn nilW))
    (hinc : P.funcs[t.inc]? = some IxCC.Rt.Rc.Procs.inc)
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (hnil : Cond.holds .tnz .w64 nilW 1 = true)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {span : Nat} {xs : List Word} (ha : RunSrc mem a span .boxed xs)
    (haA : SrcApart ctx base bump limit lists a span)
    (havail : xs.length ≤ cellAvail lists bump limit cls) {memI : Memory}
    (hincs : IncAll mem xs.reverse memI)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hhd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false →
      SrcApart ctx base bump limit lists (y + 4) 4)
    (hcw : ∀ x, CountWords xs x → ¬ (a.toNat + 8 ≤ x ∧ x < a.toNat + span)) :
    ∃ r cells mem' bump' lists',
      Returns1 P fn (toListEnv a) mem ctx (3 * xs.length) r mem' ∧
      ListAt mem' r xs cells ∧
      FreshCells mem' base bump' lists' cls hdr cells ∧
      cells.Pairwise (CellApart cls) ∧
      (∀ c ∈ cells, ∀ c' d, Allocated base bump lists c' d →
        c'.toNat + d ≤ c.toNat ∨ c.toNat + classBytes cls ≤ c'.toNat) ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      (∀ c d, Allocated base bump lists c d → Allocated base bump' lists' c d) ∧
      cellAvail lists' bump' limit cls + xs.length = cellAvail lists bump limit cls ∧
      RunSrc mem' a span .boxed xs ∧
      MemFrame memI mem' (fun y => AllocBytes ctx lists y ∨ ∃ c ∈ cells, CellBytes c cls y) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ (∃ c ∈ cells, CellBytes c cls y) ∨
        CountWords xs y) := by
  have hlen := ha.len_lt
  have hinv0 : ToListInvB mem mem ctx base bump limit lists a span xs cls hdr xs.length nilW []
      bump lists :=
    ⟨halloc, fun _ _ h => h, fun _ _ h => h, by rw [List.drop_length]; exact .nil hnil,
      fun c hc => by simp at hc, fun c hc => by simp at hc, List.Pairwise.nil, ha,
      MemFrame.refl _ _⟩
  have hL : (xs.take xs.length).reverse.take xs.length = xs.reverse := by
    rw [List.take_length, List.take_of_length_le (by simp)]
  have hmem : ∀ y, y ∈ (xs.take xs.length).reverse.take xs.length → y ∈ xs := by
    intro y hy; rw [hL] at hy; exact List.mem_reverse.mp hy
  obtain ⟨r, cs, M', m', bj', lj', e', hI', hinv, hav', h0', h2', h3', hrun⟩ :=
    toList_boxed_steps hfn hinc hcf hlo hhi haA (memI := memI) xs.length xs.length nilW [] mem mem
      bump lists ((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
        (UInt64.ofNat xs.length)).insert 3 nilW) []
      (Nat.le_refl _) (Nat.le_refl _) havail (by rw [hL, List.append_nil]; exact hincs)
      (fun y hy => hptr y (hmem y hy)) (fun y hy => hhd y (hmem y hy))
      (fun x hx => hcw x (CountWords.mono hmem hx)) hinv0
      (by env_lookup) (by env_lookup) (by env_lookup)
  have hMe : M' = memI := by cases hI'; rfl
  rw [hMe] at hinv
  rw [Nat.sub_self] at hinv h2'
  have hlist := hinv.list
  rw [List.drop_zero] at hlist
  have hfrI : MemFrame mem memI (CountWords xs) :=
    (hincs.frame (fun y hy hp => hptr y (List.mem_reverse.mp hy) hp)).mono
      (fun x hx => CountWords.mono (fun y hy => List.mem_reverse.mp hy) hx)
  refine ⟨r, cs, m', bj', lj', ?_, hlist, hinv.cells, hinv.apart, hinv.older, hinv.alloc, hinv.mono,
    hav', hinv.src, hinv.incs,
    (hfrI.mono (fun x hx => Or.inr (Or.inr hx))).trans (hinv.incs.mono (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)))⟩
  refine returns1_of_star (lbl := 3) (env' := e') hfn rfl rfl (by arg_eval) (fun rest => ?_)
  unfold toListEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    (wordAt_load64 ha.size_word)) ?_
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
  refine star_cast ((hrun rest).trans (c' := 0) ?_) (by omega)
  exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
    (evalArgs_nil _) rfl rfl (.refl _)

/-- **`toList`, boxed, refused**: the cells run out (`a` available) before the array does. The
turns that complete increment the last `a` elements and the refusing turn one more, before its
cell is refused: the hypotheses are over those `a + 1` elements only. -/
theorem toList_boxed_refuses {P : Program} {fn cellFn : FunId} {t : Fns}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t .boxed cellFn nilW))
    (hinc : P.funcs[t.inc]? = some IxCC.Rt.Rc.Procs.inc)
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (hnil : Cond.holds .tnz .w64 nilW 1 = true)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {span : Nat} {xs : List Word} (ha : RunSrc mem a span .boxed xs)
    (haA : SrcApart ctx base bump limit lists a span)
    (hno : cellAvail lists bump limit cls < xs.length) {memI : Memory}
    (hincs : IncAll mem (xs.reverse.take (cellAvail lists bump limit cls + 1)) memI)
    (hptr : ∀ y ∈ xs.reverse.take (cellAvail lists bump limit cls + 1),
      Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hhd : ∀ y ∈ xs.reverse.take (cellAvail lists bump limit cls + 1),
      Cond.holds .tnz .w64 y 1 = false → SrcApart ctx base bump limit lists (y + 4) 4)
    (hcw : ∀ x, CountWords (xs.reverse.take (cellAvail lists bump limit cls + 1)) x →
      ¬ (a.toNat + 8 ≤ x ∧ x < a.toNat + span))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := toListEnv a } :: rest))
      (clock + 3 * cellAvail lists bump limit cls + 2) (.resource .heap) := by
  have hlen := ha.len_lt
  have hinv0 : ToListInvB mem mem ctx base bump limit lists a span xs cls hdr xs.length nilW []
      bump lists :=
    ⟨halloc, fun _ _ h => h, fun _ _ h => h, by rw [List.drop_length]; exact .nil hnil,
      fun c hc => by simp at hc, fun c hc => by simp at hc, List.Pairwise.nil, ha,
      MemFrame.refl _ _⟩
  generalize hA : cellAvail lists bump limit cls = A at *
  obtain ⟨p, hp⟩ : ∃ p, xs.length - A = p + 1 := ⟨xs.length - A - 1, by omega⟩
  have hpx : p < xs.length := by omega
  have hsplit : xs.reverse.take (A + 1) = xs.reverse.take A ++ [xs[p]] := by
    have hidx : xs.length - 1 - A = p := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
    simp [hidx]
  have hL : (xs.take xs.length).reverse.take A = xs.reverse.take A := by rw [List.take_length]
  have hsub : ∀ y, y ∈ (xs.take xs.length).reverse.take A → y ∈ xs.reverse.take (A + 1) := by
    intro y hy; rw [hL] at hy; rw [hsplit]; exact List.mem_append_left _ hy
  have hpin : xs[p] ∈ xs.reverse.take (A + 1) := by rw [hsplit]; simp
  obtain ⟨r, cs, M', m', bj', lj', e', hI', hinv, hav', h0', h2', h3', hrun⟩ :=
    toList_boxed_steps hfn hinc hcf hlo hhi haA (memI := memI) A xs.length nilW [] mem mem bump
      lists ((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
        (UInt64.ofNat xs.length)).insert 3 nilW) [xs[p]]
      (by omega) (Nat.le_refl _) (by omega) (by rw [hL, ← hsplit]; exact hincs)
      (fun y hy => hptr y (hsub y hy)) (fun y hy => hhd y (hsub y hy))
      (fun x hx => hcw x (CountWords.mono hsub hx)) hinv0
      (by env_lookup) (by env_lookup) (by env_lookup)
  rw [hp] at hinv h2'
  have hav0 : cellAvail lj' bj' limit cls = 0 := by omega
  cases hI' with
  | cons hstep _ =>
  have hcj : ∀ x, CountWords [xs[p]] x → ¬ (a.toNat + 8 ≤ x ∧ x < a.toNat + span) :=
    fun x hx => hcw x (CountWords.mono (fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hpin) hx)
  obtain ⟨m1, hinv1, hrun1⟩ := toList_boxed_inc hfn hinc hlo hhi hpx (hptr _ hpin) (hhd _ hpin)
    hcj hinv hstep h0' h2'
  rw [show clock + 3 * A + 2 = (clock + 1) + (3 * A + 1) by omega]
  refine Sem.Reaches.star (c := 3 * A + 1) (k := clock + 1)
    (s' := State.mk m1 ctx
      ({ fn, label := 2, pos := 4,
         env := ((e'.insert 4 (UInt64.ofNat p)).insert 5 xs[p]).insert 7 xs[p] } :: rest))
    ?pre ?post
  case pre =>
    unfold toListEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      (wordAt_load64 ha.size_word)) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact star_cast ((hrun rest).trans (hrun1 rest)) rfl
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs_nil _) hcf rfl
      (allocCell_refuses hcf hinv1.alloc hlo hhi hav0 _ clock)

end IxCC.Rt.Rc.Array
