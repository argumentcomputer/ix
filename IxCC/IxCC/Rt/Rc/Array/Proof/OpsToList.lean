import IxCC.Rt.Rc.Array.Proof.OpsList

/-! # `allocCell` and `toList`, specified (packed arrays)

`allocCell cls hdr` hands out one cell of class `cls` (from its free list, else the bump pointer)
with its header word `hdr`: `allocCell_returns` (the allocator after it, the cell, and one cell
fewer available: `cellAvail`), `allocCell_refuses` (none available: the heap failure).

`toList t (.packed w) cellFn nilW` builds the list of an array's elements from the last to the
first, one `cons` cell from `allocCell` per element, each head the immediate `boxImm x`. An element
of `2⁶³` or more has no immediate on the counted route (a 64-bit element, `UInt64`): the
procedure checks each element and stops with `natOverflow`, the outcome of the runtime's failed
retag; `RunSrc.lt63_of_narrow` discharges the check for the narrower widths:

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `allocCell cls hdr` | free list or bump | `allocCell_returns` | `0` |
| `allocCell cls hdr` | refused | `allocCell_refuses` | — |
| `toList (.packed w)` | the loop | `toList_packed` | `2n` |
| `toList (.packed w)` | refused | `toList_refuses` | clock `2a + 1` (`a` cells available) |
| `toList (.packed w)` | an element without an immediate | `toList_overflows` | clock `2(n − 1 − p)` |

The array is read (`RunSrc`) and lies apart from the allocator (`SrcApart`). The cells are
pairwise apart, apart from every cell allocated before, each holds the header and is
allocated. A class below `minArrayClass` (fewer than three words) is not covered: a `cons` cell
has three. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount maxCellWords)
open IxCC.Rt.Rc.Procs (v i to cellAddr freeHeadAddress bumpAddress)
open IxCC.X86 (Memory)
open Ops

/-! ## `allocCell` -/

/-- The cells of class `cls` the allocator can still hand out: its free cells and the room below
the limit. -/
def cellAvail (lists : Nat → List Word) (bump limit : Word) (cls : Nat) : Nat :=
  (lists cls).length + (limit.toNat - bump.toNat) / classBytes cls

/-- What `allocCell` leaves: the allocator after it, the cell with its header, one cell fewer
available, and everything else kept. -/
structure CellDone (mem mem' : Memory) (ctx base bump limit : Word) (lists : Nat → List Word)
    (cls : Nat) (hdr : Word) (addr bump' : Word) (lists' : Nat → List Word) : Prop where
  alloc : ArrayAllocator mem' ctx base bump' limit lists'
  header : WordAt mem' addr hdr
  access : ∀ j < classBytes cls,
    mem'.readable (addr + UInt64.ofNat j) = true ∧ mem'.writable (addr + UInt64.ofNat j) = true
  aligned : addr.toNat % 8 = 0
  nonzero : addr ≠ 0
  fit : addr.toNat + classBytes cls < 2 ^ 63
  allocated : Allocated base bump' lists' addr (classBytes cls)
  keeps : ∀ a n, Allocated base bump lists a n →
    Allocated base bump' lists' a n ∧ (a.toNat + n ≤ addr.toNat ∨ addr.toNat + classBytes cls ≤ a.toNat)
  frame : MemFrame mem mem' (fun x => AllocBytes ctx lists x ∨ (addr.toNat ≤ x ∧ x < addr.toNat + 8))
  avail : cellAvail lists' bump' limit cls + 1 = cellAvail lists bump limit cls
  sub : ∀ c a, a ∈ lists' c → a ∈ lists c
  step : AllocStep bump lists cls addr bump' lists'

private theorem classBytes_ge_24' {cls : Nat} (hlo : minArrayClass ≤ cls) (hhi : cls ≤ maxClass) :
    24 ≤ classBytes cls := by
  have := classWords_ge_three hlo hhi; unfold classBytes; omega

/-- The header store into an allocated cell. -/
private theorem header_store {m : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    {cls : Nat} (hlo : minArrayClass ≤ cls) (hhi : cls ≤ maxClass)
    (hal : ArrayAllocator m ctx base bump limit lists) {addr : Word}
    (hA : Allocated base bump lists addr (classBytes cls)) (hdr : Word) :
    m.write? .w64 addr hdr = .ok (m.write .w64 addr hdr) ∧
    ArrayAllocator (m.write .w64 addr hdr) ctx base bump limit lists ∧
    WordAt (m.write .w64 addr hdr) addr hdr ∧
    (∀ j < classBytes cls, (m.write .w64 addr hdr).readable (addr + UInt64.ofNat j) = true ∧
      (m.write .w64 addr hdr).writable (addr + UInt64.ofNat j) = true) ∧
    MemFrame m (m.write .w64 addr hdr) (fun x => addr.toNat ≤ x ∧ x < addr.toNat + 8) := by
  have h24 := classBytes_ge_24' hlo hhi
  have hbl := hal.bump_le_limit
  have hlf := hal.limit_fit
  have hA1 := hA.1
  have hA2 := hA.2.1
  have hacc : ∀ j < classBytes cls, m.readable (addr + UInt64.ofNat j) = true ∧
      m.writable (addr + UInt64.ofNat j) = true := by
    intro j hj
    have hja : (addr + UInt64.ofNat j).toNat = addr.toNat + j := addr_toNat (by omega)
    exact hal.arena_access _ (by omega) (by omega)
  have hw : m.write? .w64 addr hdr = .ok (m.write .w64 addr hdr) :=
    write?_ok (fun j hj => (hacc j (by simp [X86.Width.bytes] at hj; omega)).2)
  have hfw := MemFrame.write m .w64 addr hdr (by simp [X86.Width.bytes]; omega)
  refine ⟨hw, hal.frame hfw (fun x hx => ?_), wordAt_write64 (fun j hj => (hacc j (by omega)).1),
    fun j hj => by simpa [Memory.write] using hacc j hj, hfw.mono (fun x hx => ?_)⟩
  · unfold Span at hx; simp [X86.Width.bytes] at hx
    exact hA.not_allocBytes hal x (by omega) (by omega)
  · unfold Span at hx; simp [X86.Width.bytes] at hx; exact ⟨by omega, by omega⟩

/-- **A cell.** With a cell of class `cls` available, `allocCell` returns one, in no charge. -/
theorem allocCell_returns {P : Program} {fn : FunId} {cls : Nat} {hdr : Word}
    (hfn : P.funcs[fn]? = some (allocCell cls hdr))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (havail : 0 < cellAvail lists bump limit cls) :
    ∃ addr mem' bump' lists', Returns1 P fn ({} : Env) mem ctx 0 addr mem' ∧
      CellDone mem mem' ctx base bump limit lists cls hdr addr bump' lists' := by
  have hc1 : 1 ≤ cls := by unfold minArrayClass at hlo; omega
  have hcb := halloc.context_before
  have hcf' := halloc.context_fit
  have hcl := halloc.context_lower
  have hlf := halloc.limit_fit
  have hbl := halloc.bump_le_limit
  have hbb := halloc.base_le_bump
  have h24 := classBytes_ge_24' hlo hhi
  have hcwm := IxCC.Rt.Rc.classWords_le_max hhi
  have hmax : maxCellWords = 2 ^ 26 := IxCC.Rt.Rc.maxCellWords_eq
  have hcbytes : classBytes cls = 8 * classWords cls := rfl
  have hhn := halloc.freeHead_toNat hhi
  have hhead := wordAt_load64 (halloc.free_heads _ hc1 hhi)
  have hmc : maxClass = 71 := rfl
  cases hlist : lists cls with
  | cons a tail =>
    rw [hlist, List.headD_cons] at hhead
    have hin := halloc.free_in_arena _ a (by rw [hlist]; exact List.mem_cons_self)
    obtain ⟨hwh, halloc1, hdisj⟩ := halloc.pop_free_head hlo hhi hlist
    have hchain := halloc.free_chains cls
    rw [hlist] at hchain
    have hmem_old : ∀ c b, b ∈ (fun c => if c = cls then tail else lists c) c → b ∈ lists c := by
      intro c b hb
      by_cases hce : c = cls
      · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa using hb)
      · simpa [hce] using hb
    have hA : Allocated base bump (fun c => if c = cls then tail else lists c) a (classBytes cls) :=
      ⟨hin.1, hin.2.1, fun c b hb => hdisj c b hb⟩
    have hfr1 : MemFrame mem (mem.write .w64 (freeHeadAddress ctx (UInt64.ofNat cls))
        (tail.headD 0)) (fun x => AllocBytes ctx lists x) :=
      (MemFrame.write mem .w64 _ _ (by simp [X86.Width.bytes]; omega)).mono
        (fun x hx => by
          unfold Span at hx; simp [X86.Width.bytes] at hx
          exact Or.inl ⟨by omega, by omega⟩)
    obtain ⟨hw2, hal2, hhdr, hacc2, hfr2⟩ := header_store hlo hhi halloc1 hA hdr
    refine ⟨a, _, bump, _, ?_, ⟨hal2, hhdr, hacc2, hin.2.2.1, hin.2.2.2, by omega, hA, ?_, ?_, ?_,
      hmem_old, Or.inl ⟨by simp [hlist], fun c hc => by simp [hc], rfl⟩⟩⟩
    · have hne0 : Cond.holds .eq .w64 a (UInt64.ofNat 0) = false := by
        rw [cond_eq_w64]; exact beq_false_of_ne hin.2.2.2
      refine returns1_of_star (lbl := 5) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
      case run =>
        refine star_assign hfn rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) ?_
        refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (headAt_eval (by env_lookup))
          hhead) ?_
        refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne0
          (evalArgs_nil _) rfl rfl ?_
        refine star_assign hfn rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr0_eval (by env_lookup)) (wordAt_load64 hchain.1)) ?_
        refine star_store hfn rfl (by body_pos) rfl (headAt_eval (by env_lookup)) (by arg_eval)
          hwh ?_
        refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
        refine star_store hfn rfl (by body_pos) rfl (cellAddr0_eval (by env_lookup)) (by arg_eval)
          hw2 ?_
        exact .refl _
      case ha => arg_eval
    · intro b m hb
      refine ⟨⟨hb.1, hb.2.1, fun c d hd => hb.2.2 c d (hmem_old c d hd)⟩, ?_⟩
      rcases hb.2.2 cls a (by rw [hlist]; exact List.mem_cons_self) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · exact (hfr1.mono (fun x hx => Or.inl hx)).trans (hfr2.mono (fun x hx => Or.inr hx))
    · unfold cellAvail; simp [hlist] <;> omega
  | nil =>
    rw [hlist, List.headD_nil] at hhead
    have hroom' : bump.toNat + classBytes cls ≤ limit.toNat := by
      unfold cellAvail at havail; rw [hlist, List.length_nil, Nat.zero_add] at havail
      by_cases hc : bump.toNat + classBytes cls ≤ limit.toNat
      · exact hc
      · rw [Nat.div_eq_of_lt (by omega)] at havail; omega
    obtain ⟨hwb, halloc1, _⟩ := halloc.advance_bump (cls := cls) hroom'
    have hbn' : (bump + UInt64.ofNat (classBytes cls)).toNat = bump.toNat + classBytes cls :=
      addr_toNat (by omega)
    have hA : Allocated base (bump + UInt64.ofNat (classBytes cls)) lists bump (classBytes cls) :=
      ⟨hbb, by rw [hbn']; exact Nat.le_refl _, fun c b hb => by
        have := halloc.free_in_arena c b hb; exact Or.inl (by omega)⟩
    have hnz : bump ≠ 0 := fun h => by rw [h] at hbb; simp at hbb; omega
    have hbn := halloc.bump_toNat
    have hfr1 : MemFrame mem (mem.write .w64 (bumpAddress ctx)
        (bump + UInt64.ofNat (classBytes cls))) (fun x => AllocBytes ctx lists x) :=
      (MemFrame.write mem .w64 _ _ (by simp [X86.Width.bytes]; omega)).mono
        (fun x hx => by
          unfold Span at hx; simp [X86.Width.bytes] at hx
          exact Or.inl ⟨by omega, by omega⟩)
    obtain ⟨hw2, hal2, hhdr, hacc2, hfr2⟩ := header_store hlo hhi halloc1 hA hdr
    refine ⟨bump, _, _, lists, ?_, ⟨hal2, hhdr, hacc2, halloc.bump_aligned, hnz, by omega, hA, ?_, ?_,
      ?_, fun c b hb => hb, Or.inr ⟨hlist, rfl, rfl, rfl⟩⟩⟩
    · have hcbw : (UInt64.ofNat (classBytes cls)).toNat = classBytes cls :=
        u64_toNat_ofNat_lt (by omega)
      have hule : Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = true := by
        rw [cond_ule_w64, hbn']; exact decide_eq_true hroom'
      refine returns1_of_star (lbl := 5) (env' := ?env2) hfn rfl rfl ?ha2 (fun rest => ?run2)
      case run2 =>
        refine star_assign hfn rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) ?_
        refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (headAt_eval (by env_lookup))
          hhead) ?_
        refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
          (evalArgs_nil _) rfl rfl ?_
        refine star_assign hfn rfl (by body_pos) rfl
          (rhs_load_eval (ctxAddr_eval_bump _ _) (wordAt_load64 halloc.bump_word)) ?_
        refine star_assign hfn rfl (by body_pos) rfl
          (rhs_load_eval (ctxAddr_eval_limit _ _) (wordAt_load64 halloc.limit_word)) ?_
        refine star_brOvf_ok_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
          (ovf_addC_ok (by rw [hcbw]; omega)) (evalArgs_nil _) rfl rfl ?_
        refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hule
          (evalArgs_nil _) rfl rfl ?_
        refine star_store hfn rfl (by body_pos) rfl (ctxAddr_eval_bump _ _) (by arg_eval) hwb ?_
        refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
        refine star_store hfn rfl (by body_pos) rfl (cellAddr0_eval (by env_lookup)) (by arg_eval)
          hw2 ?_
        exact .refl _
      case ha2 => arg_eval
    · intro b m hb
      exact ⟨⟨hb.1, by rw [hbn']; have := hb.2.1; omega, hb.2.2⟩, Or.inl hb.2.1⟩
    · exact (hfr1.mono (fun x hx => Or.inl hx)).trans (hfr2.mono (fun x hx => Or.inr hx))
    · unfold cellAvail
      rw [hlist, List.length_nil, Nat.zero_add, Nat.zero_add, hbn',
        show limit.toNat - (bump.toNat + classBytes cls) =
          limit.toNat - bump.toNat - classBytes cls by omega]
      exact (Nat.div_eq_sub_div (a := limit.toNat - bump.toNat) (b := classBytes cls) (by omega)
        (by omega)).symm

/-- **Refusal.** No cell of class `cls` available: the heap failure, at any clock. -/
theorem allocCell_refuses {P : Program} {fn : FunId} {cls : Nat} {hdr : Word}
    (hfn : P.funcs[fn]? = some (allocCell cls hdr))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (hno : cellAvail lists bump limit cls = 0) (rest : List Frame)
    (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := {} } :: rest))
      clock (.resource .heap) := by
  have hc1 : 1 ≤ cls := by unfold minArrayClass at hlo; omega
  have hlf := halloc.limit_fit
  have hbl := halloc.bump_le_limit
  have h24 := classBytes_ge_24' hlo hhi
  have hcwm := IxCC.Rt.Rc.classWords_le_max hhi
  have hmax : maxCellWords = 2 ^ 26 := IxCC.Rt.Rc.maxCellWords_eq
  have hcbytes : classBytes cls = 8 * classWords cls := rfl
  unfold cellAvail at hno
  have hlen0 : (lists cls).length = 0 := by
    generalize (limit.toNat - bump.toNat) / classBytes cls = q at hno; omega
  have hlist : lists cls = [] := List.eq_nil_of_length_eq_zero hlen0
  have hlt : limit.toNat < bump.toNat + classBytes cls := by
    by_cases hc : limit.toNat < bump.toNat + classBytes cls
    · exact hc
    · have := Nat.div_pos (show classBytes cls ≤ limit.toNat - bump.toNat by omega) (by omega)
      omega
  have hhead := wordAt_load64 (halloc.free_heads _ hc1 hhi)
  rw [hlist, List.headD_nil] at hhead
  have hcbw : (UInt64.ofNat (classBytes cls)).toNat = classBytes cls := u64_toNat_ofNat_lt (by omega)
  have hbn' : (bump + UInt64.ofNat (classBytes cls)).toNat = bump.toNat + classBytes cls :=
    addr_toNat (by omega)
  have hule : Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = false := by
    rw [cond_ule_w64, hbn']; exact decide_eq_false (by omega)
  let E : Env := (((((({} : Env).insert 6 (UInt64.ofNat cls)).insert 0 0).insert 2 bump).insert 3
    limit).insert 4 (bump + UInt64.ofNat (classBytes cls)))
  refine Sem.Reaches.star (c := 0) (k := clock)
    (s' := State.mk mem ctx ({ fn, label := 6, pos := 0, env := E } :: rest)) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (headAt_eval (by env_lookup))
      hhead) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (ctxAddr_eval_bump _ _) (wordAt_load64 halloc.bump_word)) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (ctxAddr_eval_limit _ _) (wordAt_load64 halloc.limit_word)) ?_
    refine star_brOvf_ok_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      (ovf_addC_ok (by rw [hcbw]; omega)) (evalArgs_nil _) rfl rfl ?_
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hule
      (evalArgs_nil _) rfl rfl (.refl _)
  case post => exact reaches_fail (lbl := 6) (pos := 0) hfn rfl rfl rfl

/-! ## `toList` -/

/-- The bytes of two cells of class `cls` are apart. -/
def CellApart (cls : Nat) (c d : Word) : Prop :=
  c.toNat + classBytes cls ≤ d.toNat ∨ d.toNat + classBytes cls ≤ c.toNat

/-- Fresh cells of class `cls`: each holds the header `hdr`, is allocated, and its bytes are
readable and writable. -/
def FreshCells (m : Memory) (base bump : Word) (lists : Nat → List Word) (cls : Nat) (hdr : Word)
    (cs : List Word) : Prop :=
  ∀ c ∈ cs, WordAt m c hdr ∧ Allocated base bump lists c (classBytes cls) ∧
    (∀ j < classBytes cls,
      m.readable (c + UInt64.ofNat j) = true ∧ m.writable (c + UInt64.ofNat j) = true)

theorem allocBytes_sub {ctx : Word} {lists lists' : Nat → List Word}
    (hsub : ∀ c a, a ∈ lists' c → a ∈ lists c) : ∀ x, AllocBytes ctx lists' x → AllocBytes ctx lists x := by
  intro x hx
  rcases hx with h | ⟨c, a, ha, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, a, hsub c a ha, h1, h2⟩

theorem tnz_of_aligned {c : Word} (h : c.toNat % 8 = 0) : Cond.holds .tnz .w64 c 1 = false := by
  have hbit : (c &&& 1).toNat = 0 := by
    rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hzero : c &&& 1 = 0 := UInt64.toNat_inj.mp hbit
  simp [Cond.holds, X86.Width.truncate, X86.Width.mask, hzero]

theorem shl1_eval {x : Word} (h : x.toNat < 2 ^ 63) :
    BinOp.eval .shl .w64 x (UInt64.ofNat 1) = some (UInt64.ofNat (2 * x.toNat)) := by
  have := binOp_shl64 x.toNat 1 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega)
  rw [UInt64.ofNat_toNat, Nat.shiftLeft_eq] at this
  rw [this]; congr 2; omega

theorem maxImm_toNat : Ops.maxImm.toNat = 2 ^ 63 - 1 := by decide

/-- An element below `2⁶³` passes `toList`'s check. -/
theorem imm_check_ok {x : Word} (h : x.toNat < 2 ^ 63) :
    Cond.holds .ugt .w64 x Ops.maxImm = false := by
  rw [cond_ugt_w64, maxImm_toNat]; exact decide_eq_false (by omega)

/-- An element of `2⁶³` or more fails `toList`'s check. -/
theorem imm_check_bad {x : Word} (h : 2 ^ 63 ≤ x.toNat) :
    Cond.holds .ugt .w64 x Ops.maxImm = true := by
  rw [cond_ugt_w64, maxImm_toNat]; exact decide_eq_true (by omega)

/-- The state of `toList`'s loop with `j` elements left: the allocator, the list built so far
(the elements from `j` on) in fresh cells, the array, and memory changed only in the allocator's
bytes and the fresh cells. -/
structure ToListInv (mem m : Memory) (ctx base bump limit : Word) (lists : Nat → List Word)
    (a : Word) (span : Nat) (w : X86.Width) (xs : List Word) (cls : Nat) (hdr : Word)
    (j : Nat) (acc : Word) (cs : List Word) (bj : Word) (lj : Nat → List Word) : Prop where
  alloc : ArrayAllocator m ctx base bj limit lj
  mono : ∀ c d, Allocated base bump lists c d → Allocated base bj lj c d
  sub : ∀ c b, b ∈ lj c → b ∈ lists c
  list : ListAt m acc ((xs.drop j).map boxImm) cs
  cells : FreshCells m base bj lj cls hdr cs
  older : ∀ c ∈ cs, ∀ c' d, Allocated base bump lists c' d →
    c'.toNat + d ≤ c.toNat ∨ c.toNat + classBytes cls ≤ c'.toNat
  apart : cs.Pairwise (CellApart cls)
  src : RunSrc m a span (.packed w) xs
  frame : MemFrame mem m (fun y => AllocBytes ctx lists y ∨ ∃ c ∈ cs, CellBytes c cls y)

/-- One turn of `toList`'s loop. -/
private theorem toList_step {P : Program} {fn cellFn : FunId} {t : Fns} {w : X86.Width}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t (.packed w) cellFn nilW))
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    {a : Word} {span : Nat} {xs : List Word}
    (haA : SrcApart ctx base bump limit lists a span)
    {j : Nat} {acc : Word} {cs : List Word} {m : Memory} {bj : Word} {lj : Nat → List Word}
    {e : Env} (hj : j < xs.length) (hx63 : xs[j].toNat < 2 ^ 63)
    (hinv : ToListInv mem m ctx base bump limit lists a span w xs cls hdr (j + 1) acc cs bj lj)
    (hav : 0 < cellAvail lj bj limit cls)
    (h0 : e[0]? = some a) (h2 : e[2]? = some (UInt64.ofNat (j + 1))) (h3 : e[3]? = some acc) :
    ∃ c m' bj' lj' e',
      ToListInv mem m' ctx base bump limit lists a span w xs cls hdr j c (c :: cs) bj' lj' ∧
      cellAvail lj' bj' limit cls + 1 = cellAvail lj bj limit cls ∧
      e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat j) ∧ e'[3]? = some c ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 2
        (State.mk m' ctx ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  have h24 := classBytes_ge_24' hlo hhi
  have hsrc := hinv.src
  have hsg := hsrc.span_ge
  have hsfit := hsrc.fit
  have hlen := hsrc.len_lt
  have hbm := Nat.mul_le_mul_left (ElemKind.packed w).bytes (Nat.le_of_lt hj)
  -- the element and its immediate
  have hload : loadWord m (ElemKind.packed w).width .zero (elemAddr a (.packed w) j) = some xs[j] :=
    (hsrc.elems j hj).load (hsrc.fits _ (List.getElem_mem hj))
  have hne : Cond.holds .eq .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  have hsub1 : BinOp.eval .sub .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 1) = some (UInt64.ofNat j) := by
    rw [binOp_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel]
  have hadd1 : BinOp.eval .add .w64 (UInt64.ofNat (2 * xs[j].toNat)) (UInt64.ofNat 1) =
      some (boxImm xs[j]) := binOp_add64 _ _ (by omega)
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
  have hw1 : m1.write? .w64 (c + 8) (boxImm xs[j]) = .ok (m1.write .w64 (c + 8) (boxImm xs[j])) :=
    write?_ok_of_access (off := 8) (n := classBytes cls) (base := c) _
      (fun i hi => (hD.access i hi).2) (by omega) (by simp [X86.Width.bytes]; omega)
  let m2 := m1.write .w64 (c + 8) (boxImm xs[j])
  have hw2 : m2.write? .w64 (c + 16) acc = .ok (m2.write .w64 (c + 16) acc) :=
    write?_ok_of_access (off := 16) (n := classBytes cls) (base := c) _
      (fun i hi => by simpa [m2, Memory.write] using (hD.access i hi).2) (by omega)
      (by simp [X86.Width.bytes]; omega)
  let m3 := m2.write .w64 (c + 16) acc
  have f2 := MemFrame.write m1 .w64 (c + 8) (boxImm xs[j]) (by rw [h8]; simp [X86.Width.bytes]; omega)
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
  have hcons : (xs.drop j).map boxImm = boxImm xs[j] :: (xs.drop (j + 1)).map boxImm := by
    rw [List.drop_eq_getElem_cons hj, List.map_cons]
  have hrest : ListAt m3 acc ((xs.drop (j + 1)).map boxImm) cs :=
    hF.listAt hinv.list (fun c' hc' x h1 h2 => hold c' hc' x (by omega) (by omega))
  have hhead : WordAt m3 (c + 8) (boxImm xs[j]) :=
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
  have hlist : ListAt m3 c ((xs.drop j).map boxImm) (c :: cs) := by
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
  let E' : Env := ((((((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 6
    (UInt64.ofNat (2 * xs[j].toNat))).insert 7 (boxImm xs[j])).insert 8 c).insert 2
    (UInt64.ofNat j)).insert 3 c
  refine ⟨c, m3, bj', lj', E', ⟨hD.alloc.frame G (fun x hx =>
      hD.allocated.not_allocBytes hD.alloc x hx.1 hx.2),
    fun c'' d h => (hD.keeps c'' d (hinv.mono c'' d h)).1,
    fun c'' b hb => hinv.sub c'' b (hD.sub c'' b hb), hlist, hcells, ?older, ?apart, ?src, ?frm⟩,
    hD.avail, ?r0, ?r2, ?r3, fun rest => ?run⟩
  case run =>
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub1) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) (by unfold arrayPayloadOffset at hsg ⊢; omega)) hload) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (imm_check_ok hx63)
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (shl1_eval hx63)) ?_
    refine star_assign (val := boxImm xs[j]) hfn rfl (by body_pos) rfl
      (rhs_bin_eval (by arg_eval) (by arg_eval) hadd1) ?_
    refine star_call1_eq (c' := 1) hfn rfl (by body_pos) rfl (evalArgs_nil _) hcf rfl hret ?_
      (by omega)
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw1 ?_
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_16 (by env_lookup)) (by arg_eval)
      hw2 ?_
    exact star_jump_back hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl (.refl _)
  case r0 => env_lookup
  case r2 => env_lookup
  case r3 => env_lookup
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
    refine (hinv.frame.mono (fun y hy => ?_)).trans (hF.mono (fun y hy => ?_))
    · rcases hy with hy | ⟨c', hc', hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hy⟩
    · rcases hy with hy | hy
      · exact Or.inl (allocBytes_sub hinv.sub y hy)
      · exact Or.inr ⟨c, List.mem_cons_self, hy⟩

/-- `q` turns of `toList`'s loop. -/
private theorem toList_steps {P : Program} {fn cellFn : FunId} {t : Fns} {w : X86.Width}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t (.packed w) cellFn nilW))
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    {a : Word} {span : Nat} {xs : List Word}
    (haA : SrcApart ctx base bump limit lists a span) :
    ∀ (q j : Nat) (acc : Word) (cs : List Word) (m : Memory) (bj : Word)
      (lj : Nat → List Word) (e : Env),
      q ≤ j → j ≤ xs.length → q ≤ cellAvail lj bj limit cls →
      (∀ (p : Nat) (hp : p < xs.length), j - q ≤ p → p < j → xs[p].toNat < 2 ^ 63) →
      ToListInv mem m ctx base bump limit lists a span w xs cls hdr j acc cs bj lj →
      e[0]? = some a → e[2]? = some (UInt64.ofNat j) → e[3]? = some acc →
      ∃ acc' cs' m' bj' lj' e',
        ToListInv mem m' ctx base bump limit lists a span w xs cls hdr (j - q) acc' cs' bj' lj' ∧
        cellAvail lj' bj' limit cls + q = cellAvail lj bj limit cls ∧
        e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat (j - q)) ∧ e'[3]? = some acc' ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) (2 * q)
          (State.mk m' ctx ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  intro q
  induction q with
  | zero =>
    intro j acc cs m bj lj e _ _ _ _ hinv h0 h2 h3
    exact ⟨acc, cs, m, bj, lj, e, by simpa using hinv, by simp, h0, by simpa using h2, h3,
      fun rest => .refl _⟩
  | succ q ih =>
    intro j acc cs m bj lj e hq hj hav h63 hinv h0 h2 h3
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨c, m1, bj1, lj1, e1, hinv1, hav1, h01, h21, h31, hstep⟩ :=
      toList_step hfn hcf hlo hhi haA (by omega) (h63 j' (by omega) (by omega) (by omega)) hinv
        (by omega) h0 h2 h3
    obtain ⟨acc', cs', m', bj', lj', e', hinv', hav', h0', h2', h3', hrun⟩ :=
      ih j' c (c :: cs) m1 bj1 lj1 e1 (by omega) (by omega) (by omega)
        (fun p hp h1 h2 => h63 p hp (by omega) (by omega)) hinv1 h01 h21 h31
    refine ⟨acc', cs', m', bj', lj', e', by rwa [show j' + 1 - (q + 1) = j' - q by omega],
      by omega, h0', by rwa [show j' + 1 - (q + 1) = j' - q by omega], h3', fun rest => ?_⟩
    exact star_cast ((hstep rest).trans (hrun rest)) (by omega)

/-- The registers of `toList` at its entry. -/
def toListEnv (a : Word) : Env := ({} : Env).insert 0 a

/-- **`toList`, packed**: a fresh list of the array's elements, each head the immediate of the
element, in fresh `cons` cells from `allocCell`; the array is read, not released. This is the
branch where every element has an immediate (`h63`; for widths below 64 always,
`RunSrc.lt63_of_narrow`); otherwise `toList_overflows`. -/
theorem toList_packed {P : Program} {fn cellFn : FunId} {t : Fns} {w : X86.Width}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t (.packed w) cellFn nilW))
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (hnil : Cond.holds .tnz .w64 nilW 1 = true)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {span : Nat} {xs : List Word} (ha : RunSrc mem a span (.packed w) xs)
    (haA : SrcApart ctx base bump limit lists a span) (h63 : ∀ x ∈ xs, x.toNat < 2 ^ 63)
    (havail : xs.length ≤ cellAvail lists bump limit cls) :
    ∃ r cells mem' bump' lists',
      Returns1 P fn (toListEnv a) mem ctx (2 * xs.length) r mem' ∧
      ListAt mem' r (xs.map boxImm) cells ∧
      FreshCells mem' base bump' lists' cls hdr cells ∧
      cells.Pairwise (CellApart cls) ∧
      (∀ c ∈ cells, ∀ c' d, Allocated base bump lists c' d →
        c'.toNat + d ≤ c.toNat ∨ c.toNat + classBytes cls ≤ c'.toNat) ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      (∀ c d, Allocated base bump lists c d → Allocated base bump' lists' c d) ∧
      cellAvail lists' bump' limit cls + xs.length = cellAvail lists bump limit cls ∧
      RunSrc mem' a span (.packed w) xs ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ ∃ c ∈ cells, CellBytes c cls y) := by
  have hlen := ha.len_lt
  have hinv0 : ToListInv mem mem ctx base bump limit lists a span w xs cls hdr xs.length nilW []
      bump lists :=
    ⟨halloc, fun _ _ h => h, fun _ _ h => h, by rw [List.drop_length, List.map_nil]; exact .nil hnil,
      fun c hc => by simp at hc, fun c hc => by simp at hc, List.Pairwise.nil, ha,
      MemFrame.refl _ _⟩
  obtain ⟨r, cs, m', bj', lj', e', hinv, hav', h0', h2', h3', hrun⟩ :=
    toList_steps hfn hcf hlo hhi haA xs.length xs.length nilW [] mem bump lists
      ((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
        (UInt64.ofNat xs.length)).insert 3 nilW)
      (Nat.le_refl _) (Nat.le_refl _) havail (fun p hp _ _ => h63 _ (List.getElem_mem hp)) hinv0
      (by env_lookup) (by env_lookup) (by env_lookup)
  rw [Nat.sub_self] at hinv h2'
  have hlist := hinv.list
  rw [List.drop_zero] at hlist
  refine ⟨r, cs, m', bj', lj', ?_, hlist, hinv.cells, hinv.apart, hinv.older, hinv.alloc, hinv.mono,
    hav', hinv.src, hinv.frame⟩
  refine returns1_of_star (lbl := 3) (env' := e') hfn rfl rfl (by arg_eval) (fun rest => ?_)
  unfold toListEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    (wordAt_load64 ha.size_word)) ?_
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
  refine star_cast ((hrun rest).trans (c' := 0) ?_) (by omega)
  exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
    (evalArgs_nil _) rfl rfl (.refl _)


/-- Every element of a packed array of width below 64 has an immediate. -/
theorem RunSrc.lt63_of_narrow {mem : Memory} {a : Word} {span : Nat} {w : X86.Width}
    {xs : List Word} (h : RunSrc mem a span (.packed w) xs) (hw : w ≠ .w64) :
    ∀ x ∈ xs, x.toNat < 2 ^ 63 := by
  intro x hx
  have := h.fits x hx
  cases w with
  | w8 => simp [ElemKind.Fits, X86.Width.bits] at this; omega
  | w16 => simp [ElemKind.Fits, X86.Width.bits] at this; omega
  | w32 => simp [ElemKind.Fits, X86.Width.bits] at this; omega
  | w64 => exact absurd rfl hw

/-- **`toList`, refused**: the cells run out (`a` available) before the array does; the
elements met up to the refusal all have immediates (the turn that refuses checks its element
first). -/
theorem toList_refuses {P : Program} {fn cellFn : FunId} {t : Fns} {w : X86.Width}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t (.packed w) cellFn nilW))
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (hnil : Cond.holds .tnz .w64 nilW 1 = true)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {span : Nat} {xs : List Word} (ha : RunSrc mem a span (.packed w) xs)
    (haA : SrcApart ctx base bump limit lists a span)
    (hno : cellAvail lists bump limit cls < xs.length)
    (h63 : ∀ (p : Nat) (hp : p < xs.length), xs.length - cellAvail lists bump limit cls - 1 ≤ p →
      xs[p].toNat < 2 ^ 63)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := toListEnv a } :: rest))
      (clock + 2 * cellAvail lists bump limit cls + 1) (.resource .heap) := by
  have hlen := ha.len_lt
  have hinv0 : ToListInv mem mem ctx base bump limit lists a span w xs cls hdr xs.length nilW []
      bump lists :=
    ⟨halloc, fun _ _ h => h, fun _ _ h => h, by rw [List.drop_length, List.map_nil]; exact .nil hnil,
      fun c hc => by simp at hc, fun c hc => by simp at hc, List.Pairwise.nil, ha,
      MemFrame.refl _ _⟩
  obtain ⟨r, cs, m', bj', lj', e', hinv, hav', h0', h2', h3', hrun⟩ :=
    toList_steps hfn hcf hlo hhi haA (cellAvail lists bump limit cls) xs.length nilW [] mem bump
      lists ((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
        (UInt64.ofNat xs.length)).insert 3 nilW)
      (by omega) (Nat.le_refl _) (Nat.le_refl _) (fun p hp h1 _ => h63 p hp (by omega)) hinv0
      (by env_lookup) (by env_lookup) (by env_lookup)
  generalize cellAvail lists bump limit cls = A at *
  obtain ⟨j, hj⟩ : ∃ j, xs.length - A = j + 1 := ⟨xs.length - A - 1, by omega⟩
  rw [hj] at hinv h2'
  have hav0 : cellAvail lj' bj' limit cls = 0 := by omega
  have hjx : j < xs.length := by omega
  -- the turn that refuses
  have hsrc := hinv.src
  have hsg := hsrc.span_ge
  have hsfit := hsrc.fit
  have hbm := Nat.mul_le_mul_left (ElemKind.packed w).bytes (Nat.le_of_lt hjx)
  have hx63 := h63 j hjx (by omega)
  have hload : loadWord m' (ElemKind.packed w).width .zero (elemAddr a (.packed w) j) =
      some xs[j] := (hsrc.elems j hjx).load (hsrc.fits _ (List.getElem_mem hjx))
  have hne : Cond.holds .eq .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  have hsub1 : BinOp.eval .sub .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 1) =
      some (UInt64.ofNat j) := by
    rw [binOp_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel]
  have hadd1 : BinOp.eval .add .w64 (UInt64.ofNat (2 * xs[j].toNat)) (UInt64.ofNat 1) =
      some (boxImm xs[j]) := binOp_add64 _ _ (by omega)
  rw [show clock + 2 * A + 1 = (clock + 1) + 2 * A by omega]
  refine Sem.Reaches.star (c := 2 * A) (k := clock + 1) (s' := ?mid) ?pre ?post
  case pre =>
    unfold toListEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      (wordAt_load64 ha.size_word)) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    refine star_cast ((hrun rest).trans (c' := 0) ?_) (by omega)
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub1) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) (by unfold arrayPayloadOffset at hsg ⊢; omega)) hload) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (imm_check_ok hx63)
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (shl1_eval hx63)) ?_
    refine star_assign (val := boxImm xs[j]) hfn rfl (by body_pos) rfl
      (rhs_bin_eval (by arg_eval) (by arg_eval) hadd1) ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs_nil _) hcf rfl
      (allocCell_refuses hcf hinv.alloc hlo hhi hav0 _ clock)

/-- **`toList`, no immediate**: the last element of `2⁶³` or more (index `p`) stops the run with
`natOverflow`, the runtime's outcome of a failed retag, once the elements after it are in cells
(which the cells available allow). -/
theorem toList_overflows {P : Program} {fn cellFn : FunId} {t : Fns} {w : X86.Width}
    {cls : Nat} {hdr nilW : Word}
    (hfn : P.funcs[fn]? = some (toList t (.packed w) cellFn nilW))
    (hcf : P.funcs[cellFn]? = some (allocCell cls hdr)) (hlo : minArrayClass ≤ cls)
    (hhi : cls ≤ maxClass) (hnil : Cond.holds .tnz .w64 nilW 1 = true)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {span : Nat} {xs : List Word} (ha : RunSrc mem a span (.packed w) xs)
    (haA : SrcApart ctx base bump limit lists a span) {p : Nat} (hp : p < xs.length)
    (hbig : 2 ^ 63 ≤ xs[p].toNat)
    (h63 : ∀ (q : Nat) (hq : q < xs.length), p < q → xs[q].toNat < 2 ^ 63)
    (havail : xs.length - 1 - p ≤ cellAvail lists bump limit cls)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := toListEnv a } :: rest))
      (clock + 2 * (xs.length - 1 - p)) (.resource .natOverflow) := by
  have hlen := ha.len_lt
  have hinv0 : ToListInv mem mem ctx base bump limit lists a span w xs cls hdr xs.length nilW []
      bump lists :=
    ⟨halloc, fun _ _ h => h, fun _ _ h => h, by rw [List.drop_length, List.map_nil]; exact .nil hnil,
      fun c hc => by simp at hc, fun c hc => by simp at hc, List.Pairwise.nil, ha,
      MemFrame.refl _ _⟩
  obtain ⟨r, cs, m', bj', lj', e', hinv, hav', h0', h2', h3', hrun⟩ :=
    toList_steps hfn hcf hlo hhi haA (xs.length - 1 - p) xs.length nilW [] mem bump
      lists ((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
        (UInt64.ofNat xs.length)).insert 3 nilW)
      (by omega) (Nat.le_refl _) havail (fun q hq h1 _ => h63 q hq (by omega)) hinv0
      (by env_lookup) (by env_lookup) (by env_lookup)
  rw [show xs.length - (xs.length - 1 - p) = p + 1 by omega] at hinv h2'
  have hsrc := hinv.src
  have hsg := hsrc.span_ge
  have hsfit := hsrc.fit
  have hbm := Nat.mul_le_mul_left (ElemKind.packed w).bytes (Nat.le_of_lt hp)
  have hload : loadWord m' (ElemKind.packed w).width .zero (elemAddr a (.packed w) p) =
      some xs[p] := (hsrc.elems p hp).load (hsrc.fits _ (List.getElem_mem hp))
  have hne : Cond.holds .eq .w64 (UInt64.ofNat (p + 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  have hsub1 : BinOp.eval .sub .w64 (UInt64.ofNat (p + 1)) (UInt64.ofNat 1) =
      some (UInt64.ofNat p) := by
    rw [binOp_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel]
  rw [show clock + 2 * (xs.length - 1 - p) = clock + 2 * (xs.length - 1 - p) + 0 by omega]
  refine Sem.Reaches.star (c := 2 * (xs.length - 1 - p)) (k := clock) (s' := ?mid) ?pre ?post
  case pre =>
    unfold toListEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      (wordAt_load64 ha.size_word)) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    refine star_cast ((hrun rest).trans (c' := 0) ?_) (by omega)
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub1) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) (by unfold arrayPayloadOffset at hsg ⊢; omega)) hload) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (imm_check_bad hbig)
      (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_fail (lbl := 5) (pos := 0) hfn rfl rfl rfl

end IxCC.Rt.Rc.Array
