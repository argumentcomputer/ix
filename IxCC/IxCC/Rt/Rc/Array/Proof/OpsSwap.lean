import IxCC.Rt.Rc.Array.Proof.OpsStatic
import IxCC.Rt.Rc.Array.Proof.OpsBoxed
import IxCC.Rt.Rc.Array.Proof.OpsShared

/-! # `swap`, specified

`Ops.swap t k` exchanges elements `i` and `j` (both in range: `ArraySpec.swapList`). A unique
array is changed in place; a shared or static one is copied first (boxed: the elements kept
incremented), the old array released, and the exchange made in the copy:

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `swap k` | unique | `swap_unique` | `0` |
| `swap (.packed w)` | shared | `swap_shared_packed` | `copyCharges (.packed w) n + 6` |
| `swap (.packed w)` | static source | `swap_static_packed` | `copyCharges (.packed w) n + 6` |
| `swap .boxed` | shared | `swap_shared_boxed` | `3n + 7` |
| `swap .boxed` | static source | `swap_static_boxed` | `3n + 7` |
| `swap (.packed w)` | shared or static, refused | `swap_shared_packed_refuses`, `swap_static_packed_refuses` | clock `3` |
| `swap .boxed` | shared or static, refused | `swap_shared_boxed_refuses`, `swap_static_boxed_refuses` | clock `2n + 4` | -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr storeCount)
open IxCC.X86 (Memory)
open Ops

/-- The registers of `swap` at its entry. -/
def swapEnv (a : Word) (i j : Nat) : Env :=
  ((({} : Env).insert 0 a).insert 1 (UInt64.ofNat i)).insert 2 (UInt64.ofNat j)

/-- The memory after the exchange in the cell at `b`. -/
def swapMem (m : Memory) (b : Word) (k : ElemKind) (xs : List Word) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) : Memory :=
  (m.write k.width (elemAddr b k i) xs[j]).write k.width (elemAddr b k j) xs[i]

private theorem elem_store_ok {m : Memory} {b : Word} {refs cls cap : Nat} {k : ElemKind}
    {xs : List Word} (h : ArrCell m b refs cls cap k xs) {p : Nat} (hp : p < xs.length)
    (m' : Memory) (hperm : m'.writable = m.writable) (x : Word) :
    m'.write? k.width (elemAddr b k p) x = .ok (m'.write k.width (elemAddr b k p) x) := by
  obtain ⟨hja, hjb⟩ := h.shell.elem_toNat (j := p) (by have := h.shell.size_le; omega)
  have hbw : k.width.bytes = k.bytes := rfl
  have hfit := h.shell.fit
  exact write?_ok (fun c hc => by
    have := h.shell.access (arrayPayloadOffset + k.bytes * p + c) (by omega)
    have hadd : elemAddr b k p + UInt64.ofNat c =
        b + UInt64.ofNat (arrayPayloadOffset + k.bytes * p + c) := by
      apply UInt64.toNat_inj.mp
      rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
    rw [hadd, hperm]; exact this.2)

/-- Block 1 of `swap`: the exchange in the unique cell at `b`. -/
private theorem swap_exchange {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (swap t k)) {m : Memory} {ctx b : Word} {cls cap : Nat}
    {xs : List Word} (h : ArrCell m b 1 cls cap k xs) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) {e : Env} (h1 : e[1]? = some (UInt64.ofNat i))
    (h2 : e[2]? = some (UInt64.ofNat j)) (h5 : e[5]? = some b) :
    ArrCell (swapMem m b k xs i j hi hj) b 1 cls cap k (IxCC.Src.ArraySpec.swapList xs i j hi hj) ∧
    MemFrame m (swapMem m b k xs i j hi hj) (CellBytes b cls) ∧
    ∀ rest : List Frame, Sem.Star (semStep P)
      (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 0
      (State.mk (swapMem m b k xs i j hi hj) ctx
        ({ fn, label := 1, pos := 4, env := (e.insert 6 xs[i]).insert 7 xs[j] } :: rest)) := by
  have hr := h.arrRead
  have hbi := hr.elem_bound hi
  have hbj := hr.elem_bound hj
  have hs := h.shell
  have hfit := hs.fit
  have hbw : k.width.bytes = k.bytes := rfl
  obtain ⟨hia, hib⟩ := hs.elem_toNat (j := i) (by have := hs.size_le; omega)
  obtain ⟨hja, hjb⟩ := hs.elem_toNat (j := j) (by have := hs.size_le; omega)
  have hw1 := elem_store_ok h hi m rfl xs[j]
  let m1 := m.write k.width (elemAddr b k i) xs[j]
  have hw2 : m1.write? k.width (elemAddr b k j) xs[i] =
      .ok (m1.write k.width (elemAddr b k j) xs[i]) :=
    elem_store_ok h hj m1 (by simp [m1, Memory.write]) xs[i]
  have h1c : ArrCell m1 b 1 cls cap k (xs.set i xs[j]) :=
    h.setElem hi (h.fits _ (List.getElem_mem hj))
  have h2c := h1c.setElem (j := j) (by simpa using hj) (h.fits _ (List.getElem_mem hi))
  have f1 := MemFrame.write m k.width (elemAddr b k i) xs[j] (by rw [hia, hbw]; omega)
  have f2 := MemFrame.write m1 k.width (elemAddr b k j) xs[i] (by rw [hja, hbw]; omega)
  refine ⟨h2c, (f1.mono (fun x hx => ?_)).trans (f2.mono (fun x hx => ?_)), fun rest => ?_⟩
  · unfold Span at hx; rw [hia, hbw] at hx; exact ⟨by omega, by omega⟩
  · unfold Span at hx; rw [hja, hbw] at hx; exact ⟨by omega, by omega⟩
  · refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) hbi) (h.elem_load hi)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) hbj) (h.elem_load hj)) ?_
    refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) hbi)
      (by arg_eval) hw1 ?_
    refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) hbj)
      (by arg_eval) hw2 ?_
    exact .refl _

/-- **`swap`, unique**: the exchange in place, no charge. -/
theorem swap_unique {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (swap t k)) {mem : Memory} {ctx a : Word} {cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a 1 cls cap k xs) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) :
    Returns1 P fn (swapEnv a i j) mem ctx 0 a (swapMem mem a k xs i j hi hj) ∧
    ArrCell (swapMem mem a k xs i j hi hj) a 1 cls cap k
      (IxCC.Src.ArraySpec.swapList xs i j hi hj) ∧
    MemFrame mem (swapMem mem a k xs i j hi hj) (CellBytes a cls) := by
  let E : Env := (((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat i)).insert 2
    (UInt64.ofNat j)).insert 3 (UInt64.ofNat xs.length)).insert 4 (UInt64.ofNat (1 - 1))).insert 5 a
  obtain ⟨hc, hfr, hx⟩ := swap_exchange (ctx := ctx) (e := E) hfn h hi hj (by env_lookup) (by env_lookup)
    (by env_lookup)
  refine ⟨returns1_of_star (lbl := 1) (env' := (E.insert 6 xs[i]).insert 7 xs[j]) hfn rfl rfl
    (by arg_eval) (fun rest => ?_), hc, hfr⟩
  unfold swapEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.shell.size_load) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
    h.shell.count_load) ?_
  refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
    (evalArgs1 (by arg_eval)) rfl rfl ?_
  exact hx rest

private theorem countFrameW {mem : Memory} {a : Word} (hfit : a.toNat + 8 ≤ 2 ^ 64) (c : Word) :
    MemFrame mem (storeCount mem a c) (CountWord a) := by
  have hf := IxCC.Rt.Rc.Procs.storeCount_frame mem a c hfit
  exact ⟨hf.readable, hf.writable, fun x hx => hf.outside x (by unfold CountWord at hx; omega)⟩

/-- **`swap`, copying**: a shared packed array; the exchange made in a fresh copy. -/
theorem swap_shared_packed {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (swap t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed w) xs) (hsh : 1 < refs)
    (ha : Allocated base bump lists a (classBytes cls)) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (hroom : AllocRoom bump limit lists (.packed w) xs.length) :
    ∃ b mem' bump' lists',
      Returns1 P fn (swapEnv a i j) mem ctx (copyCharges (.packed w) xs.length + 6) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) xs.length)
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) xs.length)) (.packed w)
        (IxCC.Src.ArraySpec.swapList xs i j hi hj) ∧
      ArrCell mem' a (refs - 1) cls cap (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed w) xs.length)) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) xs.length) y ∨ CountWord a y) := by
  have hn := h.len_le_maxCap
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed w) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy hd halloc hlo hhi h ha (off := 0) (n := xs.length) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns (ctx := ctx) hf.copy hfit hdrop hsb hdb hsrc hacc
    hapart
  obtain ⟨hw3, hb3, ha3, hal3, hA3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  have ha24 := ha3.shell.classBytes_ge_24
  have hafit := ha3.shell.fit
  have hb24 := hb3.shell.classBytes_ge_24
  obtain ⟨hdec, _⟩ := ha3.shell.decArr_returns_shared hf.dec hsh ctx
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  let m4 := storeCount m3 a (UInt64.ofNat (refs - 2))
  have hfr4 : MemFrame m3 m4 (CountWord a) := countFrameW (by omega) _
  have ha4 : ArrCell m4 a (refs - 1) cls cap (.packed w) xs := by
    have := ha3.withCount (refs' := refs - 1) (by omega) (by have := ha3.shell.refs_le; omega)
    rwa [show refs - 1 - 1 = refs - 2 by omega] at this
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    unfold CountWord at hy; rcases hsep with hs | hs <;> omega)
  have hal4 : ArrayAllocator m4 ctx base bump' limit lists' :=
    hal3.frame hfr4 (fun y hy => by
      unfold CountWord at hy; exact hA3.not_allocBytes hal3 y (by omega) (by omega))
  have hmax := h.shell.refs_le
  unfold maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  let E : Env := (((((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat i)).insert 2
    (UInt64.ofNat j)).insert 3 (UInt64.ofNat xs.length)).insert 4 (UInt64.ofNat (refs - 1))).insert
    8 b).insert 5 b)
  obtain ⟨hc5, hfr5, hx⟩ := swap_exchange (ctx := ctx) (e := E) hfn hb4 hi hj (by env_lookup) (by env_lookup)
    (by env_lookup)
  have ha5 := hfr5.arrCell ha4 (fun y y1 y2 hy => by
    obtain ⟨t1, t2⟩ := hy; rcases hsep with hs | hs <;> omega)
  have hal5 := hal4.frame hfr5 (fun y hy => hd.allocated.not_allocBytes hal4 y hy.1 hy.2)
  refine ⟨b, _, bump', lists', ?_, hc5, ha5, hal5, hd.allocated, hA3,
    fun c m hc => (hd.keeps c m hc).1,
    ((hfr3.mono (fun y hy => by
      rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy))).trans
      (hfr4.mono (fun y hy => Or.inr (Or.inr hy)))).trans
      (hfr5.mono (fun y hy => Or.inr (Or.inl hy)))⟩
  have hlen := h.arrRead.len_lt
  refine returns1_of_star (lbl := 1) (env' := (E.insert 6 xs[i]).insert 7 xs[j]) hfn rfl rfl
    (by arg_eval) (fun rest => ?_)
  unfold swapEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.shell.size_load) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
    h.shell.count_load) ?_
  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
    (evalArgs_nil _) rfl rfl ?_
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
  refine star_call1_eq (c' := copyCharges (.packed w) xs.length + 3) hfn rfl (by body_pos) rfl
    (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
  refine star_call0_eq (c' := 2) hfn rfl (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
    hcopy ?_ (by omega)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw3 ?_
  refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
    hdec ?_ rfl
  refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
  exact hx rest

/-- **`swap`, copying**: a static packed array whose copy fits a cell; the exchange made in a
fresh copy, the source left as it is. -/
theorem swap_static_packed {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (swap t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs)
    (hap : StaticApart ctx limit a (.packed w) cap) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (hn : xs.length ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) xs.length) :
    ∃ b mem' bump' lists',
      Returns1 P fn (swapEnv a i j) mem ctx (copyCharges (.packed w) xs.length + 6) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) xs.length)
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) xs.length)) (.packed w)
        (IxCC.Src.ArraySpec.swapList xs i j hi hj) ∧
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
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns (ctx := ctx) hf.copy hfit hdrop hsb hdb hsrc hacc
    hapart
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  have hdec := ha3.decArr_returns hf.dec ctx
  let E : Env := (((((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat i)).insert 2
    (UInt64.ofNat j)).insert 3 (UInt64.ofNat xs.length)).insert 4
    (UInt64.ofNat IxCC.Rt.immortalRc)).insert 8 b).insert 5 b)
  obtain ⟨hc5, hfr5, hx⟩ := swap_exchange (ctx := ctx) (e := E) hfn hb3 hi hj (by env_lookup) (by env_lookup)
    (by env_lookup)
  have ha5 := hfr5.staticArrCell ha3 (fun y hy ht => by
    obtain ⟨t1, t2⟩ := ht; obtain ⟨y1, y2⟩ := hy; rcases hsep with hs | hs <;> omega)
  have hal5 := hal3.frame hfr5 (fun y hy => hd.allocated.not_allocBytes hal3 y hy.1 hy.2)
  refine ⟨b, _, bump', lists', ?_, hc5, ha5, hal5, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, hfr3.trans (hfr5.mono (fun y hy => Or.inr hy))⟩
  have hlen := h.arrRead.len_lt
  refine returns1_of_star (lbl := 1) (env' := (E.insert 6 xs[i]).insert 7 xs[j]) hfn rfl rfl
    (by arg_eval) (fun rest => ?_)
  unfold swapEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.size_load) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
    h.count_load) ?_
  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
    (evalArgs_nil _) rfl rfl ?_
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
  refine star_call1_eq (c' := copyCharges (.packed w) xs.length + 3) hfn rfl (by body_pos) rfl
    (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
  refine star_call0_eq (c' := 2) hfn rfl (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
    hcopy ?_ (by omega)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw3 ?_
  refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
    hdec ?_ rfl
  refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
  exact hx rest

/-- **`swap`, copying**: a shared boxed array; the elements kept incremented first, the exchange
made in a fresh copy. -/
theorem swap_shared_boxed {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (swap t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs)
    (ha : Allocated base bump lists a (classBytes cls)) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (hroom : AllocRoom bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ CellBytes a cls y) :
    ∃ b mem' bump' lists',
      Returns1 P fn (swapEnv a i j) mem ctx (3 * xs.length + 7) b mem' ∧
      ArrCell mem' b 1 (allocClass .boxed xs.length)
        (ElemKind.boxed.capOfClass (allocClass .boxed xs.length)) .boxed
        (IxCC.Src.ArraySpec.swapList xs i j hi hj) ∧
      ArrCell mem' a (refs - 1) cls cap .boxed xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass .boxed xs.length)) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass .boxed xs.length) y ∨ CountWord a y ∨ CountWords xs y) := by
  obtain ⟨hfr0, h0, halloc0, hincsR⟩ := incs_keep hf halloc h hincs hptr hcw
  have hn := h.len_le_maxCap
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec .boxed hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc0 hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy hd halloc0 hlo hhi h0 ha (off := 0) (n := xs.length) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns (ctx := ctx) hf.copy hfit hdrop hsb hdb hsrc hacc
    hapart
  simp only [copyCharges_boxed] at hcopy
  obtain ⟨hw3, hb3, ha3, hal3, hA3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  have ha24 := ha3.shell.classBytes_ge_24
  have hafit := ha3.shell.fit
  have hb24 := hb3.shell.classBytes_ge_24
  obtain ⟨hdec, _⟩ := ha3.shell.decArr_returns_shared hf.dec hsh ctx
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  let m4 := storeCount m3 a (UInt64.ofNat (refs - 2))
  have hfr4 : MemFrame m3 m4 (CountWord a) := countFrameW (by omega) _
  have ha4 : ArrCell m4 a (refs - 1) cls cap .boxed xs := by
    have := ha3.withCount (refs' := refs - 1) (by omega) (by have := ha3.shell.refs_le; omega)
    rwa [show refs - 1 - 1 = refs - 2 by omega] at this
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    unfold CountWord at hy; rcases hsep with hs | hs <;> omega)
  have hal4 : ArrayAllocator m4 ctx base bump' limit lists' :=
    hal3.frame hfr4 (fun y hy => by
      unfold CountWord at hy; exact hA3.not_allocBytes hal3 y (by omega) (by omega))
  have hmax := h.shell.refs_le
  unfold maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  let E : Env := (((((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat i)).insert 2
    (UInt64.ofNat j)).insert 3 (UInt64.ofNat xs.length)).insert 4 (UInt64.ofNat (refs - 1))).insert
    8 b).insert 5 b)
  obtain ⟨hc5, hfr5, hx⟩ := swap_exchange (ctx := ctx) (e := E) hfn hb4 hi hj (by env_lookup)
    (by env_lookup) (by env_lookup)
  have ha5 := hfr5.arrCell ha4 (fun y y1 y2 hy => by
    obtain ⟨t1, t2⟩ := hy; rcases hsep with hs | hs <;> omega)
  have hal5 := hal4.frame hfr5 (fun y hy => hd.allocated.not_allocBytes hal4 y hy.1 hy.2)
  refine ⟨b, _, bump', lists', ?_, hc5, ha5, hal5, hd.allocated, hA3,
    fun c m hc => (hd.keeps c m hc).1,
    (((hfr0.mono (fun y hy => Or.inr (Or.inr (Or.inr hy)))).trans
      (hfr3.mono (fun y hy => by
        rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy)))).trans
      (hfr4.mono (fun y hy => Or.inr (Or.inr (Or.inl hy))))).trans
      (hfr5.mono (fun y hy => Or.inr (Or.inl hy)))⟩
  have hlen := h.arrRead.len_lt
  refine returns1_of_star (lbl := 1) (env' := (E.insert 6 xs[i]).insert 7 xs[j]) hfn rfl rfl
    (by arg_eval) (fun rest => ?_)
  unfold swapEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.shell.size_load) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
    h.shell.count_load) ?_
  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
    (evalArgs_nil _) rfl rfl ?_
  refine star_call0_eq (c' := xs.length + 6) hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
  refine star_call1_eq (c' := xs.length + 3) hfn rfl (by body_pos) rfl
    (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
  refine star_call0_eq (c' := 2) hfn rfl (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
    hcopy ?_ (by omega)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw3 ?_
  refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
    hdec ?_ rfl
  refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
  exact hx rest

/-- **`swap`, copying**: a static boxed array whose copy fits a cell; the elements kept
incremented first, the exchange made in a fresh copy, the source left as it is. -/
theorem swap_static_boxed {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (swap t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap .boxed xs)
    (hap : StaticApart ctx limit a .boxed cap) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (hn : xs.length ≤ ElemKind.boxed.maxCap)
    (hroom : AllocRoom bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ StaticBytes a .boxed cap y) :
    ∃ b mem' bump' lists',
      Returns1 P fn (swapEnv a i j) mem ctx (3 * xs.length + 7) b mem' ∧
      ArrCell mem' b 1 (allocClass .boxed xs.length)
        (ElemKind.boxed.capOfClass (allocClass .boxed xs.length)) .boxed
        (IxCC.Src.ArraySpec.swapList xs i j hi hj) ∧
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
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns (ctx := ctx) hf.copy hfit hdrop hsb hdb hsrc hacc
    hapart
  simp only [copyCharges_boxed] at hcopy
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  have hdec := ha3.decArr_returns hf.dec ctx
  let E : Env := (((((((({} : Env).insert 0 a).insert 1 (UInt64.ofNat i)).insert 2
    (UInt64.ofNat j)).insert 3 (UInt64.ofNat xs.length)).insert 4
    (UInt64.ofNat IxCC.Rt.immortalRc)).insert 8 b).insert 5 b)
  obtain ⟨hc5, hfr5, hx⟩ := swap_exchange (ctx := ctx) (e := E) hfn hb3 hi hj (by env_lookup)
    (by env_lookup) (by env_lookup)
  have ha5 := hfr5.staticArrCell ha3 (fun y hy ht => by
    obtain ⟨t1, t2⟩ := ht; obtain ⟨y1, y2⟩ := hy; rcases hsep with hs | hs <;> omega)
  have hal5 := hal3.frame hfr5 (fun y hy => hd.allocated.not_allocBytes hal3 y hy.1 hy.2)
  refine ⟨b, _, bump', lists', ?_, hc5, ha5, hal5, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1,
    ((hfr0.mono (fun y hy => Or.inr (Or.inr hy))).trans (hfr3.mono (fun y hy => by
      rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy)))).trans
      (hfr5.mono (fun y hy => Or.inr (Or.inl hy)))⟩
  have hlen := h.arrRead.len_lt
  refine returns1_of_star (lbl := 1) (env' := (E.insert 6 xs[i]).insert 7 xs[j]) hfn rfl rfl
    (by arg_eval) (fun rest => ?_)
  unfold swapEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.size_load) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
    h.count_load) ?_
  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
    (evalArgs_nil _) rfl rfl ?_
  refine star_call0_eq (c' := xs.length + 6) hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
  refine star_call1_eq (c' := xs.length + 3) hfn rfl (by body_pos) rfl
    (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
  refine star_call0_eq (c' := 2) hfn rfl (by body_pos) rfl
    (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy rfl
    hcopy ?_ (by omega)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw3 ?_
  refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
    hdec ?_ rfl
  refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
  exact hx rest

/-- **`swap`, copying, refused**: a shared packed array whose copy the arena cannot hold. -/
theorem swap_shared_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (swap t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed w) xs) (hsh : 1 < refs) {i j : Nat}
    (hno : Refused bump limit lists (.packed w) xs.length) (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := swapEnv a i j } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  unfold swapEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`swap`, copying, refused**: a static packed array whose copy the arena cannot hold (or which
is longer than the largest capacity). -/
theorem swap_static_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (swap t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed w) xs) {i j : Nat}
    (hno : Refused bump limit lists (.packed w) xs.length) (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := swapEnv a i j } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  unfold swapEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`swap`, copying, refused**: a shared boxed array whose copy the arena cannot hold (or which
is longer than the largest capacity). The elements are incremented first (the increments return,
as for `swap_shared_boxed`), then the allocation is refused. -/
theorem swap_shared_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (swap t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs) {i j : Nat}
    (hno : Refused bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ CellBytes a cls y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := swapEnv a i j } ::
      rest)) (clock + 2 * xs.length + 4) (.resource .heap) := by
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep hf halloc h hincs hptr hcw
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  unfold swapEnv
  rw [show clock + 2 * xs.length + 4 = (clock + 2 + 1) + (2 * xs.length + 1) by omega]
  refine Sem.Reaches.star (c := 2 * xs.length + 1) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc0 (by omega) hno _ clock)

/-- **`swap`, copying, refused**: a static boxed array whose copy the arena cannot hold (or which
is longer than the largest capacity). The elements are incremented first, then the allocation is
refused. -/
theorem swap_static_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (swap t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap .boxed xs) {i j : Nat}
    (hno : Refused bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ StaticBytes a .boxed cap y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := swapEnv a i j } ::
      rest)) (clock + 2 * xs.length + 4) (.resource .heap) := by
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep_static hf halloc h hincs hptr hcw
  have hlen := h.arrRead.len_lt
  unfold swapEnv
  rw [show clock + 2 * xs.length + 4 = (clock + 2 + 1) + (2 * xs.length + 1) by omega]
  refine Sem.Reaches.star (c := 2 * xs.length + 1) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size_load) ?_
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

end IxCC.Rt.Rc.Array
