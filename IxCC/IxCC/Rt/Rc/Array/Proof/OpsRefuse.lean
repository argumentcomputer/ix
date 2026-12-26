import IxCC.Rt.Rc.Array.Proof.OpsGrow
import IxCC.Rt.Rc.Array.Proof.OpsBoxed

/-! # Refusal: an allocation the arena cannot meet is a heap failure

`alloc_refuses`: `Ops.alloc k` refuses a request above `k.maxCap`, or one whose class has no
free cell and no room below the limit, by the runtime's heap-resource failure (`.resource .heap`),
whatever its caller. `reaches_call` carries a callee's failure to its caller, so a procedure whose
allocation is refused fails the same way:

| procedure | path | theorem | clock |
| --- | --- | --- | --- |
| `push k` | unique, grown | `push_grow_refuses` | `3` |
| `push`, `set`, `pop` (packed) | shared | `push_shared_packed_refuses`, `set_shared_packed_refuses`, `pop_shared_packed_refuses` | `3` |
| `extract` (packed) | live or static source | `extract_packed_refuses` | `3` |
| `set`, `push` (boxed) | shared | `set_shared_boxed_refuses`, `push_shared_boxed_refuses` | `2n + 4` |
| `pop` (boxed) | shared, non-empty | `pop_shared_boxed_refuses` | `2(n − 1) + 4` |
| `extract` (boxed) | live source | `extract_boxed_refuses` | `2n + 4` |

(the failure is reached at every clock of at least the one listed, `clock + …` in the
statements; `n` is the number of elements incremented). A boxed path increments the elements it keeps before it
allocates, so its refusal assumes the increments return (`IncAll`, as the path's specification
does); a saturated count fails earlier, in the increment. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCellWords)
open IxCC.Rt.Rc.Procs (v i to cellAddr freeHeadAddress)
open IxCC.X86 (Memory)
open Ops

/-- A callee's end result is its caller's: the call is one charge. -/
theorem reaches_call {p : Program} {fn lbl pos : Nat} {f gFunc : Func} {blk : Block}
    {dsts : List VReg} {g : FunId} {args : List Arg} {vals : List Word} {env calleeEnv : Env}
    {mem : Memory} {context : Word} {rest : List Frame} {k : Nat} {r : Sem.Result (List Word × Memory)}
    (hf : p.funcs[fn]? = some f) (hb : f.blocks[lbl]? = some blk)
    (hpos : pos < blk.body.size) (hst : blk.body[pos]'hpos = .call dsts g args)
    (hargs : evalArgs env args = some vals) (hg : p.funcs[g]? = some gFunc)
    (hbind : bindParams {} gFunc.params vals = some calleeEnv)
    (hk : Sem.Reaches (semStep p) (State.mk mem context
      ({ fn := g, label := 0, pos := 0, env := calleeEnv } ::
        { fn, label := lbl, pos := pos + 1, env, dsts } :: rest)) k r) :
    Sem.Reaches (semStep p) (State.mk mem context ({ fn, label := lbl, pos, env } :: rest)) (k + 1) r :=
  .charge (step_call hf hb hpos hst hargs hg hbind) hk

/-- The registers of `alloc` at its entry. -/
def allocEnv (n : Nat) : Env := ({} : Env).insert 0 (UInt64.ofNat n)

/-- **Refusal.** A request above the largest capacity, or one the arena cannot meet. -/
theorem alloc_refuses {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (alloc t k)) (hcf : P.funcs[t.classFor]? = some arrClassFor)
    (hcw : P.funcs[t.classWords]? = some arrClassWords)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {n : Nat} (hn64 : n < 2 ^ 64)
    (hno : k.maxCap < n ∨ (n ≤ k.maxCap ∧ lists (allocClass k n) = [] ∧
      limit.toNat < bump.toNat + classBytes (allocClass k n)))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := allocEnv n } ::
      rest)) (clock + 2) (.resource .heap) := by
  unfold allocEnv
  have hmcl := ElemKind.maxCap_lt k
  rcases hno with hbig | ⟨hn, hlist, hlim⟩
  · have hugt : Cond.holds .ugt .w64 (UInt64.ofNat n) (UInt64.ofNat k.maxCap) = true := by
      rw [cond_ugt_w64, u64_toNat_ofNat_lt hn64, u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hbig
    exact Sem.Reaches.star (c := 0) (k := clock + 2) (star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hugt
      (evalArgs_nil _) rfl rfl (.refl _)) (reaches_fail (lbl := 7) (pos := 0) hfn rfl rfl rfl)
  · obtain ⟨hlo, hhi, _⟩ := allocClass_spec k hn
    have hc1 : 1 ≤ allocClass k n := by unfold minArrayClass at hlo; omega
    have hhead := wordAt_load64 (halloc.free_heads _ hc1 hhi)
    rw [hlist, List.headD_nil] at hhead
    obtain ⟨e, h5, h6, h7, hpre⟩ := alloc_prefix hfn hcf hcw hn hhead
    have hcwm := IxCC.Rt.Rc.classWords_le_max hhi
    have hmax : maxCellWords = 2 ^ 26 := IxCC.Rt.Rc.maxCellWords_eq
    have hcbytes : classBytes (allocClass k n) = 8 * classWords (allocClass k n) := rfl
    have hlf := halloc.limit_fit
    have hbl := halloc.bump_le_limit
    have hshl3 : BinOp.eval .shl .w64 (UInt64.ofNat (classWords (allocClass k n))) (UInt64.ofNat 3) =
        some (UInt64.ofNat (classBytes (allocClass k n))) := by
      rw [binOp_shl64 _ 3 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq,
        hcbytes, Nat.mul_comm]
    have hcbw : (UInt64.ofNat (classBytes (allocClass k n))).toNat = classBytes (allocClass k n) :=
      u64_toNat_ofNat_lt (by omega)
    have hbn' : (bump + UInt64.ofNat (classBytes (allocClass k n))).toNat =
        bump.toNat + classBytes (allocClass k n) := addr_toNat (by omega)
    have hule : Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes (allocClass k n))) limit = false := by
      rw [cond_ule_w64, hbn']; exact decide_eq_false (by omega)
    have hrun := (hpre rest).trans (star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      (by decide) (evalArgs_nil _) rfl rfl
      (star_assign hfn rfl (by body_pos) rfl
        (rhs_load_eval (ctxAddr_eval_bump _ _) (wordAt_load64 halloc.bump_word))
      (star_assign hfn rfl (by body_pos) rfl
        (rhs_load_eval (ctxAddr_eval_limit _ _) (wordAt_load64 halloc.limit_word))
      (star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hshl3)
      (star_brOvf_ok_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
        (ovf_addC_ok (by rw [hcbw]; omega)) (evalArgs_nil _) rfl rfl
      (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hule
        (evalArgs_nil _) rfl rfl (.refl _)))))))
    have := Sem.Reaches.star hrun (reaches_fail (lbl := 7) (pos := 0) (k := clock) hfn rfl rfl rfl)
    simpa [Nat.add_comm] using this

/-- The arena cannot meet a request of `n` elements of kind `k`. -/
def Refused (bump limit : Word) (lists : Nat → List Word) (k : ElemKind) (n : Nat) : Prop :=
  k.maxCap < n ∨ (n ≤ k.maxCap ∧ lists (allocClass k n) = [] ∧
    limit.toNat < bump.toNat + classBytes (allocClass k n))

/-- **`push`, growing, refused.** -/
theorem push_grow_refuses {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (push t k)) (hf : FnsOk P t k)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {cls : Nat}
    {xs : List Word} (h : ArrCell mem a 1 cls xs.length k xs)
    (hno : Refused bump limit lists k (growCap k xs.length)) (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := pushEnv a x } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hmc := k.maxCap_lt
  have hle := h.len_le_maxCap
  have hnlt : Cond.holds .ult .w64 (UInt64.ofNat xs.length) (UInt64.ofNat xs.length) = false := by
    rw [cond_ult_w64]; simp
  have hshl : BinOp.eval .shl .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 1) =
      some (UInt64.ofNat (xs.length <<< 1)) :=
    binOp_shl64 _ 1 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega)
  have hgc := growCap_eval (k := k) hle hmc
  have hg64 : growCap k xs.length < 2 ^ 64 := by unfold growCap; split <;> omega
  unfold pushEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      h.shell.cap_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 xs.length 1 (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hshl) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_select_eval (by arg_eval) (by arg_eval)
      (by arg_eval) (by arg_eval)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_select_eval (by arg_eval) (by arg_eval)
      (by arg_eval) (by arg_eval)) ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by rw [← hgc]; arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc hg64 hno _ clock)

/-- **`push`, copying, refused**: a shared packed array whose copy the arena cannot hold. -/
theorem push_shared_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (push t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed w) xs) (hsh : 1 < refs)
    (hno : Refused bump limit lists (.packed w) (xs.length + 1)) (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := pushEnv a x } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold IxCC.Rt.Rc.maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  unfold pushEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      h.shell.cap_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 xs.length 1 (by omega))) ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`set`, copying, refused**: a shared packed array whose copy the arena cannot hold. -/
theorem set_shared_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (set t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed w) xs) (hsh : 1 < refs) {j : Nat}
    (hj : j < xs.length) (hno : Refused bump limit lists (.packed w) xs.length)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } ::
      rest)) (clock + 2 + 1) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold IxCC.Rt.Rc.maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  unfold setEnv
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- **`pop`, copying, refused**: a shared non-empty packed array whose copy the arena cannot
hold. -/
theorem pop_shared_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (pop t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed w) xs) (hsh : 1 < refs)
    (hne : xs ≠ []) (hno : Refused bump limit lists (.packed w) (xs.length - 1))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := ({} : Env).insert 0 a } :: rest)) (clock + 2 + 1)
      (.resource .heap) := by
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold IxCC.Rt.Rc.maxCount at hmax
  have hne' : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hnz : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_sub64 xs.length 1 (by omega) (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne'
      (evalArgs_nil _) rfl rfl ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by omega) hno _ clock)

/-- Block 0 of `extract` (any kind): the run's start and length are computed, and the run goes on
to block 1 with them in registers 9 (start), 6 (length) and 7 (their sum). -/
theorem extract_head {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (extract t k)) {mem : Memory} {ctx a : Word} {xs : List Word}
    (h : ArrRead mem a k xs) {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64) :
    ∃ e : Env, e[0]? = some a ∧
      e[6]? = some (UInt64.ofNat (extractLen xs.length start stop)) ∧
      e[7]? = some (UInt64.ofNat (extractStart xs.length start stop +
        extractLen xs.length start stop)) ∧
      e[9]? = some (UInt64.ofNat (extractStart xs.length start stop)) ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 0, pos := 0, env := extractEnv a start stop } :: rest)) 0
        (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) := by
  have hlen := h.len_lt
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
  refine ⟨?e, ?h0, ?h6, ?h7, ?h9, fun rest => ?run⟩
  case run =>
    unfold extractEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size) ?_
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
    exact .refl _
  case h0 => env_lookup
  case h6 => env_lookup
  case h7 => env_lookup
  case h9 => env_lookup

/-- **`extract`, refused**: a packed array (live or static) whose run the arena cannot hold. -/
theorem extract_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (extract t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {xs : List Word}
    (h : ArrRead mem a (.packed w) xs) {start stop : Nat} (hs64 : start < 2 ^ 64)
    (ht64 : stop < 2 ^ 64)
    (hno : Refused bump limit lists (.packed w) (extractLen xs.length start stop))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := extractEnv a start stop } :: rest)) (clock + 2 + 1)
      (.resource .heap) := by
  have hlen := h.len_lt
  have hn : extractLen xs.length start stop < 2 ^ 64 := by unfold extractLen; split <;> omega
  obtain ⟨e, _, h6, _, _, hhead⟩ := extract_head hfn h hs64 ht64
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_trans0 (hhead rest) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc hn hno _ clock)

/-! ## The boxed copying paths

A boxed copying path increments the elements it keeps before it allocates. When the increments
return (`IncAll`, as in the paths' specifications) and the allocation is refused, the procedure
fails as the allocation does; the clock covers the increments (`2` per element) and the call. -/

/-- **`set`, copying, refused**: a shared boxed array whose copy the arena cannot hold. -/
theorem set_shared_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (set t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs) {j : Nat}
    (hj : j < xs.length) (hno : Refused bump limit lists .boxed xs.length) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ CellBytes a cls y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } ::
      rest)) (clock + 2 * xs.length + 4) (.resource .heap) := by
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep hf halloc h hincs hptr hcw
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold IxCC.Rt.Rc.maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  unfold setEnv
  rw [show clock + 2 * xs.length + 4 = (clock + 2 + 1) + (2 * xs.length + 1) by omega]
  refine Sem.Reaches.star (c := 2 * xs.length + 1) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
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

/-- **`push`, copying, refused**: a shared boxed array whose copy the arena cannot hold (or which
is at the largest capacity). -/
theorem push_shared_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (push t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a x : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs)
    (hno : Refused bump limit lists .boxed (xs.length + 1)) {mem0 : Memory}
    (hincs : IncAll mem xs mem0)
    (hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords xs y → ¬ AllocBytes ctx lists y ∧ ¬ CellBytes a cls y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := pushEnv a x } ::
      rest)) (clock + 2 * xs.length + 4) (.resource .heap) := by
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep hf halloc h hincs hptr hcw
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold IxCC.Rt.Rc.maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  unfold pushEnv
  rw [show clock + 2 * xs.length + 4 = (clock + 2 + 1) + (2 * xs.length + 1) by omega]
  refine Sem.Reaches.star (c := 2 * xs.length + 1) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      h.shell.cap_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 xs.length 1 (by omega))) ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc0 (by omega) hno _ clock)

/-- **`pop`, copying, refused**: a shared non-empty boxed array whose copy the arena cannot hold;
the elements kept are incremented first. -/
theorem pop_shared_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (pop t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs)
    (hne : xs ≠ []) (hno : Refused bump limit lists .boxed (xs.length - 1)) {mem0 : Memory}
    (hincs : IncAll mem (xs.take (xs.length - 1)) mem0)
    (hptr : ∀ y ∈ xs.take (xs.length - 1), Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords (xs.take (xs.length - 1)) y → ¬ AllocBytes ctx lists y ∧
      ¬ CellBytes a cls y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := ({} : Env).insert 0 a } :: rest))
      (clock + 2 * (xs.length - 1) + 4) (.resource .heap) := by
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep_take hf halloc h (Nat.sub_le _ _) hincs hptr hcw
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hlen := h.arrRead.len_lt
  have hmax := h.shell.refs_le
  unfold IxCC.Rt.Rc.maxCount at hmax
  have hne' : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hnz : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  rw [show clock + 2 * (xs.length - 1) + 4 = (clock + 2 + 1) + (2 * (xs.length - 1) + 1) by omega]
  refine Sem.Reaches.star (c := 2 * (xs.length - 1) + 1) (k := clock + 2 + 1) (s' := ?mid) ?pre
    ?post
  case pre =>
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.shell.size_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_sub64 xs.length 1 (by omega) (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne'
      (evalArgs_nil _) rfl rfl ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc0 (by omega) hno _ clock)

/-- **`extract`, refused**: a live boxed array whose run the arena cannot hold; the run's
elements are incremented first. -/
theorem extract_boxed_refuses {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (extract t .boxed)) (hf : FnsOk P t .boxed)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) {start stop : Nat}
    (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hno : Refused bump limit lists .boxed (extractLen xs.length start stop)) {mem0 : Memory}
    (hincs : IncAll mem (IxCC.Src.ArraySpec.extractList xs start stop) mem0)
    (hptr : ∀ y ∈ IxCC.Src.ArraySpec.extractList xs start stop, Cond.holds .tnz .w64 y 1 = false →
      y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords (IxCC.Src.ArraySpec.extractList xs start stop) y →
      ¬ AllocBytes ctx lists y ∧ ¬ CellBytes a cls y)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := extractEnv a start stop } :: rest))
      (clock + 2 * extractLen xs.length start stop + 4) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hle : extractStart xs.length start stop + extractLen xs.length start stop ≤ xs.length := by
    unfold extractStart extractLen; split <;> omega
  rw [extractList_eq] at hincs hptr hcw
  obtain ⟨_, _, halloc0, hincsR⟩ := incs_keep_range hf halloc h hle hincs hptr hcw
  obtain ⟨e, h0, h6, h7, h9, hhead⟩ := extract_head hfn h.arrRead hs64 ht64
  rw [show clock + 2 * extractLen xs.length start stop + 4 =
    (clock + 2 + 1) + (2 * extractLen xs.length start stop + 1) by omega]
  refine Sem.Reaches.star (c := 2 * extractLen xs.length start stop + 1) (k := clock + 2 + 1)
    (s' := ?mid) ?pre ?post
  case pre =>
    refine star_trans0 (hhead rest) ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsR ?_ (by omega)
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc0 (by omega) hno _ clock)

end IxCC.Rt.Rc.Array
