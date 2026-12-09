import IxCC.Rt.Rc.Array.Proof.OpsExtract
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Rt.BigNat.LeafCell
import IxCC.BigNat.Proof.NatEntry

/-! # `natToLimbs`, specified

`wrapToLimbs t` (`t` the `.packed .w64` table) on its three paths, in any program holding it, the
`.packed .w64` allocation procedures (`FnsOk`) and `Ops.extract` of that kind:

* `wrapToLimbs_zero`: the immediate of `0` returns the empty array immediate `1`, memory unchanged;
* `wrapToLimbs_small`: the immediate of `0 < m < 2^63` returns a fresh one-element cell `[m]`;
* `wrapToLimbs_big`: the address of a natural's leaf cell returns a fresh array cell holding the
  same limbs; the leaf cell is read, not released, and keeps everything.

In every case the result's elements are `NatRep.limbsOf n` as words (`NatLeafCell.limbs_eq`,
`limbsOf_small`), the elements `Src.ArrOp.eval .toLimbs` computes. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr)
open IxCC.X86 (Memory)
open Ops

/-- The limbs of a leaf cell are the canonical limbs of its natural. -/
theorem _root_.IxCC.Rt.BigNat.NatLeafCell.limbs_eq {mem : Memory} {addr : Word}
    {refs cls cap : Nat} {limbs : List Word} {n : Nat}
    (h : IxCC.Rt.BigNat.NatLeafCell mem addr refs cls cap limbs n) :
    limbs = (IxCC.NatRep.limbsOf n).map UInt64.ofNat := by
  have ht := IxCC.BigNat.NatEntry.toLimbs_toNat h.wf
  rw [h.val] at ht
  rw [← IxCC.NatRep.toList_toLimbs, ht]

/-- A positive natural below `2^64` is one limb. -/
theorem limbsOf_small {m : Nat} (h0 : 0 < m) (h64 : m < 2 ^ 64) :
    IxCC.NatRep.limbsOf m = [m] := by
  have hb : IxCC.NatRep.limbBase = 2 ^ 64 := rfl
  rw [IxCC.NatRep.limbsOf_of_ne (by omega), hb, Nat.mod_eq_of_lt h64, Nat.div_eq_of_lt h64]
  rfl

/-- The registers of `wrapToLimbs` at its entry. -/
def toLimbsEnv (w : Word) : Env := ({} : Env).insert 0 w

/-- **`natToLimbs` of `0`**: the empty array immediate. -/
theorem wrapToLimbs_zero {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapToLimbs t)) (mem : Memory) (ctx : Word) :
    Returns1 P fn (toLimbsEnv (UInt64.ofNat (2 * 0 + 1))) mem ctx 0 1 mem := by
  refine returns1_of_star (lbl := 4) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    unfold toLimbsEnv
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_shr64 1 1 (by decide) (by decide))) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case ha => arg_eval

/-- **`natToLimbs` of `0 < m < 2^63`**: a fresh cell holding the one limb `m`. -/
theorem wrapToLimbs_small {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapToLimbs t)) (hf : FnsOk P t.ops (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {m : Nat} (h0 : 0 < m)
    (h63 : m < 2 ^ 63) (hroom : AllocRoom bump limit lists (.packed .w64) 1) :
    ∃ b mem' bump' lists',
      Returns1 P fn (toLimbsEnv (UInt64.ofNat (2 * m + 1))) mem ctx 3 b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed .w64) 1)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) 1)) (.packed .w64)
        ((IxCC.NatRep.limbsOf m).map UInt64.ofNat) ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed .w64) 1)) ∧
      (∀ c n, Allocated base bump lists c n →
        Allocated base bump' lists' c n ∧
          (c.toNat + n ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed .w64) 1) ≤ c.toNat)) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) 1) y) ∧
      AllocStep bump lists (allocClass (.packed .w64) 1) b bump' lists' := by
  have hn : 1 ≤ (ElemKind.packed .w64).maxCap := by decide
  obtain ⟨_, _, hcap⟩ := allocClass_spec (.packed .w64) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  have hcell := hd.cell
  have hs := hcell.shell
  have h24 := hs.classBytes_ge_24
  have hfit := hs.fit
  have h8 := hs.off8
  have hroom1 : ([] : List Word).length <
      (ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) 1) := by
    simp only [List.length_nil]; omega
  obtain ⟨hja, hjb⟩ := hs.elem_toNat hroom1
  have hpo : arrayPayloadOffset = 24 := rfl
  have hbw : (ElemKind.packed .w64).bytes = 8 := rfl
  rw [hpo, hbw, List.length_nil] at hjb
  have hfits : (ElemKind.packed .w64).Fits (UInt64.ofNat m) := (UInt64.ofNat m).toNat_lt
  obtain ⟨hwr1, hwr2, _⟩ := hcell.push_writes hroom1 (UInt64.ofNat m)
  have hcell2 := hcell.pushElem hroom1 hfits
  have hf1 := MemFrame.write m1 .w64 (elemAddr b (.packed .w64) ([] : List Word).length)
    (UInt64.ofNat m) (by rw [hja, hpo, hbw, List.length_nil]; simp only [X86.Width.bytes]; omega)
  have hf2 := MemFrame.write (m1.write .w64 (elemAddr b (.packed .w64) ([] : List Word).length)
    (UInt64.ofNat m)) .w64 (b + 8) (UInt64.ofNat (([] : List Word).length + 1))
    (by rw [h8]; simp only [X86.Width.bytes]; omega)
  have hfr : MemFrame m1 _ (CellBytes b (allocClass (.packed .w64) 1)) :=
    (hf1.mono (fun x hx => by
      unfold Span at hx; rw [hja, hpo, hbw, List.length_nil] at hx; unfold CellBytes
      simp only [X86.Width.bytes] at hx; omega)).trans
    (hf2.mono (fun x hx => by
      unfold Span at hx; rw [h8] at hx; unfold CellBytes
      simp only [X86.Width.bytes] at hx; omega))
  rw [limbsOf_small h0 (by omega)]
  refine ⟨b, _, bump', lists', ?_, by simpa using hcell2,
    hd.alloc.frame hfr (fun x hx => hd.allocated.not_allocBytes hd.alloc x hx.1 hx.2),
    hd.allocated, hd.keeps, hd.frame.trans (hfr.mono (fun x hx => Or.inr hx)), hd.step⟩
  have hshr : BinOp.eval .shr .w64 (UInt64.ofNat (2 * m + 1)) (UInt64.ofNat 1) =
      some (UInt64.ofNat m) := by
    rw [binOp_shr64 _ 1 (by decide) (by omega), Nat.shiftRight_eq_div_pow]
    congr 2; omega
  have htag : UInt64.ofNat (2 * m + 1) &&& 1 = 1 := by
    rw [show (1 : Word) = UInt64.ofNat 1 from rfl, u64_and_ofNat (by omega) (by decide),
      Nat.and_one_is_mod]
    congr 1; omega
  have hodd : Cond.holds .tnz .w64 (UInt64.ofNat (2 * m + 1)) (UInt64.ofNat 1) = true := by
    simp only [Cond.holds, w64_trunc]
    rw [show UInt64.ofNat 1 = (1 : Word) from rfl, htag]; decide
  have hne : Cond.holds .eq .w64 (UInt64.ofNat m) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    apply beq_false_of_ne
    intro heq
    have := congrArg UInt64.toNat heq
    rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this
    omega
  refine returns1_of_star (lbl := 2) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    unfold toLimbsEnv
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hodd
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hshr) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_call1_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      hret ?_ (by omega)
    have he : elemAddr b (.packed .w64) ([] : List Word).length = b + UInt64.ofNat 24 := rfl
    refine star_store hfn rfl (by body_pos) rfl
      (by rw [he]; exact cellAddr_eval (off := 24) (by env_lookup)) (by arg_eval) hwr1 ?_
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hwr2 ?_
    exact .refl _
  case ha => arg_eval

/-- **`natToLimbs` of a natural's leaf cell**: a fresh array cell holding its limbs, in
`copyCharges (.packed .w64) |limbs| + 5` charges; the leaf cell is read, not released. -/
theorem wrapToLimbs_big {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapToLimbs t)) (hf : FnsOk P t.ops (.packed .w64))
    (hx : P.funcs[t.extract]? = some (extract t.ops (.packed .w64)))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {limbs : List Word} {n : Nat} (h : IxCC.Rt.BigNat.NatLeafCell mem a refs cls cap limbs n)
    (ha : Allocated base bump lists a (classBytes cls))
    (hroom : AllocRoom bump limit lists (.packed .w64) limbs.length) :
    ∃ b mem' bump' lists',
      Returns1 P fn (toLimbsEnv a) mem ctx (copyCharges (.packed .w64) limbs.length + 5) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed .w64) limbs.length)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) limbs.length)) (.packed .w64)
        ((IxCC.NatRep.limbsOf n).map UInt64.ofNat) ∧
      IxCC.Rt.BigNat.NatLeafCell mem' a refs cls cap limbs n ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed .w64) limbs.length)) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) limbs.length) y) ∧
      AllocStep bump lists (allocClass (.packed .w64) limbs.length) b bump' lists' := by
  have hlen := h.cell.arrRead.len_lt
  have hne : limbs ≠ [] := by
    rw [h.limbs_eq, ne_eq, List.map_eq_nil_iff, IxCC.NatRep.limbsOf_of_ne (by
      have := h.ge; unfold Own.natCellMin at this; omega)]
    exact List.cons_ne_nil _ _
  have hpos : 0 < limbs.length := List.length_pos_iff.mpr hne
  have hEL : extractLen limbs.length 0 limbs.length = limbs.length := by
    unfold extractLen; simp [hpos]
  have hEX : IxCC.Src.ArraySpec.extractList limbs 0 limbs.length = limbs := by
    rw [extractList_eq]; unfold extractStart; simp [hEL]
  rw [← hEL] at hroom
  obtain ⟨b, mem', bump', lists', hret, hb, ha', hal, hAb, hAa, hkeep, hfr, hstep⟩ :=
    extract_packed_step hx hf halloc h.cell ha (start := 0) (stop := limbs.length) (by decide)
      (by omega) hroom
  rw [hEL] at hret hb hAb hfr hstep
  rw [hEX] at hb
  have heven : Cond.holds .tnz .w64 a (UInt64.ofNat 1) = false := by
    simp only [Cond.holds, w64_trunc]
    rw [show UInt64.ofNat 1 = (1 : Word) from rfl, h.even]; decide
  refine ⟨b, mem', bump', lists', ?_, by rw [← h.limbs_eq]; exact hb, ⟨ha', h.wf, h.val, h.ge⟩,
    hal, hAb, hAa, hkeep, hfr, hstep⟩
  refine returns1_of_star (lbl := 3) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    unfold toLimbsEnv
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heven
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.cell.shell.size_load) ?_
    refine star_call1_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hx rfl hret ?_ (by omega)
    exact .refl _
  case ha => arg_eval

end IxCC.Rt.Rc.Array
