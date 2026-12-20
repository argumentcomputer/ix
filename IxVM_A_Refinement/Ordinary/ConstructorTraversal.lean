import IxVM_A_Refinement.Ordinary.OriginalMetadata
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Ingress.RawAnnotationErasure
import IxCK.Kernel.Inductives.Gate.Pins

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KLevel KKey addrTy ixAddr kciEnum)
open IxVM.Refinement.Decl (RawTmExact)
open Ix.Kernel (Expr)
open Ix.Kernel.Inductives.Gate (piCount ctorPins BlockFacts CtorRecord)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 120000

theorem fval_natCast {n : Nat} (hn : n < 18446744069414584321) : ZMod.val (n : F) = n :=
  ZMod.val_natCast_of_lt hn


theorem natCast_inj_small {a b : Nat} (ha : a < 18446744069414584321)
    (hb : b < 18446744069414584321) (h : (a : F) = (b : F)) : a = b := by
  have := congrArg ZMod.val h
  rwa [fval_natCast ha, fval_natCast hb] at this


theorem binop_sub_eq_zero_nat {a b : Nat} (ha : a < 18446744069414584321)
    (hb : b < 18446744069414584321)
    (op : evalBinOp .sub (.field (a : F) : SourceValue F) (.field (b : F)) = .ok (.field 0)) :
    a = b := by
  simp only [evalBinOp, Except.ok.injEq, Value.field.injEq] at op
  exact natCast_inj_small ha hb (sub_eq_zero.mp op)

theorem binop_add_one_nat {a : Nat} {v : SourceValue F}
    (op : evalBinOp .add (.field (a : F) : SourceValue F) (.field 1) = .ok v) :
    v = .field (((a + 1 : Nat) : F)) := by
  simp only [evalBinOp] at op
  injection op with hv
  rw [← hv]
  simp [Nat.cast_add]

theorem erase_piCount : ∀ e : KExpr, piCount e.eraseMeta = piCount e := by
  intro e
  induction e <;> simp_all [Expr.eraseMeta, piCount]

private theorem strip_piCount {e body : KExpr} {n : Nat}
    {bs : List (KExpr × Ix.Kernel.BinderMeta)} (strip : e.stripPis n = some (bs, body))
    (ends : ∀ d b m, body ≠ .forallE d b m) : piCount e = n := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at strip
    rw [strip.2]
    cases body <;> first | rfl | exact (ends _ _ _ rfl).elim
  | succ n ih =>
    cases e <;> simp only [Expr.stripPis] at strip <;> try cases strip
    obtain ⟨⟨rest, tail⟩, stripped, result⟩ := Option.map_eq_some_iff.mp strip
    obtain ⟨_, rfl⟩ := Prod.mk.inj result
    rw [piCount, ih stripped]


theorem returned_fields {κ : _root_.Address → KKey} {k : Nat} {γ : Nat → KExpr}
    {raw ty : KExpr} {np nf : Nat} {p idx nl b i r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (small : np + nf < 18446744069414584321)
    (represented : RawTmExact κ 0 γ h k raw ty p)
    (check : ObsFn W "KernelCheck::check_ctor_return_type"
      [p, .field (np : F), idx, .field (nf : F), nl, b, i] h r h' cs) :
    piCount raw = np + nf := by
  match Obs.«KernelCheck::check_ctor_return_type».obs check with
  | .run (op37 := add) (ev14 := peel) (ev54 := view) (ld90 := head) .. =>
    rw [Decl.evalBinOp_add_nat np nf add] at peel
    obtain ⟨rfl, _, _, _, _, strip, -, -, -, body⟩ :=
      Decl.peel_n_foralls_raw_bounded_spec (np + nf) small represented peel
    obtain ⟨_, _, _, _, _, _, tup, hd, -, -, rfl, rfl⟩ :=
      Decl.collect_spine_raw_spec body view
    injection tup with xs
    injection xs with same _
    subst same
    obtain ⟨_, _, rfl, rfl, -⟩ := hd.const_of_load head
    exact strip_piCount strip (Decl.mkAppN_const_not_forallE _ _ _)

def Traversal (calls : List (Call F)) (ind : Ixon.Inductive)
    (xrc xni xblk : SourceValue F) (k c : Nat) (h : Heap F) : Prop :=
  ∃ r h' cs, (∀ cl ∈ cs, cl ∈ calls) ∧
    ObsFn W "KernelCheck::check_modeled_ctors"
      [xrc, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
        .field (ind.lvls.toNat : F), xblk, .field (k : F), .field 0, .field (c : F)] h r h' cs

theorem Traversal.cons {calls : List (Call F)} {ind : Ixon.Inductive}
    {xrc xni xblk : SourceValue F} {k c : Nat} {h : Heap F}
    (step : Traversal calls ind xrc xni xblk k c h)
    (left : c < ind.ctors.size) (small : ind.ctors.size < 72057594037927936) :
    ∃ ptr ty blk i nf m cs before after output checks next,
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (c : F)] h ptr m cs ∧
      loadValue m ptr = .ok (.construct kciEnum "Ctor"
        [.field (ind.lvls.toNat : F), ty, blk, i, .field (c : F), .field (ind.params.toNat : F),
          nf, .field 0]) ∧
      Heap.Extends m before ∧
      (∃ pre post result sub, Heap.Extends m pre ∧
        (⟨"KernelCheck::validate_expr_well_scoped", [ty, .field 0, .field (ind.lvls.toNat : F)], pre⟩ : Call F) ∈ calls ∧
        ObsFn W "KernelCheck::validate_expr_well_scoped"
          [ty, .field 0, .field (ind.lvls.toNat : F)] pre result post sub) ∧
      ObsFn W "KernelCheck::check_ctor_return_type"
        [ty, .field (ind.params.toNat : F), xni, nf, .field (ind.lvls.toNat : F),
          xblk, .field (k : F)] before output after checks ∧
      Heap.Extends after next ∧ Traversal calls ind xrc xni xblk k (c + 1) next := by
  obtain ⟨r, h', cs, sub, matched⟩ := step
  · match Obs.«KernelCheck::check_modeled_ctors».obs matched with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other (m319 := m3) (m387 := m3a) (ev49 := load) (ld43 := ld) (ev154 := address)
        (heq233 := ci) (heq261 := nl) (heq289 := np) (heq317 := safe)
        (ev331 := val) (hm395 := alloc) (ev368 := sort) (ev412 := safety) (ev442 := result)
        (ev512 := proj) (ev561 := role) (op669 := op) (ev590 := rest) (hc671 := hc) .. =>
      rw [ci, nl, np, safe] at ld
      rw [np] at result
      obtain rfl := binop_add_one_nat op
      have extra : Heap.Extends m3 m3a := by rw [alloc]; exact Heap.Extends.snoc _ _
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        fun _ hm => sub _ (by rw [hc]; simp [hm]), load, ld,
        address.heap_extends.trans <| val.heap_extends.trans <| extra.trans <|
          sort.heap_extends.trans safety.heap_extends,
        ⟨_, _, _, _, address.heap_extends, sub _ (by rw [hc]; simp), val⟩,
        result, proj.heap_extends.trans role.heap_extends, _, _, _,
        fun _ hm => sub _ (by rw [hc]; simp [hm]), rest⟩

end IxVM_A.Ordinary
