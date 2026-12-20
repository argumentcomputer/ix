import IxVM_A_Refinement.Ordinary.MemberInputs
import IxVM_A_Refinement.Ordinary.TargetParent

/-! # The head of each constructor's return type -/

namespace IxVM_A.Ordinary.Declared

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (addrTy ixAddr KExpr KKey)
open Ix.Kernel (Expr Level BinderMeta)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2800000

private theorem headAddress {calls cs : List (Call F)} {a b : ByteAddr} {p block r : SV}
    {h m : Heap F} {i : Nat}
    (bounded : Bounded calls) (unique : ¬ HashConflict calls)
    (sub : ∀ cl ∈ cs, cl ∈ calls)
    (small : i < 72057594037927936) (pa : AddressRef h a p) (pb : AddressRef h b block)
    (run : ObsFn Obs.W "KernelCheck::assert_return_head_is_parent"
      [p, block, .field (i : F)] h r m cs) (ind : Ixon.Inductive) :
    ixAddr a = memberAddr (ixAddr b) i (.indc ind) := by
  match Obs.«KernelCheck::assert_return_head_is_parent».obs run with
  | .run (cs15 := src) (ev17 := load) (ld11 := member) (ev112 := same)
      (heq135 := equal) (heq163 := index) (hc168 := parts) .. =>
    have included : ∀ cl ∈ src, cl ∈ calls :=
      fun cl mem => sub cl (by rw [parts]; simp [mem])
    have bound := RomBound.bounded_mono bounded included
    obtain ⟨owner, _, raw, c, ip, _, _, _, addr, _, verified, hash, read,
      proj, parent, _, _, _, _, _, size, _, _, idx, _⟩ := targetParent bound load member
    obtain ⟨_, bytes, c', _, hashed, digest, decoded, _, valid, _⟩ :=
      Ingress.get_ci_spec bound pa load
    have eq : bytes = raw := Classical.byContradiction fun ne =>
      unique ⟨_, _, Core.hashed_mono included hashed, Core.hashed_mono included hash, ne,
        digest.trans (verified.eq pa).symm⟩
    subst bytes
    cases Except.ok.inj (decoded.symm.trans read)
    have canonical := (LoadedReads.iprj_canonical ind read valid proj).2
    have test := (Lib.address_eq_spec same addr
      (Bytes.repAddressRef_heapMono₂ addrTy load.heap_extends pb)).1
    rw [equal] at test
    have sameOwner : owner = b := by
      by_cases he : owner = b
      · exact he
      rw [ite_eq_right he] at test
      exact (one_ne_zero (Value.field.inj test)).elim
    have atI : ip.idx.toNat = i :=
      Ingress.natCast_inj_56 size small (Value.field.inj (idx.symm.trans index))
    rw [parent, sameOwner, atI] at canonical
    exact digest.symm.trans canonical

def Returns (n : Nat) (type : KExpr) (key : KKey) (nl : Nat) : Prop :=
  ∃ bs body, type.stripPis n = some (bs, body) ∧
    body.getAppFn = .const key ((List.range nl).map Level.param)

theorem returnedHead {κ : _root_.Address → KKey} {k : Nat} {γ : Nat → KExpr}
    {raw ty : KExpr} {np nf nl i : Nat} {p idx b r : SV} {addr : ByteAddr}
    {h h' : Heap F} {cs : List (Call F)}
    (bounded : Bounded cs) (unique : ¬ HashConflict cs)
    (tiny : nl < 4294967296) (index : i < 72057594037927936)
    (small : np + nf < 18446744069414584321)
    (represented : Decl.RawTmExact κ 0 γ h k raw ty p)
    (base : AddressRef h addr b)
    (check : ObsFn Obs.W "KernelCheck::check_ctor_return_type"
      [p, .field (np : F), idx, .field (nf : F), .field (nl : F), b, .field (i : F)] h r h' cs)
    (ind : Ixon.Inductive) :
    Returns (np + nf) raw (κ (memberAddr (ixAddr addr) i (.indc ind))) nl := by
  match Obs.«KernelCheck::check_ctor_return_type».obs check with
  | .run (op37 := add) (ev14 := peel) (ev54 := view) (ld90 := head)
      (ev121 := parent) (cs157 := lvlCalls) (ev159 := levels) (hc397 := parts) .. =>
    rw [Decl.evalBinOp_add_nat np nf add] at peel
    obtain ⟨rfl, _, _, _, _, strip, _, _, _, body⟩ :=
      Decl.peel_n_foralls_raw_bounded_spec (np + nf) small represented peel
    obtain ⟨_, _, _, _, _, _, tup, hd, _, _, rfl, rfl⟩ :=
      Decl.collect_spine_raw_spec body view
    injection tup with xs
    injection xs with same _
    subst same
    obtain ⟨a, us, rfl, rfl, key, lvls⟩ := hd.const_of_load head
    have actual := headAddress bounded unique (fun cl mem => by rw [parts]; simp [mem])
      index key (Bytes.repAddressRef_heapMono₂ addrTy view.heap_extends base) parent ind
    have lim : Bounded lvlCalls := RomBound.bounded_mono bounded
      (fun cl mem => by rw [parts]; simp [mem])
    obtain ⟨params, _⟩ := Decl.assert_lvls_are_params_spec nl 0 (by omega) lim
      (lvls.mono parent.heap_extends) levels
    refine ⟨_, _, strip, ?_⟩
    rw [Expr.getAppFn_mkAppN, actual, params]
    simp [Expr.getAppFn]

end IxVM_A.Ordinary.Declared
