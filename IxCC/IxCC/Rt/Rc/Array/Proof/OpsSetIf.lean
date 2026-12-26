import IxCC.Rt.Rc.Array.Proof.OpsRefuse
import IxCC.Rt.Rc.Array.Proof.OpsInPlace

/-! # `setIfInBounds`, specified

`Ops.setIfInBounds k setFn` reads the size; in range it calls `set k` at `setFn`, out of range it
returns the array as it is (and, boxed, the element as the one to drop). So every path of `set`
is a path of `setIfInBounds` with one charge more, whichever of `set`'s specifications holds:

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `setIfInBounds (.packed w)` | in range: any return of `set` | `setIfInBounds_packed_set` | `c + 1` |
| `setIfInBounds .boxed` | in range: any return of `set` | `setIfInBounds_boxed_set` | `c + 1` |
| `setIfInBounds k` | in range: any end of `set` (a refusal) | `setIfInBounds_set_reaches` | clock `k + 1` |
| `setIfInBounds (.packed w)` | out of range | `setIfInBounds_packed_out` | `0` |
| `setIfInBounds .boxed` | out of range | `setIfInBounds_boxed_out` | `0` |

The array is any array the reads can read (`ArrRead`: live or static). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)
open IxCC.X86 (Memory)
open Ops

/-- **In range, packed**: `set`'s return. -/
theorem setIfInBounds_packed_set {P : Program} {fn setFn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (setIfInBounds (.packed w) setFn))
    (hs : P.funcs[setFn]? = some (set t (.packed w)))
    {mem mem' : Memory} {ctx a x r : Word} {xs : List Word} (h : ArrRead mem a (.packed w) xs)
    {j c : Nat} (hj : j < xs.length)
    (hset : Returns1 P setFn (setEnv a j x) mem ctx c r mem') :
    Returns1 P fn (setEnv a j x) mem ctx (c + 1) r mem' := by
  have hlen := h.len_lt
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  refine returns1_of_star (lbl := 1) (env' := (((((({} : Env).insert 0 a).insert 1
    (UInt64.ofNat j)).insert 2 x).insert 3 (UInt64.ofNat xs.length)).insert 4 r)) hfn rfl rfl
    (by arg_eval) (fun rest => ?_)
  unfold setEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.size) ?_
  refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
    (evalArgs_nil _) rfl rfl ?_
  let E : Env := (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat j)).insert 2 x).insert 3
    (UInt64.ofNat xs.length)
  exact star_call hfn rfl (by body_pos) rfl (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval))
    hs rfl (hset { fn, label := 1, pos := 1, env := E, dsts := [4] } rest 4 rfl)

/-- **In range, boxed**: `set`'s return (the array and the element to drop). -/
theorem setIfInBounds_boxed_set {P : Program} {fn setFn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (setIfInBounds .boxed setFn))
    (hs : P.funcs[setFn]? = some (set t .boxed))
    {mem mem' : Memory} {ctx a x r₁ r₂ : Word} {xs : List Word} (h : ArrRead mem a .boxed xs)
    {j c : Nat} (hj : j < xs.length)
    (hset : Returns2 P setFn (setEnv a j x) mem ctx c r₁ r₂ mem') :
    Returns2 P fn (setEnv a j x) mem ctx (c + 1) r₁ r₂ mem' := by
  have hlen := h.len_lt
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  refine returns2_of_star (lbl := 1) (env' := ((((((({} : Env).insert 0 a).insert 1
    (UInt64.ofNat j)).insert 2 x).insert 3 (UInt64.ofNat xs.length)).insert 4 r₁).insert 5 r₂))
    hfn rfl rfl (by arg_eval) (by arg_eval) (fun rest => ?_)
  unfold setEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.size) ?_
  refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
    (evalArgs_nil _) rfl rfl ?_
  let E : Env := (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat j)).insert 2 x).insert 3
    (UInt64.ofNat xs.length)
  exact star_call hfn rfl (by body_pos) rfl (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval))
    hs rfl (hset { fn, label := 1, pos := 1, env := E, dsts := [4, 5] } rest 4 5 rfl)

/-- **In range, any end**: a run of `set` that ends (a refusal, say) is a run of
`setIfInBounds` that ends the same way, one charge later. -/
theorem setIfInBounds_set_reaches {P : Program} {fn setFn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (setIfInBounds k setFn)) (hs : P.funcs[setFn]? = some (set t k))
    {mem : Memory} {ctx a x : Word} {xs : List Word} (h : ArrRead mem a k xs) {j : Nat}
    (hj : j < xs.length) {clock : Nat} {r : Sem.Result (List Word × Memory)}
    (hset : ∀ rest : List Frame, Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn := setFn, label := 0, pos := 0, env := setEnv a j x } :: rest)) clock r)
    (rest : List Frame) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } ::
      rest)) (clock + 1) r := by
  have hlen := h.len_lt
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  unfold setEnv
  cases k with
  | boxed =>
    refine Sem.Reaches.star (c := 0) (k := clock + 1) (s' := ?mid) ?pre ?post
    case pre =>
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        h.size) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      exact .refl _
    case post =>
      exact reaches_call hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hs rfl (hset _)
  | packed w =>
    refine Sem.Reaches.star (c := 0) (k := clock + 1) (s' := ?mid) ?pre ?post
    case pre =>
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        h.size) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      exact .refl _
    case post =>
      exact reaches_call hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hs rfl (hset _)

/-- **Out of range, packed**: the array as it is, nothing written. -/
theorem setIfInBounds_packed_out {P : Program} {fn setFn : FunId} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (setIfInBounds (.packed w) setFn))
    {mem : Memory} {ctx a x : Word} {xs : List Word} (h : ArrRead mem a (.packed w) xs) {j : Nat}
    (hj : xs.length ≤ j) (hj64 : j < 2 ^ 64) :
    Returns1 P fn (setEnv a j x) mem ctx 0 a mem := by
  have hlen := h.len_lt
  have hge : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = false := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt hj64, u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  refine returns1_of_star (lbl := 2) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    unfold setEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case ha => arg_eval

/-- **Out of range, boxed**: the array as it is, and the element returned to drop. -/
theorem setIfInBounds_boxed_out {P : Program} {fn setFn : FunId}
    (hfn : P.funcs[fn]? = some (setIfInBounds .boxed setFn))
    {mem : Memory} {ctx a x : Word} {xs : List Word} (h : ArrRead mem a .boxed xs) {j : Nat}
    (hj : xs.length ≤ j) (hj64 : j < 2 ^ 64) :
    Returns2 P fn (setEnv a j x) mem ctx 0 a x mem := by
  have hlen := h.len_lt
  have hge : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = false := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt hj64, u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  refine returns2_of_star (lbl := 2) (env' := ?env) hfn rfl rfl ?ha ?hb (fun rest => ?run)
  case run =>
    unfold setEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      h.size) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case ha => arg_eval
  case hb => arg_eval

end IxCC.Rt.Rc.Array
