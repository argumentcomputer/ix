import IxCC.Rt.Rc.Array.Limbs
import IxCC.Rt.Rc.Array.Proof.OpsCopying
import IxCC.Rt.Rc.Array.Proof.NatCell
import IxCC.BigNat.Proof.NatEntry
import IxCC.Rt.Rc.Array.Proof.OpsStatic
import IxCC.Rt.Rc.Proof.InitPool

/-! # `toLimbs` and `ofLimbs`, specified (obligation O15 of lane nat-rc, runtime half)

The two representation primitives of `Nat` (`Ops.toLimbs`, `Ops.ofLimbs`, `Limbs.lean`), path by
path, in any program that holds the procedure at `fn` and the packed 64-bit kind's procedures where
`t` says (`FnsOk P t (.packed .w64)`). A natural is a tagged word `2n+1` below `2^63`
(`Rt.natWord`) or a natural cell (`NatCell`) at or above it; an array of limbs is a live packed
64-bit array cell (`ArrCell … (.packed .w64) xs`). The meaning is the library's:
`IxCC.NatRep.toLimbs n` (the canonical limbs) and `IxCC.NatRep.ofLimbs xs.toArray` (the natural
the limbs denote, canonical or not).

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `toLimbs` | a tagged word (`0`, one limb) | `toLimbs_imm` | `3` |
| `toLimbs` | a unique natural cell | `toLimbs_unique` | `0` |
| `toLimbs` | a shared natural cell | `toLimbs_shared` | `\|limbs\| + 5` |
| `ofLimbs` | below `2^63`, unique | `ofLimbs_imm_unique` | `\|xs\| − L + 2` |
| `ofLimbs` | below `2^63`, shared | `ofLimbs_imm_shared` | `\|xs\| − L + 1` |
| `ofLimbs` | at or above `2^63`, unique | `ofLimbs_big_unique` | `\|xs\| − L` |
| `ofLimbs` | at or above `2^63`, shared | `ofLimbs_big_shared` | `\|xs\| + 5` |

`L = trimLen xs` is the count of limbs `ofLimbs` keeps: all but the trailing zero limbs, which
is what the library's `BigNat.normalize` keeps (`normalize_toArray`). The unique paths change the
cell's kind in place: a natural cell is returned as the array of its limbs as it is, and an array
of limbs whose natural is at or above `2^63` is returned as the natural's cell with its size
lowered to `L`. The other paths copy into a fresh cell (or return a tagged word) and release the
argument by the one release, which recycles a unique cell at once and lowers a shared one's
count. A static argument (count word negative) takes the copying paths too; its specifications
come with the literal pool. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr storeCount storeCount_frame freeHeadAddress recycleParent)
open IxCC.X86 (Memory)
open Ops

/-! ## The limbs `ofLimbs` keeps -/

section Trim

open IxCC.BigNat (normalize)

private theorem normalize_empty {a : Array UInt64} (h : a.size = 0) : normalize a = a := by
  conv => lhs; unfold normalize
  simp [h]

private theorem normalize_pop {a : Array UInt64} (hpos : 0 < a.size) (hz : a[a.size - 1] = 0) :
    normalize a = normalize a.pop := by
  conv => lhs; unfold normalize
  simp [hpos, hz]

private theorem normalize_stop {a : Array UInt64} (hpos : 0 < a.size) (hz : a[a.size - 1] ≠ 0) :
    normalize a = a := by
  conv => lhs; unfold normalize
  simp [hpos, hz]

/-- `normalize` keeps a prefix, and every limb it drops is zero. -/
theorem normalize_prefix : ∀ (n : Nat) (a : Array UInt64), a.size = n →
    (normalize a).toList = a.toList.take (normalize a).size ∧
      ∀ j (hj : j < a.size), (normalize a).size ≤ j → a[j] = 0
  | 0, a, h => by
    rw [normalize_empty h]
    exact ⟨(List.take_of_length_le (Nat.le_of_eq Array.length_toList)).symm,
      fun j hj _ => absurd hj (by omega)⟩
  | n + 1, a, h => by
    have hpos : 0 < a.size := by omega
    by_cases hz : a[a.size - 1] = 0
    · rw [normalize_pop hpos hz]
      have hps : a.pop.size = n := by simp [h]
      obtain ⟨h1, h2⟩ := normalize_prefix n a.pop hps
      have hs := IxCC.BigNat.size_normalize_le a.pop
      refine ⟨?_, fun j hj hle => ?_⟩
      · rw [h1, Array.toList_pop, List.dropLast_eq_take, List.take_take, Array.length_toList]
        congr 1; omega
      · by_cases hjn : j = a.size - 1
        · subst hjn; exact hz
        · have hj' : j < a.pop.size := by rw [hps]; omega
          have := h2 j hj' hle
          rwa [Array.getElem_pop] at this
    · rw [normalize_stop hpos hz]
      exact ⟨(List.take_of_length_le (Nat.le_of_eq Array.length_toList)).symm,
        fun j hj hle => absurd hj (by omega)⟩

/-- The count of limbs `ofLimbs` keeps of `xs`: all but its trailing zero limbs. -/
def trimLen (xs : List Word) : Nat := (normalize xs.toArray).size

theorem trimLen_le (xs : List Word) : trimLen xs ≤ xs.length := by
  have := IxCC.BigNat.size_normalize_le xs.toArray
  simpa [trimLen] using this

/-- The kept limbs are the library's normal form. -/
theorem normalize_toArray (xs : List Word) :
    normalize xs.toArray = (xs.take (trimLen xs)).toArray := by
  have h := (normalize_prefix _ xs.toArray rfl).1
  apply Array.toList_inj.mp
  rw [h]
  simp [trimLen]

/-- Every dropped limb is zero. -/
theorem trimLen_zeros (xs : List Word) :
    ∀ j (hj : j < xs.length), trimLen xs ≤ j → xs[j] = 0 := by
  intro j hj hle
  have := (normalize_prefix _ xs.toArray rfl).2 j (by simpa using hj) hle
  simpa using this

/-- The top kept limb is not zero. -/
theorem trimLen_top (xs : List Word) (h : 0 < trimLen xs) :
    ∃ hl : trimLen xs - 1 < xs.length, xs[trimLen xs - 1] ≠ 0 := by
  have hL := trimLen_le xs
  have hw := IxCC.BigNat.wf_normalize xs.toArray
  rw [normalize_toArray] at hw
  have hsz : (xs.take (trimLen xs)).toArray.size = trimLen xs := by simp; omega
  refine ⟨by omega, ?_⟩
  rcases hw with h0 | h1
  · omega
  · rw [hsz, IxCC.BigNat.getLimb_lt (by rw [hsz]; omega)] at h1
    simpa using h1

/-- The kept limbs are canonical. -/
theorem wf_trim (xs : List Word) : IxCC.BigNat.WF (xs.take (trimLen xs)).toArray := by
  rw [← normalize_toArray]
  exact IxCC.BigNat.wf_normalize _

/-- The kept limbs denote the natural all of them denote. -/
theorem toNat_trim (xs : List Word) :
    IxCC.BigNat.toNat (xs.take (trimLen xs)).toArray = IxCC.NatRep.ofLimbs xs.toArray := by
  rw [← normalize_toArray, IxCC.BigNat.toNat_normalize, IxCC.BigNat.NatEntry.ofLimbs_eq_toNat]

/-- No limb kept: the natural is `0`. -/
theorem ofLimbs_of_trim_zero {xs : List Word} (h : trimLen xs = 0) :
    IxCC.NatRep.ofLimbs xs.toArray = 0 := by
  rw [← toNat_trim, h]
  rfl

/-- One limb kept: the natural is its number. -/
theorem ofLimbs_of_trim_one {xs : List Word} (h : trimLen xs = 1) (h0 : 0 < xs.length) :
    IxCC.NatRep.ofLimbs xs.toArray = xs[0].toNat := by
  rw [← toNat_trim, h]
  obtain ⟨y, ys, rfl⟩ : ∃ y ys, xs = y :: ys := by
    cases xs with
    | nil => simp at h0
    | cons y ys => exact ⟨y, ys, rfl⟩
  have := IxCC.BigNat.NatEntry.toNat_mk_cons y []
  simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_zero]
  rw [show (y :: ([] : List Word)).toArray = Array.mk [y] from rfl, this]
  have h0 : IxCC.BigNat.toNat (Array.mk ([] : List UInt64)) = 0 := rfl
  rw [h0]; omega

/-- Two limbs or more kept: the natural is at least `2^64`. -/
theorem ofLimbs_of_trim_two {xs : List Word} (h : 2 ≤ trimLen xs) :
    2 ^ 64 ≤ IxCC.NatRep.ofLimbs xs.toArray := by
  have hL := trimLen_le xs
  rw [← toNat_trim]
  have hsz : (xs.take (trimLen xs)).toArray.size = trimLen xs := by simp; omega
  have := IxCC.BigNat.toNat_ge_top _ (wf_trim xs) (by rw [hsz]; omega)
  rw [hsz] at this
  have hp : (2 ^ 64 : Nat) ≤ (2 ^ 64) ^ (trimLen xs - 1) := by
    calc (2 ^ 64 : Nat) = (2 ^ 64) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (2 ^ 64) ^ (trimLen xs - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Trim

/-! ## The limbs of a natural -/

/-- The limbs of a natural below `2^63`: none for `0`, else the one limb. -/
theorem toLimbs_small {n : Nat} (h : n < Rt.natLimit) :
    (IxCC.NatRep.toLimbs n).toList = if n = 0 then [] else [UInt64.ofNat n] := by
  unfold Rt.natLimit at h
  by_cases h0 : n = 0
  · subst h0; simp [IxCC.NatRep.toLimbs_zero]
  · rw [IxCC.NatRep.toList_toLimbs_of_ne h0, ite_eq_right h0,
      show n / IxCC.NatRep.limbBase = 0 from Nat.div_eq_of_lt (by unfold IxCC.NatRep.limbBase; omega),
      show n % IxCC.NatRep.limbBase = n from Nat.mod_eq_of_lt (by unfold IxCC.NatRep.limbBase; omega),
      IxCC.NatRep.toLimbs_zero]

/-- The limbs a natural cell holds are the natural's limbs. -/
theorem toLimbs_of_cell {limbs : List Word} (hwf : IxCC.BigNat.WF limbs.toArray) :
    (IxCC.NatRep.toLimbs (IxCC.BigNat.toNat limbs.toArray)).toList = limbs := by
  rw [IxCC.BigNat.NatEntry.toLimbs_toNat hwf]

/-! ## Small word facts -/

private theorem tnz_tagged {n : Nat} (hn : 2 * n + 1 < 2 ^ 64) :
    Cond.holds .tnz .w64 (UInt64.ofNat (2 * n + 1)) 1 = true := by
  have hbit : (UInt64.ofNat (2 * n + 1) &&& 1).toNat = 1 := by
    rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, u64_toNat_ofNat_lt hn]
    omega
  have hne : UInt64.ofNat (2 * n + 1) &&& 1 ≠ 0 := fun h => by rw [h] at hbit; simp at hbit
  generalize UInt64.ofNat (2 * n + 1) = x at hne ⊢
  simp only [Cond.holds, w64_trunc]
  simp [hne]

private theorem shr_tagged {n : Nat} (hn : 2 * n + 1 < 2 ^ 64) :
    BinOp.eval .shr .w64 (UInt64.ofNat (2 * n + 1)) (UInt64.ofNat 1) = some (UInt64.ofNat n) := by
  rw [binOp_shr64 _ _ (by decide) hn, Nat.shiftRight_eq_div_pow]
  congr 2
  omega

private theorem eq_ofNat_w64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Cond.holds .eq .w64 (UInt64.ofNat a) (UInt64.ofNat b) = decide (a = b) :=
  cond_eq_ofNat .w64 ha hb

private theorem eq_zero_w64 {x : Word} :
    Cond.holds .eq .w64 x (UInt64.ofNat 0) = decide (x = 0) := by
  rw [cond_eq_w64]
  by_cases h : x = 0
  · subst h; rfl
  · simp [h]

private theorem binOp_add_self {x : Word} (h : x.toNat < 2 ^ 63) :
    BinOp.eval .add .w64 x x = some (UInt64.ofNat (2 * x.toNat)) := by
  have := binOp_add64 x.toNat x.toNat (by omega)
  rw [UInt64.ofNat_toNat] at this
  rw [this]
  congr 2
  omega

private theorem countFrameL {mem : Memory} {a : Word} (hfit : a.toNat + 8 ≤ 2 ^ 64) (c : Word) :
    MemFrame mem (storeCount mem a c) (CountWord a) := by
  have hf := storeCount_frame mem a c hfit
  exact ⟨hf.readable, hf.writable, fun x hx => hf.outside x (by unfold CountWord at hx; omega)⟩

/-! ## `ofLimbs`: the trim loop -/

/-- The loop of `ofLimbs` at its head with `m = L + r` limbs left, all from `L` on zero: back at
the head with `m = L`, one charge per limb dropped. -/
private theorem trim_loop {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) {mem : Memory} {ctx a : Word} {xs : List Word}
    (hr : ArrRead mem a (.packed .w64) xs) {L : Nat}
    (hzero : ∀ j (hj : j < xs.length), L ≤ j → xs[j] = 0) :
    ∀ r (e : Env), L + r ≤ xs.length → e[0]? = some a → e[2]? = some (UInt64.ofNat (L + r)) →
      ∃ e', e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat L) ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) r
          (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  have hlen := hr.len_lt
  intro r
  induction r with
  | zero => intro e _ h0 h2; exact ⟨e, h0, h2, fun rest => .refl _⟩
  | succ r ih =>
    intro e hle h0 h2
    have hj : L + r < xs.length := by omega
    have hz := hzero (L + r) hj (by omega)
    have hb := hr.elem_bound hj
    have hne : Cond.holds .eq .w64 (UInt64.ofNat (L + (r + 1))) (UInt64.ofNat 0) = false := by
      rw [eq_ofNat_w64 (by omega) (by decide)]; simp
    have hsub : BinOp.eval .sub .w64 (UInt64.ofNat (L + (r + 1))) (UInt64.ofNat 1) =
        some (UInt64.ofNat (L + r)) := by
      rw [binOp_sub64 _ _ (by omega) (by omega)]; congr 2
    have hz' : Cond.holds .eq .w64 xs[L + r] (UInt64.ofNat 0) = true := by
      rw [eq_zero_w64, hz]; rfl
    obtain ⟨e', h0', h2', hk⟩ := ih
      (((e.insert 3 (UInt64.ofNat (L + r))).insert 4 xs[L + r]).insert 2 (UInt64.ofNat (L + r)))
      (by omega) (by env_lookup) (by env_lookup)
    refine ⟨e', h0', h2', fun rest => ?_⟩
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
      (by env_lookup) hb) (hr.elem _ hj)) ?_
    exact star_br_true_back hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hz'
      (evalArgs1 (by arg_eval)) rfl rfl (hk rest)

/-- Blocks 0 and 1 of `ofLimbs`: at the loop's head with the kept count, in `|xs| − L` charges. -/
private theorem ofLimbs_to_trimmed {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) {mem : Memory} {ctx a : Word} {xs : List Word}
    (hr : ArrRead mem a (.packed .w64) xs) :
    ∃ e, e[0]? = some a ∧ e[2]? = some (UInt64.ofNat (trimLen xs)) ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 0, pos := 0, env := ({} : Env).insert 0 a } :: rest))
        (xs.length - trimLen xs)
        (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) := by
  have hL := trimLen_le xs
  obtain ⟨e, h0, h2, hk⟩ := trim_loop hfn hr (trimLen_zeros xs) (xs.length - trimLen xs)
    (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
      (UInt64.ofNat xs.length)) (by omega) (by env_lookup)
    (by rw [show trimLen xs + (xs.length - trimLen xs) = xs.length by omega]; env_lookup)
  refine ⟨e, h0, h2, fun rest => ?_⟩
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    hr.size) ?_
  exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (hk rest)

private theorem eq_self_w64 (x : Word) : Cond.holds .eq .w64 x x = true := by
  rw [cond_eq_w64]; simp

private theorem star_trans' {P : Program} {s s' s'' : State} {c₁ c₂ c : Nat}
    (h₁ : Sem.Star (semStep P) s c₁ s') (h₂ : Sem.Star (semStep P) s' c₂ s'') (hc : c₁ + c₂ = c) :
    Sem.Star (semStep P) s c s'' := hc ▸ h₁.trans h₂

private theorem getElem_idx {xs : List Word} {i j : Nat} (hi : i < xs.length) (hij : i = j) :
    xs[i] = xs[j]'(hij ▸ hi) := by
  subst hij; rfl

/-- The tagged word of a natural below `2^63`. -/
theorem natWord_of_lt {n : Nat} (h : n < 2 ^ 63) :
    Rt.natWord n = some (UInt64.ofNat (2 * n + 1)) := by
  unfold Rt.natWord Rt.natLimit
  rw [ite_eq_left h]

/-- Block 2 of `ofLimbs` from the loop's head with `L = j + 1` kept: on to block 4 with the top
kept limb `xs[j]` (not zero) in `v4`. -/
private theorem ofLimbs_top {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) {mem : Memory} {ctx a : Word} {xs : List Word}
    (hr : ArrRead mem a (.packed .w64) xs) {j : Nat} (hj : j + 1 = trimLen xs) {e : Env}
    (h0 : e[0]? = some a) (h2 : e[2]? = some (UInt64.ofNat (trimLen xs))) :
    ∃ hl : j < xs.length, ∃ e', e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat (trimLen xs)) ∧
      e'[4]? = some xs[j] ∧ xs[j] ≠ 0 ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 0
        (State.mk mem ctx ({ fn, label := 4, pos := 0, env := e' } :: rest)) := by
  have hL := trimLen_le xs
  have hlen := hr.len_lt
  obtain ⟨hl', htop⟩ := trimLen_top xs (by omega)
  have hl : j < xs.length := by omega
  have htop' : xs[j] ≠ 0 := by
    rwa [getElem_idx hl' (show trimLen xs - 1 = j by omega)] at htop
  have hb := hr.elem_bound hl
  have hne : Cond.holds .eq .w64 (UInt64.ofNat (trimLen xs)) (UInt64.ofNat 0) = false := by
    rw [eq_ofNat_w64 (by omega) (by decide)]; simp; omega
  have hsub : BinOp.eval .sub .w64 (UInt64.ofNat (trimLen xs)) (UInt64.ofNat 1) =
      some (UInt64.ofNat j) := by
    rw [binOp_sub64 _ _ (by omega) (by omega)]; congr 2; omega
  have hnz : Cond.holds .eq .w64 xs[j] (UInt64.ofNat 0) = false := by
    rw [eq_zero_w64]; simp [htop']
  refine ⟨hl, (e.insert 3 (UInt64.ofNat j)).insert 4 xs[j], by env_lookup, by env_lookup,
    by env_lookup, htop', fun rest => ?_⟩
  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
    (evalArgs_nil _) rfl rfl ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (elemAt_eval (by env_lookup)
    (by env_lookup) hb) (hr.elem _ hl)) ?_
  exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
    (evalArgs_nil _) rfl rfl (.refl _)

/-- From the loop's head, a natural at or above `2^63`: on to block 7 with the kept count. -/
private theorem ofLimbs_to_big {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) {mem : Memory} {ctx a : Word} {xs : List Word}
    (hr : ArrRead mem a (.packed .w64) xs)
    (hbig : Rt.natLimit ≤ IxCC.NatRep.ofLimbs xs.toArray) {e : Env}
    (h0 : e[0]? = some a) (h2 : e[2]? = some (UInt64.ofNat (trimLen xs))) :
    ∃ e', e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat (trimLen xs)) ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 0
        (State.mk mem ctx ({ fn, label := 7, pos := 0, env := e' } :: rest)) := by
  have hL := trimLen_le xs
  have hlen := hr.len_lt
  unfold Rt.natLimit at hbig
  have hpos : 0 < trimLen xs := by
    rcases Nat.eq_zero_or_pos (trimLen xs) with h | h
    · have := ofLimbs_of_trim_zero h; omega
    · exact h
  by_cases h1 : trimLen xs = 1
  · have hv := ofLimbs_of_trim_one h1 (by omega)
    obtain ⟨hl, e1, h0', h2', h4', htop, hk⟩ := ofLimbs_top hfn hr (j := 0) (by omega) h0 h2
    have heq : Cond.holds .eq .w64 (UInt64.ofNat (trimLen xs)) (UInt64.ofNat 1) = true := by
      rw [h1]; exact eq_self_w64 _
    have hge : Cond.holds .ult .w64 xs[0] (UInt64.ofNat 0x8000000000000000) = false := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by decide)]; simp; omega
    refine ⟨e1, h0', h2', fun rest => star_trans0 (hk rest) ?_⟩
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heq
      (evalArgs_nil _) rfl rfl ?_
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl (.refl _)
  · obtain ⟨hl, e1, h0', h2', h4', htop, hk⟩ :=
      ofLimbs_top hfn hr (j := trimLen xs - 1) (by omega) h0 h2
    have hne : Cond.holds .eq .w64 (UInt64.ofNat (trimLen xs)) (UInt64.ofNat 1) = false := by
      rw [eq_ofNat_w64 (by omega) (by decide)]; simp; omega
    refine ⟨e1, h0', h2', fun rest => star_trans0 (hk rest) ?_⟩
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl (.refl _)

/-- `ofLimbs` of limbs denoting a natural below `2^63`, whatever the release does: the tagged
word, after the trim loop and the release's charges and one. -/
private theorem ofLimbs_imm {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) (hdec : P.funcs[t.dec]? = some IxCC.Rt.Rc.Gen.decArr)
    {mem mem' : Memory} {ctx a : Word} {xs : List Word} {c : Nat}
    (hr : ArrRead mem a (.packed .w64) xs)
    (hrel : Returns0 P t.dec (decArrEnv a) mem ctx c mem')
    (hsmall : IxCC.NatRep.ofLimbs xs.toArray < Rt.natLimit) :
    ∃ w, Rt.natWord (IxCC.NatRep.ofLimbs xs.toArray) = some w ∧
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length - trimLen xs + (c + 1)) w mem' := by
  have hL := trimLen_le xs
  have hlen := hr.len_lt
  unfold Rt.natLimit at hsmall
  obtain ⟨e, h0, h2, hpre⟩ := ofLimbs_to_trimmed hfn hr
  rcases Nat.eq_zero_or_pos (trimLen xs) with hz | hpos
  · have hn := ofLimbs_of_trim_zero hz
    refine ⟨UInt64.ofNat (2 * 0 + 1), by rw [hn]; exact natWord_of_lt (by decide), ?_⟩
    have heq : Cond.holds .eq .w64 (UInt64.ofNat (trimLen xs)) (UInt64.ofNat 0) = true := by
      rw [hz]; exact eq_self_w64 _
    refine returns1_of_star (lbl := 3) (env' := e) hfn rfl rfl (by arg_eval) (fun rest => ?_)
    refine star_trans' (hpre rest) (c₂ := c + 1) ?_ rfl
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heq
      (evalArgs_nil _) rfl rfl ?_
    refine star_call0_eq hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hdec rfl hrel
      (c' := 0) ?_ rfl
    exact .refl _
  · have h2L : trimLen xs < 2 := by
      rcases Nat.lt_or_ge (trimLen xs) 2 with h | h
      · exact h
      · have := ofLimbs_of_trim_two h; omega
    have h1 : trimLen xs = 1 := by omega
    have hv := ofLimbs_of_trim_one h1 (by omega)
    obtain ⟨hl, e1, h0', h2', h4', htop, hk⟩ := ofLimbs_top hfn hr (j := 0) (by omega) h0 h2
    have hlt : xs[0].toNat < 2 ^ 63 := by omega
    refine ⟨UInt64.ofNat (2 * xs[0].toNat + 1), by rw [hv]; exact natWord_of_lt hlt, ?_⟩
    have heq : Cond.holds .eq .w64 (UInt64.ofNat (trimLen xs)) (UInt64.ofNat 1) = true := by
      rw [h1]; exact eq_self_w64 _
    have hult : Cond.holds .ult .w64 xs[0] (UInt64.ofNat 0x8000000000000000) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by decide)]; exact decide_eq_true (by omega)
    refine returns1_of_star (lbl := 6) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine star_trans' (hpre rest) (c₂ := c + 1) ?_ rfl
      refine star_trans0 (hk rest) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heq
        (evalArgs_nil _) rfl rfl ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hult
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
        (binOp_add_self hlt)) ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
        (binOp_add64 (2 * xs[0].toNat) 1 (by omega))) ?_
      refine star_call0_eq hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hdec rfl hrel
        (c' := 0) ?_ rfl
      exact .refl _
    case ha => arg_eval

/-! ## `ofLimbs`, path by path -/

/-- **`ofLimbs`** of a unique array whose natural is below `2^63`: the tagged word; the array
recycled at once. -/
theorem ofLimbs_imm_unique {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a 1 cls cap (.packed .w64) xs)
    (ha : Allocated base bump lists a (classBytes cls))
    (hsmall : IxCC.NatRep.ofLimbs xs.toArray < Rt.natLimit) :
    ∃ w, Rt.natWord (IxCC.NatRep.ofLimbs xs.toArray) = some w ∧
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length - trimLen xs + 2) w
        (recycleParent mem ctx (UInt64.ofNat cls) a ((lists cls).headD 0)) ∧
      ArrayAllocator (recycleParent mem ctx (UInt64.ofNat cls) a ((lists cls).headD 0)) ctx base
        bump limit (pushFree lists cls a) := by
  obtain ⟨hrel, hal⟩ := h.shell.decArr_returns_packed hf.dec halloc ha
  obtain ⟨w, hw, hret⟩ := ofLimbs_imm hfn hf.dec h.arrRead hrel hsmall
  exact ⟨w, hw, hret, hal⟩

/-- **`ofLimbs`** of a shared array whose natural is below `2^63`: the tagged word; the array's
count lowered. -/
theorem ofLimbs_imm_shared {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs) (hsh : 1 < refs)
    (ha : Allocated base bump lists a (classBytes cls))
    (hsmall : IxCC.NatRep.ofLimbs xs.toArray < Rt.natLimit) :
    ∃ w, Rt.natWord (IxCC.NatRep.ofLimbs xs.toArray) = some w ∧
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length - trimLen xs + 1) w
        (storeCount mem a (UInt64.ofNat (refs - 2))) ∧
      ArrCell (storeCount mem a (UInt64.ofNat (refs - 2))) a (refs - 1) cls cap (.packed .w64) xs ∧
      ArrayAllocator (storeCount mem a (UInt64.ofNat (refs - 2))) ctx base bump limit lists := by
  obtain ⟨hrel, _⟩ := h.shell.decArr_returns_shared hf.dec hsh ctx
  obtain ⟨w, hw, hret⟩ := ofLimbs_imm hfn hf.dec h.arrRead hrel hsmall
  have h24 := h.shell.classBytes_ge_24
  have hfit := h.shell.fit
  have hfr : MemFrame mem (storeCount mem a (UInt64.ofNat (refs - 2))) (CountWord a) :=
    countFrameL (by omega) _
  refine ⟨w, hw, hret, ?_, halloc.frame hfr (fun y hy => by
    unfold CountWord at hy; exact ha.not_allocBytes halloc y (by omega) (by omega))⟩
  have := h.withCount (refs' := refs - 1) (by omega) (by have := h.shell.refs_le; omega)
  rwa [show refs - 1 - 1 = refs - 2 by omega] at this

/-- **`ofLimbs`** of a unique array whose natural is at or above `2^63`: in place, the array
becomes the natural's cell, its size lowered to the kept limbs. -/
theorem ofLimbs_big_unique {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) {mem : Memory} {ctx a : Word} {cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a 1 cls cap (.packed .w64) xs)
    (hbig : Rt.natLimit ≤ IxCC.NatRep.ofLimbs xs.toArray) :
    Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length - trimLen xs) a
        (mem.write .w64 (a + 8) (UInt64.ofNat (trimLen xs))) ∧
      NatCell (mem.write .w64 (a + 8) (UInt64.ofNat (trimLen xs))) a 1 cls
        (IxCC.NatRep.ofLimbs xs.toArray) := by
  have hL := trimLen_le xs
  refine ⟨?_, ?_⟩
  · have hr := h.arrRead
    obtain ⟨e, h0, h2, hpre⟩ := ofLimbs_to_trimmed hfn hr
    obtain ⟨e1, h0', h2', hk⟩ := ofLimbs_to_big hfn hr hbig h0 h2
    have h24 := h.shell.classBytes_ge_24
    have hcnt : Cond.holds .eq .w32 (UInt64.ofNat (1 - 1)) (UInt64.ofNat 0) = true := by decide
    refine returns1_of_star (lbl := 8) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine star_trans' (hpre rest) (c₂ := 0) ?_ (by omega)
      refine star_trans0 (hk rest) ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
        h.shell.count_load) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hcnt
        (evalArgs_nil _) rfl rfl ?_
      refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
        (h.shell.write_ok (off := 8) (w := .w64) (by simp [X86.Width.bytes]; omega) _) ?_
      exact .refl _
    case ha => arg_eval
  · unfold NatCell
    exact ⟨cap, xs.take (trimLen xs), h.truncate hL, wf_trim xs,
      by rw [toNat_trim]; exact hbig, toNat_trim xs⟩

/-- **`ofLimbs`** of a shared array whose natural is at or above `2^63`: the kept limbs copied into
a fresh natural cell; the array's count lowered. -/
theorem ofLimbs_big_shared {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs) (hsh : 1 < refs)
    (ha : Allocated base bump lists a (classBytes cls))
    (hbig : Rt.natLimit ≤ IxCC.NatRep.ofLimbs xs.toArray)
    (hroom : AllocRoom bump limit lists (.packed .w64) (trimLen xs)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length + 5) b mem' ∧
      NatCell mem' b 1 (allocClass (.packed .w64) (trimLen xs)) (IxCC.NatRep.ofLimbs xs.toArray) ∧
      ArrCell mem' a (refs - 1) cls cap (.packed .w64) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed .w64) (trimLen xs))) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) (trimLen xs)) y ∨ CountWord a y) := by
  have hL := trimLen_le xs
  have hr := h.arrRead
  obtain ⟨e, h0, h2, hpre⟩ := ofLimbs_to_trimmed hfn hr
  obtain ⟨e1, h0', h2', hk⟩ := ofLimbs_to_big hfn hr hbig h0 h2
  have hn : trimLen xs ≤ (ElemKind.packed .w64).maxCap := Nat.le_trans hL h.len_le_maxCap
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed .w64) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy hd halloc hlo hhi h ha (off := 0) (n := trimLen xs) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hA3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero] at hb3
  have ha24 := ha3.shell.classBytes_ge_24
  have hafit := ha3.shell.fit
  obtain ⟨hdec, _⟩ := ha3.shell.decArr_returns_shared hf.dec hsh ctx
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat (trimLen xs))
  let m4 := storeCount m3 a (UInt64.ofNat (refs - 2))
  have hfr4 : MemFrame m3 m4 (CountWord a) := countFrameL (by omega) _
  have ha4 : ArrCell m4 a (refs - 1) cls cap (.packed .w64) xs := by
    have := ha3.withCount (refs' := refs - 1) (by omega) (by have := ha3.shell.refs_le; omega)
    rwa [show refs - 1 - 1 = refs - 2 by omega] at this
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    unfold CountWord at hy; rcases hsep with hs | hs <;> omega)
  have hal4 : ArrayAllocator m4 ctx base bump' limit lists' :=
    hal3.frame hfr4 (fun y hy => by
      unfold CountWord at hy; exact hA3.not_allocBytes hal3 y (by omega) (by omega))
  refine ⟨b, m4, bump', lists', ?_, ?_, ha4, hal4, hd.allocated, hA3,
    fun c m hc => (hd.keeps c m hc).1, ?_⟩
  · have hmax := h.shell.refs_le
    unfold maxCount at hmax
    have hne' : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
      rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
    refine returns1_of_star (lbl := 9) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine star_trans' (hpre rest) (c₂ := trimLen xs + 5) ?_ (by omega)
      refine star_trans0 (hk rest) ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
        h.shell.count_load) ?_
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne'
        (evalArgs_nil _) rfl rfl ?_
      refine star_call1_eq (c' := trimLen xs + 2) hfn rfl (by body_pos) rfl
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
  · unfold NatCell
    exact ⟨_, _, hb4, wf_trim xs, by rw [toNat_trim]; exact hbig, toNat_trim xs⟩
  · exact (hfr3.mono (fun y hy => by
        rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy))).trans
      (hfr4.mono (fun y hy => Or.inr (Or.inr hy)))

/-! ## `toLimbs`, path by path -/

/-- **`toLimbs`** of a natural below `2^63` (a tagged word): a fresh array holding its limbs (none
for `0`, else the one limb). -/
theorem toLimbs_imm {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (toLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {n : Nat} {x : Word}
    (hx : Rt.natWord n = some x)
    (hroom : AllocRoom bump limit lists (.packed .w64) (IxCC.NatRep.toLimbs n).size) :
    ∃ b mem' bump' lists',
      Returns1 P fn (({} : Env).insert 0 x) mem ctx 3 b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size))
        (.packed .w64) (IxCC.NatRep.toLimbs n).toList ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size) y) := by
  have hlt : n < Rt.natLimit := by
    unfold Rt.natWord at hx; split at hx
    · assumption
    · cases hx
  have hxw : x = UInt64.ofNat (2 * n + 1) := by
    rw [natWord_of_lt (by unfold Rt.natLimit at hlt; exact hlt)] at hx; cases hx; rfl
  subst hxw
  have hs := toLimbs_small hlt
  unfold Rt.natLimit at hlt
  have hn64 : 2 * n + 1 < 2 ^ 64 := by omega
  have htnz := tnz_tagged hn64
  have hshr := shr_tagged hn64
  by_cases h0 : n = 0
  · subst h0
    have hsz : (IxCC.NatRep.toLimbs 0).size = 0 := rfl
    rw [hsz] at hroom ⊢
    rw [IxCC.NatRep.toLimbs_zero]
    obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
      halloc (Nat.zero_le _) hroom
    refine ⟨b, m1, bump', lists', ?_, hd.cell, hd.alloc, hd.allocated,
      fun c m hc => (hd.keeps c m hc).1, hd.frame⟩
    refine returns1_of_star (lbl := 2) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) htnz
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
        hshr) ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (eq_self_w64 _)
        (evalArgs_nil _) rfl rfl ?_
      refine star_call1_eq hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl hret
        (c' := 0) ?_ rfl
      exact .refl _
    case ha => arg_eval
  · have hlist : (IxCC.NatRep.toLimbs n).toList = [UInt64.ofNat n] := by rw [hs, ite_eq_right h0]
    have hsz : (IxCC.NatRep.toLimbs n).size = 1 := by
      rw [← Array.length_toList, hlist]; rfl
    rw [hsz] at hroom ⊢
    rw [hlist]
    have hn1 : 1 ≤ (ElemKind.packed .w64).maxCap := by decide
    obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed .w64) hn1
    obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
      halloc hn1 hroom
    have hc := hd.cell
    have hs1 := hc.shell
    have hroom1 : ([] : List Word).length <
        (ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) 1) := by
      simp only [List.length_nil]; omega
    obtain ⟨hw1, hw2, _⟩ := hc.push_writes hroom1 (UInt64.ofNat n)
    have hc3 := hc.pushElem hroom1 (x := UInt64.ofNat n)
      (by unfold ElemKind.Fits; exact (UInt64.ofNat n).toNat_lt_size)
    obtain ⟨hja, hjb⟩ := hs1.elem_toNat (j := 0) (by omega)
    have h8 := hs1.off8
    have hfit := hs1.fit
    have h24 := hs1.classBytes_ge_24
    let m2 := m1.write .w64 (elemAddr b (.packed .w64) 0) (UInt64.ofNat n)
    let m3 := m2.write .w64 (b + 8) (UInt64.ofNat 1)
    have hb8 : (ElemKind.packed .w64).bytes = 8 := rfl
    rw [hb8] at hja hjb
    unfold arrayPayloadOffset at hja hjb
    have f1 : MemFrame m1 m2 (CellBytes b (allocClass (.packed .w64) 1)) :=
      (MemFrame.write m1 .w64 (elemAddr b (.packed .w64) 0) (UInt64.ofNat n)
        (by show _ + 8 ≤ _; omega)).mono (fun y hy => by
          have hy' : (elemAddr b (.packed .w64) 0).toNat ≤ y ∧
            y < (elemAddr b (.packed .w64) 0).toNat + 8 := hy
          show b.toNat ≤ y ∧ y < b.toNat + classBytes _
          omega)
    have f2 : MemFrame m2 m3 (CellBytes b (allocClass (.packed .w64) 1)) :=
      (MemFrame.write m2 .w64 (b + 8) (UInt64.ofNat 1) (by show _ + 8 ≤ _; omega)).mono
        (fun y hy => by
          have hy' : (b + 8).toNat ≤ y ∧ y < (b + 8).toNat + 8 := hy
          show b.toNat ≤ y ∧ y < b.toNat + classBytes _
          omega)
    have hfrW := f1.trans f2
    refine ⟨b, m3, bump', lists', ?_, hc3, hd.alloc.frame hfrW (fun y hy =>
        hd.allocated.not_allocBytes hd.alloc y hy.1 hy.2), hd.allocated,
      fun c m hc => (hd.keeps c m hc).1,
      hd.frame.trans (hfrW.mono (fun y hy => Or.inr hy))⟩
    have hne : Cond.holds .eq .w64 (UInt64.ofNat n) (UInt64.ofNat 0) = false := by
      rw [eq_ofNat_w64 (by omega) (by decide)]; simp [h0]
    refine returns1_of_star (lbl := 3) (env' := ?env1) hfn rfl rfl ?ha1 (fun rest => ?run1)
    case run1 =>
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) htnz
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
        hshr) ?_
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
        (evalArgs_nil _) rfl rfl ?_
      refine star_call1_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc
        rfl hret ?_ rfl
      refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval (off := 24) (by env_lookup))
        (by arg_eval) hw1 ?_
      refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
        hw2 ?_
      exact .refl _
    case ha1 => arg_eval

/-- **`toLimbs`** of a unique natural cell: in place, the cell is the array of its limbs. -/
theorem toLimbs_unique {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (toLimbs t)) {mem : Memory} {ctx a : Word} {cls n : Nat}
    (h : NatCell mem a 1 cls n) :
    Returns1 P fn (({} : Env).insert 0 a) mem ctx 0 a mem ∧
      ∃ cap, ArrCell mem a 1 cls cap (.packed .w64) (IxCC.NatRep.toLimbs n).toList := by
  obtain ⟨cap, limbs, hc, hwf, _, hval⟩ := h
  refine ⟨?_, cap, by rw [← hval, toLimbs_of_cell hwf]; exact hc⟩
  have hcnt : Cond.holds .eq .w32 (UInt64.ofNat (1 - 1)) (UInt64.ofNat 0) = true := by decide
  refine returns1_of_star (lbl := 5) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      hc.shell.pointer_branch (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      hc.shell.count_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hcnt
      (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case ha => arg_eval

/-- **`toLimbs`** of a shared natural cell: its limbs copied into a fresh array; the cell's count
lowered. -/
theorem toLimbs_shared {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (toLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls n : Nat}
    (h : NatCell mem a refs cls n) (hsh : 1 < refs)
    (ha : Allocated base bump lists a (classBytes cls))
    (hroom : AllocRoom bump limit lists (.packed .w64) (IxCC.NatRep.toLimbs n).size) :
    ∃ b mem' bump' lists',
      Returns1 P fn (({} : Env).insert 0 a) mem ctx ((IxCC.NatRep.toLimbs n).size + 5) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size))
        (.packed .w64) (IxCC.NatRep.toLimbs n).toList ∧
      NatCell mem' a (refs - 1) cls n ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size)) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size) y ∨ CountWord a y) := by
  obtain ⟨cap, xs, h, hwf, hbig, hval⟩ := h
  have hxs : (IxCC.NatRep.toLimbs n).toList = xs := by rw [← hval]; exact toLimbs_of_cell hwf
  have hsz : (IxCC.NatRep.toLimbs n).size = xs.length := by rw [← Array.length_toList, hxs]
  rw [hsz] at hroom ⊢
  rw [hxs]
  have hn : xs.length ≤ (ElemKind.packed .w64).maxCap := h.len_le_maxCap
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed .w64) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy hd halloc hlo hhi h ha (off := 0) (n := xs.length) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hA3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero, List.take_length] at hb3
  have ha24 := ha3.shell.classBytes_ge_24
  have hafit := ha3.shell.fit
  obtain ⟨hdec, _⟩ := ha3.shell.decArr_returns_shared hf.dec hsh ctx
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  let m4 := storeCount m3 a (UInt64.ofNat (refs - 2))
  have hfr4 : MemFrame m3 m4 (CountWord a) := countFrameL (by omega) _
  have ha4 : ArrCell m4 a (refs - 1) cls cap (.packed .w64) xs := by
    have := ha3.withCount (refs' := refs - 1) (by omega) (by have := ha3.shell.refs_le; omega)
    rwa [show refs - 1 - 1 = refs - 2 by omega] at this
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    unfold CountWord at hy; rcases hsep with hs | hs <;> omega)
  have hal4 : ArrayAllocator m4 ctx base bump' limit lists' :=
    hal3.frame hfr4 (fun y hy => by
      unfold CountWord at hy; exact hA3.not_allocBytes hal3 y (by omega) (by omega))
  refine ⟨b, m4, bump', lists', ?_, hb4, ⟨cap, xs, ha4, hwf, hbig, hval⟩, hal4, hd.allocated, hA3,
    fun c m hc => (hd.keeps c m hc).1, ?_⟩
  · have hmax := h.shell.refs_le
    unfold maxCount at hmax
    have hne' : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
      rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
    refine returns1_of_star (lbl := 6) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
        h.shell.pointer_branch (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
        h.shell.count_load) ?_
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne'
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        h.shell.size_load) ?_
      refine star_call1_eq (c' := xs.length + 2) hfn rfl (by body_pos) rfl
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
  · exact (hfr3.mono (fun y hy => by
        rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy))).trans
      (hfr4.mono (fun y hy => Or.inr (Or.inr hy)))

/-! ## Static arguments (the literal pool) -/

/-- A literal's cell in the pool lies between the context block and the arena: apart from the
allocator (`StaticApart`, its middle case). -/
theorem pool_staticApart {ctx base limit : Word} {pool : List Nat}
    (hb : Pool.PoolBelow ctx base pool) {i : Nat} (hi : i < pool.length) :
    StaticApart ctx base limit (ctx + UInt64.ofNat (Pool.offset pool i)) (.packed .w64)
      (IxCC.NatRep.toLimbs pool[i]).size := by
  have hsplit := Pool.words_split pool i hi
  have hlen : (Pool.words pool).length = (Pool.words (pool.take i)).length +
      ((Pool.cellWords pool[i]).length + (Pool.words (pool.drop (i + 1))).length) := by
    rw [hsplit]; simp only [List.length_append]
  have hC := Pool.cellWords_length pool[i]
  have hbw : Pool.bytes pool = 8 * (Pool.words pool).length := rfl
  have hs : Pool.start = 576 := rfl
  have hmc : maxClass = 71 := rfl
  have hbase := base.toNat_lt_size
  have hb8 : (ElemKind.packed .w64).bytes = 8 := rfl
  unfold Pool.PoolBelow at hb
  have ho : (ctx + UInt64.ofNat (Pool.offset pool i)).toNat =
      ctx.toNat + Pool.start + 8 * (Pool.words (pool.take i)).length := by
    unfold Pool.offset; rw [addr_toNat (by simp only [UInt64.size] at hbase; omega)]; omega
  unfold StaticApart
  right; left
  rw [ho, hb8]
  unfold arrayPayloadOffset
  constructor <;> omega

/-- **`toLimbs`** of a static natural cell (a literal): its limbs copied into a fresh array; the
cell left alone. -/
theorem toLimbs_static {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (toLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {n : Nat}
    (h : StaticNatCell mem a n)
    (hap : StaticApart ctx base limit a (.packed .w64) (IxCC.NatRep.toLimbs n).size)
    (hn : (IxCC.NatRep.toLimbs n).size ≤ (ElemKind.packed .w64).maxCap)
    (hroom : AllocRoom bump limit lists (.packed .w64) (IxCC.NatRep.toLimbs n).size) :
    ∃ b mem' bump' lists',
      Returns1 P fn (({} : Env).insert 0 a) mem ctx ((IxCC.NatRep.toLimbs n).size + 5) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size))
        (.packed .w64) (IxCC.NatRep.toLimbs n).toList ∧
      StaticNatCell mem' a n ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) (IxCC.NatRep.toLimbs n).size) y) := by
  unfold StaticNatCell at h ⊢
  have hsz : (IxCC.NatRep.toLimbs n).toList.length = (IxCC.NatRep.toLimbs n).size :=
    Array.length_toList
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed .w64) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc h hap (off := 0) (n := (IxCC.NatRep.toLimbs n).size)
      (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  have htake : ((IxCC.NatRep.toLimbs n).toList.drop 0).take (IxCC.NatRep.toLimbs n).size =
      (IxCC.NatRep.toLimbs n).toList := by
    rw [List.drop_zero, ← hsz, List.take_length]
  rw [htake] at hb3
  have hdec := ha3.decArr_returns hf.dec ctx
  refine ⟨b, _, bump', lists', ?_, hb3, ha3, hal3, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, hfr3⟩
  have hne' : Cond.holds .eq .w32 (UInt64.ofNat Rt.immortalRc) (UInt64.ofNat 0) = false := by
    decide
  have hsl : loadWord mem .w64 .zero (a + 8) = some (UInt64.ofNat (IxCC.NatRep.toLimbs n).size) := by
    rw [← hsz]; exact h.size_load
  refine returns1_of_star (lbl := 6) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      h.pointer_branch (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
      h.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne'
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      hsl) ?_
    refine star_call1_eq (c' := (IxCC.NatRep.toLimbs n).size + 2) hfn rfl (by body_pos) rfl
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

/-- **`ofLimbs`** of a static array whose natural is below `2^63`: the tagged word; the array left
alone. -/
theorem ofLimbs_imm_static {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx a : Word} {cap : Nat} {xs : List Word}
    (h : StaticArrCell mem a cap (.packed .w64) xs)
    (hsmall : IxCC.NatRep.ofLimbs xs.toArray < Rt.natLimit) :
    ∃ w, Rt.natWord (IxCC.NatRep.ofLimbs xs.toArray) = some w ∧
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length - trimLen xs + 1) w mem :=
  ofLimbs_imm hfn hf.dec h.arrRead (h.decArr_returns hf.dec ctx) hsmall

/-- **`ofLimbs`** of a static array whose natural is at or above `2^63`: the kept limbs copied
into a fresh natural cell; the array left alone. -/
theorem ofLimbs_big_static {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (ofLimbs t)) (hf : FnsOk P t (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {cap : Nat}
    {xs : List Word} (h : StaticArrCell mem a cap (.packed .w64) xs)
    (hap : StaticApart ctx base limit a (.packed .w64) cap)
    (hbig : Rt.natLimit ≤ IxCC.NatRep.ofLimbs xs.toArray)
    (hn : trimLen xs ≤ (ElemKind.packed .w64).maxCap)
    (hroom : AllocRoom bump limit lists (.packed .w64) (trimLen xs)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (({} : Env).insert 0 a) mem ctx (xs.length + 5) b mem' ∧
      NatCell mem' b 1 (allocClass (.packed .w64) (trimLen xs)) (IxCC.NatRep.ofLimbs xs.toArray) ∧
      StaticArrCell mem' a cap (.packed .w64) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed .w64) (trimLen xs))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) (trimLen xs)) y) := by
  have hL := trimLen_le xs
  have hr := h.arrRead
  obtain ⟨e, h0, h2, hpre⟩ := ofLimbs_to_trimmed hfn hr
  obtain ⟨e1, h0', h2', hk⟩ := ofLimbs_to_big hfn hr hbig h0 h2
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed .w64) hn
  obtain ⟨b, m1, bump', lists', hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  obtain ⟨hdrop, hsb, hdb, hsrc, hfit, hacc, hapart, hafter⟩ :=
    fresh_copy_static hd halloc h hap (off := 0) (n := trimLen xs) (by omega) hcap
  obtain ⟨m2, hcopy, hel2, hfr2⟩ := copy_returns hf.copy hfit hdrop hsb hdb hsrc hacc hapart
  obtain ⟨hw3, hb3, ha3, hal3, hsep, hfr3⟩ := hafter m2 hel2 hfr2
  simp only [List.drop_zero] at hb3
  have hdec := ha3.decArr_returns hf.dec ctx
  refine ⟨b, _, bump', lists', ?_, ?_, ha3, hal3, hd.allocated,
    fun c m hc => (hd.keeps c m hc).1, hfr3⟩
  · have hne' : Cond.holds .eq .w32 (UInt64.ofNat Rt.immortalRc) (UInt64.ofNat 0) = false := by
      decide
    refine returns1_of_star (lbl := 9) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine star_trans' (hpre rest) (c₂ := trimLen xs + 5) ?_ (by omega)
      refine star_trans0 (hk rest) ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup))
        h.count_load) ?_
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne'
        (evalArgs_nil _) rfl rfl ?_
      refine star_call1_eq (c' := trimLen xs + 2) hfn rfl (by body_pos) rfl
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
  · unfold NatCell
    exact ⟨_, _, hb3, wf_trim xs, by rw [toNat_trim]; exact hbig, toNat_trim xs⟩

end IxCC.Rt.Rc.Array
