import IxCC.Rt.Rc.Array.Proof.OpsExtract
import IxCC.Rt.Rc.Array.Proof.OpsRefuse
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


/-! ## `natOfLimbs` -/

/-- The count of significant limbs among the first `L` elements: high zero limbs dropped. -/
def trimLen (xs : List Word) : Nat → Nat
  | 0 => 0
  | L + 1 => if xs.getD L 0 = 0 then trimLen xs L else L + 1

theorem trimLen_le (xs : List Word) : ∀ L, trimLen xs L ≤ L
  | 0 => Nat.le_refl 0
  | L + 1 => by
    unfold trimLen
    split
    · exact Nat.le_succ_of_le (trimLen_le xs L)
    · exact Nat.le_refl _

theorem trimLen_zero_above (xs : List Word) :
    ∀ L j, trimLen xs L ≤ j → j < L → xs.getD j 0 = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | L + 1, j, hT, hj => by
    unfold trimLen at hT
    split at hT
    · rename_i hz
      by_cases hjL : j = L
      · subst hjL; exact hz
      · exact trimLen_zero_above xs L j hT (by omega)
    · omega

theorem trimLen_top (xs : List Word) :
    ∀ L, 0 < trimLen xs L → xs.getD (trimLen xs L - 1) 0 ≠ 0
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | L + 1, h => by
    unfold trimLen at h ⊢
    split
    · rename_i hz
      simp only [hz, ↓reduceIte] at h
      exact trimLen_top xs L h
    · rename_i hz
      simpa using hz

theorem natOfLimbs_append_zeros (ls zs : List Nat) (hz : ∀ z ∈ zs, z = 0) :
    IxCC.NatRep.natOfLimbs (ls ++ zs) = IxCC.NatRep.natOfLimbs ls := by
  induction ls with
  | nil =>
    simp only [List.nil_append, IxCC.NatRep.natOfLimbs_nil]
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [IxCC.NatRep.natOfLimbs_cons, hz z List.mem_cons_self,
        ih (fun w hw => hz w (List.mem_cons_of_mem _ hw))]
      simp
  | cons l ls ih => rw [List.cons_append, IxCC.NatRep.natOfLimbs_cons, IxCC.NatRep.natOfLimbs_cons, ih]

/-- The high zero limbs do not count. -/
theorem natOfLimbs_trim (xs : List Word) :
    IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) =
      IxCC.NatRep.natOfLimbs ((xs.take (trimLen xs xs.length)).map UInt64.toNat) := by
  have hT := trimLen_le xs xs.length
  rw [show xs.map UInt64.toNat =
      (xs.take (trimLen xs xs.length) ++ xs.drop (trimLen xs xs.length)).map UInt64.toNat by
    rw [List.take_append_drop]]
  rw [List.map_append, natOfLimbs_append_zeros]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  rw [List.getElem_drop]
  have hj' : trimLen xs xs.length + j < xs.length := by simp at hj; omega
  have h0 := trimLen_zero_above xs xs.length (trimLen xs xs.length + j) (by omega) hj'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at h0
  simp only [Option.getD_some] at h0
  rw [h0]; rfl

/-- The significant limbs are canonical. -/
theorem canonical_trim (xs : List Word) :
    IxCC.NatRep.CanonicalLimbs ((xs.take (trimLen xs xs.length)).map UInt64.toNat) := by
  have hT := trimLen_le xs xs.length
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hl
    exact w.toNat_lt
  · rw [List.getLast?_eq_getElem?]
    rcases Nat.eq_zero_or_pos (trimLen xs xs.length) with h0 | hpos
    · simp [h0]
    · have htop := trimLen_top xs xs.length hpos
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at htop
      simp only [Option.getD_some] at htop
      intro hc
      have hc' : (xs[trimLen xs xs.length - 1]).toNat = 0 := by
        simpa [List.getElem?_take, Nat.min_eq_left hT,
          List.getElem?_eq_getElem (show trimLen xs xs.length - 1 < xs.length by omega),
          show trimLen xs xs.length - 1 < trimLen xs xs.length by omega] using hc
      exact htop (UInt64.toNat_inj.mp (by rw [hc']; rfl))

/-- The significant limbs as the library's array: canonical, with the natural's value. -/
theorem trim_wf_val (xs : List Word) :
    IxCC.BigNat.WF (xs.take (trimLen xs xs.length)).toArray ∧
      IxCC.BigNat.toNat (xs.take (trimLen xs xs.length)).toArray =
        IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) := by
  refine ⟨IxCC.BigNat.NatEntry.wf_of_canonical (by simpa using canonical_trim xs), ?_⟩
  rw [← IxCC.BigNat.NatEntry.ofLimbs_eq_toNat, IxCC.NatRep.ofLimbs_spec, natOfLimbs_trim xs]

/-- The scan of `wrapOfLimbs` (blocks 3 and 4) from `L` limbs: one charge per skipped limb, then
block 9 when no limb is significant, else block 5 with the count and the top limb. -/
theorem wrapOfLimbs_scan {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) {mem : Memory} {ctx a : Word}
    {refs cls cap : Nat} {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs) :
    ∀ (L : Nat) (e : Env), L ≤ xs.length → e[0]? = some a → e[2]? = some (UInt64.ofNat L) →
      (trimLen xs L = 0 → ∃ e', ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) L
          (State.mk mem ctx ({ fn, label := 9, pos := 0, env := e' } :: rest))) ∧
      (0 < trimLen xs L → ∃ e', e'[0]? = some a ∧ e'[2]? = some (UInt64.ofNat (trimLen xs L)) ∧
          e'[4]? = some (xs.getD (trimLen xs L - 1) 0) ∧ ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) (L - trimLen xs L)
          (State.mk mem ctx ({ fn, label := 5, pos := 0, env := e' } :: rest))) := by
  have hs := h.shell
  have hfit := hs.fit
  have hsz := hs.size_le
  have hcl := hs.cap_lt
  have hlen := h.arrRead.len_lt
  intro L
  induction L with
  | zero =>
    intro e _ h0 h2
    refine ⟨fun _ => ⟨e, fun rest => ?_⟩, fun hp => absurd hp (by simp [trimLen])⟩
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl (.refl _)
  | succ L ih =>
    intro e hL h0 h2
    have hLlt : L < xs.length := by omega
    obtain ⟨hja, hjb⟩ := hs.elem_toNat (show L < cap by omega)
    have hne : Cond.holds .eq .w64 (UInt64.ofNat (L + 1)) (UInt64.ofNat 0) = false := by
      rw [cond_eq_w64]
      apply beq_false_of_ne
      intro heq
      have := congrArg UInt64.toNat heq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this
      omega
    have hsub : BinOp.eval .sub .w64 (UInt64.ofNat (L + 1)) (UInt64.ofNat 1) =
        some (UInt64.ofNat L) := by
      rw [binOp_sub64 (L + 1) 1 (by omega) (by omega)]; rfl
    have hload := h.elem_load hLlt
    have hgetD : xs.getD L 0 = xs[L] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLlt]; rfl
    have hpre : ∀ (rest : List Frame) (c : Nat) (s : State), Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 4, pos := 2, env := (e.insert 3 (UInt64.ofNat L)).insert 4 xs[L] } :: rest)) c s →
        Sem.Star (semStep P) (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) c s := by
      intro rest c s hk
      refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub) ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup)
          (by unfold arrayPayloadOffset at hjb ⊢; omega)) hload) ?_
      exact hk
    by_cases hz : xs[L] = 0
    · have hT : trimLen xs (L + 1) = trimLen xs L := by
        show (if xs.getD L 0 = 0 then trimLen xs L else L + 1) = _
        simp only [show xs.getD L 0 = 0 from by rw [hgetD]; exact hz, ↓reduceIte]
      have hzc : Cond.holds .eq .w64 xs[L] (UInt64.ofNat 0) = true := by rw [hz]; decide
      obtain ⟨ihz, ihp⟩ := ih (((e.insert 3 (UInt64.ofNat L)).insert 4 xs[L]).insert 2
        (UInt64.ofNat L)) (by omega) (by env_lookup) (by env_lookup)
      rw [hT]
      refine ⟨fun hT0 => ?_, fun hp => ?_⟩
      · obtain ⟨e', hst⟩ := ihz hT0
        exact ⟨e', fun rest => hpre rest _ _ (star_br_true_back hfn rfl rfl rfl rfl (by arg_eval)
          (by arg_eval) hzc (evalArgs1 (by arg_eval)) rfl rfl (hst rest))⟩
      · obtain ⟨e', h0', h2', h4', hst⟩ := ihp hp
        have hc : L + 1 - trimLen xs L = (L - trimLen xs L) + 1 := by
          have := trimLen_le xs L; omega
        rw [hc]
        exact ⟨e', h0', h2', h4', fun rest => hpre rest _ _ (star_br_true_back hfn rfl rfl rfl rfl
          (by arg_eval) (by arg_eval) hzc (evalArgs1 (by arg_eval)) rfl rfl (hst rest))⟩
    · have hT : trimLen xs (L + 1) = L + 1 := by
        show (if xs.getD L 0 = 0 then trimLen xs L else L + 1) = _
        simp only [show ¬ (xs.getD L 0 = 0) from by rw [hgetD]; exact hz, ↓reduceIte]
      have hnz : Cond.holds .eq .w64 xs[L] (UInt64.ofNat 0) = false := by
        rw [cond_eq_w64]; exact beq_false_of_ne hz
      rw [hT, Nat.sub_self, Nat.add_sub_cancel, hgetD]
      exact ⟨fun h0' => absurd h0' (by omega), fun _ => ⟨_, by env_lookup, by env_lookup,
        by env_lookup, fun rest => hpre rest _ _ (star_br_false_fwd hfn rfl rfl rfl rfl
          (by arg_eval) (by arg_eval) hnz (evalArgs_nil _) rfl rfl (.refl _))⟩⟩

/-- **`natOfLimbs` of the empty array**: `0`. -/
theorem wrapOfLimbs_empty {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) (mem : Memory) (ctx : Word) :
    Returns1 P fn (toLimbsEnv 1) mem ctx 0 (UInt64.ofNat (2 * 0 + 1)) mem := by
  refine returns1_of_star (lbl := 1) (env' := ({} : Env).insert 0 1) hfn rfl rfl ?ha
    (fun rest => ?run)
  case run =>
    unfold toLimbsEnv
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl (.refl _)
  case ha => arg_eval

/-- Blocks 0 to 2 of `wrapOfLimbs` on an array cell, up to the scan. -/
theorem wrapOfLimbs_entry {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) {mem : Memory} {ctx a : Word}
    {refs cls cap : Nat} {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs)
    (rest : List Frame) (c : Nat) (s : State)
    (hk : Sem.Star (semStep P) (State.mk mem ctx ({ fn, label := 3, pos := 0, env := ((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2 (UInt64.ofNat xs.length) } :: rest)) c s) :
    Sem.Star (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := toLimbsEnv a } :: rest)) c s := by
  unfold toLimbsEnv
  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) h.shell.pointer_branch
    (evalArgs_nil _) rfl rfl ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
    h.shell.size_load) ?_
  exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl hk

/-- Two or more significant limbs make a natural of at least `2^64`. -/
theorem trimLen_le_one {xs : List Word}
    (h : IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) < 2 ^ 64) : trimLen xs xs.length ≤ 1 := by
  have hT := trimLen_le xs xs.length
  rw [natOfLimbs_trim] at h
  apply Classical.byContradiction
  intro hne
  have hle := IxCC.NatRep.le_natOfLimbs _
    (List.ne_nil_of_length_pos (by simp only [List.length_map, List.length_take]; omega))
    (canonical_trim xs).2
  simp only [List.length_map, List.length_take, Nat.min_eq_left hT] at hle
  have hp : IxCC.NatRep.limbBase ≤ IxCC.NatRep.limbBase ^ (trimLen xs xs.length - 1) :=
    Nat.le_self_pow (by omega) _
  have hb : IxCC.NatRep.limbBase = 2 ^ 64 := rfl
  omega

/-- One significant limb is the natural. -/
theorem natOfLimbs_trim_one {xs : List Word} (hT1 : trimLen xs xs.length = 1) (hx : 0 < xs.length) :
    IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) = xs[0].toNat ∧ xs.getD (1 - 1) 0 = xs[0] := by
  rw [natOfLimbs_trim, hT1]
  cases xs with
  | nil => simp at hx
  | cons x xs' => simp [IxCC.NatRep.natOfLimbs]

/-- **`natOfLimbs` below `2^63`**: the immediate, after one charge per high zero limb; memory
unchanged. -/
theorem wrapOfLimbs_small {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) {mem : Memory} {ctx a : Word}
    {refs cls cap : Nat} {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs)
    (hsmall : IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) < 2 ^ 63) :
    Returns1 P fn (toLimbsEnv a) mem ctx (xs.length - trimLen xs xs.length)
      (UInt64.ofNat (2 * IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) + 1)) mem := by
  have hT := trimLen_le xs xs.length
  have hlen := h.arrRead.len_lt
  have hT1 := trimLen_le_one (xs := xs) (by omega)
  have hscan := wrapOfLimbs_scan (ctx := ctx) hfn h xs.length
      (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2 (UInt64.ofNat xs.length)) (Nat.le_refl _) (by env_lookup) (by env_lookup)
  rcases Nat.eq_zero_or_pos (trimLen xs xs.length) with h0 | hpos
  · obtain ⟨e', hst⟩ := hscan.1 h0
    have hN : IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat) = 0 := by
      rw [natOfLimbs_trim, h0]; rfl
    rw [hN, h0, Nat.sub_zero]
    refine returns1_of_star (lbl := 9) (env' := e') hfn rfl rfl ?ha
      (fun rest => wrapOfLimbs_entry hfn h rest _ _ (hst rest))
    case ha => arg_eval
  · have h1 : trimLen xs xs.length = 1 := by omega
    obtain ⟨e', h0', h2', h4', hst⟩ := hscan.2 hpos
    obtain ⟨hN, hx0⟩ := natOfLimbs_trim_one h1 (by omega)
    rw [h1] at h2' h4' hst ⊢
    rw [hx0, show xs[0] = UInt64.ofNat xs[0].toNat from UInt64.ofNat_toNat.symm] at h4'
    rw [hN] at hsmall ⊢
    have hc5 : Cond.holds .eq .w64 (UInt64.ofNat 1) (UInt64.ofNat 1) = true := by decide
    have hc6 : Cond.holds .ult .w64 (UInt64.ofNat xs[0].toNat)
        (UInt64.ofNat 9223372036854775808) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)]
      exact decide_eq_true (by omega)
    have hshl : BinOp.eval .shl .w64 (UInt64.ofNat xs[0].toNat) (UInt64.ofNat 1) =
        some (UInt64.ofNat (2 * xs[0].toNat)) := by
      rw [binOp_shl64 _ 1 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega),
        Nat.shiftLeft_eq]
      congr 2; omega
    have hor : BinOp.eval .or .w64 (UInt64.ofNat (2 * xs[0].toNat)) (UInt64.ofNat 1) =
        some (UInt64.ofNat (2 * xs[0].toNat + 1)) := by
      rw [binOp_or64]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_or, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide),
        u64_toNat_ofNat_lt (by omega), IxCC.Rt.Proof.even_or_one]
    refine returns1_of_star (lbl := 7) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
    case run =>
      refine wrapOfLimbs_entry hfn h rest _ _ ?_
      rw [← Nat.add_zero (xs.length - 1)]
      refine (hst rest).trans ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hc5
        (evalArgs_nil _) rfl rfl ?_
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hc6
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hshl) ?_
      refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hor) ?_
      exact .refl _
    case ha => arg_eval

/-- Blocks 5 and 6 of `wrapOfLimbs` for a natural of at least `2^63`: on to the copy of the
significant limbs (block 8). -/
theorem wrapOfLimbs_toCopy {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) {mem : Memory} {ctx : Word} {xs : List Word}
    (hlen : xs.length < 2 ^ 63)
    (hbig : 2 ^ 63 ≤ IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat))
    {e' : Env}
    (h2' : e'[2]? = some (UInt64.ofNat (trimLen xs xs.length)))
    (h4' : e'[4]? = some (xs.getD (trimLen xs xs.length - 1) 0))
    (rest : List Frame) {c : Nat} {s : State}
    (hk : Sem.Star (semStep P) (State.mk mem ctx ({ fn, label := 8, pos := 0, env := e' } :: rest))
      c s) :
    Sem.Star (semStep P) (State.mk mem ctx ({ fn, label := 5, pos := 0, env := e' } :: rest)) c s := by
  have hT := trimLen_le xs xs.length
  by_cases h1 : trimLen xs xs.length = 1
  · obtain ⟨hN, hx0⟩ := natOfLimbs_trim_one h1 (by omega)
    rw [h1] at h2' h4'
    rw [hx0] at h4'
    have hc5 : Cond.holds .eq .w64 (UInt64.ofNat 1) (UInt64.ofNat 1) = true := by decide
    have hc6 : Cond.holds .ult .w64 xs[0] (UInt64.ofNat 9223372036854775808) = false := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by decide)]
      rw [hN] at hbig
      exact decide_eq_false (by omega)
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hc5
      (evalArgs_nil _) rfl rfl ?_
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hc6
      (evalArgs_nil _) rfl rfl hk
  · have hc5 : Cond.holds .eq .w64 (UInt64.ofNat (trimLen xs xs.length)) (UInt64.ofNat 1) =
        false := by
      rw [cond_eq_w64]
      apply beq_false_of_ne
      intro heq
      have := congrArg UInt64.toNat heq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this
      exact h1 this
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hc5
      (evalArgs_nil _) rfl rfl hk

/-- **`natOfLimbs` at or above `2^63`**: a fresh leaf cell of the significant limbs, after one
charge per high zero limb and the copy; the array is read, not released, and keeps everything. -/
theorem wrapOfLimbs_big {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) (hf : FnsOk P t.ops (.packed .w64))
    (hx : P.funcs[t.extract]? = some (extract t.ops (.packed .w64)))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs)
    (ha : Allocated base bump lists a (classBytes cls))
    (hbig : 2 ^ 63 ≤ IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat))
    (hroom : AllocRoom bump limit lists (.packed .w64) (trimLen xs xs.length)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (toLimbsEnv a) mem ctx
        (xs.length - trimLen xs xs.length + (copyCharges (.packed .w64) (trimLen xs xs.length) + 5))
        b mem' ∧
      IxCC.Rt.BigNat.NatLeafCell mem' b 1 (allocClass (.packed .w64) (trimLen xs xs.length))
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) (trimLen xs xs.length)))
        (xs.take (trimLen xs xs.length)) (IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat)) ∧
      ArrCell mem' a refs cls cap (.packed .w64) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed .w64) (trimLen xs xs.length))) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed .w64) (trimLen xs xs.length)) y) ∧
      AllocStep bump lists (allocClass (.packed .w64) (trimLen xs xs.length)) b bump' lists' := by
  have hT := trimLen_le xs xs.length
  have hlen := h.arrRead.len_lt
  have hpos : 0 < trimLen xs xs.length := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [natOfLimbs_trim, h0] at hbig
    simp at hbig
  have hEL : extractLen xs.length 0 (trimLen xs xs.length) = trimLen xs xs.length := by
    unfold extractLen; simp [Nat.min_eq_left hT, hpos]
  have hEX : IxCC.Src.ArraySpec.extractList xs 0 (trimLen xs xs.length) =
      xs.take (trimLen xs xs.length) := by
    rw [extractList_eq]; unfold extractStart; simp [hEL]
  rw [← hEL] at hroom
  obtain ⟨b, mem', bump', lists', hret, hb, ha', hal, hAb, hAa, hkeep, hfr, hstep⟩ :=
    extract_packed_step hx hf halloc h ha (start := 0) (stop := trimLen xs xs.length) (by decide)
      (by omega) hroom
  rw [hEL] at hret hb hAb hfr hstep
  rw [hEX] at hb
  obtain ⟨hwf, hval⟩ := trim_wf_val xs
  refine ⟨b, mem', bump', lists', ?_, ⟨hb, hwf, hval, hbig⟩, ha', hal, hAb, hAa, hkeep, hfr, hstep⟩
  obtain ⟨e', h0', h2', h4', hst⟩ :=
    (wrapOfLimbs_scan (ctx := ctx) hfn h xs.length
      (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2 (UInt64.ofNat xs.length)) (Nat.le_refl _) (by env_lookup) (by env_lookup)).2 hpos
  have htail : ∀ rest : List Frame, Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 5, pos := 0, env := e' } :: rest))
      (copyCharges (.packed .w64) (trimLen xs xs.length) + 5)
      (State.mk mem' ctx ({ fn, label := 8, pos := 1, env := e'.insert 7 b } :: rest)) :=
    fun rest => wrapOfLimbs_toCopy hfn hlen hbig h2' h4' rest
      (star_call1_eq (c' := 0) hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hx rfl hret (.refl _) (by omega))
  refine returns1_of_star (lbl := 8) (env' := e'.insert 7 b) hfn rfl rfl ?ha
    (fun rest => wrapOfLimbs_entry hfn h rest _ _ ((hst rest).trans (htail rest)))
  case ha => arg_eval

/-! ## Refusals

When the arena cannot hold the result's cell, each allocating path halts with `.resource .heap`:
the allocation (`alloc_refuses`) or the copy (`extract_packed_refuses`) it calls refuses. -/

/-- **`natToLimbs` of `0 < m < 2^63`, refused**: the one-limb cell does not fit. -/
theorem wrapToLimbs_small_refuses {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapToLimbs t)) (hf : FnsOk P t.ops (.packed .w64))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {m : Nat} (h0 : 0 < m)
    (h63 : m < 2 ^ 63) (hno : Refused bump limit lists (.packed .w64) 1)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := toLimbsEnv (UInt64.ofNat (2 * m + 1)) } :: rest))
      (clock + 3) (.resource .heap) := by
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
  unfold toLimbsEnv
  rw [show clock + 3 = clock + 2 + 1 + 0 by omega]
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1)
    (star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hodd (evalArgs_nil _) rfl rfl
      (star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hshr)
        (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne (evalArgs_nil _)
          rfl rfl (.refl _)))) ?_
  exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
    (alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by decide) hno _ clock)

/-- **`natToLimbs` of a natural's leaf cell, refused**: the copy of its limbs does not fit. -/
theorem wrapToLimbs_big_refuses {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapToLimbs t)) (hf : FnsOk P t.ops (.packed .w64))
    (hx : P.funcs[t.extract]? = some (extract t.ops (.packed .w64)))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {limbs : List Word} {n : Nat} (h : IxCC.Rt.BigNat.NatLeafCell mem a refs cls cap limbs n)
    (hno : Refused bump limit lists (.packed .w64) limbs.length)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := toLimbsEnv a } ::
      rest)) (clock + 4) (.resource .heap) := by
  have hlen := h.cell.arrRead.len_lt
  have hEL : extractLen limbs.length 0 limbs.length = limbs.length := by
    unfold extractLen; split <;> omega
  rw [← hEL] at hno
  have heven : Cond.holds .tnz .w64 a (UInt64.ofNat 1) = false := by
    simp only [Cond.holds, w64_trunc]
    rw [show UInt64.ofNat 1 = (1 : Word) from rfl, h.even]; decide
  unfold toLimbsEnv
  rw [show clock + 4 = clock + 2 + 1 + 1 + 0 by omega]
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1 + 1)
    (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heven (evalArgs_nil _) rfl rfl
      (star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
        h.cell.shell.size_load) (.refl _))) ?_
  exact reaches_call hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hx rfl
    (extract_packed_refuses hx hf halloc h.cell.arrRead (start := 0) (stop := limbs.length)
      (by decide) (by omega) hno _ clock)

/-- **`natOfLimbs` at or above `2^63`, refused**: the leaf cell of the significant limbs does not
fit. -/
theorem wrapOfLimbs_big_refuses {P : Program} {fn : FunId} {t : ArrWrapperFns}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs t)) (hf : FnsOk P t.ops (.packed .w64))
    (hx : P.funcs[t.extract]? = some (extract t.ops (.packed .w64)))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap (.packed .w64) xs)
    (hbig : 2 ^ 63 ≤ IxCC.NatRep.natOfLimbs (xs.map UInt64.toNat))
    (hno : Refused bump limit lists (.packed .w64) (trimLen xs xs.length))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx ({ fn, label := 0, pos := 0, env := toLimbsEnv a } ::
      rest)) (clock + (4 + (xs.length - trimLen xs xs.length))) (.resource .heap) := by
  have hT := trimLen_le xs xs.length
  have hlen := h.arrRead.len_lt
  have hpos : 0 < trimLen xs xs.length := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [natOfLimbs_trim, h0] at hbig
    simp at hbig
  have hEL : extractLen xs.length 0 (trimLen xs xs.length) = trimLen xs xs.length := by
    unfold extractLen; simp [Nat.min_eq_left hT, hpos]
  rw [← hEL] at hno
  obtain ⟨e', h0', h2', h4', hst⟩ :=
    (wrapOfLimbs_scan (ctx := ctx) hfn h xs.length
      (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2 (UInt64.ofNat xs.length))
      (Nat.le_refl _) (by env_lookup) (by env_lookup)).2 hpos
  rw [show clock + (4 + (xs.length - trimLen xs xs.length)) =
      clock + 2 + 1 + 1 + (xs.length - trimLen xs xs.length + 0) by omega]
  refine Sem.Reaches.star (k := clock + 2 + 1 + 1)
    (wrapOfLimbs_entry hfn h rest _ _ ((hst rest).trans
      (wrapOfLimbs_toCopy hfn hlen hbig h2' h4' rest (.refl _)))) ?_
  exact reaches_call hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hx rfl
    (extract_packed_refuses hx hf halloc h.arrRead (start := 0) (stop := trimLen xs xs.length)
      (by decide) (by omega) hno _ clock)

end IxCC.Rt.Rc.Array
