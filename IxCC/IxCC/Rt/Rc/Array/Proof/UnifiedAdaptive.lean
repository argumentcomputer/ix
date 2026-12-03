import IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers

/-! # Certified Adaptive Packed + Boxed Array Helpers (`IxCC.Rt.Rc.Array.Proof.UnifiedAdaptive`)

Proves the unified-heap specifications for all adaptive multi-kind array runtime procedures:
* `widenCopy_returns`: widening element copy (`.w8 → .w32`, `.w8 → .boxed`, `.w32 → .boxed`).
* `promote_returns` / `promote_refuses`: single-block promotion helper used by `wrapSetAdaptive`
  and `wrapPushAdaptive` when widening an array on a wider element.
* `extract_packed_unified` / `extractAny_unified`: kind-dispatching `extract` across `.w8`, `.w32`,
  and `.boxed`.
* `copySlice_packed_unified`, `copySliceMixed_unified`, and `copySliceAny_unified`: single-allocation
  same-kind and cross-kind `copySlice` across all 9 `(kSrc, kDst)` combinations. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (AddressMap valueWord v i to cellAddr storeCount Slot SlotKind)
open IxCC.X86 (Memory)
open Ops

/-! ## Section 1: Widening Copy (`widenCopy`) -/

/-- Element transformation performed by `widenCopy kSrc kDst`:
retags `(x <<< 1) ||| 1` when `kDst = .boxed`, otherwise preserves raw word `x`. -/
def widenWord (kDst : ElemKind) (x : Word) : Word :=
  if kDst.isBoxed then (x <<< 1) ||| 1 else x

/-- Valid strict widening pairs supported by the adaptive runtime. -/
def WidenPair (kSrc kDst : ElemKind) : Prop :=
  (kSrc = .packed .w8 ∧ kDst = .packed .w32) ∨
  (kSrc = .packed .w8 ∧ kDst = .boxed) ∨
  (kSrc = .packed .w32 ∧ kDst = .boxed)

theorem WidenPair.supported_dst {kSrc kDst : ElemKind} (h : WidenPair kSrc kDst) :
    SupportedKind kDst := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem WidenPair.src_packed {kSrc kDst : ElemKind} (h : WidenPair kSrc kDst) :
    ∃ pw, kSrc = .packed pw ∧ (pw = .w8 ∨ pw = .w32) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.w8, rfl, Or.inl rfl⟩
  · exact ⟨.w8, rfl, Or.inl rfl⟩
  · exact ⟨.w32, rfl, Or.inr rfl⟩

theorem WidenPair.fits {kSrc kDst : ElemKind} (hp : WidenPair kSrc kDst) {xs : List Word}
    (hfit : ElemsFit kSrc xs) :
    ElemsFit kDst (xs.map (widenWord kDst)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hfx := hfit x hx
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [widenWord, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte,
      ElemKind.Fits, ElemKind.width, X86.Width.bits] at hfx ⊢
    omega
  · exact ElemKind.boxed_fits _
  · exact ElemKind.boxed_fits _

theorem WidenPair.listRel {addresses : AddressMap} {kSrc kDst : ElemKind}
    (hp : WidenPair kSrc kDst) {vs : List RVal} {xs : List Word}
    (hrel : ListRel (arrElemRel addresses kSrc) vs xs) :
    ListRel (arrElemRel addresses kDst) vs (xs.map (widenWord kDst)) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmap : xs.map (widenWord (.packed .w32)) = xs := by
      have : widenWord (.packed .w32) = id := by funext x; rfl
      rw [this, List.map_id]
    rw [hmap]; exact listRel_arrElemRel_u32_of_u8 hrel
  · have hmap : xs.map (widenWord .boxed) = xs.map (fun (x : Word) => (x <<< 1) ||| 1) := rfl
    rw [hmap]; exact listRel_arrElemRel_boxed_of_packed hrel
  · have hmap : xs.map (widenWord .boxed) = xs.map (fun (x : Word) => (x <<< 1) ||| 1) := rfl
    rw [hmap]; exact listRel_arrElemRel_boxed_of_packed hrel

private theorem cellAddr_eval_2 {ρ : Env} {ctx a : Word} {r : VReg} (hr : ρ[r]? = some a) :
    Addr.eval ρ ctx (cellAddr r 2) = some (a + 2) := by
  simp [cellAddr, Addr.eval, hr]; rfl

private theorem split_append_cons' {α : Type} {a b pre suf : List α} {z : α}
    (h : a ++ b = pre ++ z :: suf) :
    (∃ suf', a = pre ++ z :: suf' ∧ suf = suf' ++ b) ∨
    (∃ pre', b = pre' ++ z :: suf ∧ pre = a ++ pre') := by
  induction a generalizing pre with
  | nil => exact Or.inr ⟨pre, by simpa using h, by simp⟩
  | cons x xs ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨xs, rfl, rfl⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases ih hrest with ⟨suf', ha, hsuf⟩ | ⟨pre', hb, hpre⟩
      · exact Or.inl ⟨suf', by simp [ha], hsuf⟩
      · exact Or.inr ⟨pre', hb, by simp [hpre]⟩

private theorem widenCopy_loop {P : Program} {fn : FunId} {kSrc kDst : ElemKind}
    (hfn : P.funcs[fn]? = some (widenCopy kSrc kDst)) {mem : Memory} {ctx src dst : Word}
    {xs : List Word} {srcOff dstOff n : Nat} (hfit : ElemsFit kSrc xs) (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + kSrc.bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + kDst.bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src kSrc srcOff xs)
    (hacc : ∀ j < n, ∀ b < kDst.bytes,
      mem.readable (elemAddr dst kDst (dstOff + j) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst kDst (dstOff + j) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst kDst dstOff (dstOff + n) x → ¬ ElemRange src kSrc srcOff (srcOff + n) x) :
    ∀ r j m e, j + r = n →
      e[0]? = some src → e[1]? = some (UInt64.ofNat srcOff) →
      e[2]? = some dst → e[3]? = some (UInt64.ofNat dstOff) →
      e[4]? = some (UInt64.ofNat n) → e[5]? = some (UInt64.ofNat j) →
      MemFrame mem m (ElemRange dst kDst dstOff (dstOff + j)) →
      ElemsAt m dst kDst dstOff ((xs.map (widenWord kDst)).take j) →
      ∃ m' e', MemFrame mem m' (ElemRange dst kDst dstOff (dstOff + n)) ∧
        ElemsAt m' dst kDst dstOff ((xs.map (widenWord kDst)).take n) ∧
        ∀ rest, Sem.Star (semStep P)
          (State.mk m ctx (Frame.mk fn 1 0 e [] :: rest)) r
          (State.mk m' ctx (Frame.mk fn 3 0 e' [] :: rest)) := by
  have hsbp := kSrc.bytes_pos
  have hdbp := kDst.bytes_pos
  have hsbw : kSrc.width.bytes = kSrc.bytes := rfl
  have hdbw : kDst.width.bytes = kDst.bytes := rfl
  have hn64 : n < 2 ^ 63 := by
    have : n ≤ kDst.bytes * (dstOff + n) := by
      calc n ≤ dstOff + n := by omega
        _ ≤ kDst.bytes * (dstOff + n) := Nat.le_mul_of_pos_left _ hdbp
    unfold arrayPayloadOffset at hdb; omega
  intro r
  induction r with
  | zero =>
    intro j m e hj _ _ _ _ _ _ hfr hel
    have hjn : j = n := by omega
    subst hjn
    refine ⟨m, e, hfr, hel, fun rest => ?_⟩
    have hge : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat j) = false := by
      rw [cond_ult_w64]; simp
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl (.refl _)
  | succ r ih =>
    intro j m e hj h0 h1 h2 h3 h4 h5 hfr hel
    have hjn : j < n := by omega
    have hjx : j < xs.length := by omega
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat n) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjn
    have hsmono : ∀ {a c : Nat}, a ≤ c → kSrc.bytes * a ≤ kSrc.bytes * c :=
      fun h => Nat.mul_le_mul_left _ h
    have hdmono : ∀ {a c : Nat}, a ≤ c → kDst.bytes * a ≤ kDst.bytes * c :=
      fun h => Nat.mul_le_mul_left _ h
    have hssucc : ∀ a, kSrc.bytes * (a + 1) = kSrc.bytes * a + kSrc.bytes := fun a => Nat.mul_succ _ _
    have hdsucc : ∀ a, kDst.bytes * (a + 1) = kDst.bytes * a + kDst.bytes := fun a => Nat.mul_succ _ _
    have hsm := hsmono (show srcOff + j + 1 ≤ srcOff + n by omega)
    have hdm := hdmono (show dstOff + j + 1 ≤ dstOff + n by omega)
    have hsl := hsmono (show srcOff ≤ srcOff + j by omega)
    have hdl := hdmono (show dstOff ≤ dstOff + j by omega)
    have hdj1 : kDst.bytes * (dstOff + (j + 1)) = kDst.bytes * (dstOff + j) + kDst.bytes := by
      rw [show dstOff + (j + 1) = dstOff + j + 1 by omega, hdsucc]
    rw [hssucc] at hsm; rw [hdsucc] at hdm
    unfold arrayPayloadOffset at hsb hdb
    have hsle : srcOff + j ≤ kSrc.bytes * (srcOff + j) := Nat.le_mul_of_pos_left _ hsbp
    have hdle : dstOff + j ≤ kDst.bytes * (dstOff + j) := Nat.le_mul_of_pos_left _ hdbp
    have hsa : (elemAddr src kSrc (srcOff + j)).toNat = src.toNat + (24 + kSrc.bytes * (srcOff + j)) :=
      addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
    have hda : (elemAddr dst kDst (dstOff + j)).toNat = dst.toNat + (24 + kDst.bytes * (dstOff + j)) :=
      addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
    have hsrcm : ValAt m (elemAddr src kSrc (srcOff + j)) kSrc.width xs[j] :=
      hfr.valAt (hsrc j hjx) (by rw [hsa]; omega) (fun x x1 x2 hx => by
        rw [hsa] at x1 x2
        obtain ⟨hx1, hx2⟩ := hx
        unfold arrayPayloadOffset at hx1 hx2
        have hdjn := hdmono (show dstOff + j ≤ dstOff + n by omega)
        exact hapart x ⟨by unfold arrayPayloadOffset; omega, by unfold arrayPayloadOffset; omega⟩
          ⟨by unfold arrayPayloadOffset; omega, by unfold arrayPayloadOffset; omega⟩)
    have hload : loadWord m kSrc.width .zero (elemAddr src kSrc (srcOff + j)) = some xs[j] :=
      hsrcm.load (hfit _ (List.getElem_mem hjx))
    let wVal := widenWord kDst xs[j]
    have hwr : m.write? kDst.width (elemAddr dst kDst (dstOff + j)) wVal =
        .ok (m.write kDst.width (elemAddr dst kDst (dstOff + j)) wVal) :=
      write?_ok (fun b hb => by rw [hfr.writable]; exact (hacc j hjn b (by rw [← hdbw]; exact hb)).2)
    let m' := m.write kDst.width (elemAddr dst kDst (dstOff + j)) wVal
    have hfw := MemFrame.write m kDst.width (elemAddr dst kDst (dstOff + j)) wVal (by rw [hda]; omega)
    have hfr' : MemFrame mem m' (ElemRange dst kDst dstOff (dstOff + (j + 1))) :=
      (hfr.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        unfold arrayPayloadOffset at hx1 hx2
        unfold ElemRange arrayPayloadOffset; rw [hdj1]; omega)).trans
      (hfw.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2
        unfold ElemRange arrayPayloadOffset; rw [hdj1]; omega))
    have hel' : ElemsAt m' dst kDst dstOff ((xs.map (widenWord kDst)).take (j + 1)) := by
      intro p hp
      have hp' : p < j + 1 := by simp at hp; omega
      rw [List.getElem_take, List.getElem_map]
      by_cases hpj : p = j
      · subst hpj
        apply valAt_write
        intro b hb
        rw [hfr.readable]; exact (hacc p hjn b (by rw [← hdbw]; exact hb)).1
      · have hpj' : p < j := by omega
        have hold := hel p (by simp; omega)
        rw [List.getElem_take, List.getElem_map] at hold
        have hpm := hdmono (show dstOff + p + 1 ≤ dstOff + j by omega)
        rw [hdsucc] at hpm
        have hdp : (elemAddr dst kDst (dstOff + p)).toNat = dst.toNat + (24 + kDst.bytes * (dstOff + p)) :=
          addr_toNat (by first | (unfold arrayPayloadOffset; omega) | omega)
        exact hfw.valAt hold (by rw [hdp]; omega) (fun x x1 x2 hx => by
          obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2; rw [hdp] at x1 x2; omega)
    cases kDst with
    | boxed =>
      have hwEq : wVal = (xs[j] <<< 1) ||| 1 := rfl
      let eNext := ((((((e.insert 6 (UInt64.ofNat (srcOff + j))).insert 7 xs[j]).insert 8
        (xs[j] <<< 1)).insert 9 wVal).insert 10 (UInt64.ofNat (dstOff + j))).insert 11
        (UInt64.ofNat (j + 1))).insert 5 (UInt64.ofNat (j + 1))
      obtain ⟨mf, ef, hfrf, helf, hstar⟩ := ih (j + 1) m' eNext (by omega)
        (by unfold eNext; env_lookup) (by unfold eNext; env_lookup) (by unfold eNext; env_lookup)
        (by unfold eNext; env_lookup) (by unfold eNext; env_lookup) (by unfold eNext; env_lookup)
        hfr' hel'
      refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 srcOff j (by omega))) ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega)) hload) ?_
      refine star_assign (val := xs[j] <<< 1) hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval)
          (by simp [BinOp.eval, shiftMask, show ((1 : Word) &&& 63) = 1 from rfl])) ?_
      refine star_assign (val := wVal) hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (by simp [BinOp.eval, hwEq])) ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 dstOff j (by omega))) ?_
      refine star_store hfn rfl (by body_pos) rfl
        (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega))
        (by arg_eval) hwr ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 j 1 (by omega))) ?_
      refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
      exact star_cast (hstar rest) (by omega)
    | packed pw =>
      have hwEq : wVal = xs[j] := rfl
      let eNext := (((((e.insert 6 (UInt64.ofNat (srcOff + j))).insert 7 xs[j]).insert 10
        (UInt64.ofNat (dstOff + j))).insert 11 (UInt64.ofNat (j + 1))).insert 5
        (UInt64.ofNat (j + 1)))
      obtain ⟨mf, ef, hfrf, helf, hstar⟩ := ih (j + 1) m' eNext (by omega)
        (by unfold eNext; env_lookup) (by unfold eNext; env_lookup) (by unfold eNext; env_lookup)
        (by unfold eNext; env_lookup) (by unfold eNext; env_lookup) (by unfold eNext; env_lookup)
        hfr' hel'
      refine ⟨mf, ef, hfrf, helf, fun rest => ?_⟩
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 srcOff j (by omega))) ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega)) hload) ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 dstOff j (by omega))) ?_
      refine star_store hfn rfl (by body_pos) rfl
        (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega))
        (by arg_eval) (by simpa [hwEq] using hwr) ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 j 1 (by omega))) ?_
      refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
      exact star_cast (hstar rest) (by omega)

/-- **`widenCopy` specification**: copies and widens `n` elements from `src[srcOff..]` of kind
`kSrc` into `dst[dstOff..]` of kind `kDst` in `n` charges. -/
theorem widenCopy_returns {P : Program} {fn : FunId} {kSrc kDst : ElemKind}
    (hfn : P.funcs[fn]? = some (widenCopy kSrc kDst)) {mem : Memory} {ctx src dst : Word}
    {xs : List Word} {srcOff dstOff n : Nat} (hfit : ElemsFit kSrc xs) (hn : n ≤ xs.length)
    (hsb : src.toNat + (arrayPayloadOffset + kSrc.bytes * (srcOff + n)) < 2 ^ 63)
    (hdb : dst.toNat + (arrayPayloadOffset + kDst.bytes * (dstOff + n)) < 2 ^ 63)
    (hsrc : ElemsAt mem src kSrc srcOff xs)
    (hacc : ∀ j < n, ∀ b < kDst.bytes,
      mem.readable (elemAddr dst kDst (dstOff + j) + UInt64.ofNat b) = true ∧
        mem.writable (elemAddr dst kDst (dstOff + j) + UInt64.ofNat b) = true)
    (hapart : ∀ x, ElemRange dst kDst dstOff (dstOff + n) x → ¬ ElemRange src kSrc srcOff (srcOff + n) x) :
    ∃ mem', Returns0 P fn (copyEnv src srcOff dst dstOff n) mem ctx n mem' ∧
      ElemsAt mem' dst kDst dstOff ((xs.map (widenWord kDst)).take n) ∧
      MemFrame mem mem' (ElemRange dst kDst dstOff (dstOff + n)) := by
  have h0 : MemFrame mem mem (ElemRange dst kDst dstOff (dstOff + 0)) := MemFrame.refl _ _
  have hel0 : ElemsAt mem dst kDst dstOff ((xs.map (widenWord kDst)).take 0) := fun j hj => by simp at hj
  obtain ⟨mf, ef, hfrf, helf, hstar⟩ := widenCopy_loop hfn hfit hn hsb hdb hsrc hacc hapart
    n 0 mem ((copyEnv src srcOff dst dstOff n).insert 5 (UInt64.ofNat 0)) (by omega)
    (by unfold copyEnv; env_lookup) (by unfold copyEnv; env_lookup) (by unfold copyEnv; env_lookup)
    (by unfold copyEnv; env_lookup) (by unfold copyEnv; env_lookup) (by env_lookup) h0 hel0
  refine ⟨mf, fun caller callers hd => ?_, helf, hfrf⟩
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
  exact star_cast ((hstar (caller :: callers)).trans (star_ret_zero hfn rfl rfl rfl hd)) (by omega)

/-! ## Section 2: `promote` Specification (`promote_returns` & `promote_refuses`) -/

def promoteEnv (src : Word) (extra : Nat) : Env :=
  (({} : Env).insert 0 src).insert 1 (UInt64.ofNat extra)

/-- **`promote` success**: allocates a fresh unique array cell of kind `kDst` with capacity
`≥ |xs| + extra`, widens all `|xs|` elements from `src` into it, sets `size = |xs|`, and returns
the fresh cell (leaving `src` intact and disjoint). -/
theorem promote_returns {P : Program} {fn widenFn : FunId} {tDst : Fns} {kSrc kDst : ElemKind}
    (hfn : P.funcs[fn]? = some (promote tDst.alloc widenFn kSrc kDst))
    (hallocFn : FnsOk P tDst kDst)
    (hwiden : P.funcs[widenFn]? = some (widenCopy kSrc kDst))
    (hp : WidenPair kSrc kDst)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {refs cls cap : Nat} {xs : List Word}
    (h : ArrCell mem a refs cls cap kSrc xs)
    (ha : Allocated base bump lists a (classBytes cls))
    {extra : Nat} (hn : xs.length + extra ≤ kDst.maxCap)
    (hroom : AllocRoom bump limit lists kDst (xs.length + extra)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (promoteEnv a extra) mem ctx (xs.length + 4) b mem' ∧
      ArrCell mem' b 1 (allocClass kDst (xs.length + extra))
        (kDst.capOfClass (allocClass kDst (xs.length + extra))) kDst (xs.map (widenWord kDst)) ∧
      xs.length + extra ≤ kDst.capOfClass (allocClass kDst (xs.length + extra)) ∧
      ArrCell mem' a refs cls cap kSrc xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass kDst (xs.length + extra))) ∧
      Allocated base bump' lists' a (classBytes cls) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass kDst (xs.length + extra)) y) ∧
      AllocStep bump lists (allocClass kDst (xs.length + extra)) b bump' lists' := by
  have hmcDst := kDst.maxCap_lt
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec kDst hn
  obtain ⟨b, m1, bump', lists', hret, hD⟩ :=
    alloc_returns hallocFn.alloc hallocFn.classFor hallocFn.classWords halloc hn hroom
  generalize allocClass kDst (xs.length + extra) = cls' at *
  have hb1 : ArrShell m1 b 1 cls' (kDst.capOfClass cls') kDst 0 := by
    have := hD.cell.shell; rwa [List.length_nil] at this
  obtain ⟨hA1, hsep⟩ := hD.keeps a (classBytes cls) ha
  have ha1 : ArrCell m1 a refs cls cap kSrc xs :=
    hD.frame.arrCell h (fun y y1 y2 ht => by
      rcases ht with ht | ht
      · exact ha.not_allocBytes halloc y y1 y2 ht
      · obtain ⟨t1, t2⟩ := ht; rcases hsep with hs | hs <;> omega)
  have has := ha1.shell
  have hbs := hb1
  have hafit := has.fit; have hap := has.payload_le
  have hbfit := hbs.fit; have hbp := hbs.payload_le
  have hmS := Nat.mul_le_mul_left kSrc.bytes has.size_le
  have hmD := Nat.mul_le_mul_left kDst.bytes (show xs.length ≤ kDst.capOfClass cls' by omega)
  have hsb : a.toNat + (arrayPayloadOffset + kSrc.bytes * (0 + xs.length)) < 2 ^ 63 := by
    rw [Nat.zero_add]; omega
  have hdb : b.toNat + (arrayPayloadOffset + kDst.bytes * (0 + xs.length)) < 2 ^ 63 := by
    rw [Nat.zero_add]; omega
  have hacc := hbs.elem_access (lo := 0) (n := xs.length) (by omega)
  have hapart : ∀ x, ElemRange b kDst 0 (0 + xs.length) x →
      ¬ ElemRange a kSrc 0 (0 + xs.length) x := by
    intro x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    rw [Nat.zero_add] at hx2 hy2
    unfold arrayPayloadOffset at hx1 hx2 hy1 hy2 hap hbp
    rcases hsep with hs | hs <;> omega
  obtain ⟨m2, hwidenRet, hel2, hfr2⟩ :=
    widenCopy_returns (ctx := ctx) hwiden ha1.fits (Nat.le_refl _) hsb hdb ha1.elems.elemsAt hacc hapart
  simp only [List.take_of_length_le (show (xs.map (widenWord kDst)).length ≤ xs.length by simp)] at hel2
  have hRb : ∀ x, ElemRange b kDst 0 (0 + xs.length) x → CellBytes b cls' x := by
    intro x ⟨hx1, hx2⟩
    rw [Nat.zero_add] at hx2
    unfold arrayPayloadOffset at hx1 hx2 hbp
    exact ⟨by omega, by omega⟩
  have hb2 : ArrShell m2 b 1 cls' (kDst.capOfClass cls') kDst 0 :=
    hfr2.arrShell hb1 (fun x _ hx2 ht => by
      obtain ⟨ht1, _⟩ := ht; unfold arrayPayloadOffset at ht1; omega)
  obtain ⟨hw3, hcell3, hfw3⟩ :=
    hb2.fill (n := xs.length) hel2.elems (hp.fits ha1.fits) (by simp; omega) (by simp)
  have h8 := hb2.off8
  let m3 := m2.write .w64 (b + 8) (UInt64.ofNat xs.length)
  have hfr23 : MemFrame m1 m3 (CellBytes b cls') :=
    (hfr2.mono hRb).trans (hfw3.mono (fun x hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      have := hb2.classBytes_ge_24; exact ⟨by omega, by omega⟩))
  have ha3 : ArrCell m3 a refs cls cap kSrc xs :=
    hfr23.arrCell ha1 (fun y y1 y2 ht => by
      unfold CellBytes at ht; rcases hsep with hs | hs <;> omega)
  have hal3 : ArrayAllocator m3 ctx base bump' limit lists' :=
    hD.alloc.frame hfr23 (fun x hx => hD.allocated.not_allocBytes hD.alloc x hx.1 hx.2)
  have hframe : MemFrame mem m3 (fun y => AllocBytes ctx lists y ∨ CellBytes b cls' y) :=
    hD.frame.trans (hfr23.mono (fun _ hy => Or.inr hy))
  refine ⟨b, m3, bump', lists', ?_, hcell3, hcap, ha3, hal3, hD.allocated, hA1, hframe, hD.step⟩
  refine returns1_of_star (lbl := 0)
    (env' := (((promoteEnv a extra).insert 2 (UInt64.ofNat xs.length)).insert 3
      (UInt64.ofNat (xs.length + extra))).insert 4 b) hfn rfl rfl (by unfold promoteEnv; arg_eval)
    (fun rest => ?run)
  case run =>
    unfold promoteEnv
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) h.shell.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 xs.length extra (by omega))) ?_
    refine star_call1_eq (c' := xs.length + 1) hfn rfl (by body_pos) rfl
      (evalArgs1 (by arg_eval)) hallocFn.alloc rfl hret ?_ (by omega)
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval))
      hwiden rfl hwidenRet ?_ (by omega)
    exact star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw3 (.refl _)

/-- **`promote` refusal**: halts with `.resource .heap` when `Refused ... kDst (|xs| + extra)`. -/
theorem promote_refuses {P : Program} {fn widenFn : FunId} {tDst : Fns} {kSrc kDst : ElemKind}
    (hfn : P.funcs[fn]? = some (promote tDst.alloc widenFn kSrc kDst))
    (hallocFn : FnsOk P tDst kDst)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {a : Word} {refs cls cap : Nat} {xs : List Word}
    (h : ArrCell mem a refs cls cap kSrc xs)
    {extra : Nat} (hlt64 : xs.length + extra < 2 ^ 64)
    (href : Refused bump limit lists kDst (xs.length + extra))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx (Frame.mk fn 0 0 (promoteEnv a extra) [] :: rest))
      (clock + 3) (.resource .heap) := by
  let e2 := ((promoteEnv a extra).insert 2 (UInt64.ofNat xs.length)).insert 3
    (UInt64.ofNat (xs.length + extra))
  have hpre : Sem.Star (semStep P)
      (State.mk mem ctx (Frame.mk fn 0 0 (promoteEnv a extra) [] :: rest)) 0
      (State.mk mem ctx (Frame.mk fn 0 2 e2 [] :: rest)) := by
    unfold e2 promoteEnv
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) h.shell.size_load) ?_
    exact star_assign hfn rfl (by body_pos) rfl
      (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 xs.length extra hlt64)) (.refl _)
  have hfail := alloc_refuses hallocFn.alloc hallocFn.classFor hallocFn.classWords
    halloc hlt64 href ({ fn, label := 0, pos := 3, env := e2, dsts := [4] } :: rest) clock
  have hcall := reaches_call (lbl := 0) (pos := 2) (env := e2) (rest := rest) (k := clock + 2)
    hfn rfl (by body_pos) rfl (evalArgs1 (by unfold e2; arg_eval)) hallocFn.alloc rfl hfail
  simpa [Nat.add_assoc] using Sem.Reaches.star hpre hcall

/-! ## Section 3: Packed & Polymorphic `extract` (`extract_packed_unified`, `extractAny_unified`) -/

/-- Unified specification of `Ops.extract (.packed w)` on a non-empty packed array (`w ∈ {.w8, .w32}`). -/
theorem UnifiedAllocatorReady.extract_packed_unified
    {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (Ops.extract t (.packed w)))
    (hf : FnsOk P t (.packed w))
    (hk : SupportedKind (.packed w))
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap (.packed w) xs)
    (hrelA : ListRel (arrElemRel addresses (.packed w)) bodyA.fields xs)
    {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hne : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length) :
    let us := Src.ArraySpec.extractList bodyA.fields start stop
    (∃ (H₁ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      Returns1 P fn (extractEnv slotA.address start stop) mem context charges b mem' ∧
      UnifiedAllocatorReady (H₁.alloc .rc (Own.Plain.arrBody us)).2
        (placeAddr addresses H.size b) mem'
        (fun k => external k + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      H₁.size = H.size ∧
      HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk fn 0 0
          (extractEnv slotA.address start stop) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  have hrelUs : ListRel (arrElemRel addresses (.packed w)) us
      (Src.ArraySpec.extractList xs start stop) :=
    listRel_extractList hrelA start stop
  have hinc : Own.Plain.incList H us = some H := listRel_arrElemRel_packed_incList hrelUs
  have hmaxCap : extractLen xs.length start stop ≤ (ElemKind.packed w).maxCap := by
    have h1' := hacA.len_le_maxCap; unfold extractLen; split <;> omega
  by_cases hroom : AllocRoom bump limit lists (.packed w) (extractLen xs.length start stop)
  · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
    obtain ⟨b, mem', bump', lists', hret, hcb, _, halloc', _, _, _, hpost, hstep⟩ :=
      extract_packed_step hfn hf h.toArrayAllocator hacA hallocA hs64 ht64 hroom
    have hnlUs := listRel_arrElemRel_packed_nonloc hrelUs
    have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := fun u hu => by
      cases u with
      | loc child => exact absurd rfl (hnlUs _ hu child)
      | lit _ | ctor0 _ | erased => trivial
    have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) :=
      fun child hm => absurd rfl (hnlUs _ hm child)
    have hbal2 : Balance (H.alloc .rc (Own.Plain.arrBody us)).2
        (fun k => external k + refsIn k [.loc H.size]) [] := by
      intro k
      have hb0 := h.idle.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
      have hru : refsIn k us = 0 := listRel_arrElemRel_packed_refsIn hrelUs k
      by_cases hk' : k = H.size
      · subst hk'
        rw [Own.Rc.dynCount_fresh H] at hb0
        simp [Own.Plain.arrBody, hru]; omega
      · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk' rfl
        simp [hk', hne', Own.Plain.arrBody, hru]; omega
    obtain ⟨slots', hready'⟩ := h.install_fresh_arr hHok hk hne hstep halloc' hcb hrelUs
      hvbUs hpost hflUs hbal2
    have hHok2 : HeapOk (H.alloc .rc (Own.Plain.arrBody us)).2 :=
      Own.Rc.heapOk_alloc hHok ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
        by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hne,
        fun child hc => absurd rfl (hnlUs _ hc child)⟩
    exact Or.inl ⟨H, b, mem', bump', slots', lists', _, hinc, hret, hready', rfl, hHok2,
      hpost.readable, hpost.writable⟩
  · have href : Refused bump limit lists (.packed w) (extractLen xs.length start stop) := by
      unfold Refused; right; refine ⟨hmaxCap, ?_⟩
      unfold AllocRoom at hroom
      cases hl : lists (allocClass (.packed w) (extractLen xs.length start stop)) with
      | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hroom (Or.inr hle))⟩
      | cons a as => exact absurd (Or.inl (by simp [hl])) hroom
    exact Or.inr (fun rest => ⟨3, fun clock => by
      simpa [Nat.add_assoc] using
        extract_packed_refuses hfn hf h.toArrayAllocator hacA.arrRead hs64 ht64 href rest clock⟩)

/-- Unified specification of `extractAnyProc`: dispatches on `[a + 2]` across `.w8`, `.w32`, and
`.boxed` for any supported array cell! -/
theorem UnifiedAllocatorReady.extractAny_unified
    {P : Program} {t : ArrAdaptiveFns} {wrapId : Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {k : ElemKind} (hk : SupportedKind k) {bodyA : Body} {slotA : Slot} {xs : List Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap k xs)
    (hrelA : ListRel (arrElemRel addresses k) bodyA.fields xs)
    {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hne : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length) :
    let us := Src.ArraySpec.extractList bodyA.fields start stop
    (∃ (H₁ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      Returns1 P t.extractAny (extractEnv slotA.address start stop) mem context charges b mem' ∧
      UnifiedAllocatorReady (H₁.alloc .rc (Own.Plain.arrBody us)).2
        (placeAddr addresses H.size b) mem'
        (fun k => external k + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      H₁.size = H.size ∧
      HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk t.extractAny 0 0
          (extractEnv slotA.address start stop) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  have htag := arrShell_tag_load hacA.shell
  rcases hk with rfl | rfl | rfl
  · -- `.boxed`
    have hneU8 : Cond.holds .eq .w64 (UInt64.ofNat ElemKind.boxed.tag) tagU8Word = false := by decide
    have hneU32 : Cond.holds .eq .w64 (UInt64.ofNat ElemKind.boxed.tag) tagU32Word = false := by decide
    let eTag := (extractEnv slotA.address start stop).insert 3 (UInt64.ofNat ElemKind.boxed.tag)
    rcases h.extract_boxed_unified hok hHok hcA hsmA hskA haA hacA hrelA hs64 ht64 hne with
      ⟨H₁, b, mem', bump', slots', lists', charges, hinc, hret, hready', hsz, hHok', hr, hw⟩ | hfail
    · refine Or.inl ⟨H₁, b, mem', bump', slots', lists', charges + 1, hinc, ?_, hready', hsz, hHok', hr, hw⟩
      refine returns1_of_star (lbl := 4) (env' := eTag.insert 6 b) hok.extractAny rfl rfl (by arg_eval) (fun rest => ?run)
      case run =>
        unfold eTag extractEnv
        refine star_assign hok.extractAny rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htag) ?_
        refine star_br_false_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneU8
          (evalArgs_nil _) rfl rfl ?_
        refine star_br_false_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneU32
          (evalArgs_nil _) rfl rfl ?_
        exact star_call1_wrap (c' := 0) hok.extractAny rfl (by body_pos) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hok.extract rfl hret (.refl _) (by omega)
    · refine Or.inr (fun rest => ?_)
      obtain ⟨c, hc⟩ := hfail ({ fn := t.extractAny, label := 4, pos := 1, env := eTag, dsts := [6] } :: rest)
      refine ⟨c + 1, fun clock => ?_⟩
      have hpre : Sem.Star (semStep P)
          (State.mk mem context (Frame.mk t.extractAny 0 0 (extractEnv slotA.address start stop) [] :: rest)) 0
          (State.mk mem context (Frame.mk t.extractAny 4 0 eTag [] :: rest)) := by
        unfold eTag extractEnv
        refine star_assign hok.extractAny rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htag) ?_
        refine star_br_false_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneU8
          (evalArgs_nil _) rfl rfl ?_
        exact star_br_false_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneU32
          (evalArgs_nil _) rfl rfl (.refl _)
      have hcall := reaches_call (lbl := 4) (pos := 0) (env := eTag) (rest := rest) (k := clock + c)
        hok.extractAny rfl (by body_pos) rfl (evalArgs3 (by unfold eTag extractEnv; arg_eval)
          (by unfold eTag extractEnv; arg_eval) (by unfold eTag extractEnv; arg_eval)) hok.extract rfl (hc clock)
      simpa [Nat.add_assoc] using Sem.Reaches.star hpre hcall
  · -- `.packed .w8`
    have heqU8 : Cond.holds .eq .w64 (UInt64.ofNat (ElemKind.packed .w8).tag) tagU8Word = true := by decide
    let eTag := (extractEnv slotA.address start stop).insert 3 (UInt64.ofNat (ElemKind.packed .w8).tag)
    rcases h.extract_packed_unified hok.u8Extract hok.u8Fns (Or.inr (Or.inl rfl))
        hHok hcA hsmA hskA hacA hrelA hs64 ht64 hne with
      ⟨H₁, b, mem', bump', slots', lists', charges, hinc, hret, hready', hsz, hHok', hr, hw⟩ | hfail
    · refine Or.inl ⟨H₁, b, mem', bump', slots', lists', charges + 1, hinc, ?_, hready', hsz, hHok', hr, hw⟩
      refine returns1_of_star (lbl := 1) (env' := eTag.insert 4 b) hok.extractAny rfl rfl (by arg_eval) (fun rest => ?run)
      case run =>
        unfold eTag extractEnv
        refine star_assign hok.extractAny rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htag) ?_
        refine star_br_true_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) heqU8
          (evalArgs_nil _) rfl rfl ?_
        exact star_call1_wrap (c' := 0) hok.extractAny rfl (by body_pos) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hok.u8Extract rfl hret (.refl _) (by omega)
    · refine Or.inr (fun rest => ?_)
      obtain ⟨c, hc⟩ := hfail ({ fn := t.extractAny, label := 1, pos := 1, env := eTag, dsts := [4] } :: rest)
      refine ⟨c + 1, fun clock => ?_⟩
      have hpre : Sem.Star (semStep P)
          (State.mk mem context (Frame.mk t.extractAny 0 0 (extractEnv slotA.address start stop) [] :: rest)) 0
          (State.mk mem context (Frame.mk t.extractAny 1 0 eTag [] :: rest)) := by
        unfold eTag extractEnv
        refine star_assign hok.extractAny rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htag) ?_
        exact star_br_true_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) heqU8
          (evalArgs_nil _) rfl rfl (.refl _)
      have hcall := reaches_call (lbl := 1) (pos := 0) (env := eTag) (rest := rest) (k := clock + c)
        hok.extractAny rfl (by body_pos) rfl (evalArgs3 (by unfold eTag extractEnv; arg_eval)
          (by unfold eTag extractEnv; arg_eval) (by unfold eTag extractEnv; arg_eval)) hok.u8Extract rfl (hc clock)
      simpa [Nat.add_assoc] using Sem.Reaches.star hpre hcall
  · -- `.packed .w32`
    have hneU8 : Cond.holds .eq .w64 (UInt64.ofNat (ElemKind.packed .w32).tag) tagU8Word = false := by decide
    have heqU32 : Cond.holds .eq .w64 (UInt64.ofNat (ElemKind.packed .w32).tag) tagU32Word = true := by decide
    let eTag := (extractEnv slotA.address start stop).insert 3 (UInt64.ofNat (ElemKind.packed .w32).tag)
    rcases h.extract_packed_unified hok.u32Extract hok.u32Fns (Or.inr (Or.inr rfl))
        hHok hcA hsmA hskA hacA hrelA hs64 ht64 hne with
      ⟨H₁, b, mem', bump', slots', lists', charges, hinc, hret, hready', hsz, hHok', hr, hw⟩ | hfail
    · refine Or.inl ⟨H₁, b, mem', bump', slots', lists', charges + 1, hinc, ?_, hready', hsz, hHok', hr, hw⟩
      refine returns1_of_star (lbl := 3) (env' := eTag.insert 5 b) hok.extractAny rfl rfl (by arg_eval) (fun rest => ?run)
      case run =>
        unfold eTag extractEnv
        refine star_assign hok.extractAny rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htag) ?_
        refine star_br_false_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneU8
          (evalArgs_nil _) rfl rfl ?_
        refine star_br_true_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) heqU32
          (evalArgs_nil _) rfl rfl ?_
        exact star_call1_wrap (c' := 0) hok.extractAny rfl (by body_pos) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hok.u32Extract rfl hret (.refl _) (by omega)
    · refine Or.inr (fun rest => ?_)
      obtain ⟨c, hc⟩ := hfail ({ fn := t.extractAny, label := 3, pos := 1, env := eTag, dsts := [5] } :: rest)
      refine ⟨c + 1, fun clock => ?_⟩
      have hpre : Sem.Star (semStep P)
          (State.mk mem context (Frame.mk t.extractAny 0 0 (extractEnv slotA.address start stop) [] :: rest)) 0
          (State.mk mem context (Frame.mk t.extractAny 3 0 eTag [] :: rest)) := by
        unfold eTag extractEnv
        refine star_assign hok.extractAny rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htag) ?_
        refine star_br_false_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneU8
          (evalArgs_nil _) rfl rfl ?_
        exact star_br_true_fwd hok.extractAny rfl rfl rfl rfl (by arg_eval) (by arg_eval) heqU32
          (evalArgs_nil _) rfl rfl (.refl _)
      have hcall := reaches_call (lbl := 3) (pos := 0) (env := eTag) (rest := rest) (k := clock + c)
        hok.extractAny rfl (by body_pos) rfl (evalArgs3 (by unfold eTag extractEnv; arg_eval)
          (by unfold eTag extractEnv; arg_eval) (by unfold eTag extractEnv; arg_eval)) hok.u32Extract rfl (hc clock)
      simpa [Nat.add_assoc] using Sem.Reaches.star hpre hcall

/-! ## Section 4: Packed, Cross-Kind, and Polymorphic `copySlice` -/

/-- Unified specification of same-kind packed `Ops.copySlice (.packed w)` on two non-empty packed
arrays (`w ∈ {.w8, .w32}`). -/
theorem UnifiedAllocatorReady.copySlice_packed_unified
    {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (Ops.copySlice t (.packed w)))
    (hf : FnsOk P t (.packed w))
    (hdec : P.funcs[t.dec]? = some Gen.decArr)
    (hk : SupportedKind (.packed w))
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    (hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS (.packed w) ys)
    (hrelS : ListRel (arrElemRel addresses (.packed w)) bodyS.fields ys)
    {lD refsD capD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD (.packed w) zs)
    (hrelD : ListRel (arrElemRel addresses (.packed w)) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₁ H₃ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P fn (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      H₁.size = H.size ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk fn 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  let ws := Src.ArraySpec.copySliceList ys sOff zs dOff len
  have hrelUs : ListRel (arrElemRel addresses (.packed w)) us ws :=
    listRel_copySliceList hrelS hrelD sOff dOff len
  have hinc : Own.Plain.incList H us = some H := listRel_arrElemRel_packed_incList hrelUs
  have hlenEqD : zs.length = bodyD.fields.length := (listRel_len hrelD).symm
  have hneUs : 0 < us.length := by
    rw [listRel_len hrelUs]
    have hlen : ws.length = csNew ys.length zs.length sOff dOff len := by
      unfold ws; rw [copySliceList_pieces]
      simp only [List.length_append, List.length_take, List.length_drop]
      unfold csNew csS3 csD0 csN csS0; split <;> omega
    rw [hlen]; unfold csNew; omega
  let N := csNew ys.length zs.length sOff dOff len
  by_cases hcan : N ≤ (ElemKind.packed w).maxCap ∧ AllocRoom bump limit lists (.packed w) N
  · obtain ⟨hNcap, hroom⟩ := hcan
    have hallocS := h.idle.slot_allocated hsmS (by rw [hskS]; intro hc; cases hc)
    have hallocD := h.idle.slot_allocated hsmD (by rw [hskD]; intro hc; cases hc)
    obtain ⟨b, mem3, bump', lists', hcb, halloc', _, _, _, _, hpost, hstep, htail⟩ :=
      copySlice_packed_run_step hfn hf h.toArrayAllocator
        hacS.runSrc (hallocS.srcApart h.toArrayAllocator)
        hacD.runSrc (hallocD.srcApart h.toArrayAllocator)
        ho1 ho3 ho4 hNcap hroom
    have hnlUs := listRel_arrElemRel_packed_nonloc hrelUs
    have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := fun u hu => by
      cases u with
      | loc child => exact absurd rfl (hnlUs _ hu child)
      | lit _ | ctor0 _ | erased => trivial
    have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) :=
      fun child hm => absurd rfl (hnlUs _ hm child)
    have hbal2 : Balance (H.alloc .rc (Own.Plain.arrBody us)).2
        (fun k => external k + refsIn k [.loc H.size]) [] := by
      intro k
      have hb0 := h.idle.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
      have hru : refsIn k us = 0 := listRel_arrElemRel_packed_refsIn hrelUs k
      by_cases hk' : k = H.size
      · subst hk'; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hru]; omega
      · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk' rfl
        simp [hk', hne', Own.Plain.arrBody, hru]; omega
    obtain ⟨slots2, hready2⟩ := h.install_fresh_arr hHok hk hneUs hstep halloc' hcb hrelUs
      hvbUs hpost hflUs hbal2
    have hlDLt : lD < H.size := Own.Proof.cell?_some hcD
    have hvalD : valueWord (placeAddr addresses H.size b) (.loc lD) = some slotD.address := by
      rw [placeAddr_old (by show lD < H.size; omega)]; exact haD
    have hready2' := hready2.congr_external (external' := fun k =>
      (external k - refsIn k [.loc lD] + refsIn k [.loc H.size]) + refsIn k [.loc lD]) (by
        funext k
        by_cases hk' : lD = k
        · subst hk'; simp [refsIn]; omega
        · have hne' : ¬ RVal.loc lD = RVal.loc k := fun e => by cases e; exact hk' rfl
          simp [refsIn, hne'])
    obtain ⟨H₃, mem4, slots3, lists3, cd, hd3, hready3, hprot3, hdecRet⟩ :=
      decArr_release_unified hdec hready2' hvalD
    have hHok2 : HeapOk (H.alloc .rc (Own.Plain.arrBody us)).2 :=
      Own.Rc.heapOk_alloc hHok ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
        by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hneUs,
        fun child hc => absurd rfl (hnlUs _ hc child)⟩
    have hHok3 : HeapOk H₃ := (Own.Rc.dropAll_shape _ _ hHok2 hd3).1
    exact Or.inl ⟨H, H₃, b, mem4, bump', slots3, lists3, _, hinc, hd3,
      htail cd mem4 hdecRet, hready3, rfl, hHok3,
      hprot3.readable.trans hpost.readable, hprot3.writable.trans hpost.writable⟩
  · have href : Refused bump limit lists (.packed w) N := by
      unfold Refused
      by_cases hcap : (ElemKind.packed w).maxCap < N
      · exact Or.inl hcap
      · right; refine ⟨by omega, ?_⟩
        have hnoRoom : ¬ AllocRoom bump limit lists (.packed w) N := fun hr => hcan ⟨by omega, hr⟩
        unfold AllocRoom at hnoRoom
        cases hl : lists (allocClass (.packed w) N) with
        | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hnoRoom (Or.inr hle))⟩
        | cons a as => exact absurd (Or.inl (by simp [hl])) hnoRoom
    exact Or.inr (fun rest => ⟨3, fun clock => by
      simpa [Nat.add_assoc] using copySlice_packed_refuses hfn hf h.toArrayAllocator
        hacS.runSrc hacD.runSrc ho1 ho3 ho4 href rest clock⟩)

/-- Helper: `copySlice_head` works identically for `copySliceMixed` because block 0 is identical
to `Ops.copySlice`. -/
private theorem copySliceMixed_head {P : Program} {fn widenFn : FunId} {tRes : Fns}
    {kSrc kDst kRes : ElemKind}
    (hfn : P.funcs[fn]? = some (copySliceMixed tRes widenFn kSrc kDst kRes))
    {mem : Memory} {ctx s d : Word} {ys zs : List Word}
    (hs : WordAt mem (s + 8) (UInt64.ofNat ys.length))
    (hd : WordAt mem (d + 8) (UInt64.ofNat zs.length))
    (hsl : ys.length < 2 ^ 63) (hdl : zs.length < 2 ^ 63)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    ∃ e, e[0]? = some s ∧ e[2]? = some d ∧ e[6]? = some (UInt64.ofNat zs.length) ∧
      e[9]? = some (UInt64.ofNat (csN ys.length srcOff len)) ∧
      e[10]? = some (UInt64.ofNat (csD0 zs.length destOff)) ∧
      e[12]? = some (UInt64.ofNat (csNew ys.length zs.length srcOff destOff len)) ∧
      e[13]? = some (UInt64.ofNat (zs.length - csS3 ys.length zs.length srcOff destOff len)) ∧
      e[15]? = some (UInt64.ofNat (csS0 ys.length srcOff)) ∧
      e[16]? = some (UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len)) ∧
      e[17]? = some (UInt64.ofNat (csS0 ys.length srcOff + csN ys.length srcOff len)) ∧
      ∀ rest, Sem.Star (semStep P)
        (State.mk mem ctx (Frame.mk fn 0 0 (copySliceEnv s srcOff d destOff len) [] :: rest)) 0
        (State.mk mem ctx (Frame.mk fn 1 0 e [] :: rest)) := by
  have hN : csN ys.length srcOff len ≤ ys.length - srcOff := by unfold csN; omega
  have hD : csD0 zs.length destOff ≤ zs.length := by unfold csD0; omega
  have hS3 : csS3 ys.length zs.length srcOff destOff len ≤ zs.length := by unfold csS3; omega
  have hS0 : csS0 ys.length srcOff ≤ ys.length := by unfold csS0; split <;> omega
  have hsub7 : BinOp.eval .sub .w64 (UInt64.ofNat ys.length) (UInt64.ofNat srcOff) =
      some (UInt64.ofNat ys.length - UInt64.ofNat srcOff) := by simp only [BinOp.eval, w64_trunc]
  have h8 : (if Cond.holds .ult .w64 (UInt64.ofNat srcOff) (UInt64.ofNat ys.length) then
      UInt64.ofNat ys.length - UInt64.ofNat srcOff else UInt64.ofNat 0) =
      UInt64.ofNat (ys.length - srcOff) := by
    rw [sel_ult_ofNat ho1 (by omega)]
    by_cases hc : srcOff < ys.length
    · simp only [hc, ↓reduceIte]; exact u64_sub_ofNat (by omega) (by omega)
    · simp only [hc, ↓reduceIte]; rw [show ys.length - srcOff = 0 by omega]
  have h9 : (if Cond.holds .ult .w64 (UInt64.ofNat len) (UInt64.ofNat (ys.length - srcOff)) then
      UInt64.ofNat len else UInt64.ofNat (ys.length - srcOff)) =
      UInt64.ofNat (csN ys.length srcOff len) := by
    rw [sel_ult_ofNat ho4 (by omega)]; unfold csN
    by_cases hc : len < ys.length - srcOff <;> (simp only [hc, ↓reduceIte]; congr 1; omega)
  have h15 : (if Cond.holds .ult .w64 (UInt64.ofNat srcOff) (UInt64.ofNat ys.length) then
      UInt64.ofNat srcOff else UInt64.ofNat 0) = UInt64.ofNat (csS0 ys.length srcOff) := by
    rw [sel_ult_ofNat ho1 (by omega)]; unfold csS0
    by_cases hc : srcOff < ys.length <;> simp only [hc, ↓reduceIte]
  have h10 : (if Cond.holds .ult .w64 (UInt64.ofNat destOff) (UInt64.ofNat zs.length) then
      UInt64.ofNat destOff else UInt64.ofNat zs.length) = UInt64.ofNat (csD0 zs.length destOff) := by
    rw [sel_ult_ofNat ho3 (by omega)]; unfold csD0
    by_cases hc : destOff < zs.length <;> (simp only [hc, ↓reduceIte]; congr 1; omega)
  have h11 : BinOp.eval .add .w64 (UInt64.ofNat (csD0 zs.length destOff))
      (UInt64.ofNat (csN ys.length srcOff len)) =
      some (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len)) :=
    binOp_add64 _ _ (by omega)
  have h12 : (if Cond.holds .ult .w64
      (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len))
      (UInt64.ofNat zs.length) then UInt64.ofNat zs.length else
      UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len)) =
      UInt64.ofNat (csNew ys.length zs.length srcOff destOff len) := by
    rw [sel_ult_ofNat (by omega) (by omega)]; unfold csNew
    by_cases hc : csD0 zs.length destOff + csN ys.length srcOff len < zs.length <;>
      (simp only [hc, ↓reduceIte]; congr 1; omega)
  have h16 : (if Cond.holds .ult .w64
      (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len))
      (UInt64.ofNat zs.length) then
      UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len) else
      UInt64.ofNat zs.length) =
      UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len) := by
    rw [sel_ult_ofNat (by omega) (by omega)]; unfold csS3
    by_cases hc : csD0 zs.length destOff + csN ys.length srcOff len < zs.length <;>
      (simp only [hc, ↓reduceIte]; congr 1; omega)
  let e := ((((((((((((copySliceEnv s srcOff d destOff len).insert 5 (UInt64.ofNat ys.length)).insert 6
    (UInt64.ofNat zs.length)).insert 7 (UInt64.ofNat ys.length - UInt64.ofNat srcOff)).insert 8
    (UInt64.ofNat (ys.length - srcOff))).insert 9
    (UInt64.ofNat (csN ys.length srcOff len))).insert 15 (UInt64.ofNat (csS0 ys.length srcOff))).insert 10
    (UInt64.ofNat (csD0 zs.length destOff))).insert 11 (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len))).insert 12
    (UInt64.ofNat (csNew ys.length zs.length srcOff destOff len))).insert 16 (UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len))).insert 13
    (UInt64.ofNat (zs.length - csS3 ys.length zs.length srcOff destOff len))).insert 17
    (UInt64.ofNat (csS0 ys.length srcOff + csN ys.length srcOff len))
  refine ⟨e, by unfold e copySliceEnv; env_lookup, by unfold e copySliceEnv; env_lookup,
    by unfold e; env_lookup, by unfold e; env_lookup, by unfold e; env_lookup,
    by unfold e; env_lookup, by unfold e; env_lookup, by unfold e; env_lookup,
    by unfold e; env_lookup, by unfold e; env_lookup, fun rest => ?_⟩
  unfold e copySliceEnv
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) (wordAt_load64 hs)) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) (wordAt_load64 hd)) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub7) ?_
  refine star_assign (val := UInt64.ofNat (ys.length - srcOff)) hfn rfl (by body_pos) rfl
    (by rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]; exact congrArg some h8) ?_
  refine star_assign (val := UInt64.ofNat (csN ys.length srcOff len)) hfn rfl (by body_pos) rfl
    (by rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]; exact congrArg some h9) ?_
  refine star_assign (val := UInt64.ofNat (csS0 ys.length srcOff)) hfn rfl (by body_pos) rfl
    (by rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]; exact congrArg some h15) ?_
  refine star_assign (val := UInt64.ofNat (csD0 zs.length destOff)) hfn rfl (by body_pos) rfl
    (by rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]; exact congrArg some h10) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) h11) ?_
  refine star_assign (val := UInt64.ofNat (csNew ys.length zs.length srcOff destOff len)) hfn rfl (by body_pos) rfl
    (by rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]; exact congrArg some h12) ?_
  refine star_assign (val := UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len)) hfn rfl (by body_pos) rfl
    (by rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]; exact congrArg some h16) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_sub64 zs.length _ hS3 (by omega))) ?_
  refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 _ _ (by omega))) ?_
  exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl (.refl _)

/-- Common tail of `copySliceMixed` (block 2): allocates a single cell of `kRes`, copies/widens
all 3 slices into it, writes its size, releases `dst`, and returns the fresh cell (or refuses). -/
private theorem copySliceMixed_block2
    {P : Program} {fn widenFn : FunId} {tRes : Fns} {kSrc kDst kRes : ElemKind}
    (hfn : P.funcs[fn]? = some (copySliceMixed tRes widenFn kSrc kDst kRes))
    (hf : FnsOk P tRes kRes)
    (hdec : P.funcs[tRes.dec]? = some Gen.decArr)
    (hkRes : SupportedKind kRes)
    (hwiden : (kSrc = kRes ∧ WidenPair kDst kRes ∧ P.funcs[widenFn]? = some (widenCopy kDst kRes)) ∨
              (kDst = kRes ∧ WidenPair kSrc kRes ∧ P.funcs[widenFn]? = some (widenCopy kSrc kRes)))
    {H H₁ : Heap} {addresses : AddressMap} {mem mem1 : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {lS refsS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    {lD refsD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    {sOff dOff len : Nat}
    (h1 : UnifiedAllocatorReady H₁ addresses mem1
      (fun k => external k + refsIn k (Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len))
      context base bump limit slots lists)
    (hHok : HeapOk H) (hHok1 : HeapOk H₁)
    (hsz1 : H₁.size = H.size)
    (hinc : Own.Plain.incList H (Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len) = some H₁)
    (hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS)
    (hrsS : RunSrc mem1 slotS.address (classBytes slotS.cls) kSrc ys)
    (hrelS : ListRel (arrElemRel addresses kSrc) bodyS.fields ys)
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hrsD : RunSrc mem1 slotD.address (classBytes slotD.cls) kDst zs)
    (hrelD : ListRel (arrElemRel addresses kDst) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    (hflUs : ∀ child, .loc child ∈ Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len →
      ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb))
    (hvbUs : ∀ u ∈ Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len,
      Own.Plain.Bounded H₁.size u)
    (hprot1 : mem1.readable = mem.readable ∧ mem1.writable = mem.writable)
    {e : Env}
    (he0 : e[0]? = some slotS.address) (he2 : e[2]? = some slotD.address)
    (he9 : e[9]? = some (UInt64.ofNat (csN ys.length sOff len)))
    (he10 : e[10]? = some (UInt64.ofNat (csD0 zs.length dOff)))
    (he12 : e[12]? = some (UInt64.ofNat (csNew ys.length zs.length sOff dOff len)))
    (he13 : e[13]? = some (UInt64.ofNat (zs.length - csS3 ys.length zs.length sOff dOff len)))
    (he15 : e[15]? = some (UInt64.ofNat (csS0 ys.length sOff)))
    (he16 : e[16]? = some (UInt64.ofNat (csS3 ys.length zs.length sOff dOff len)))
    (cPre : Nat)
    (hpre : ∀ rest, Sem.Star (semStep P)
      (State.mk mem context (Frame.mk fn 0 0 (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
      cPre
      (State.mk mem1 context (Frame.mk fn 2 0 e [] :: rest))) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₁' H₃ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁' ∧
      dropAll (H₁'.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P fn (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      H₁'.size = H.size ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk fn 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  let ys' := if kSrc == kRes then ys else ys.map (widenWord kRes)
  let zs' := if kDst == kRes then zs else zs.map (widenWord kRes)
  have hrelS' : ListRel (arrElemRel addresses kRes) bodyS.fields ys' := by
    rcases hwiden with ⟨hEq, hpD, _⟩ | ⟨hEq, hpS, _⟩
    · subst hEq; simp only [ys', beq_self_eq_true, ↓reduceIte]; exact hrelS
    · have hne : (kSrc == kRes) = false := by
        rcases hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      simp only [ys', hne, Bool.false_eq_true, ↓reduceIte]; exact hpS.listRel hrelS
  have hrelD' : ListRel (arrElemRel addresses kRes) bodyD.fields zs' := by
    rcases hwiden with ⟨hEq, hpD, _⟩ | ⟨hEq, hpS, _⟩
    · have hne : (kDst == kRes) = false := by
        rcases hpD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      simp only [zs', hne, Bool.false_eq_true, ↓reduceIte]; exact hpD.listRel hrelD
    · subst hEq; simp only [zs', beq_self_eq_true, ↓reduceIte]; exact hrelD
  have hfitsS' : ElemsFit kRes ys' := by
    rcases hwiden with ⟨hEq, hpD, _⟩ | ⟨hEq, hpS, _⟩
    · subst hEq; simp only [ys', beq_self_eq_true, ↓reduceIte]; exact hrsS.fits
    · have hne : (kSrc == kRes) = false := by
        rcases hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      simp only [ys', hne, Bool.false_eq_true, ↓reduceIte]; exact hpS.fits hrsS.fits
  have hfitsD' : ElemsFit kRes zs' := by
    rcases hwiden with ⟨hEq, hpD, _⟩ | ⟨hEq, hpS, _⟩
    · have hne : (kDst == kRes) = false := by
        rcases hpD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      simp only [zs', hne, Bool.false_eq_true, ↓reduceIte]; exact hpD.fits hrsD.fits
    · subst hEq; simp only [zs', beq_self_eq_true, ↓reduceIte]; exact hrsD.fits
  have hlenS' : ys'.length = ys.length := by unfold ys'; split <;> simp
  have hlenD' : zs'.length = zs.length := by unfold zs'; split <;> simp
  let ws := Src.ArraySpec.copySliceList ys' sOff zs' dOff len
  have hrelUs : ListRel (arrElemRel addresses kRes) us ws :=
    listRel_copySliceList hrelS' hrelD' sOff dOff len
  have hlenEqD : zs.length = bodyD.fields.length := (listRel_len hrelD).symm
  let N := csNew ys.length zs.length sOff dOff len
  have hNlen : ws.length = N := by
    unfold ws N; rw [copySliceList_pieces, hlenS', hlenD']
    simp only [List.length_append, List.length_take, List.length_drop, hlenS', hlenD']
    unfold csNew csS3 csD0 csN csS0; split <;> omega
  have hneUs : 0 < us.length := by rw [listRel_len hrelUs, hNlen]; unfold N csNew; omega
  have hNlt64 : N < 2 ^ 64 := by
    have h1 := hrsS.len_lt; have h2 := hrsD.len_lt
    unfold N csNew csD0 csN; omega
  by_cases hcan : N ≤ kRes.maxCap ∧ AllocRoom bump limit lists kRes N
  · obtain ⟨hNcap, hroom⟩ := hcan
    obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec kRes hNcap
    obtain ⟨b, m2, bump', lists', hallocRet, hD⟩ :=
      alloc_returns hf.alloc hf.classFor hf.classWords h1.toArrayAllocator hNcap hroom
    generalize allocClass kRes N = cls' at *
    have hb1 : ArrShell m2 b 1 cls' (kRes.capOfClass cls') kRes 0 := by
      have := hD.cell.shell; rwa [List.length_nil] at this
    have hallocS := h1.idle.slot_allocated hsmS (by rw [hskS]; intro hc; cases hc)
    have hallocD := h1.idle.slot_allocated hsmD (by rw [hskD]; intro hc; cases hc)
    have hsepS := (hallocS.srcApart h1.toArrayAllocator).after hD
    have hsepD := (hallocD.srcApart h1.toArrayAllocator).after hD
    have hs1 : RunSrc m2 slotS.address (classBytes slotS.cls) kSrc ys :=
      hD.frame.runSrc hrsS (fun x hx1 hx2 ht => by
        rcases ht with ht | ht
        · exact (hallocS.srcApart h1.toArrayAllocator).not_alloc x (by omega) hx2 ht
        · obtain ⟨t1, t2⟩ := ht; rcases hsepS with hs | hs <;> omega)
    have hd1 : RunSrc m2 slotD.address (classBytes slotD.cls) kDst zs :=
      hD.frame.runSrc hrsD (fun x hx1 hx2 ht => by
        rcases ht with ht | ht
        · exact (hallocD.srcApart h1.toArrayAllocator).not_alloc x (by omega) hx2 ht
        · obtain ⟨t1, t2⟩ := ht; rcases hsepD with hs | hs <;> omega)
    -- Helper to run either `tRes.copy` or `widenFn` on a slice!
    have hcopyOrWiden : ∀ {kFrom : ElemKind} {mCur : Memory} {srcAddr : Word} {spanF : Nat}
        {xsF xsF' : List Word} {offF offB cnt : Nat},
        (kFrom = kRes ∧ xsF' = xsF) ∨
        (kFrom ≠ kRes ∧ WidenPair kFrom kRes ∧ P.funcs[widenFn]? = some (widenCopy kFrom kRes) ∧
          xsF' = xsF.map (widenWord kRes)) →
        RunSrc mCur srcAddr spanF kFrom xsF →
        (srcAddr.toNat + spanF ≤ b.toNat ∨ b.toNat + classBytes cls' ≤ srcAddr.toNat) →
        offF + cnt ≤ xsF.length →
        offB + cnt ≤ kRes.capOfClass cls' →
        mCur.readable = m2.readable → mCur.writable = m2.writable →
        ∃ mNext,
          Returns0 P (if kFrom == kRes then tRes.copy else widenFn)
            (copyEnv srcAddr offF b offB cnt) mCur context cnt mNext ∧
          ElemsAt mNext b kRes offB ((xsF'.drop offF).take cnt) ∧
          MemFrame mCur mNext (ElemRange b kRes offB (offB + cnt)) := by
      intro kFrom mCur srcAddr spanF xsF xsF' offF offB cnt hmode hrsF hsepF hoffF hoffB hrd hwr
      have hsf := hrsF.fit; have hsg := hrsF.span_ge
      have hbf := hb1.fit; have hbp := hb1.payload_le
      have hsm := Nat.mul_le_mul_left kFrom.bytes hoffF
      have hdm := Nat.mul_le_mul_left kRes.bytes hoffB
      have hsb : srcAddr.toNat + (arrayPayloadOffset + kFrom.bytes * (offF + cnt)) < 2 ^ 63 := by omega
      have hdb : b.toNat + (arrayPayloadOffset + kRes.bytes * (offB + cnt)) < 2 ^ 63 := by omega
      have hacc : ∀ j < cnt, ∀ off < kRes.bytes,
          mCur.readable (elemAddr b kRes (offB + j) + UInt64.ofNat off) = true ∧
            mCur.writable (elemAddr b kRes (offB + j) + UInt64.ofNat off) = true := by
        intro j hj off hoff
        rw [hrd, hwr]; exact hb1.elem_access (lo := offB) (n := cnt) hoffB j hj off hoff
      have hapart : ∀ x, ElemRange b kRes offB (offB + cnt) x →
          ¬ ElemRange srcAddr kFrom offF (offF + cnt) x := by
        intro x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        unfold arrayPayloadOffset at hx1 hx2 hy1 hy2 hsg hbp
        rcases hsepF with hs | hs <;> omega
      rcases hmode with ⟨rfl, rfl⟩ | ⟨hne, _, hwFn, rfl⟩
      · simp only [beq_self_eq_true, ↓reduceIte]
        exact copy_returns hf.copy (fun y hy => hrsF.fits y (List.mem_of_mem_drop hy))
          (by simp; omega) hsb hdb (hrsF.elems.drop offF) hacc hapart
      · have hbeq : (kFrom == kRes) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨mNext, hret, hel, hfr⟩ :=
          widenCopy_returns (ctx := context) hwFn (fun y hy => hrsF.fits y (List.mem_of_mem_drop hy))
            (by simp; omega) hsb hdb (hrsF.elems.drop offF) hacc hapart
        rw [List.map_drop] at hel
        exact ⟨mNext, hret, hel, hfr⟩
    -- Bounds for the 3 segments
    have hn0 : csS0 ys.length sOff + csN ys.length sOff len ≤ ys.length := by
      unfold csS0 csN; split <;> omega
    have hd0 : csD0 zs.length dOff ≤ zs.length := by unfold csD0; omega
    have hs3L : csS3 ys.length zs.length sOff dOff len ≤ zs.length := by unfold csS3; omega
    have hD0N : csD0 zs.length dOff + csN ys.length sOff len ≤ N := by unfold N csNew; omega
    have hS3tail : csS3 ys.length zs.length sOff dOff len +
        (zs.length - csS3 ys.length zs.length sOff dOff len) ≤ N := by unfold N csNew; omega
    have hRb : ∀ lo hi, hi ≤ N → ∀ x, ElemRange b kRes lo hi x → CellBytes b cls' x := by
      intro lo hi hhi' x ⟨hx1, hx2⟩
      have hbp := hb1.payload_le
      have := Nat.mul_le_mul_left kRes.bytes (show hi ≤ kRes.capOfClass cls' by omega)
      unfold arrayPayloadOffset at hx1 hx2 hbp
      exact ⟨by omega, by omega⟩
    have hmodeD : (kDst = kRes ∧ zs' = zs) ∨
        (kDst ≠ kRes ∧ WidenPair kDst kRes ∧ P.funcs[widenFn]? = some (widenCopy kDst kRes) ∧
          zs' = zs.map (widenWord kRes)) := by
      rcases hwiden with ⟨rfl, hpD, hwFn⟩ | ⟨rfl, _, _⟩
      · have hne : kDst ≠ kSrc := by
          rcases hpD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact Or.inr ⟨hne, hpD, hwFn, by simp [zs', beq_false_of_ne hne]⟩
      · exact Or.inl ⟨rfl, by simp [zs']⟩
    have hmodeS : (kSrc = kRes ∧ ys' = ys) ∨
        (kSrc ≠ kRes ∧ WidenPair kSrc kRes ∧ P.funcs[widenFn]? = some (widenCopy kSrc kRes) ∧
          ys' = ys.map (widenWord kRes)) := by
      rcases hwiden with ⟨rfl, _, _⟩ | ⟨rfl, hpS, hwFn⟩
      · exact Or.inl ⟨rfl, by simp [ys']⟩
      · have hne : kSrc ≠ kDst := by
          rcases hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact Or.inr ⟨hne, hpS, hwFn, by simp [ys', beq_false_of_ne hne]⟩
    -- Segment 1: dst[0 .. d0) -> b[0 .. d0)
    obtain ⟨m3, hcopy1, hel1, hfr1⟩ := hcopyOrWiden hmodeD hd1 hsepD
      (offF := 0) (offB := 0) (cnt := csD0 zs.length dOff) (by omega) (by omega) rfl rfl
    simp only [List.drop_zero, Nat.zero_add] at hel1 hfr1
    -- Segment 2: src[s0 .. s0 + n) -> b[d0 .. d0 + n)
    have hs2 : RunSrc m3 slotS.address (classBytes slotS.cls) kSrc ys :=
      hfr1.runSrc hs1 (fun x hx1 hx2 ht => by
        have hcb := hRb 0 _ (by omega) x ht
        unfold CellBytes at hcb; rcases hsepS with hs | hs <;> omega)
    obtain ⟨m4, hcopy2, hel2, hfr2⟩ := hcopyOrWiden hmodeS hs2 hsepS
      (offF := csS0 ys.length sOff) (offB := csD0 zs.length dOff) (cnt := csN ys.length sOff len)
      hn0 (by omega) hfr1.readable hfr1.writable
    -- Segment 3: dst[s3 .. |dst|) -> b[s3 .. |dst|)
    have hfr12 : MemFrame m2 m4 (CellBytes b cls') :=
      (hfr1.mono (hRb _ _ (by omega))).trans (hfr2.mono (hRb _ _ (by omega)))
    have hd3 : RunSrc m4 slotD.address (classBytes slotD.cls) kDst zs :=
      hfr12.runSrc hd1 (fun x hx1 hx2 ht => by
        unfold CellBytes at ht; rcases hsepD with hs | hs <;> omega)
    obtain ⟨m5, hcopy3, hel3, hfr3⟩ := hcopyOrWiden hmodeD hd3 hsepD
      (offF := csS3 ys.length zs.length sOff dOff len)
      (offB := csS3 ys.length zs.length sOff dOff len)
      (cnt := zs.length - csS3 ys.length zs.length sOff dOff len)
      (by omega) (by omega) hfr12.readable hfr12.writable
    -- Stitch the 3 segments into `ElemsAt m5 b kRes 0 ws`!
    have hbf := hb1.fit; have hbp := hb1.payload_le
    have hmonoR : ∀ {a c : Nat}, a ≤ c → kRes.bytes * a ≤ kRes.bytes * c :=
      fun h => Nat.mul_le_mul_left _ h
    have hlen1' : (zs'.take (csD0 zs.length dOff)).length = csD0 zs.length dOff := by
      simp [hlenD']; omega
    have hel1' : ElemsAt m5 b kRes 0 (zs'.take (csD0 zs.length dOff)) := by
      have h12 : ElemsAt m4 b kRes 0 (zs'.take (csD0 zs.length dOff)) :=
        hfr2.elemsAt hel1 (by rw [Nat.zero_add, hlen1']; have := hmonoR (show csD0 zs.length dOff ≤ kRes.capOfClass cls' by omega); omega)
          (fun x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
            rw [Nat.zero_add, hlen1'] at hx2
            unfold arrayPayloadOffset at hx1 hx2 hy1 hy2; omega)
      exact hfr3.elemsAt h12 (by rw [Nat.zero_add, hlen1']; have := hmonoR (show csD0 zs.length dOff ≤ kRes.capOfClass cls' by omega); omega)
        (fun x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
          rw [Nat.zero_add, hlen1'] at hx2
          unfold arrayPayloadOffset at hx1 hx2 hy1 hy2
          have := hmonoR (show csD0 zs.length dOff ≤ csS3 ys.length zs.length sOff dOff len by
            unfold csS3; omega)
          omega)
    have hel2' : ElemsAt m5 b kRes (csD0 zs.length dOff)
        ((ys'.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)) :=
      hfr3.elemsAt hel2 (by
        have hlen2 : ((ys'.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)).length =
            csN ys.length sOff len := by simp [hlenS']; omega
        rw [hlen2]
        have := hmonoR (show csD0 zs.length dOff + csN ys.length sOff len ≤ kRes.capOfClass cls' by omega)
        omega)
        (fun x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
          have hlen2 : ((ys'.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)).length =
              csN ys.length sOff len := by simp [hlenS']; omega
          rw [hlen2] at hx2
          unfold arrayPayloadOffset at hx1 hx2 hy1 hy2
          have hle : csD0 zs.length dOff + csN ys.length sOff len ≤ csS3 ys.length zs.length sOff dOff len ∨
              zs.length - csS3 ys.length zs.length sOff dOff len = 0 := by
            unfold csS3; omega
          rcases hle with hle | hz
          · have := hmonoR hle; omega
          · rw [hz, Nat.add_zero] at hy2; omega)
    have hws_eq : ws = (zs'.take (csD0 zs.length dOff) ++
        (ys'.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)) ++
        (zs'.drop (csS3 ys.length zs.length sOff dOff len)).take
          (zs.length - csS3 ys.length zs.length sOff dOff len) := by
      unfold ws; rw [copySliceList_pieces, hlenS', hlenD']
    have hall : ElemsAt m5 b kRes 0 ws := by
      rw [hws_eq]
      have hl1 : (zs'.take (csD0 zs.length dOff)).length = csD0 zs.length dOff := by
        simp [hlenD']; omega
      have hl2 : ((ys'.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)).length =
          csN ys.length sOff len := by simp [hlenS']; omega
      have h12 := hel1'.append (by rw [Nat.zero_add, hl1]; exact hel2')
      have hlen12 : (zs'.take (csD0 zs.length dOff) ++
          (ys'.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)).length =
          csD0 zs.length dOff + csN ys.length sOff len := by simp [hl1, hl2]
      by_cases hz : zs.length - csS3 ys.length zs.length sOff dOff len = 0
      · have hnil : (zs'.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len) = [] := by rw [hz]; simp
        rw [hnil, List.append_nil]; exact h12
      · have hs3eq : csS3 ys.length zs.length sOff dOff len =
            csD0 zs.length dOff + csN ys.length sOff len := by unfold csS3 at hz ⊢; omega
        exact h12.append (by rw [Nat.zero_add, hlen12, ← hs3eq]; exact hel3)
    have hfrAll : MemFrame m2 m5 (CellBytes b cls') :=
      hfr12.trans (hfr3.mono (hRb _ _ (by omega)))
    have hfitsWs : ElemsFit kRes ws := by
      intro y hy
      rw [hws_eq] at hy
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact hfitsD' y (List.mem_of_mem_take hy)
      · exact hfitsS' y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
      · exact hfitsD' y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    have hb5' : ArrShell m5 b 1 cls' (kRes.capOfClass cls') kRes 0 := by
      have hb3 := hfr1.arrShell hb1 (fun x _ hx2 ht => by obtain ⟨ht1, _⟩ := ht; unfold arrayPayloadOffset at ht1; omega)
      have hb4 := hfr2.arrShell hb3 (fun x _ hx2 ht => by obtain ⟨ht1, _⟩ := ht; unfold arrayPayloadOffset at ht1; omega)
      exact hfr3.arrShell hb4 (fun x _ hx2 ht => by obtain ⟨ht1, _⟩ := ht; unfold arrayPayloadOffset at ht1; omega)
    obtain ⟨hw6, hcell6, hfw6⟩ := hb5'.fill hall.elems hfitsWs (by rw [hNlen]; exact hcap) hNlen
    have h8 := hb5'.off8
    let m6 := m5.write .w64 (b + 8) (UInt64.ofNat N)
    have hfr6 : MemFrame m2 m6 (CellBytes b cls') :=
      hfrAll.trans (hfw6.mono (fun x hx => by
        unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
        have := hb5'.classBytes_ge_24; exact ⟨by omega, by omega⟩))
    have hal6 : ArrayAllocator m6 context base bump' limit lists' :=
      hD.alloc.frame hfr6 (fun x hx => hD.allocated.not_allocBytes hD.alloc x hx.1 hx.2)
    have hpost : MemFrame mem1 m6 (fun x => AllocBytes context lists x ∨ CellBytes b cls' x) :=
      hD.frame.trans (hfr6.mono (fun _ hx => Or.inr hx))
    -- Install `b` into `UnifiedAllocatorReady` and release `dst`!
    have hbal2 : Balance (H₁.alloc .rc (Own.Plain.arrBody us)).2
        (fun k => external k + refsIn k [.loc H₁.size]) [] := by
      intro k
      have hb1' := h1.idle.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb1' ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
      by_cases hk' : k = H₁.size
      · subst hk'
        rw [Own.Rc.dynCount_fresh H₁] at hb1'
        have hru : refsIn H₁.size us = 0 := by
          apply Own.Plain.refsIn_zero_of_avoid
          intro u hu heq; subst heq; have : H₁.size < H₁.size := hvbUs _ hu; omega
        simp [Own.Plain.arrBody, hru]; omega
      · have hne' : ¬ RVal.loc H₁.size = RVal.loc k := fun e => by cases e; exact hk' rfl
        simp only [us, hk', ↓reduceIte, hne', Own.Plain.arrBody, refsIn, Nat.add_zero] at hb1' ⊢; omega
    obtain ⟨slots2, hready2⟩ := h1.install_fresh_arr hHok1 hkRes hneUs hD.step hal6 hcell6 hrelUs
      hvbUs hpost hflUs hbal2
    have hlDLt : lD < H.size := Own.Proof.cell?_some hcD
    have hvalD : valueWord (placeAddr addresses H₁.size b) (.loc lD) = some slotD.address := by
      rw [placeAddr_old (by show lD < H₁.size; rw [hsz1]; exact hlDLt)]; exact haD
    have hready2' := hready2.congr_external (external' := fun k =>
      (external k - refsIn k [.loc lD] + refsIn k [.loc H₁.size]) + refsIn k [.loc lD]) (by
        funext k
        by_cases hk' : lD = k
        · subst hk'; simp [refsIn]; omega
        · have hne' : ¬ RVal.loc lD = RVal.loc k := fun e => by cases e; exact hk' rfl
          simp [refsIn, hne'])
    obtain ⟨H₃, mem7, slots3, lists3, cd, hd3, hready3, hprot3, hdecRet⟩ :=
      decArr_release_unified hdec hready2' hvalD
    have hHok2 : HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 :=
      Own.Rc.heapOk_alloc hHok1 ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
        by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hneUs,
        fun child hc => hvbUs (.loc child) hc⟩
    have hHok3 : HeapOk H₃ := (Own.Rc.dropAll_shape _ _ hHok2 hd3).1
    rw [hsz1] at hready3
    let dstCopyFunc : Func := if kDst == kRes then Ops.copy kRes else widenCopy kDst kRes
    let srcCopyFunc : Func := if kSrc == kRes then Ops.copy kRes else widenCopy kSrc kRes
    have hdstFn : P.funcs[if kDst == kRes then tRes.copy else widenFn]? = some dstCopyFunc := by
      rcases hmodeD with ⟨rfl, _⟩ | ⟨hne, _, hwFn, _⟩
      · simp [dstCopyFunc, hf.copy]
      · simp [dstCopyFunc, beq_false_of_ne hne, hwFn]
    have hdstParams : dstCopyFunc.params = [0, 1, 2, 3, 4] := by
      unfold dstCopyFunc; split <;> rfl
    have hsrcFn : P.funcs[if kSrc == kRes then tRes.copy else widenFn]? = some srcCopyFunc := by
      rcases hmodeS with ⟨rfl, _⟩ | ⟨hne, _, hwFn, _⟩
      · simp [srcCopyFunc, hf.copy]
      · simp [srcCopyFunc, beq_false_of_ne hne, hwFn]
    have hsrcParams : srcCopyFunc.params = [0, 1, 2, 3, 4] := by
      unfold srcCopyFunc; split <;> rfl
    refine Or.inl ⟨H₁, H₃, b, mem7, bump', slots3, lists3,
      cPre + (csD0 zs.length dOff + csN ys.length sOff len +
        (zs.length - csS3 ys.length zs.length sOff dOff len) + 7 + cd),
      hinc, hd3, ?_, hready3, hsz1, hHok3,
      hprot3.readable.trans (hpost.readable.trans hprot1.1),
      hprot3.writable.trans (hpost.writable.trans hprot1.2)⟩
    refine returns1_of_star (lbl := 2) (env' := e.insert 18 b) hfn rfl rfl (by arg_eval) (fun rest => ?run)
    case run =>
      refine star_cast ((hpre rest).trans (c' := csD0 zs.length dOff + csN ys.length sOff len +
          (zs.length - csS3 ys.length zs.length sOff dOff len) + 7 + cd) ?_) (by omega)
      refine star_call1_eq (c' := csD0 zs.length dOff + csN ys.length sOff len +
          (zs.length - csS3 ys.length zs.length sOff dOff len) + 4 + cd)
        hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl hallocRet ?_ (by omega)
      refine star_call0_eq (c' := csN ys.length sOff len +
          (zs.length - csS3 ys.length zs.length sOff dOff len) + 3 + cd)
        hfn rfl (by body_pos) rfl
        (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval))
        hdstFn (by rw [hdstParams]; rfl) hcopy1 ?_ (by omega)
      refine star_call0_eq (c' := (zs.length - csS3 ys.length zs.length sOff dOff len) + 2 + cd)
        hfn rfl (by body_pos) rfl
        (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval))
        hsrcFn (by rw [hsrcParams]; rfl) hcopy2 ?_ (by omega)
      refine star_call0_eq (c' := cd + 1)
        hfn rfl (by body_pos) rfl
        (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval))
        hdstFn (by rw [hdstParams]; rfl) hcopy3 ?_ (by omega)
      refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
        hw6 ?_
      refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
        hdec rfl hdecRet (.refl _) (by omega)
  · -- Refused by arena!
    have href : Refused bump limit lists kRes N := by
      unfold Refused
      by_cases hcap : kRes.maxCap < N
      · exact Or.inl hcap
      · right; refine ⟨by omega, ?_⟩
        have hnoRoom : ¬ AllocRoom bump limit lists kRes N := fun hr => hcan ⟨by omega, hr⟩
        unfold AllocRoom at hnoRoom
        cases hl : lists (allocClass kRes N) with
        | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hnoRoom (Or.inr hle))⟩
        | cons a as => exact absurd (Or.inl (by simp [hl])) hnoRoom
    refine Or.inr (fun rest => ⟨cPre + 3, fun clock => ?_⟩)
    have hfail := alloc_refuses hf.alloc hf.classFor hf.classWords h1.toArrayAllocator hNlt64 href
      ({ fn, label := 2, pos := 1, env := e, dsts := [18] } :: rest) clock
    have hcall := reaches_call (lbl := 2) (pos := 0) (rest := rest) (k := clock + 2)
      hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl hfail
    have hcomb := Sem.Reaches.star (hpre rest) hcall
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- Unified specification of `copySliceMixed` for ALL 6 cross-kind `(kSrc, kDst)` pairs! -/
theorem UnifiedAllocatorReady.copySliceMixed_unified
    {P : Program} {fn widenFn : FunId} {tRes : Fns} {kSrc kDst kRes : ElemKind}
    (hfn : P.funcs[fn]? = some (copySliceMixed tRes widenFn kSrc kDst kRes))
    (hf : FnsOk P tRes kRes)
    (hdec : P.funcs[tRes.dec]? = some Gen.decArr)
    (hkRes : SupportedKind kRes)
    (hwiden : (kSrc = kRes ∧ WidenPair kDst kRes ∧ P.funcs[widenFn]? = some (widenCopy kDst kRes)) ∨
              (kDst = kRes ∧ WidenPair kSrc kRes ∧ P.funcs[widenFn]? = some (widenCopy kSrc kRes)))
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    (hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS kSrc ys)
    (hrelS : ListRel (arrElemRel addresses kSrc) bodyS.fields ys)
    {lD refsD capD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD kDst zs)
    (hrelD : ListRel (arrElemRel addresses kDst) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₁ H₃ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P fn (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      H₁.size = H.size ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk fn 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  obtain ⟨e, he0, he2, he6, he9, he10, he12, he13, he15, he16, he17, hhead⟩ :=
    copySliceMixed_head (ctx := context) hfn hacS.runSrc.size_word hacD.runSrc.size_word
      hacS.runSrc.len_lt hacD.runSrc.len_lt ho1 ho3 ho4
  have hlenEqS : bodyS.fields.length = ys.length := listRel_len hrelS
  have hlenEqD : bodyD.fields.length = zs.length := listRel_len hrelD
  have hus_pieces : us = (bodyD.fields.take (csD0 zs.length dOff) ++
      (bodyS.fields.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)) ++
      (bodyD.fields.drop (csS3 ys.length zs.length sOff dOff len)).take
        (zs.length - csS3 ys.length zs.length sOff dOff len) := by
    unfold us Src.ArraySpec.copySliceList Src.ArraySpec.extractList csS3
    unfold csD0 csS0 csN
    rw [hlenEqS, hlenEqD, List.drop_zero, Nat.sub_zero]
    congr 1
    · congr 1
      by_cases hs : sOff < ys.length
      · simp only [hs, ↓reduceIte]; congr 1; omega
      · simp only [hs, ↓reduceIte]
        have h1 : min (sOff + len) ys.length - sOff = 0 := by omega
        have h2 : min len (ys.length - sOff) = 0 := by omega
        simp [h1, h2]
    · by_cases hlt : dOff + min len (ys.length - sOff) ≤ zs.length
      · have h1 : min dOff zs.length = dOff := by omega
        have h2 : min (dOff + min len (ys.length - sOff)) zs.length =
            dOff + min len (ys.length - sOff) := by omega
        have h3 : min zs.length zs.length = zs.length := Nat.min_self _
        rw [h1, h2, h3]
      · have hdrop1 : bodyD.fields.drop (dOff + min len (ys.length - sOff)) = [] :=
          List.drop_eq_nil_of_le (by omega)
        have h1 : zs.length - min (min dOff zs.length + min len (ys.length - sOff)) zs.length = 0 := by
          omega
        rw [hdrop1, h1]; simp
  have husMem : ∀ u ∈ us, u ∈ bodyS.fields ∨ u ∈ bodyD.fields := by
    intro u hu
    unfold us Src.ArraySpec.copySliceList Src.ArraySpec.extractList at hu
    simp only [List.mem_append] at hu
    rcases hu with (h1 | h2) | h3
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h2))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3))
  have hvbBase : ∀ u ∈ us, Own.Plain.Bounded H.size u := by
    intro u hu
    have hltS := Own.Proof.cell?_some hcS
    have hltD := Own.Proof.cell?_some hcD
    cases u with
    | lit _ | ctor0 _ | erased => trivial
    | loc child =>
      rcases husMem _ hu with hm | hm
      · have := (hHok lS refsS .dyn bodyS hcS).2.2.2.2 child hm; show child < H.size; omega
      · have := (hHok lD refsD .dyn bodyD hcD).2.2.2.2 child hm; show child < H.size; omega
  -- Split into the 3 cases of block 1 (`kDst.isBoxed`, `kSrc.isBoxed`, or both packed)!
  cases kDst with
  | boxed =>
    -- `kDst = .boxed`, so `kRes = .boxed` and `kSrc` is packed (`u8` or `u32`).
    have hkrEq : kRes = .boxed := by
      rcases hwiden with ⟨rfl, hpD, _⟩ | ⟨rfl, _, _⟩
      · rcases hpD with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · rfl
    subst hkrEq
    have ⟨pwS, hkS, _⟩ : ∃ pw, kSrc = .packed pw ∧ (pw = .w8 ∨ pw = .w32) := by
      rcases hwiden with ⟨_, hpD, _⟩ | ⟨_, hpS, _⟩
      · rcases hpD with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · exact hpS.src_packed
    subst hkS
    let dPre := bodyD.fields.take (csD0 zs.length dOff)
    let sMid := (bodyS.fields.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)
    let dSuf := (bodyD.fields.drop (csS3 ys.length zs.length sOff dOff len)).take
      (zs.length - csS3 ys.length zs.length sOff dOff len)
    have hrelMid : ListRel (arrElemRel addresses (.packed pwS)) sMid
        ((ys.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)) :=
      listRel_take (listRel_drop hrelS _) _
    have hrelDPre : ListRel (fun v u => valueWord addresses v = some u) dPre
        (zs.take (csD0 zs.length dOff)) := listRel_take hrelD _
    have hrelDSuf : ListRel (fun v u => valueWord addresses v = some u) dSuf
        ((zs.drop (csS3 ys.length zs.length sOff dOff len)).take
          (zs.length - csS3 ys.length zs.length sOff dOff len)) :=
      listRel_take (listRel_drop hrelD _) _
    have hrelDBoth : ListRel (fun v u => valueWord addresses v = some u) (dPre ++ dSuf)
        (zs.take (csD0 zs.length dOff) ++
          (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len)) :=
      listRel_append hrelDPre hrelDSuf
    have hdupD : ∀ u ∈ dPre ++ dSuf, CanDup H u := fun u hu => by
      have hm : u ∈ bodyD.fields := by
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
      cases u with
      | lit _ | ctor0 _ | erased => trivial
      | loc child =>
        obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lD refsD bodyD child hcD hm
        simp [CanDup, dynCount, hch]; exact (hHok child cr .dyn cb hch).2.1
    have hrefsEq : ∀ k, refsIn k us = refsIn k (dPre ++ dSuf) := fun k => by
      rw [hus_pieces]
      have hm0 := listRel_arrElemRel_packed_refsIn hrelMid k
      simp only [Own.Rc.refsIn_append, dPre, sMid, dSuf, hm0]; omega
    have hincEq : ∀ {H₁}, Own.Plain.incList H (dPre ++ dSuf) = some H₁ →
        Own.Plain.incList H us = some H₁ := by
      intro H₁ hi
      rw [incList_append] at hi
      cases hi1 : Own.Plain.incList H dPre with
      | none => simp [hi1] at hi
      | some Hm =>
        simp only [hi1, Option.bind_some] at hi
        rw [hus_pieces, incList_append, incList_append, hi1]
        simp only [Option.bind_some]
        rw [listRel_arrElemRel_packed_incList (heap := Hm) hrelMid]
        simp only [Option.bind_some]
        exact hi
    have hd0 : csD0 zs.length dOff ≤ zs.length := by unfold csD0; omega
    have hs3L : csS3 ys.length zs.length sOff dOff len ≤ zs.length := by unfold csS3; omega
    have hdsg := hacD.runSrc.span_ge; have hdfit := hacD.runSrc.fit
    have hb8 : ElemKind.boxed.bytes = 8 := rfl; rw [hb8] at hdsg
    have hlen1 : (zs.take (csD0 zs.length dOff)).length = csD0 zs.length dOff := by simp; omega
    have hlen3 : ((zs.drop (csS3 ys.length zs.length sOff dOff len)).take
        (zs.length - csS3 ys.length zs.length sOff dOff len)).length =
        zs.length - csS3 ys.length zs.length sOff dOff len := by simp
    have hSAp := h.listRel_countWords_apart_plus8 hrelDBoth hdupD hsmS
    have hDAp := h.listRel_countWords_apart_plus8 hrelDBoth hdupD hsmD
    rcases UnifiedAllocatorReady.incList_or_fails hf.incs hf.inc (dPre ++ dSuf) _ h hrelDBoth hdupD with
      ⟨H₁, mem1, hincB, hallB, h1, hprot1⟩ |
      ⟨pre, z, suf, memF, hsplit, hpreI, hptrPre, _, _, hfail⟩
    · obtain ⟨mMid, hIA, hIC⟩ := IncAll.split hallB
      have hptrB := h.listRel_hptr hrelDBoth hdupD
      have hsubA : ∀ y ∈ zs.take (csD0 zs.length dOff),
          y ∈ zs.take (csD0 zs.length dOff) ++
            (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
              (zs.length - csS3 ys.length zs.length sOff dOff len) := fun y hy => by simp [hy]
      have hsubC : ∀ y ∈ (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len),
          y ∈ zs.take (csD0 zs.length dOff) ++
            (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
              (zs.length - csS3 ys.length zs.length sOff dOff len) := fun y hy => by simp [hy]
      have hRA : Returns0 P tRes.incs (incsEnv slotD.address 0 (csD0 zs.length dOff)) mem context
          (2 * csD0 zs.length dOff) mMid := by
        have := incs_returns (ctx := context) hf.incs hf.inc (lo := 0)
          (ys := zs.take (csD0 zs.length dOff))
          (by rw [hlen1]; have := Nat.mul_le_mul_left 8 hd0; unfold arrayPayloadOffset at hdsg ⊢; omega)
          (hacD.runSrc.elems.elemsAt.take _) hIA
          (fun y hy => hptrB y (hsubA y hy))
          (fun x hx hr => hDAp x (CountWords.mono hsubA hx)
            ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
             by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hlen1, hb8] at r2
                have := Nat.mul_le_mul_left 8 hd0; unfold arrayPayloadOffset at hdsg r2; omega⟩)
        simpa only [hlen1, Nat.zero_add] using this
      have hfrA := hIA.frame (fun y hy => hptrB y (hsubA y hy))
      have hdA : RunSrc mMid slotD.address (classBytes slotD.cls) .boxed zs :=
        hfrA.runSrc hacD.runSrc (fun x hx1 hx2 hx => hDAp x (CountWords.mono hsubA hx) ⟨by omega, hx2⟩)
      have hRC : Returns0 P tRes.incs
          (incsEnv slotD.address (csS3 ys.length zs.length sOff dOff len) zs.length)
          mMid context (2 * (zs.length - csS3 ys.length zs.length sOff dOff len)) mem1 := by
        have := incs_returns (ctx := context) hf.incs hf.inc
          (lo := csS3 ys.length zs.length sOff dOff len)
          (ys := (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len))
          (by rw [hlen3, Nat.add_sub_of_le hs3L]; unfold arrayPayloadOffset at hdsg ⊢; omega)
          ((hdA.elems.drop _).take _) hIC
          (fun y hy => hptrB y (hsubC y hy))
          (fun x hx hr => hDAp x (CountWords.mono hsubC hx)
            ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
             by obtain ⟨_, r2⟩ := hr; rw [hlen3, Nat.add_sub_of_le hs3L, hb8] at r2
                unfold arrayPayloadOffset at hdsg r2; omega⟩)
        simpa only [hlen3, Nat.add_sub_of_le hs3L] using this
      have hfrB := hallB.frame hptrB
      have hs1 : RunSrc mem1 slotS.address (classBytes slotS.cls) (.packed pwS) ys :=
        hfrB.runSrc hacS.runSrc (fun x hx1 hx2 hx => hSAp x hx ⟨by omega, hx2⟩)
      have hd1 : RunSrc mem1 slotD.address (classBytes slotD.cls) .boxed zs :=
        hfrB.runSrc hacD.runSrc (fun x hx1 hx2 hx => hDAp x hx ⟨by omega, hx2⟩)
      obtain ⟨hsz1, hc1⟩ := incList_cell_exact (hincEq hincB) hHok
      have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok (hincEq hincB)).1
      have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
        intro child hm
        rcases husMem _ hm with hms | hmd
        · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lS refsS bodyS child hcS hms
          exact ⟨cr + refsIn child us, cb, by rw [hc1 child, hch]⟩
        · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lD refsD bodyD child hcD hmd
          exact ⟨cr + refsIn child us, cb, by rw [hc1 child, hch]⟩
      refine copySliceMixed_block2 hfn hf hdec hkRes hwiden
        (h1.congr_external (by funext k; rw [hrefsEq k])) hHok hHok1 hsz1 (hincEq hincB)
        hcS hsmS hskS hs1 hrelS hcD hsmD hskD haD hd1 hrelD h0D hextD
        hflUs (fun u hu => by rw [hsz1]; exact hvbBase u hu)
        ⟨hprot1.readable, hprot1.writable⟩ he0 he2 he9 he10 he12 he13 he15 he16
        (2 * csD0 zs.length dOff + 1 + (2 * (zs.length - csS3 ys.length zs.length sOff dOff len) + 1))
        (fun rest => ?_)
      refine star_trans0 (hhead rest) ?_
      refine star_call0_eq (c' := 2 * (zs.length - csS3 ys.length zs.length sOff dOff len) + 1)
        hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRA ?_ (by omega)
      refine star_call0_eq (c' := 0)
        hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRC ?_ (by omega)
      exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl (.refl _)
    · -- Saturation in one of the 2 `incs` calls on `dst`!
      have hsubPre : ∀ y ∈ pre, y ∈ zs.take (csD0 zs.length dOff) ++
          (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len) := fun y hy => by rw [hsplit]; simp [hy]
      rcases split_append_cons' hsplit with ⟨sufA, hA, _⟩ | ⟨preC, hC, rfl⟩
      · refine Or.inr (fun rest => ⟨2 * pre.length + 2, fun clock => ?_⟩)
        have hF1 := incs_reaches_fail hf.incs hf.inc (lo := 0) (ys := zs.take (csD0 zs.length dOff))
          (ctx := context) (by rw [Nat.zero_add, hlen1]; have := Nat.mul_le_mul_left 8 hd0; unfold arrayPayloadOffset at hdsg ⊢; omega)
          (hacD.runSrc.elems.elemsAt.take _) hA hpreI hptrPre
          (fun x hx hr => hDAp x (CountWords.mono hsubPre hx)
            ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
             by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hlen1, hb8] at r2
                have := Nat.mul_le_mul_left 8 hd0; unfold arrayPayloadOffset at hdsg r2; omega⟩)
          hfail ({ fn, label := 1, pos := 1, env := e, dsts := [] } :: rest) clock
        simp only [Nat.zero_add, hlen1] at hF1
        have hcall := reaches_call (lbl := 1) (pos := 0) (env := e) (rest := rest)
          (k := clock + 2 * pre.length + 1) hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hF1
        simpa [Nat.add_assoc] using Sem.Reaches.star (hhead rest) hcall
      · obtain ⟨mA, hIA, hIC⟩ := IncAll.split hpreI
        have hsubA : ∀ y ∈ zs.take (csD0 zs.length dOff),
            y ∈ zs.take (csD0 zs.length dOff) ++ preC := fun y hy => by simp [hy]
        have hsubC : ∀ y ∈ preC, y ∈ zs.take (csD0 zs.length dOff) ++ preC := fun y hy => by simp [hy]
        have hRA : Returns0 P tRes.incs (incsEnv slotD.address 0 (csD0 zs.length dOff)) mem context
            (2 * csD0 zs.length dOff) mA := by
          have := incs_returns (ctx := context) hf.incs hf.inc (lo := 0)
            (ys := zs.take (csD0 zs.length dOff))
            (by rw [hlen1]; have := Nat.mul_le_mul_left 8 hd0; unfold arrayPayloadOffset at hdsg ⊢; omega)
            (hacD.runSrc.elems.elemsAt.take _) hIA
            (fun y hy => hptrPre y (hsubA y hy))
            (fun x hx hr => hDAp x (CountWords.mono (fun y hy => hsubPre y (hsubA y hy)) hx)
              ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
               by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hlen1, hb8] at r2
                  have := Nat.mul_le_mul_left 8 hd0; unfold arrayPayloadOffset at hdsg r2; omega⟩)
          simpa only [hlen1, Nat.zero_add] using this
        have hfrA := hIA.frame (fun y hy => hptrPre y (hsubA y hy))
        have hdA : RunSrc mA slotD.address (classBytes slotD.cls) .boxed zs :=
          hfrA.runSrc hacD.runSrc (fun x hx1 hx2 hx => hDAp x (CountWords.mono (fun y hy => hsubPre y (hsubA y hy)) hx) ⟨by omega, hx2⟩)
        refine Or.inr (fun rest => ⟨2 * csD0 zs.length dOff + 1 + (2 * preC.length + 2), fun clock => ?_⟩)
        have hF2 := incs_reaches_fail hf.incs hf.inc
          (lo := csS3 ys.length zs.length sOff dOff len)
          (ys := (zs.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len))
          (ctx := context) (by rw [hlen3, Nat.add_sub_of_le hs3L]; unfold arrayPayloadOffset at hdsg ⊢; omega)
          ((hdA.elems.drop _).take _) hC hIC (fun y hy => hptrPre y (hsubC y hy))
          (fun x hx hr => hDAp x (CountWords.mono (fun y hy => hsubPre y (hsubC y hy)) hx)
            ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
             by obtain ⟨_, r2⟩ := hr; rw [hlen3, Nat.add_sub_of_le hs3L, hb8] at r2
                unfold arrayPayloadOffset at hdsg r2; omega⟩)
          hfail ({ fn, label := 1, pos := 2, env := e, dsts := [] } :: rest) clock
        rw [hlen3, Nat.add_sub_of_le hs3L] at hF2
        have hpre1 : Sem.Star (semStep P)
            (State.mk mem context (Frame.mk fn 0 0 (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
            (2 * csD0 zs.length dOff + 1)
            (State.mk mA context (Frame.mk fn 1 1 e [] :: rest)) := by
          refine star_trans0 (hhead rest) ?_
          exact star_call0_eq (c' := 0) hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
            (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRA (.refl _) (by omega)
        have hcall := reaches_call (lbl := 1) (pos := 1) (env := e) (rest := rest)
          (k := clock + 2 * preC.length + 1) hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hF2
        have hcomb := Sem.Reaches.star hpre1 hcall
        rwa [show clock + 2 * preC.length + 1 + 1 + (2 * csD0 zs.length dOff + 1) =
          clock + (2 * csD0 zs.length dOff + 1 + (2 * preC.length + 2)) by omega] at hcomb
  | packed pwD =>
    cases kSrc with
    | boxed =>
      -- `kSrc = .boxed`, `kDst = .packed pwD`, `kRes = .boxed`: 1 `incs` call on `src`!
      have hkrEq : kRes = .boxed := by
        rcases hwiden with ⟨rfl, _, _⟩ | ⟨rfl, hpS, _⟩
        · rfl
        · rcases hpS with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      subst hkrEq
      let dPre := bodyD.fields.take (csD0 zs.length dOff)
      let sMid := (bodyS.fields.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)
      let dSuf := (bodyD.fields.drop (csS3 ys.length zs.length sOff dOff len)).take
        (zs.length - csS3 ys.length zs.length sOff dOff len)
      have hrelDPre : ListRel (arrElemRel addresses (.packed pwD)) dPre
          (zs.take (csD0 zs.length dOff)) := listRel_take hrelD _
      have hrelDSuf : ListRel (arrElemRel addresses (.packed pwD)) dSuf
          ((zs.drop (csS3 ys.length zs.length sOff dOff len)).take
            (zs.length - csS3 ys.length zs.length sOff dOff len)) :=
        listRel_take (listRel_drop hrelD _) _
      have hrelMid : ListRel (fun v u => valueWord addresses v = some u) sMid
          ((ys.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)) :=
        listRel_take (listRel_drop hrelS _) _
      have hdupMid : ∀ u ∈ sMid, CanDup H u := fun u hu => by
        have hm : u ∈ bodyS.fields := List.mem_of_mem_drop (List.mem_of_mem_take hu)
        cases u with
        | lit _ | ctor0 _ | erased => trivial
        | loc child =>
          obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lS refsS bodyS child hcS hm
          simp [CanDup, dynCount, hch]; exact (hHok child cr .dyn cb hch).2.1
      have hrefsEq : ∀ k, refsIn k us = refsIn k sMid := fun k => by
        rw [hus_pieces]
        have h1 := listRel_arrElemRel_packed_refsIn hrelDPre k
        have h3 := listRel_arrElemRel_packed_refsIn hrelDSuf k
        simp only [Own.Rc.refsIn_append, dPre, sMid, dSuf, h1, h3]; omega
      have hincEq : ∀ {H₁}, Own.Plain.incList H sMid = some H₁ →
          Own.Plain.incList H us = some H₁ := by
        intro H₁ hi
        rw [hus_pieces, incList_append, incList_append,
          listRel_arrElemRel_packed_incList (heap := H) hrelDPre]
        simp only [Option.bind_some]
        change ((Own.Plain.incList H sMid).bind fun H₁ => Own.Plain.incList H₁ dSuf) = some H₁
        rw [hi]
        simp only [Option.bind_some]
        exact listRel_arrElemRel_packed_incList (heap := H₁) hrelDSuf
      have hn0 : csS0 ys.length sOff + csN ys.length sOff len ≤ ys.length := by
        unfold csS0 csN; split <;> omega
      have hssg := hacS.runSrc.span_ge; have hsfit := hacS.runSrc.fit
      have hb8 : ElemKind.boxed.bytes = 8 := rfl; rw [hb8] at hssg
      have hlen2 : ((ys.drop (csS0 ys.length sOff)).take (csN ys.length sOff len)).length =
          csN ys.length sOff len := by simp; omega
      have hSAp := h.listRel_countWords_apart_plus8 hrelMid hdupMid hsmS
      have hDAp := h.listRel_countWords_apart_plus8 hrelMid hdupMid hsmD
      rcases UnifiedAllocatorReady.incList_or_fails hf.incs hf.inc sMid _ h hrelMid hdupMid with
        ⟨H₁, mem1, hincM, hallM, h1, hprot1⟩ |
        ⟨pre, z, suf, memF, hsplit, hpreI, hptrPre, _, _, hfail⟩
      · have hptrM := h.listRel_hptr hrelMid hdupMid
        have hRM : Returns0 P tRes.incs
            (incsEnv slotS.address (csS0 ys.length sOff) (csS0 ys.length sOff + csN ys.length sOff len))
            mem context (2 * csN ys.length sOff len) mem1 := by
          have := incs_returns (ctx := context) hf.incs hf.inc
            (lo := csS0 ys.length sOff)
            (ys := (ys.drop (csS0 ys.length sOff)).take (csN ys.length sOff len))
            (by rw [hlen2]; have := Nat.mul_le_mul_left 8 hn0; unfold arrayPayloadOffset at hssg ⊢; omega)
            ((hacS.runSrc.elems.drop _).take _) hallM hptrM
            (fun x hx hr => hSAp x hx
              ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
               by obtain ⟨_, r2⟩ := hr; rw [hlen2, hb8] at r2
                  have := Nat.mul_le_mul_left 8 hn0; unfold arrayPayloadOffset at hssg r2; omega⟩)
          simpa only [hlen2] using this
        have hfrM := hallM.frame hptrM
        have hs1 : RunSrc mem1 slotS.address (classBytes slotS.cls) .boxed ys :=
          hfrM.runSrc hacS.runSrc (fun x hx1 hx2 hx => hSAp x hx ⟨by omega, hx2⟩)
        have hd1 : RunSrc mem1 slotD.address (classBytes slotD.cls) (.packed pwD) zs :=
          hfrM.runSrc hacD.runSrc (fun x hx1 hx2 hx => hDAp x hx ⟨by omega, hx2⟩)
        obtain ⟨hsz1, hc1⟩ := incList_cell_exact (hincEq hincM) hHok
        have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok (hincEq hincM)).1
        have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
          intro child hm
          rcases husMem _ hm with hms | hmd
          · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lS refsS bodyS child hcS hms
            exact ⟨cr + refsIn child us, cb, by rw [hc1 child, hch]⟩
          · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lD refsD bodyD child hcD hmd
            exact ⟨cr + refsIn child us, cb, by rw [hc1 child, hch]⟩
        refine copySliceMixed_block2 hfn hf hdec hkRes hwiden
          (h1.congr_external (by funext k; rw [hrefsEq k])) hHok hHok1 hsz1 (hincEq hincM)
          hcS hsmS hskS hs1 hrelS hcD hsmD hskD haD hd1 hrelD h0D hextD
          hflUs (fun u hu => by rw [hsz1]; exact hvbBase u hu)
          ⟨hprot1.readable, hprot1.writable⟩ he0 he2 he9 he10 he12 he13 he15 he16
          (2 * csN ys.length sOff len + 1) (fun rest => ?_)
        refine star_trans0 (hhead rest) ?_
        refine star_call0_eq (c' := 0) hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRM ?_ (by omega)
        exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl (.refl _)
      · have hsubPre : ∀ y ∈ pre, y ∈ (ys.drop (csS0 ys.length sOff)).take (csN ys.length sOff len) :=
          fun y hy => by rw [hsplit]; simp [hy]
        refine Or.inr (fun rest => ⟨2 * pre.length + 2, fun clock => ?_⟩)
        have hFM := incs_reaches_fail hf.incs hf.inc
          (lo := csS0 ys.length sOff)
          (ys := (ys.drop (csS0 ys.length sOff)).take (csN ys.length sOff len))
          (ctx := context) (by rw [hlen2]; have := Nat.mul_le_mul_left 8 hn0; unfold arrayPayloadOffset at hssg ⊢; omega)
          ((hacS.runSrc.elems.drop _).take _) hsplit hpreI hptrPre
          (fun x hx hr => hSAp x (CountWords.mono hsubPre hx)
            ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
             by obtain ⟨_, r2⟩ := hr; rw [hlen2, hb8] at r2
                have := Nat.mul_le_mul_left 8 hn0; unfold arrayPayloadOffset at hssg r2; omega⟩)
          hfail ({ fn, label := 1, pos := 1, env := e, dsts := [] } :: rest) clock
        rw [hlen2] at hFM
        have hcall := reaches_call (lbl := 1) (pos := 0) (env := e) (rest := rest)
          (k := clock + 2 * pre.length + 1) hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hFM
        simpa [Nat.add_assoc] using Sem.Reaches.star (hhead rest) hcall
    | packed pwS =>
      -- Both packed (`u8/u32` or `u32/u8`): ZERO `incs` calls!
      have hnlS := listRel_arrElemRel_packed_nonloc hrelS
      have hnlD := listRel_arrElemRel_packed_nonloc hrelD
      have hnlUs : ∀ u ∈ us, ∀ l, u ≠ .loc l := fun u hu l => by
        rcases husMem _ hu with hms | hmd
        · exact hnlS u hms l
        · exact hnlD u hmd l
      have hinc0 : Own.Plain.incList H us = some H := by
        have haux : ∀ xs : List RVal, (∀ u ∈ xs, ∀ l, u ≠ .loc l) → Own.Plain.incList H xs = some H := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons u rest ih =>
            intro hnl
            have h1 : Own.Rc.inc H u 1 = some H := by
              cases u with
              | loc l => exact absurd rfl (hnl _ List.mem_cons_self l)
              | lit _ | ctor0 _ | erased => rfl
            simp [Own.Plain.incList, h1, ih (fun x hx => hnl x (List.mem_cons_of_mem _ hx))]
        exact haux us hnlUs
      have hrefs0 : ∀ k, refsIn k us = 0 := fun k =>
        Own.Plain.refsIn_zero_of_avoid (fun u hu heq => hnlUs u hu k heq)
      refine copySliceMixed_block2 hfn hf hdec hkRes hwiden
        (h.congr_external (by funext k; have h0 := hrefs0 k; simp [us] at h0; simp [h0])) hHok hHok rfl hinc0
        hcS hsmS hskS hacS.runSrc hrelS hcD hsmD hskD haD hacD.runSrc hrelD h0D hextD
        (fun child hm => absurd rfl (hnlUs _ hm child)) hvbBase ⟨rfl, rfl⟩
        he0 he2 he9 he10 he12 he13 he15 he16 0 (fun rest => ?_)
      refine star_trans0 (hhead rest) ?_
      exact star_jump_fwd hfn rfl (by simp [copySliceMixed, ElemKind.isBoxed]) rfl rfl
        (evalArgs_nil _) rfl rfl (.refl _)

/-- Unified specification of `copySliceAnyProc`: dispatches all 9 `(kSrc, kDst)` combinations
across `.w8`, `.w32`, and `.boxed`! -/
theorem UnifiedAllocatorReady.copySliceAny_unified
    {P : Program} {t : ArrAdaptiveFns} {wrapId : Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {kS : ElemKind} (hkS : SupportedKind kS) {bodyS : Body} {slotS : Slot} {ys : List Word}
    (hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS) (haS : addresses lS = some slotS.address)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS kS ys)
    (hrelS : ListRel (arrElemRel addresses kS) bodyS.fields ys)
    {lD refsD capD : Nat} {kD : ElemKind} (hkD : SupportedKind kD) {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD kD zs)
    (hrelD : ListRel (arrElemRel addresses kD) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₁ H₃ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P t.copySliceAny (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      H₁.size = H.size ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk t.copySliceAny 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  have htagS := arrShell_tag_load hacS.shell
  have htagD := arrShell_tag_load hacD.shell
  -- Helper: given a path from block 0 to a tail-call block `lbl` calling `callee`, lift its unified spec!
  let env0 := copySliceEnv slotS.address sOff slotD.address dOff len
  let envTags := (env0.insert 5 (UInt64.ofNat kS.tag)).insert 6 (UInt64.ofNat kD.tag)
  have hlift : ∀ {lbl : Nat} {dstR : VReg} {callee : FunId} {gf : Func},
      (copySliceAnyProc t).blocks[lbl]? =
        some { body := #[.call [dstR] callee [v 0, v 1, v 2, v 3, v 4]], term := .ret [v dstR] } →
      P.funcs[callee]? = some gf →
      gf.params = [0, 1, 2, 3, 4] →
      (∀ rest, Sem.Star (semStep P)
        (State.mk mem context (Frame.mk t.copySliceAny 0 0 env0 [] :: rest)) 0
        (State.mk mem context (Frame.mk t.copySliceAny lbl 0 envTags [] :: rest))) →
      ((∃ (H₁ H₃ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
          (lists' : Nat → List Word) (charges : Nat),
        Own.Plain.incList H us = some H₁ ∧
        dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
        Returns1 P callee env0 mem context charges b mem' ∧
        UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
          (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
          context base bump' limit slots' lists' ∧
        H₁.size = H.size ∧
        HeapOk H₃ ∧
        mem'.readable = mem.readable ∧
        mem'.writable = mem.writable) ∨
       (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
        Sem.Reaches (semStep P)
          (State.mk mem context (Frame.mk callee 0 0 env0 [] :: rest))
          (clock + c) (.resource .heap))) →
      (∃ (H₁ H₃ : Heap) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
          (lists' : Nat → List Word) (charges : Nat),
        Own.Plain.incList H us = some H₁ ∧
        dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
        Returns1 P t.copySliceAny env0 mem context charges b mem' ∧
        UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
          (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
          context base bump' limit slots' lists' ∧
        H₁.size = H.size ∧
        HeapOk H₃ ∧
        mem'.readable = mem.readable ∧
        mem'.writable = mem.writable) ∨
      (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
        Sem.Reaches (semStep P)
          (State.mk mem context (Frame.mk t.copySliceAny 0 0 env0 [] :: rest))
          (clock + c) (.resource .heap)) := by
    intro lbl dstR callee gf hblk hgf hparams hpre hspec
    have hbind : bindParams {} gf.params
        [slotS.address, UInt64.ofNat sOff, slotD.address, UInt64.ofNat dOff, UInt64.ofNat len] =
        some env0 := by
      rw [hparams]; rfl
    have heval : evalArgs envTags [v 0, v 1, v 2, v 3, v 4] =
        some [slotS.address, UInt64.ofNat sOff, slotD.address, UInt64.ofNat dOff, UInt64.ofNat len] := by
      unfold envTags env0 copySliceEnv
      exact evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)
    rcases hspec with
      ⟨H₁, H₃, b, mem', bump', slots', lists', charges, hinc, hd3, hret, hready', hsz, hHok', hr, hw⟩ | hfail
    · refine Or.inl ⟨H₁, H₃, b, mem', bump', slots', lists', charges + 1, hinc, hd3, ?_, hready', hsz, hHok', hr, hw⟩
      refine returns1_of_star (lbl := lbl) (env' := envTags.insert dstR b)
        hok.copySliceAny hblk rfl (by arg_eval) (fun rest => ?_)
      refine star_trans0 (hpre rest) ?_
      exact star_call1_wrap (c' := 0) hok.copySliceAny hblk (by simp) rfl heval hgf hbind hret (.refl _) (by omega)
    · refine Or.inr (fun rest => ?_)
      obtain ⟨c, hc⟩ := hfail ({ fn := t.copySliceAny, label := lbl, pos := 1, env := envTags, dsts := [dstR] } :: rest)
      refine ⟨c + 1, fun clock => ?_⟩
      have hcall := reaches_call (lbl := lbl) (pos := 0) (env := envTags) (rest := rest)
        (k := clock + c) hok.copySliceAny hblk (by simp) rfl heval hgf hbind (hc clock)
      simpa [Nat.add_assoc] using Sem.Reaches.star (hpre rest) hcall
  have hloadTags : ∀ rest, Sem.Star (semStep P)
      (State.mk mem context (Frame.mk t.copySliceAny 0 0 env0 [] :: rest)) 0
      (State.mk mem context (Frame.mk t.copySliceAny 0 2 envTags [] :: rest)) := by
    intro rest
    unfold envTags env0 copySliceEnv
    refine star_assign hok.copySliceAny rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htagS) ?_
    exact star_assign hok.copySliceAny rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_2 (by env_lookup)) htagD) (.refl _)
  have hdecU8 : P.funcs[t.u8.ops.dec]? = some Gen.decArr := by rw [hok.u8Dec]; exact hok.dec
  have hdecU32 : P.funcs[t.u32.ops.dec]? = some Gen.decArr := by rw [hok.u32Dec]; exact hok.dec
  rcases hkS with rfl | rfl | rfl <;> rcases hkD with rfl | rfl | rfl
  · -- (boxed, boxed) -> block 16
    exact hlift (lbl := 16) (dstR := 15) rfl hok.copySlice rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _))))))
      (h.copySlice_boxed_unified hok hHok hcS hsmS hskS haS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (boxed, u8) -> block 13
    exact hlift (lbl := 13) (dstR := 13) rfl hok.copySliceBoxedU8 rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _)))))
      (h.copySliceMixed_unified hok.copySliceBoxedU8 hok.fns hok.dec (Or.inl rfl)
        (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hok.widenU8ToBoxed⟩)
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (boxed, u32) -> block 15
    exact hlift (lbl := 15) (dstR := 14) rfl hok.copySliceBoxedU32 rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _))))))
      (h.copySliceMixed_unified hok.copySliceBoxedU32 hok.fns hok.dec (Or.inl rfl)
        (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), hok.widenU32ToBoxed⟩)
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (u8, boxed) -> block 5
    exact hlift (lbl := 5) (dstR := 9) rfl hok.copySliceU8Boxed rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _)))))
      (h.copySliceMixed_unified hok.copySliceU8Boxed hok.fns hok.dec (Or.inl rfl)
        (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hok.widenU8ToBoxed⟩)
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (u8, u8) -> block 2
    exact hlift (lbl := 2) (dstR := 7) rfl hok.u8CopySlice rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _))))
      (h.copySlice_packed_unified hok.u8CopySlice hok.u8Fns hdecU8 (Or.inr (Or.inl rfl))
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (u8, u32) -> block 4
    exact hlift (lbl := 4) (dstR := 8) rfl hok.copySliceU8U32 rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _)))))
      (h.copySliceMixed_unified hok.copySliceU8U32 hok.u32Fns hdecU32 (Or.inr (Or.inr rfl))
        (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩, hok.widenU8ToU32⟩)
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (u32, boxed) -> block 11
    exact hlift (lbl := 11) (dstR := 12) rfl hok.copySliceU32Boxed rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _))))))
      (h.copySliceMixed_unified hok.copySliceU32Boxed hok.fns hok.dec (Or.inl rfl)
        (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), hok.widenU32ToBoxed⟩)
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (u32, u8) -> block 8
    exact hlift (lbl := 8) (dstR := 10) rfl hok.copySliceU32U8 rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _)))))
      (h.copySliceMixed_unified hok.copySliceU32U8 hok.u32Fns hdecU32 (Or.inr (Or.inr rfl))
        (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩, hok.widenU8ToU32⟩)
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)
  · -- (u32, u32) -> block 10
    exact hlift (lbl := 10) (dstR := 11) rfl hok.u32CopySlice rfl (fun rest =>
      star_trans0 (hloadTags rest)
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_false_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl
        (star_br_true_fwd hok.copySliceAny rfl rfl rfl rfl (by unfold envTags; arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _))))))
      (h.copySlice_packed_unified hok.u32CopySlice hok.u32Fns hdecU32 (Or.inr (Or.inr rfl))
        hHok hcS hsmS hskS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4)

end IxCC.Rt.Rc.Array
