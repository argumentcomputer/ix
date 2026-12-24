import IxCC.Cfg.Rc.Proof.Array.CellsSlow
import IxCC.Rt.Rc.Array.Proof.UnifiedLimbs
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease
import IxCC.Rt.Rc.Array.Proof.DecArrCell

/-! # `ensureUnique` on a natural's cell (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The packed `w64` `ensureUnique` wrapper (`Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)`)
on the word of a natural. An immediate and a counted leaf cell of one reference come back as they
are (`ensureUniq_keep`). A counted leaf cell of more than one reference is cloned: its size is
read, `extract` copies its limbs into a fresh cell of one reference, and the one release lowers
the source's count (`ensureUniq_shared`, the model's `evalEnsureUnique` of the cell). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind storeCount)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## Determinism of returns -/

/-- Two runs from one state to states that cannot step end in the same state. -/
theorem star_stuck_eq {lp : Lir.Program} {s t u : Lir.State} {c c' : Nat}
    (h1 : Sem.Star (Lir.semStep lp) s c t) (h2 : Sem.Star (Lir.semStep lp) s c' u)
    (ht : ∀ s' b, Lir.semStep lp t ≠ .next s' b) (hu : ∀ s' b, Lir.semStep lp u ≠ .next s' b) :
    t = u := by
  induction h1 generalizing c' u with
  | refl s =>
    cases h2 with
    | refl => rfl
    | free hs _ => exact absurd hs (ht _ _)
    | charge hs _ => exact absurd hs (ht _ _)
  | free hs _ ih =>
    cases h2 with
    | refl => exact absurd hs (hu _ _)
    | free hs' h2' =>
      rw [hs] at hs'
      cases hs'
      exact ih h2' ht hu
    | charge hs' _ => rw [hs] at hs'; cases hs'
  | charge hs _ ih =>
    cases h2 with
    | refl => exact absurd hs (hu _ _)
    | free hs' _ => rw [hs] at hs'; cases hs'
    | charge hs' h2' =>
      rw [hs] at hs'
      cases hs'
      exact ih h2' ht hu

/-- A procedure that returns nothing returns one memory. -/
theorem returns0_mem_eq {P : Lir.Program} {fn : Nat} {env : Lir.Env} {mem m1 m2 : Memory}
    {ctx : Word} {c1 c2 : Nat} (h1 : Returns0 P fn env mem ctx c1 m1)
    (h2 : Returns0 P fn env mem ctx c2 m2) : m1 = m2 := by
  let caller : Lir.Frame := { fn := P.funcs.size, label := 0, pos := 0, env := {} }
  have hstuck : ∀ m : Memory, ∀ s' b,
      Lir.semStep P (Lir.State.mk m ctx [caller]) ≠ .next s' b := by
    intro m s' b hs
    rw [Lir.semStep_next] at hs
    simp [Lir.step, caller] at hs
  have := star_stuck_eq (h1 caller [] rfl) (h2 caller [] rfl) (hstuck m1) (hstuck m2)
  cases this
  rfl

/-! ## An allocation apart from the allocated regions -/

/-- An allocation's cell is apart from every allocated region. -/
theorem allocStep_apart {bump : Word} {lists : Nat → List Word} {cls : Nat} {b bump' : Word}
    {lists' : Nat → List Word} (hs : AllocStep bump lists cls b bump' lists') {base a : Word}
    {n : Nat} (ha : Allocated base bump lists a n) :
    a.toNat + n ≤ b.toNat ∨ b.toNat + classBytes cls ≤ a.toNat := by
  rcases hs with ⟨hl, _, _⟩ | ⟨_, _, rfl, _⟩
  · rcases ha.2.2 cls b (by rw [hl]; exact List.mem_cons_self) with h | h
    · exact .inr h
    · exact .inl h
  · exact .inl ha.2.1

/-! ## `ensureUnique` on a shared leaf cell -/

theorem cond_eq_w32_ne_zero {refs : Nat} (hgt : 1 < refs) (hbnd : refs ≤ Rc.maxCount) :
    Lir.Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) 0 = false := by
  unfold Rc.maxCount at hbnd
  have hr : (UInt64.ofNat (refs - 1)).toNat = refs - 1 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have htr : X86.Width.truncate .w32 (UInt64.ofNat (refs - 1)) = UInt64.ofNat (refs - 1) := by
    simp only [X86.Width.truncate]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, hr]
    change (refs - 1) &&& (2 ^ 32 - 1) = refs - 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have htr0 : X86.Width.truncate .w32 0 = 0 := by decide
  simp only [Lir.Cond.holds, htr, htr0, beq_eq_false_iff_ne]
  intro hEq
  have := congrArg UInt64.toNat hEq
  rw [hr] at this
  simp at this
  omega

/-- The release of one reference to a cell of two or more. -/
theorem dropAll_shared {nc : Bool} {H : Own.Heap nc} {l rc : Nat} {b : Own.Body}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b)) :
    Own.Rc.dropAll H [.loc l] = some (Own.Rc.setCell H l (.live (rc + 1) .dyn b)) := by
  rw [Own.Rc.dropAll.eq_def]
  simp only [Own.Rc.releaseOne]
  split
  · next h => simp [hc] at h
  · next H' ps' h =>
    simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Own.Rc.dropAll.eq_def]

/-- **`ensureUnique` on a shared leaf cell** (`wrapEnsureUniqFunc t (.packed .w64)`, block 2): the
word of a live counted leaf cell `l` of `n` with more than one reference. The run returns the word
`u` of a fresh leaf cell of `n` with one reference, placed at the fresh location `H.size`; the
heap is the model's `evalEnsureUnique` of `l` (the fresh cell allocated, `l` down by one), the
external counts trade the reference to `l` for the one to the fresh cell. Or the allocation refuses
and the run stops with `.heap`. -/
theorem ensureUniq_shared {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : Nat}
    (hfn : P.funcs[fn]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {l refs n : Nat}
    (h : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [.loc l]) ctx base
      bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hc : H.cell? l = some (.live refs .dyn (Own.natBody n))) (hgt : 1 < refs)
    {w : Word} (hw : addresses l = some w) :
    (∃ u mem' bump' slots' lists' c,
      Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 (.loc l)) H 0 =
        .ok (.loc H.size, Own.Rc.setCell (H.alloc .rc (Own.natBody n)).2 l
          (.live (refs - 1) .dyn (Own.natBody n))) ∧
      Returns1 P fn (({} : Lir.Env).insert 0 w) mem ctx c u mem' ∧
      UnifiedAllocatorReady (Own.Rc.setCell (H.alloc .rc (Own.natBody n)).2 l
          (.live (refs - 1) .dyn (Own.natBody n)))
        (placeAddr addresses H.size u) mem' (fun k => ext k + Own.Rc.refsIn k [.loc H.size]) ctx
        base bump' limit slots' lists' ∧
      (∃ cls cap limbs, NatCells.NatLeafCell mem' u 1 cls cap limbs n) ∧
      ArrKindsPreserved H (Own.Rc.setCell (H.alloc .rc (Own.natBody n)).2 l
          (.live (refs - 1) .dyn (Own.natBody n))) addresses (placeAddr addresses H.size u) mem mem') ∨
    ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
      (Lir.State.mk mem ctx ({ fn, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 w } :: rest))
      (clock + c) (.resource .heap) := by
  obtain ⟨_, slot, hsm, hsk, ha, n', cap, limbs, hb, hleaf, _⟩ := h.idle.live_nat hc rfl
  have hnn : n' = n := by
    have := congrArg Own.Body.fields hb
    simp [Own.natBody] at this
    exact this.symm
  subst n'
  rw [ha] at hw
  obtain rfl : slot.address = w := Option.some.inj hw
  obtain ⟨rc, rfl⟩ : ∃ rc, refs = rc + 2 := ⟨refs - 2, by omega⟩
  have hf : FnsOk P (t.forKind (.packed .w64)).ops (.packed .w64) := hok.packedFns .w64
  have hx : P.funcs[(t.forKind (.packed .w64)).extract]? =
      some (Ops.extract (t.forKind (.packed .w64)).ops (.packed .w64)) := hok.packedExtract .w64
  have hdecFn : P.funcs[(t.forKind (.packed .w64)).ops.dec]? = some Rc.Gen.decArr := by
    change P.funcs[(t.packed .w64).ops.dec]? = some Rc.Gen.decArr
    rw [hok.packedDec .w64]; exact hok.dec
  have hszFn : P.funcs[(t.forKind (.packed .w64)).size]? = some Ops.size := hok.size
  have hlLt : l < H.size := Own.Proof.cell?_some hc
  have hallocA := h.idle.slot_allocated hsm (by rw [hsk]; intro hk; cases hk)
  have hlen := hleaf.cell.arrRead.len_lt
  have hne : limbs ≠ [] := by
    rw [hleaf.limbs_eq, ne_eq, List.map_eq_nil_iff, IxCC.NatRep.limbsOf_of_ne (by
      have := hleaf.ge; unfold Own.natCellMin at this; omega)]
    exact List.cons_ne_nil _ _
  have hpos : 0 < limbs.length := List.length_pos_iff.mpr hne
  have hEL : extractLen limbs.length 0 limbs.length = limbs.length := by
    unfold extractLen; simp [hpos]
  have hEX : IxCC.Src.ArraySpec.extractList limbs 0 limbs.length = limbs := by
    rw [extractList_eq]; unfold extractStart; simp [hEL]
  let e0 : Lir.Env := ({} : Lir.Env).insert 0 slot.address
  let e1 := e0.insert 1 (UInt64.ofNat (rc + 2 - 1))
  let e2 := e1.insert 2 (UInt64.ofNat limbs.length)
  have heven : Lir.Cond.holds .tnz .w64 slot.address 1 = false := hleaf.cell.shell.pointer_branch
  have hrcNe0 : Lir.Cond.holds .eq .w32 (UInt64.ofNat (rc + 2 - 1)) 0 = false :=
    cond_eq_w32_ne_zero (by omega) hleaf.cell.shell.refs_le
  have htoEx : ∀ rest : List Lir.Frame, Sem.Star (Lir.semStep P)
      (Lir.State.mk mem ctx ({ fn, label := 0, pos := 0, env := e0 } :: rest)) 1
      (Lir.State.mk mem ctx ({ fn, label := 2, pos := 1, env := e2 } :: rest)) := by
    intro rest
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold e0; arg_eval) (by arg_eval)
      heven rfl rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_4 (by unfold e0; env_lookup)) hleaf.cell.shell.count_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      hrcNe0 rfl rfl rfl ?_
    exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
      (evalArgs1 (by unfold e0; arg_eval)) hszFn rfl
      (size_returns (ctx := ctx) hok.size hleaf.cell.arrRead) (.refl _) rfl
  by_cases hroom : AllocRoom bump limit lists (.packed .w64) limbs.length
  · rw [← hEL] at hroom
    obtain ⟨b, mem1, bump1, lists1, hret, hcb, ha1, hal, _, _, _, hfr, hstep⟩ :=
      extract_packed_step hx hf h.toArrayAllocator hleaf.cell hallocA (start := 0)
        (stop := limbs.length) (by decide) (by omega) hroom
    rw [hEL] at hret hcb hfr hstep
    rw [hEX] at hcb
    have hleaf1 : NatCells.NatLeafCell mem1 b 1 _ _ limbs n := ⟨hcb, hleaf.wf, hleaf.val, hleaf.ge⟩
    have hbal : Own.Rc.Balance H (fun k => ext k + Own.Rc.refsIn k [.loc l]) [] := by
      simpa [unifiedCursorTokens] using h.idle.balance
    have hbal0 : Own.Rc.Balance H (fun k => ext k + Own.Rc.refsIn k [.loc l])
        (Own.natBody n).fields := fun k => by
      simpa [Own.natBody, Own.Rc.refsIn] using hbal k
    have hbal1 := Own.Rc.balance_alloc hbal0
    have hlo := hcb.shell.cls_lo
    unfold minArrayClass at hlo
    obtain ⟨slots1, -, hready1⟩ := h.install_fresh_cell_kept hHok hstep (by omega) hcb.shell.cls_hi
      hal (.nat _ rfl _ _ hleaf1 rfl) hfr (fun child hmem => by simp [Own.natBody] at hmem)
      (fun k => hbal1 k)
    have hext : (fun k => (ext k + Own.Rc.refsIn k [.loc l]) +
          Own.Rc.refsIn k [(H.alloc .rc (Own.natBody n)).1]) =
        (fun k => (ext k + Own.Rc.refsIn k [.loc H.size]) + Own.Rc.refsIn k [.loc l]) := by
      funext k; rw [Own.Proof.alloc_fst]; omega
    have haddrL : valueWord (placeAddr addresses H.size b) (.loc l) = some slot.address := by
      simp [valueWord, placeAddr, Nat.ne_of_lt hlLt, ha]
    obtain ⟨H₃, mem2, slots2, lists2, cdec, -, hdrop, hready2, _, htag, hdecRet⟩ :=
      decArr_release_unified_tags_kept hdecFn (hready1.congr_external hext) haddrL
    have hkA := h.allocStep_arrKindsPreserved (H' := (H.alloc .rc (Own.natBody n)).2) hstep hfr
      (fun l' r m b' hl hc' =>
      ⟨r, m, b', by rwa [(Own.Proof.Ext.alloc .rc H _).2 l' hl] at hc'⟩)
    have hkinds : ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem2 := by
      intro l' r m b' k hl hc3 hk
      obtain ⟨r1, hc1⟩ := dropAll_live_of_live hdrop hc3
      obtain ⟨addr1, ha1, hload1⟩ := hkA l' r1 m b' k hl hc1 hk
      exact ⟨addr1, ha1, (htag l' r m b' addr1 hc3 ha1).trans hload1⟩
    have hc2 : (H.alloc .rc (Own.natBody n)).2.cell? l = some (.live (rc + 2) .dyn (Own.natBody n)) := by
      rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hc
    have hH3 : H₃ = Own.Rc.setCell (H.alloc .rc (Own.natBody n)).2 l
        (.live (rc + 1) .dyn (Own.natBody n)) :=
      Option.some.inj (hdrop.symm.trans (dropAll_shared hc2))
    subst hH3
    obtain ⟨hdecS, _⟩ := ArrShell.decArr_returns_shared hdecFn ha1.shell (by omega) ctx
    have hmem2 : mem2 = storeCount mem1 slot.address (UInt64.ofNat (rc + 2 - 2)) :=
      returns0_mem_eq hdecRet hdecS
    subst hmem2
    have hsep := allocStep_apart hstep hallocA
    have hfit := live_slot_fit h.idle hsm
    have h4 : (slot.address + 4).toNat = slot.address.toNat + 4 := addr_toNat (i := 4) (by omega)
    have hfw := MemFrame.write mem1 .w32 (slot.address + 4) (UInt64.ofNat (rc + 2 - 2))
      (by rw [h4]; simp [X86.Width.bytes]; omega)
    have h24 := ha1.shell.classBytes_ge_24
    have hleaf2 : NatCells.NatLeafCell (storeCount mem1 slot.address (UInt64.ofNat (rc + 2 - 2))) b 1
        _ _ limbs n :=
      ⟨hfw.arrCell hcb (fun x x1 x2 hx => by
        unfold Span at hx; rw [h4] at hx; simp only [X86.Width.bytes] at hx
        rcases hsep with hs' | hs' <;> omega), hleaf.wf, hleaf.val, hleaf.ge⟩
    refine Or.inl ⟨b, _, bump1, slots2, lists2, (copyCharges (.packed .w64) limbs.length + 4) + cdec + 3, ?_, ?_, hready2,
      ⟨_, _, _, hleaf2⟩, hkinds⟩
    · have hinc : Own.Plain.incList H (Own.natBody n).fields = some H := by
        simp [Own.natBody, Own.Plain.incList, Own.Rc.inc, Own.Rc.changeCount]
      simp only [Own.Plain.evalEnsureUnique, Src.NatMap.get?_insert_self, hc]
      rw [Own.Plain.evalClone_eq, hinc]
      simp [dropAll_shared hc2, Sem.Result.ofOption, Own.Proof.alloc_fst]
    · let e3 := e2.insert 3 b
      refine returns1_of_star (lbl := 3) (env' := e3.insert 4 b) hfn rfl rfl
        (by arg_eval) (fun rest => ?_)
      refine star_cast ((htoEx rest).trans (c' := (copyCharges (.packed .w64) limbs.length + 4) + cdec + 2) ?_) (by omega)
      refine star_call1_wrap (c' := cdec + 1) hfn rfl (by body_pos) rfl
        (evalArgs3 (by unfold e2 e1 e0; arg_eval) (by arg_eval) (by unfold e2; arg_eval))
        hx (by simp [Ops.extract, Lir.bindParams, extractEnv]) hret ?_ (by omega)
      refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
        (evalArgs1 (by unfold e2 e1 e0; arg_eval)) hdecFn rfl hdecRet ?_ (by omega)
      exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
  · have hmaxCap : extractLen limbs.length 0 limbs.length ≤ (ElemKind.packed .w64).maxCap := by
      have h1' := hleaf.cell.len_le_maxCap
      rw [hEL]; exact h1'
    have href : Refused bump limit lists (.packed .w64) (extractLen limbs.length 0 limbs.length) := by
      rw [hEL] at hmaxCap ⊢
      unfold Refused
      unfold AllocRoom at hroom
      right; refine ⟨hmaxCap, ?_⟩
      cases hl : lists (allocClass (.packed .w64) limbs.length) with
      | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hroom (Or.inr hle))⟩
      | cons a as => exact absurd (Or.inl (by simp [hl])) hroom
    refine Or.inr (fun rest => ⟨3 + 2, fun clock => ?_⟩)
    have hcf := extract_packed_refuses hx hf h.toArrayAllocator hleaf.cell.arrRead (start := 0)
      (stop := limbs.length) (by decide) (by omega) href
      ({ fn, label := 2, pos := 2, env := e2, dsts := [3] } :: rest) clock
    have hcall := reaches_call (context := ctx) (lbl := 2) (pos := 1) (env := e2)
      (rest := rest) (k := clock + 2 + 1) hfn rfl (by body_pos) rfl
      (evalArgs3 (by unfold e2 e1 e0; arg_eval) (by arg_eval) (by unfold e2; arg_eval))
      hx (by simp [Ops.extract, Lir.bindParams]; rfl) hcf
    have hcomb := Sem.Reaches.star (htoEx rest) hcall
    rwa [show clock + 2 + 1 + 1 + 1 = clock + (3 + 2) by omega] at hcomb

/-- **`ensureUnique` on a natural's word.** The packed `w64` `ensureUnique` wrapper on the word
`w` of a value `v` holding the natural `n` (an immediate or a live counted leaf cell) returns a
word `u` of `n` that is an immediate or a counted leaf cell of one reference, owned by the caller
as the value `r`: the heap is the model's `evalEnsureUnique` of `v`. The address map is kept, or
extended by the fresh cell's address at `H.size`, and every surviving array cell keeps its kind.
Or the run stops with `.heap`. -/
theorem ensureUniq_spec {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : Nat}
    (hfn : P.funcs[fn]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {v : Own.RVal}
    (h : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [v]) ctx base
      bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) {w : Word} {n : Nat} (hv : CellWord addresses v w)
    (hn : v.natIn H = some n) :
    (∃ u mem' H' addresses' r bump' slots' lists' c,
      Returns1 P fn (({} : Lir.Env).insert 0 w) mem ctx c u mem' ∧
      UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
        bump' limit slots' lists' ∧
      valueWord addresses' r = some u ∧
      Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 v) H 0 = .ok (r, H') ∧
      NatRep mem' n u ∧
      ((n < 2 ^ 63 ∧ u = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, NatCells.NatLeafCell mem' u 1 cls cap limbs n) ∧
      (addresses' = addresses ∨ addresses' = placeAddr addresses H.size u) ∧
      ArrKindsPreserved H H' addresses addresses' mem mem') ∨
    ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
      (Lir.State.mk mem ctx ({ fn, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 w } :: rest))
      (clock + c) (.resource .heap) := by
  have hget0 : (Src.NatMap.insert .leaf 0 v).get? 0 = some v := Src.NatMap.get?_insert_self ..
  rcases natIn_word h hv hn with ⟨hlt, rfl⟩ |
      ⟨l, refs, slot, cap, limbs, rfl, hcell, hsm, hsk, ha, rfl, hleaf⟩
  · have hvl := natIn_lit_of_lt hn hlt
    subst hvl
    refine Or.inl ⟨_, mem, H, addresses, .lit (.nat n), bump, slots, lists, 0,
      ensureUniq_keep hfn (.inl ⟨hlt, rfl⟩) (fun hge => absurd hge (by omega)), h, hv, ?_,
      .inl ⟨hlt, rfl⟩, .inl ⟨hlt, rfl⟩, .inl rfl, ArrKindsPreserved.refl _ _ _⟩
    simp [Own.Plain.evalEnsureUnique, hget0]
  · have hge := hleaf.ge
    unfold Own.natCellMin at hge
    by_cases h1 : refs = 1
    · subst h1
      refine Or.inl ⟨_, mem, H, addresses, .loc l, bump, slots, lists, 0,
        ensureUniq_keep hfn (.inr ⟨hge, _, (NatLeafCell.view hleaf)⟩) (fun _ => ⟨_, _, _, hleaf⟩),
        h, hv, ?_, .inr ⟨hge, _, (NatLeafCell.view hleaf)⟩, .inr ⟨_, _, _, hleaf⟩, .inl rfl,
        ArrKindsPreserved.refl _ _ _⟩
      simp [Own.Plain.evalEnsureUnique, hget0, hcell]
    · have hgt : 1 < refs := by have := hleaf.cell.shell.refs_pos; omega
      rcases ensureUniq_shared hok hfn h hHok hcell hgt ha with
        ⟨u, mem', bump', slots', lists', c, heval, hret, hready, ⟨cls, cap', limbs', hleaf'⟩,
          hkinds⟩ | hfail
      · have hge' := hleaf'.ge
        unfold Own.natCellMin at hge'
        exact Or.inl ⟨u, mem', _, _, .loc H.size, bump', slots', lists', c, hret, hready,
          placeAddr_new addresses H.size u, heval, .inr ⟨hge', _, (NatLeafCell.view hleaf')⟩,
          .inr ⟨_, _, _, hleaf'⟩, .inr rfl, hkinds⟩
      · exact Or.inr hfail

end IxCC.Cfg.Rc.Proof.Array.Cells
