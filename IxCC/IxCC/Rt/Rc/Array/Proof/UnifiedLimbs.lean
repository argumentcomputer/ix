import IxCC.Rt.Rc.Array.Proof.UnifiedPackedOps
import IxCC.Rt.Rc.Array.Proof.OpsLimbs
import IxCC.Rt.Proof.Words

/-! # The `Nat` representation wrappers on the unified heap

`wrapToLimbsK_spec` and `wrapOfLimbsK_spec` lift the memory-level paths of `wrapToLimbs` and
`wrapOfLimbs` (`OpsLimbs.lean`) to `ArrCallOutcomeK`, the outcome every static-kind array wrapper
is specified by: on a ready unified heap, the call either returns the word of the primitive's result
in a ready heap extended by the result's cell, or halts with `.resource .heap`.

* `toLimbs` reads its natural as an immediate (`0` gives the empty array immediate, `0 < n < 2^63`
  a fresh one-limb cell) or as a natural's leaf cell (a fresh copy of its limbs); the result is
  `Own.Plain.evalArr`'s.
* `ofLimbs` reads a `.packed .w64` array (the empty array immediate, or a live cell of that kind)
  and returns the natural of its limbs placed as `Own.Plain.evalArr` places it in the big-`Nat`
  mode: an immediate below `2^63`, else a fresh leaf cell holding the significant limbs. The
  result is owned, so the call adds the result's reference to the external counts. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body)
open IxCC.Own.Rc (Balance refsIn HeapOk)
open IxCC.Rt.Proof (ListRel natWord_lt natWord_of_lt)
open IxCC.Rt.Rc (maxClass classBytes)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.X86 (Memory)
open Ops

/-- Canonical limbs as packed `.w64` elements. -/
theorem listRel_limbs (addresses : AddressMap) :
    ∀ ls : List Nat, (∀ m ∈ ls, m < 2 ^ 64) →
      ListRel (arrElemRel addresses (.packed .w64)) (ls.map fun m => .lit (.nat m))
        (ls.map UInt64.ofNat)
  | [], _ => .nil
  | m :: ls, hb =>
    .cons ⟨m, rfl, hb m List.mem_cons_self, rfl⟩
      (listRel_limbs addresses ls (fun x hx => hb x (List.mem_cons_of_mem _ hx)))

/-- The elements of a `.packed .w64` array read as limbs are its words. -/
theorem limbVals_of_listRel {addresses : AddressMap} (H : Heap nc) :
    ∀ {fs : List RVal} {xs : List Word}, ListRel (arrElemRel addresses (.packed .w64)) fs xs →
      Src.ArrOp.limbVals (Own.PVal.asNat H) (fs.map .val) = some (xs.map UInt64.toNat)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ⟨n, hv, hlt, hw⟩ ht => by
    subst hv hw
    have hb : NatRep.limbBase = 2 ^ 64 := rfl
    have hlt' : n < 2 ^ 64 := hlt
    simp only [List.map_cons, Src.ArrOp.limbVals, Own.PVal.asNat, limbVals_of_listRel H ht, hb,
      hlt', ↓reduceIte, u64_toNat_ofNat_lt hlt']

private theorem pvals_map_lit (ls : List Nat) :
    Own.Plain.pvals (ls.map fun m => Own.PVal.val (.lit (.nat m))) =
      some (ls.map fun m => RVal.lit (.nat m)) := by
  have := Own.Plain.pvals_map (ls.map fun m => RVal.lit (.nat m))
  simpa [List.map_map, Function.comp_def] using this

/-- **`toLimbs` under reference counting**: the natural's limbs, the empty array immediate for
`0`, else a fresh cell; the heap is otherwise unchanged. -/
theorem evalArr_toLimbs {H H' : Heap nc} {v res : RVal}
    (heval : Own.Plain.evalArr H .toLimbs [v] = .ok (res, H')) :
    ∃ n, v.natIn H = some n ∧
      ((n = 0 ∧ res = .ctor0 (Fir.arrInfo 0) ∧ H' = H) ∨
       (0 < n ∧ res = .loc H.size ∧
        H' = (H.alloc .rc
          (Own.Plain.arrBody ((NatRep.limbsOf n).map fun m => .lit (.nat m)))).2)) := by
  cases hn : v.natIn H with
  | none =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat_val, hn] at heval
  | some n =>
    refine ⟨n, rfl, ?_⟩
    have hp : Own.Plain.placeArr H .toLimbs [v] ((NatRep.limbsOf n).map fun m => .lit (.nat m)) =
        .ok (res, H') := by
      simpa [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat_val, hn,
        List.map_map, Function.comp_def, pvals_map_lit] using heval
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [NatRep.limbsOf_zero, Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig,
        Own.Rc.dropAll, Sem.Result.ofOption] at hp
      exact Or.inl ⟨rfl, hp.1.symm, hp.2.symm⟩
    · right
      obtain ⟨m, ms, hms⟩ := List.exists_cons_of_ne_nil (l := NatRep.limbsOf n)
        (by rw [NatRep.limbsOf_of_ne (by omega)]; exact List.cons_ne_nil _ _)
      have hinc : Own.Plain.incList H ((NatRep.limbsOf n).map fun m => RVal.lit (.nat m)) =
        some H :=
        listRel_arrElemRel_packed_incList (listRel_limbs (fun _ => none) _
          (fun m hm => (NatRep.canonical_limbsOf n).1 m hm))
      rw [hms] at hp hinc
      simp only [List.map_cons] at hp hinc
      simp [Own.Plain.placeArr, Own.Plain.inPlace, Own.Plain.placeCopy, hinc,
        Own.Plain.consumedVals, Own.Plain.arrSig, Own.Rc.dropAll, Sem.Result.ofOption,
        Own.Heap.alloc] at hp
      refine ⟨hpos, ?_, ?_⟩
      · rw [← hp.1]; rfl
      · rw [← hp.2, hms]; rfl

/-- **`ofLimbs` in the big-`Nat` mode**: the natural of the array's limbs, placed by `placeNat`. -/
theorem evalArr_ofLimbs {H H' : Heap true} {a res : RVal}
    (heval : Own.Plain.evalArr H .ofLimbs [a] none = .ok (res, H')) :
    ∃ fs, a.asArr H = some fs ∧ ∃ ls,
      Src.ArrOp.limbVals (Own.PVal.asNat H) (fs.map .val) = some ls ∧
      (res, H') = Own.Plain.placeNat H (NatRep.natOfLimbs ls) := by
  cases has : a.asArr H with
  | none =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has] at heval
  | some fs =>
    refine ⟨fs, rfl, ?_⟩
    cases hl : Src.ArrOp.limbVals (Own.PVal.asNat H) (fs.map .val) with
    | none =>
      simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has, hl] at heval
    | some ls =>
      refine ⟨ls, rfl, ?_⟩
      simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has, hl,
        Own.Plain.consumedVals, Own.Plain.arrSig, Own.Rc.dropAll, Sem.Result.ofOption,
        Own.Plain.placeVal] at heval
      exact heval.symm

/-- A natural's word on a ready unified heap: the immediate of a natural below `2^63`, or the
address of the leaf cell of a live location (big-`Nat` mode only). -/
theorem natIn_word {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} {n : Nat}
    (hw : valueWord addresses v = some w) (hn : v.natIn H = some n) :
    (n < 2 ^ 63 ∧ w = UInt64.ofNat (2 * n + 1)) ∨
    (∃ l refs slot cap limbs, v = .loc l ∧ H.cell? l = some (.live refs .dyn (Own.natBody n)) ∧
      slot ∈ slots ∧ slot.kind = .live l ∧ addresses l = some slot.address ∧ w = slot.address ∧
      NatCells.NatLeafCell mem slot.address refs slot.cls cap limbs n) := by
  cases v with
  | lit lv =>
    cases lv with
    | nat m =>
      simp only [Own.RVal.natIn, Option.some.injEq] at hn
      subst hn
      simp only [valueWord] at hw
      have hlt := natWord_lt hw
      rw [natWord_of_lt hlt] at hw
      exact Or.inl ⟨hlt, (Option.some.inj hw).symm⟩
    | str _ => simp [Own.RVal.natIn] at hn
  | ctor0 _ => cases nc <;> simp [Own.RVal.natIn] at hn
  | erased => cases nc <;> simp [Own.RVal.natIn] at hn
  | loc l =>
    cases nc with
    | false => simp [Own.RVal.natIn] at hn
    | true =>
      simp only [Own.RVal.natIn] at hn
      cases hc : H.cell? l with
      | none => simp [hc] at hn
      | some c =>
        cases c with
        | dead => simp [hc] at hn
        | live refs m b =>
          simp only [hc] at hn
          obtain ⟨rfl, _⟩ := Own.natCell?_eq_some hn
          obtain ⟨rfl, slot, hsm, hsk, ha, n', cap, limbs, hb, hleaf, _⟩ :=
            h.idle.live_nat hc rfl
          have hnn : n' = n := by
            have := congrArg Body.fields hb
            simp [Own.natBody] at this
            exact this.symm
          subst hnn
          simp only [valueWord] at hw
          rw [ha] at hw
          exact Or.inr ⟨l, refs, slot, cap, limbs, rfl, hc, hsm, hsk, ha,
            (Option.some.inj hw).symm, hleaf⟩

/-- **The decode of a natural operand** `ror (w - 1), 1` on a ready unified heap, as a natural `m`:
below `2^63` it is the operand's value; a natural held in a leaf cell (an aligned, so even,
address) decodes to some `m ≥ 2^63`. -/
theorem natDecode_word {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} {n : Nat}
    (hw : valueWord addresses v = some w) (hn : v.natIn H = some n) :
    ∃ x m, BinOp.eval .sub .w64 w (UInt64.ofNat 1) = some x ∧
      BinOp.eval .ror .w64 x (UInt64.ofNat 1) = some (UInt64.ofNat m) ∧ m < 2 ^ 64 ∧
      (n < 2 ^ 63 → m = n) ∧ (2 ^ 63 ≤ n → 2 ^ 63 ≤ m) := by
  rcases natIn_word h hw hn with ⟨hlt, rfl⟩ | ⟨_, _, slot, cap, limbs, _, _, _, _, _, rfl, hleaf⟩
  · obtain ⟨h1, h2⟩ := natDecode_small hlt
    exact ⟨_, n, h1, h2, by omega, fun _ => rfl, fun hge => absurd hge (by omega)⟩
  · have heven : slot.address.toNat % 2 = 0 := by have := hleaf.cell.shell.aligned; omega
    have hge : 2 ^ 63 ≤ n := hleaf.ge
    obtain ⟨h1, d, h2, hd⟩ := natDecode_even heven
    refine ⟨_, d.toNat, h1, by rw [UInt64.ofNat_toNat]; exact h2, d.toNat_lt, fun hlt => ?_,
      fun _ => hd⟩
    exact absurd hge (by omega)


/-- A natural below `2^63` is never held in a leaf cell (leaf cells hold canonical naturals
`≥ natCellMin`), so an operand denoting it is its literal. -/
theorem natIn_lit_of_lt {H : Heap nc} {v : RVal} {n : Nat} (hn : v.natIn H = some n)
    (hlt : n < 2 ^ 63) : v = .lit (.nat n) := by
  cases v with
  | lit lv =>
    cases lv with
    | nat m => simp only [Own.RVal.natIn, Option.some.injEq] at hn; rw [hn]
    | str _ => simp [Own.RVal.natIn] at hn
  | ctor0 _ => cases nc <;> simp [Own.RVal.natIn] at hn
  | erased => cases nc <;> simp [Own.RVal.natIn] at hn
  | loc l =>
    cases nc with
    | false => simp [Own.RVal.natIn] at hn
    | true =>
      simp only [Own.RVal.natIn] at hn
      cases hc : H.cell? l with
      | none => simp [hc] at hn
      | some c =>
        cases c with
        | dead => simp [hc] at hn
        | live refs m b =>
          simp only [hc] at hn
          have hge := (Own.natCell?_eq_some hn).2
          unfold Own.natCellMin at hge
          omega

/-- The external counts after an allocating array result: one more reference to the fresh
location. -/
private theorem balance_fresh_arr {H : Heap nc} {external : Nat → Nat}
    {addresses : AddressMap} {us : List RVal} {ws : List Word}
    (hbal : Balance H external [])
    (hrel : ListRel (arrElemRel addresses (.packed .w64)) us ws) :
    Balance (H.alloc .rc (Own.Plain.arrBody us)).2
      (fun k => external k + refsIn k [.loc H.size]) [] := by
  intro k
  have hb0 := hbal k
  simp only [refsIn, Nat.add_zero] at hb0 ⊢
  rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
  have hru := listRel_arrElemRel_packed_refsIn hrel k
  by_cases hk : k = H.size
  · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hru]; omega
  · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
    simp [hk, hne', Own.Plain.arrBody, hru]; omega

private theorem alloc_keeps_live {H : Heap nc} (b : Body) :
    ∀ l refs mode body, l < H.size → (H.alloc .rc b).2.cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0) := by
  intro l r m bd hl hc
  rw [(Own.Proof.Ext.alloc .rc H _).2 l hl] at hc
  exact ⟨r, m, bd, hc⟩

/-- **`natToLimbs` on the unified heap.** -/
theorem wrapToLimbsK_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId}
    {ll : ListLayout} (hok : ArrWrapperOk P t wrapId ll)
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapToLimbs (t.forKind (.packed .w64))))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed .w64) .toLimbs) vs ws)
    (heval : Own.Plain.evalArr H .toLimbs vs = .ok (res, H')) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) (.packed .w64) .toLimbs H H' res addresses mem
        (arrNextExternal external .toLimbs vs res) context base bump limit slots vs := by
  have hf : FnsOk P (t.forKind (.packed .w64)).ops (.packed .w64) := hok.packedFns .w64
  have hx : P.funcs[(t.forKind (.packed .w64)).extract]? =
      some (extract (t.forKind (.packed .w64)).ops (.packed .w64)) := hok.packedExtract .w64
  have hbal : Balance H external [] := by simpa [unifiedCursorTokens] using h.idle.balance
  match vs, hargs with
  | [v], .cons hw .nil =>
    rename_i w0
    refine ⟨w0, rfl, ?_⟩
    have hw' : valueWord addresses v = some w0 := hw
    have hext : ∀ r, arrNextExternal external .toLimbs [v] r = fun k => external k + refsIn k [r] := by
      intro r; funext k
      simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
    obtain ⟨n, hn, hcase⟩ := evalArr_toLimbs heval
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hpos, rfl, rfl⟩
    · have hw0 : w0 = UInt64.ofNat (2 * 0 + 1) := by
        rcases natIn_word h hw' hn with ⟨_, hw0⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hleaf⟩
        · exact hw0
        · have := hleaf.ge; unfold Own.natCellMin at this; omega
      subst hw0
      refine Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, wrapToLimbs_zero hfn mem context,
        h.congr_external ?_, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
        ArrKindsPreserved.refl _ _ _, trivial, rfl, rfl⟩
      rw [hext]; funext k; simp [refsIn]
    · have hlimbs : ∀ m ∈ NatRep.limbsOf n, m < 2 ^ 64 := fun m hm => (NatRep.canonical_limbsOf n).1 m hm
      have hrelUs := listRel_limbs addresses (NatRep.limbsOf n) hlimbs
      have hne : 0 < ((NatRep.limbsOf n).map fun m => RVal.lit (.nat m)).length := by
        rw [List.length_map, NatRep.limbsOf_of_ne (by omega)]; simp
      have hvb : ∀ u ∈ (NatRep.limbsOf n).map (fun m => RVal.lit (.nat m)),
          Own.Plain.Bounded H.size u := fun u hu => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.1 hu; trivial
      have hfl : ∀ child, RVal.loc child ∈ (NatRep.limbsOf n).map (fun m => RVal.lit (.nat m)) →
          ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := fun child hm => by
        obtain ⟨m, _, hm'⟩ := List.mem_map.1 hm; cases hm'
      have hbal2 := balance_fresh_arr hbal hrelUs
      rcases natIn_word h hw' hn with ⟨h63, rfl⟩ |
        ⟨l, refs, slot, cap, limbs, rfl, _, hsm, hsk, _, rfl, hleaf⟩
      · by_cases hroom : 1 ≤ (ElemKind.packed .w64).maxCap ∧ AllocRoom bump limit lists (.packed .w64) 1
        · obtain ⟨b, mem', bump', lists', hret, hcell, halloc', _, _, hfr, hstep⟩ :=
            wrapToLimbs_small hfn hf h.toArrayAllocator hpos h63 hroom.2
          obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial hne hstep halloc' hcell
            hrelUs hvb hfr hfl hbal2
          exact Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists', 3, hret,
            hready'.congr_external (hext _).symm, hkept', placeAddr_new addresses H.size b,
            fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
            h.allocStep_arrKindsPreserved hstep hfr (alloc_keeps_live _),
            LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcell, hfr.readable,
            hfr.writable⟩
        · exact Or.inr ⟨.heap, .inl rfl, fun rest => ⟨3, fun clock =>
            wrapToLimbs_small_refuses hfn hf h.toArrayAllocator hpos h63 (refused_of_not_can hroom)
              rest clock⟩⟩
      · have hallocA := h.idle.slot_allocated hsm (by rw [hsk]; intro hc; cases hc)
        by_cases hroom : limbs.length ≤ (ElemKind.packed .w64).maxCap ∧
            AllocRoom bump limit lists (.packed .w64) limbs.length
        · obtain ⟨b, mem', bump', lists', hret, hcell, _, halloc', _, _, _, hfr, hstep⟩ :=
            wrapToLimbs_big hfn hf hx h.toArrayAllocator hleaf hallocA hroom.2
          obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial hne hstep halloc' hcell
            hrelUs hvb hfr hfl hbal2
          exact Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists', _, hret,
            hready'.congr_external (hext _).symm, hkept', placeAddr_new addresses H.size b,
            fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
            h.allocStep_arrKindsPreserved hstep hfr (alloc_keeps_live _),
            LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcell, hfr.readable,
            hfr.writable⟩
        · exact Or.inr ⟨.heap, .inl rfl, fun rest => ⟨4, fun clock =>
            wrapToLimbs_big_refuses hfn hf hx h.toArrayAllocator hleaf (refused_of_not_can hroom)
              rest clock⟩⟩
  | [], hargs => nomatch hargs
  | _ :: _ :: _, .cons _ ht => nomatch ht

/-- **`natOfLimbs` on the unified heap**, in the big-`Nat` mode, on a `.packed .w64` array. The
result is owned: the external counts gain its reference (none for an immediate). -/
theorem wrapOfLimbsK_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId}
    {ll : ListLayout} (hok : ArrWrapperOk P t wrapId ll)
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapOfLimbs (t.forKind (.packed .w64))))
    {H H' : Heap true} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed .w64) .ofLimbs) vs ws)
    (hkIn : ∀ l, RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64))
    (heval : Own.Plain.evalArr H .ofLimbs vs none = .ok (res, H')) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) (.packed .w64) .ofLimbs H H' res addresses mem
        (fun k => external k + refsIn k [res]) context base bump limit slots vs := by
  have hf : FnsOk P (t.forKind (.packed .w64)).ops (.packed .w64) := hok.packedFns .w64
  have hx : P.funcs[(t.forKind (.packed .w64)).extract]? =
      some (extract (t.forKind (.packed .w64)).ops (.packed .w64)) := hok.packedExtract .w64
  have hbal : Balance H external [] := by simpa [unifiedCursorTokens] using h.idle.balance
  match vs, hargs with
  | [a], .cons hw .nil =>
    rename_i w0
    refine ⟨w0, rfl, ?_⟩
    have hw' : valueWord addresses a = some w0 := hw
    obtain ⟨fs, has, ls, hls, hres⟩ := evalArr_ofLimbs heval
    rcases arrCell_of_asArr h hHok (hc0 a List.mem_cons_self) hw' has with
      ⟨rfl, rfl, rfl, _⟩ |
      ⟨l, refs, cap, k0, bodyA, slotA, xs, _, rfl, _, _, rfl, _, hsmA, hskA, haA, rfl, _, hacA,
        hrelA⟩
    · simp only [List.map_nil, Src.ArrOp.limbVals, Option.some.injEq] at hls
      subst hls
      have hp : Own.Plain.placeNat H (NatRep.natOfLimbs []) = (.lit (.nat 0), H) := by
        simp [Own.Plain.placeNat, NatRep.natOfLimbs, Own.natCellMin]
      rw [hp] at hres
      cases hres
      exact Or.inl ⟨UInt64.ofNat (2 * 0 + 1), mem, bump, addresses, slots, lists, 0,
        wrapOfLimbs_empty hfn mem context, h.congr_external (by funext k; simp [refsIn]), ReservedKept.refl slots,
        natWord_of_lt (by decide), fun _ _ => rfl, ArrKindsPreserved.refl _ _ _,
        trivial, rfl, rfl⟩
    · have hk := LiveArrKind.eq_of_arrCell haA hacA (hkIn l List.mem_cons_self)
      subst hk
      rw [limbVals_of_listRel H hrelA] at hls
      cases hls
      by_cases hsmall : NatRep.natOfLimbs (xs.map UInt64.toNat) < 2 ^ 63
      · have hp : Own.Plain.placeNat H (NatRep.natOfLimbs (xs.map UInt64.toNat)) =
            (.lit (.nat (NatRep.natOfLimbs (xs.map UInt64.toNat))), H) := by
          simp [Own.Plain.placeNat, Own.natCellMin, hsmall]
        rw [hp] at hres
        cases hres
        exact Or.inl ⟨_, mem, bump, addresses, slots, lists, _, wrapOfLimbs_small hfn hacA hsmall,
          h.congr_external (by funext k; simp [refsIn]), ReservedKept.refl slots, natWord_of_lt hsmall, fun _ _ => rfl,
          ArrKindsPreserved.refl _ _ _, trivial, rfl, rfl⟩
      · have hp : Own.Plain.placeNat H (NatRep.natOfLimbs (xs.map UInt64.toNat)) =
            H.alloc .rc (Own.natBody (NatRep.natOfLimbs (xs.map UInt64.toNat))) := by
          simp [Own.Plain.placeNat, Own.natCellMin, hsmall]
        rw [hp] at hres
        cases hres
        have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
        by_cases hroom : trimLen xs xs.length ≤ (ElemKind.packed .w64).maxCap ∧
            AllocRoom bump limit lists (.packed .w64) (trimLen xs xs.length)
        · obtain ⟨b, mem', bump', lists', hret, hleaf, _, hal, _, _, _, hfr, hstep⟩ :=
            wrapOfLimbs_big hfn hf hx h.toArrayAllocator hacA hallocA (by omega) hroom.2
          have hbal0 : Balance H external
              (Own.natBody (NatRep.natOfLimbs (xs.map UInt64.toNat))).fields := fun k => by
            simpa [Own.natBody, refsIn] using hbal k
          have hbal1 := Own.Rc.balance_alloc hbal0
          have hlo := hleaf.cell.shell.cls_lo
          unfold minArrayClass at hlo
          obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_cell_kept
            (external' := fun k => external k + refsIn k
              [(H.alloc .rc (Own.natBody (NatRep.natOfLimbs (xs.map UInt64.toNat)))).1])
            hHok hstep (by omega) hleaf.cell.shell.cls_hi hal (.nat _ rfl _ _ hleaf rfl) hfr
            (fun child hmem => by simp [Own.natBody] at hmem) (fun k => hbal1 k)
          exact Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists', _, hret,
            hready', hkept', placeAddr_new addresses H.size b,
            fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
            h.allocStep_arrKindsPreserved hstep hfr (alloc_keeps_live _), trivial, hfr.readable,
            hfr.writable⟩
        · exact Or.inr ⟨.heap, .inl rfl, fun rest => ⟨_, fun clock =>
            wrapOfLimbs_big_refuses hfn hf hx h.toArrayAllocator hacA (by omega)
              (refused_of_not_can hroom) rest clock⟩⟩
  | [], hargs => nomatch hargs
  | _ :: _ :: _, .cons _ ht => nomatch ht

end IxCC.Rt.Rc.Array
