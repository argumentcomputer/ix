import IxCC.Rt.Rc.Array.Proof.UnifiedLimbs
import IxCC.Rt.Rc.Proof.NoNatCell

/-! # End-to-End Soundness of the Certified Static-Kind RC Array Wrappers (`IxCC.Rt.Rc.Array.Proof.UnifiedOps`)

Proves that every static-kind wrapper procedure in `IxCC.Rt.Rc.Array.Wrappers` refines
`Own.Plain.evalArr` on the unified counted heap `UnifiedAllocatorReady` for all 12/12 `Src.ArrOp`s
and all 5 `ElemKind`s (`.boxed`, `.packed .w8`, `.packed .w16`, `.packed .w32`, `.packed .w64`) via
`arr_wrapper_spec`:
* Boxed wrappers (`wrapEmpty`, `wrapSize`, `wrapGet`, `wrapSet`, `wrapPush`, `wrapPop`,
  `wrapReplicate`, `wrapExtract`, `wrapCopySlice`, `wrapAppend`, plus `wrapOfList`/`wrapToList`);
* Static packed raw-ABI wrappers (`UnifiedPackedOps` + `UnifiedListOps`).
* Every spec preserves `ArrKindsPreserved` across all surviving live cells `< H.size` and establishes
  `ArrResKindOk` on any fresh/reused array result. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (AddressMap valueWord cellAddr storeCount storeCount_frame Slot SlotKind)
open IxCC.X86 (Memory)
open Ops

/-! ## Small Shared Helper Lemmas -/

private theorem bindParams_1 {a : Word} : bindParams {} [0] [a] = some (env1 a) := rfl
private theorem bindParams_2 {a b : Word} : bindParams {} [0, 1] [a, b] = some (env2 a b) := rfl
private theorem bindParams_3 {a b c : Word} :
    bindParams {} [0, 1, 2] [a, b, c] = some (env3 a b c) := rfl
private theorem bindParams_5 {a b c d e : Word} :
    bindParams {} [0, 1, 2, 3, 4] [a, b, c, d, e] = some (env5 a b c d e) := rfl

private theorem listRel_1 {α β : Type} {R : α → β → Prop} {a : α} {ws : List β}
    (h : ListRel R [a] ws) : ∃ w0, ws = [w0] ∧ R a w0 := by
  cases h with | cons h0 ht => cases ht; exact ⟨_, rfl, h0⟩

private theorem listRel_2 {α β : Type} {R : α → β → Prop} {a b : α} {ws : List β}
    (h : ListRel R [a, b] ws) : ∃ w0 w1, ws = [w0, w1] ∧ R a w0 ∧ R b w1 := by
  cases h with | cons h0 ht => cases ht with | cons h1 ht2 => cases ht2; exact ⟨_, _, rfl, h0, h1⟩

private theorem listRel_3 {α β : Type} {R : α → β → Prop} {a b c : α} {ws : List β}
    (h : ListRel R [a, b, c] ws) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧ R a w0 ∧ R b w1 ∧ R c w2 := by
  cases h with
  | cons h0 ht => cases ht with
    | cons h1 ht2 => cases ht2 with
      | cons h2 ht3 => cases ht3; exact ⟨_, _, _, rfl, h0, h1, h2⟩

private theorem listRel_5 {α β : Type} {R : α → β → Prop} {a b c d e : α} {ws : List β}
    (h : ListRel R [a, b, c, d, e] ws) :
    ∃ w0 w1 w2 w3 w4, ws = [w0, w1, w2, w3, w4] ∧ R a w0 ∧ R b w1 ∧ R c w2 ∧ R d w3 ∧ R e w4 := by
  cases h with
  | cons h0 t1 => cases t1 with
    | cons h1 t2 => cases t2 with
      | cons h2 t3 => cases t3 with
        | cons h3 t4 => cases t4 with
          | cons h4 t5 => cases t5; exact ⟨_, _, _, _, _, rfl, h0, h1, h2, h3, h4⟩

private theorem mem_getElem?_of_mem {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ idx : Nat, xs[idx]? = some x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, List.getElem?_eq_getElem hj⟩

private theorem reusedHeap_cell_at {H : Heap nc} {l : Nat} {b : Body} (hl : l < H.size) (k : Nat) :
    (Own.Rc.reusedHeap H l b).cell? k =
      if k = H.size then some (.live 1 .dyn b)
      else if k = l then some .dead
      else H.cell? k := by
  rw [Own.Rc.reusedHeap_cell hl]
  by_cases h1 : k = H.size
  · simp [h1]
  · by_cases h2 : k = l
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h2]

private theorem dynCount_reusedHeap {H : Heap nc} {l : Nat} {b : Body} (hl : l < H.size) (k : Nat) :
    dynCount (Own.Rc.reusedHeap H l b) k =
      if k = H.size then 1
      else if k = l then 0
      else dynCount H k := by
  unfold dynCount
  rw [reusedHeap_cell_at hl k]
  by_cases h1 : k = H.size
  · simp [h1]
  · by_cases h2 : k = l
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem edgeCount_reusedHeap {H : Heap nc} {l : Nat} {body b : Body}
    (hc : H.cell? l = some (.live 1 .dyn body)) (k : Nat) :
    edgeCount (Own.Rc.reusedHeap H l b) k + refsIn k body.fields =
      edgeCount H k + refsIn k b.fields := by
  have hl : l < H.size := Own.Proof.cell?_some hc
  have h1 : Own.Rc.reusedHeap H l b = ((setCell H l .dead).alloc .rc b).2 := rfl
  rw [h1, Own.Rc.edgeCount_alloc]
  have h2 := Own.Rc.edgeCount_free hc k
  omega

private theorem unique_edgeCount_zero {H : Heap nc} {external : Nat → Nat} {l : Nat} {body : Body}
    (hbal : Balance H external []) (hc : H.cell? l = some (.live 1 .dyn body))
    (hext : 1 ≤ external l) :
    edgeCount H l = 0 ∧ external l = 1 := by
  have hb := hbal l
  simp only [dynCount, hc, refsIn, Nat.add_zero] at hb
  omega

private theorem bounded_of_live_field {H : Heap nc} (hHok : HeapOk H) {l refs : Nat} {body : Body}
    (hc : H.cell? l = some (.live refs .dyn body)) {u : RVal} (hu : u ∈ body.fields) :
    Own.Plain.Bounded H.size u := by
  have hl : l < H.size := Own.Proof.cell?_some hc
  cases u with
  | lit _ | ctor0 _ | erased => trivial
  | loc ch =>
    have := (hHok l refs .dyn body hc).2.2.2.2 ch hu
    show ch < H.size; omega

private theorem arrElem_ne_self {H : Heap nc} (hHok : HeapOk H) {l refs : Nat} {body : Body}
    (hc : H.cell? l = some (.live refs .dyn body)) {u : RVal} (hu : u ∈ body.fields) :
    u ≠ .loc l := by
  intro heq; subst heq
  have := (hHok l refs .dyn body hc).2.2.2.2 l hu
  omega

private theorem memFrame_arrElem_write {mem : Memory} {a x : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) {j : Nat} (hj : j < cap) :
    MemFrame mem (mem.write .w64 (elemAddr a .boxed j) x) (CellBytes a cls) := by
  obtain ⟨hja, hjb⟩ := h.shell.elem_toNat hj
  have hfit := h.shell.fit
  have hbw : X86.Width.w64.bytes = ElemKind.boxed.bytes := rfl
  refine (MemFrame.write mem .w64 (elemAddr a .boxed j) x (by rw [hja]; omega)).mono ?_
  intro y hy; unfold Span at hy; rw [hja] at hy
  exact ⟨by omega, by omega⟩

private theorem memFrame_arrSize_write {mem : Memory} {a val : Word} {refs cls cap : Nat}
    {xs : List Word} (h : ArrCell mem a refs cls cap .boxed xs) :
    MemFrame mem (mem.write .w64 (a + 8) val) (CellBytes a cls) := by
  have h8 := h.shell.off8
  have h24 := h.shell.classBytes_ge_24
  have hfit := h.shell.fit
  refine (MemFrame.write mem .w64 (a + 8) val (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
  intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
  exact ⟨by omega, by omega⟩

private theorem refused_of_not_room {bump limit : Word} {lists : Nat → List Word} {n : Nat}
    (hle : n ≤ ElemKind.boxed.maxCap) (hno : ¬ AllocRoom bump limit lists .boxed n) :
    Refused bump limit lists .boxed n := by
  unfold Refused; right; refine ⟨hle, ?_⟩
  unfold AllocRoom at hno
  cases hl : lists (allocClass .boxed n) with
  | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun h => hno (Or.inr h))⟩
  | cons a as => exact absurd (Or.inl (by simp [hl])) hno

private theorem boxed_arr_eq_kind
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {a : RVal} {w : Word} {fs : List RVal}
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hw : valueWord addresses a = some w) (has : a.asArr H = some fs)
    (hk : ∀ l, a = .loc l → LiveArrKind addresses mem l .boxed) :
    (a = .ctor0 (Fir.arrInfo 0) ∧ fs = [] ∧ w = 1 ∧ Cond.holds .tnz .w64 w 1 = true) ∨
    ∃ l refs cap body slot xs,
      a = .loc l ∧ H.cell? l = some (.live refs .dyn body) ∧
      body.ctor = Fir.arrInfo body.fields.length ∧ fs = body.fields ∧
      0 < body.fields.length ∧ slot ∈ slots ∧ slot.kind = .live l ∧
      addresses l = some slot.address ∧ w = slot.address ∧
      Cond.holds .tnz .w64 w 1 = false ∧
      ArrCell mem slot.address refs slot.cls cap .boxed xs ∧
      ListRel (fun u uW => valueWord addresses u = some uW) body.fields xs := by
  rcases arrCell_of_asArr h hHok hc0 hw has with h1 |
    ⟨l, refs, cap, k, body, slot, xs, _, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
  · exact Or.inl h1
  · have hkeq : k = .boxed := LiveArrKind.eq_of_arrCell haA hacA (hk l rfl)
    subst hkeq
    exact Or.inr ⟨l, refs, cap, body, slot, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl,
      heven, hacA, hrelA⟩

private theorem decArr_compose_arrKinds {H H₁ H₂ : Heap nc} {addresses addresses' : AddressMap}
    {mem mem1 mem2 : Memory} {v : RVal}
    (hak1 : ArrKindsPreserved H H₁ addresses addresses' mem mem1)
    (hd2 : dropAll H₁ [v] = some H₂)
    (htag2 : LiveTagPreserved H₂ addresses' mem1 mem2) :
    ArrKindsPreserved H H₂ addresses addresses' mem mem2 := by
  intro l' r' m' b' k' hl' hc2' hk'
  obtain ⟨r1, hc1'⟩ := dropAll_live_of_live hd2 hc2'
  obtain ⟨addr1, ha1, hload1⟩ := hak1 l' r1 m' b' k' hl' hc1' hk'
  exact ⟨addr1, ha1, (htag2 l' r' m' b' addr1 hc2' ha1).trans hload1⟩

private theorem decArr_preserve_newKind {H₂ : Heap nc} {addresses' : AddressMap}
    {mem1 mem2 : Memory} {ext2 : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word} {lNew : Nat} {k : ElemKind}
    (hready2 : UnifiedAllocatorReady H₂ addresses' mem2 ext2 context base bump limit slots lists)
    (hpos : 0 < ext2 lNew)
    (hnew1 : LiveArrKind addresses' mem1 lNew k)
    (htag2 : LiveTagPreserved H₂ addresses' mem1 mem2) :
    LiveArrKind addresses' mem2 lNew k := by
  have hbal2 := hready2.idle.balance lNew
  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
    List.flatten_nil, refsIn, Nat.add_zero] at hbal2
  have hdy : 0 < dynCount H₂ lNew := by omega
  cases hc2 : H₂.cell? lNew with
  | none => simp [dynCount, hc2] at hdy
  | some c => cases c with
    | dead => simp [dynCount, hc2] at hdy
    | live rN mN bN =>
      obtain ⟨addrN, haN, hloadN⟩ := hnew1
      exact ⟨addrN, haN, (htag2 lNew rN mN bN addrN hc2 haN).trans hloadN⟩

private theorem incList_compose_arrKinds {H H₁ H₂ : Heap nc} {addresses addresses' : AddressMap}
    {mem mem0 mem2 : Memory} {fs : List RVal}
    (hHok : HeapOk H) (hinc : Own.Plain.incList H fs = some H₁)
    (htag0 : LiveTagPreserved H₁ addresses mem mem0)
    (hak1 : ArrKindsPreserved H₁ H₂ addresses addresses' mem0 mem2)
    (hlive : ∀ l' r' m' b', l' < H.size → H₂.cell? l' = some (.live r' m' b') →
      ∃ r1 m1 b1, H₁.cell? l' = some (.live r1 m1 b1)) :
    ArrKindsPreserved H H₂ addresses addresses' mem mem2 := by
  obtain ⟨hsz1, _⟩ := incList_cell_exact hinc hHok
  intro l' r' m' b' k' hl' hc2' hk'
  obtain ⟨r1, m1, b1, hc1l⟩ := hlive l' r' m' b' hl' hc2'
  obtain ⟨addr0, ha0, hload0⟩ := hk'
  exact hak1 l' r' m' b' k' (by omega) hc2' ⟨addr0, ha0, (htag0 l' r1 m1 b1 addr0 hc1l ha0).trans hload0⟩

private theorem dec_noop_imm {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists) :
    ∃ mem' slots' lists' c, ReservedKept slots slots' ∧
      UnifiedAllocatorReady H addresses mem' external context base bump limit slots' lists' ∧
      LiveTagPreserved H addresses mem mem' ∧
      mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧
      Returns0 P t.boxed.ops.dec (decArrEnv 1) mem context c mem' := by
  have h' := h.congr_external (external' := fun k => external k + refsIn k [.ctor0 (Fir.arrInfo 0)])
    (by funext k; simp [refsIn])
  obtain ⟨H', mem', slots', lists', c, hkept, hd, hr', hprot, htag, hret⟩ :=
    decArr_release_unified_tags_kept hok.dec h' (valueWord_emptyArr addresses)
  rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at hd
  cases hd
  exact ⟨mem', slots', lists', c, hkept, hr', htag, hprot.readable, hprot.writable, hret⟩

private theorem arrNextExternal_same {external : Nat → Nat} {op : Src.ArrOp} {vs : List RVal}
    {res : RVal} (hc : Own.Plain.consumedVals (Own.Plain.arrSig op).args vs = [])
    (hr : ∀ k, refsIn k (arrResTokens op res) = 0) :
    arrNextExternal external op vs res = external := by
  funext k; simp [arrNextExternal, hc, hr k, refsIn]

/-! ## 1. `wrapEmpty` -/

theorem wrapEmpty_spec {P : Program}
    {fn : FunId} (hfn : P.funcs[fn]? = some wrapEmpty) {k : ElemKind}
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {vs : List RVal} {ws : List Word} {res : RVal}
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (heval : Own.Plain.evalArr H .empty vs = .ok (res, H')) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) k .empty H H' res addresses mem
        (arrNextExternal external .empty vs res) context base bump limit slots := by
  match vs, heval with
  | [c], heval =>
    obtain ⟨w0, rfl, _⟩ := listRel_1 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hnat : (Own.pmodel H).asNat (.val c) with
    | none => simp [hnat] at heval
    | some _ =>
      rw [hnat] at heval
      simp only [Own.pmodel, Own.Plain.pvals, Own.Plain.placeArr,
        Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Option.map_some, Sem.Result.ofOption,
        Sem.Result.ok.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      refine ⟨w0, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_, ?_, ReservedKept.refl slots,
        by simp only [ArrResRel, arrOpRetWidth]; exact valueWord_emptyArr addresses,
        fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem,
        trivial, rfl, rfl⟩⟩
      · exact returns1_of_star (lbl := 0) (env' := env1 w0) hfn rfl rfl (by arg_eval)
          (fun _ => .refl _)
      · exact h.congr_external (arrNextExternal_same rfl (fun _ => by simp [arrResTokens, Own.Plain.arrSig, refsIn])).symm
  | [], heval | _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 2. `wrapSize` -/

theorem wrapSize_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSize t.boxed))
    {k : ElemKind}
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (heval : Own.Plain.evalArr H .size vs = .ok (res, H')) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) k .size H H' res addresses mem
        (arrNextExternal external .size vs res) context base bump limit slots := by
  match vs, heval with
  | [a], heval =>
    obtain ⟨w0, rfl, hw0⟩ := listRel_1 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      rw [hasP] at heval
      simp only [Own.pmodel, Own.Plain.consumedVals, Own.Plain.arrSig, Own.Plain.placeVal, dropAll,
        Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
      simp only [List.length_map]
      have hext : arrNextExternal external .size [a] (.lit (.nat fs.length)) = external :=
        arrNextExternal_same rfl (fun _ => by simp [arrResTokens, Own.Plain.arrSig, refsIn])
      rcases arrCell_of_asArr h hHok (hc0 a List.mem_cons_self) hw0 has with
        ⟨rfl, rfl, rfl, hodd⟩ |
        ⟨l, refs, cap, kCell, body, slot, xs, _, rfl, _, _, rfl, _, _, _, _, rfl, heven, hac, hrelA⟩
      · refine ⟨1, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
          by simpa [ArrResRel, arrOpRetWidth, valueWord] using Rt.Proof.natWord_of_lt (n := 0) (by omega),
          fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
        refine returns1_of_star (lbl := 1) (env' := env1 1) hfn rfl rfl (by arg_eval) (fun rest => ?_)
        exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval) hodd
          (evalArgs_nil _) rfl rfl (.refl _)
      · have hlenEq : body.fields.length = xs.length := listRel_len hrelA
        have hlt63 : xs.length < 2 ^ 63 := by
          have := hac.len_le_maxCap; have := kCell.maxCap_lt; omega
        have hshl : BinOp.eval .shl .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 1) =
            some (UInt64.ofNat (2 * xs.length)) := by
          rw [binOp_shl64 xs.length 1 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq]
          congr 2; omega
        have hor : BinOp.eval .or .w64 (UInt64.ofNat (2 * xs.length)) (UInt64.ofNat 1) =
            some (UInt64.ofNat (2 * xs.length + 1)) := by
          simp only [BinOp.eval, w64_trunc, Option.some.injEq]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_or, u64_toNat_ofNat_lt (by omega), show (UInt64.ofNat 1 : Word).toNat = 1 from rfl,
            u64_toNat_ofNat_lt (by omega)]
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_or, Rt.Proof.testBit_two_mul, Rt.Proof.testBit_two_mul_add_one]
          cases i with
          | zero => simp [Nat.testBit_zero]
          | succ m =>
            have h1 : (1 : Nat).testBit (m + 1) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have : 1 < 2 ^ (m + 1) := Nat.one_lt_two_pow (by omega)
              rw [Nat.div_eq_of_lt this]; rfl
            simp [h1]
        have hvw : ArrResRel addresses (arrOpRetWidth k .size) (.lit (.nat xs.length))
            (UInt64.ofNat (2 * xs.length + 1)) := by
          simp only [ArrResRel, arrOpRetWidth, valueWord]
          exact Rt.Proof.natWord_of_lt hlt63
        have hszR := size_returns (ctx := context) hok.size hac.arrRead
        refine ⟨slot.address, rfl, Or.inl ⟨UInt64.ofNat (2 * xs.length + 1), mem, bump, addresses,
          slots, lists, 1, ?_, h.congr_external hext.symm, ReservedKept.refl slots, by rw [hlenEq]; exact hvw,
          fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
        refine returns1_of_star (lbl := 2)
          (env' := (((env1 slot.address).insert 1 (UInt64.ofNat xs.length)).insert 2
            (UInt64.ofNat (2 * xs.length))).insert 3 (UInt64.ofNat (2 * xs.length + 1)))
          hfn rfl rfl (by arg_eval) (fun rest => ?_)
        refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval) heven
          (evalArgs_nil _) rfl rfl ?_
        refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
          (evalArgs1 (by unfold env1; arg_eval)) hok.size rfl hszR ?_ rfl
        refine star_assign hfn rfl (by body_pos) rfl
          (rhs_bin_eval (by arg_eval) (by arg_eval) hshl) ?_
        exact star_assign hfn rfl (by body_pos) rfl
          (rhs_bin_eval (by arg_eval) (by arg_eval) hor) (.refl _)
  | [], heval | _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 3. `wrapGet` (`.ok` and `.trap`) -/

theorem wrapGet_spec_okN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapGet t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .get vs)
    (heval : Own.Plain.evalArr H .get vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) .boxed .get H H' res addresses mem
        (arrNextExternal external .get vs res) context base bump limit slots := by
  match vs, heval with
  | [a, iv], heval =>
    obtain ⟨w0, w1, rfl, hw0, hw1⟩ := listRel_2 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      cases hnat : (Own.pmodel H).asNat (.val iv) with
      | none => simp [hasP, hnat] at heval
      | some idx =>
        have hivIn : iv.natIn H = some idx := by rw [← Own.PVal.asNat_val]; exact hnat
        obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
        rw [hasP, hnat] at heval
        dsimp only at heval
        cases hget : (fs.map Own.PVal.val)[idx]? with
        | none => simp [hget] at heval
        | some pv =>
          simp only [hget] at heval
          have hlt : idx < fs.length := by
            have := (List.getElem?_eq_some_iff.mp hget).1; simpa using this
          have hpv : pv = .val fs[idx] := by
            rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_map] at hget
            exact (Option.some.inj hget).symm
          subst hpv
          simp only [Own.Plain.consumedVals, Own.Plain.arrSig, Own.Plain.placeVal, dropAll,
            Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          obtain ⟨xi, m, hsub, hror, hm64, hm1, hm2⟩ := natDecode_word h hw1 hivIn
          have hext : arrNextExternal external .get [a, iv] fs[idx] = external :=
            arrNextExternal_same rfl (fun _ => by simp [arrResTokens, Own.Plain.arrSig, refsIn])
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨_, rfl, _, _⟩ |
            ⟨l, refs, cap, body, slot, xs, rfl, _, _, rfl, _, _, _, _, rfl, heven, hac, hrelA⟩
          · cases hlt
          · have hltX : idx < xs.length := by rw [← listRel_len hrelA]; exact hlt
            have hgetR := get_returns (ctx := context) hok.get hac.arrRead hltX
            rw [hm1 (by have := hac.arrRead.len_lt; omega)] at hror
            refine ⟨slot.address, w1, rfl, Or.inl ⟨xs[idx], mem, bump, addresses, slots, lists, 1,
              ?_, h.congr_external hext.symm, ReservedKept.refl slots, listRel_get hrelA idx hlt hltX,
              fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
            refine returns1_of_star (lbl := 2)
              (env' := (((env2 slot.address w1).insert 4 xi).insert 2 (UInt64.ofNat idx)).insert 3 xs[idx])
              hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) heven
              (evalArgs_nil _) rfl rfl ?_
            refine star_assign hfn rfl (by body_pos) rfl
              (rhs_bin_eval (by unfold env2; arg_eval) (by arg_eval) hsub) ?_
            refine star_assign hfn rfl (by body_pos) rfl
              (rhs_bin_eval (by arg_eval) (by arg_eval) hror) ?_
            exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
              (evalArgs2 (by unfold env2; arg_eval) (by arg_eval)) hok.get rfl hgetR (.refl _) rfl
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

theorem wrapGet_spec_trapN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapGet t.boxed))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .get vs)
    (heval : Own.Plain.evalArr H .get vs = .trap) :
    ∃ w0 w1, ws = [w0, w1] ∧ ArrTrapOutcome P fn (env2 w0 w1) mem context := by
  match vs, heval with
  | [a, iv], heval =>
    obtain ⟨w0, w1, rfl, hw0, hw1⟩ := listRel_2 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      cases hnat : (Own.pmodel H).asNat (.val iv) with
      | none => simp [hasP, hnat] at heval
      | some idx =>
        have hivIn : iv.natIn H = some idx := by rw [← Own.PVal.asNat_val]; exact hnat
        obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
        rw [hasP, hnat] at heval
        dsimp only at heval
        cases hget : (fs.map Own.PVal.val)[idx]? with
        | some pv =>
          exfalso
          have hlt : idx < fs.length := by
            have := (List.getElem?_eq_some_iff.mp hget).1; simpa using this
          have hpv : pv = .val fs[idx] := by
            rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_map] at hget
            exact (Option.some.inj hget).symm
          subst hpv
          simp only [hget, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Option.map_some,
            Sem.Result.ofOption] at heval
          cases heval
        | none =>
          have hge : fs.length ≤ idx := by
            have := List.getElem?_eq_none_iff.mp hget; simpa using this
          obtain ⟨xi, m, hsub, hror, hm64, hm1, hm2⟩ := natDecode_word h hw1 hivIn
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨rfl, rfl, rfl, hodd⟩ |
            ⟨l, refs, cap, body, slot, xs, rfl, _, _, rfl, _, _, _, _, rfl, heven, hac, hrelA⟩
          · refine ⟨1, w1, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
            exact Sem.Reaches.star
              (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hodd
                (evalArgs_nil _) rfl rfl (.refl _))
              (reaches_trap_blk hfn rfl rfl rfl)
          · have hgeX : xs.length ≤ m := by
              have hlen := hac.arrRead.len_lt
              have := listRel_len hrelA
              by_cases hi : idx < 2 ^ 63
              · rw [hm1 hi]; omega
              · have := hm2 (by omega); omega
            refine ⟨slot.address, w1, rfl, fun rest => ⟨1, fun clock => ?_⟩⟩
            have hpre : Sem.Star (semStep P)
                (State.mk mem context (Frame.mk fn 0 0 (env2 slot.address w1) [] :: rest)) 0
                (State.mk mem context (Frame.mk fn 2 2
                  (((env2 slot.address w1).insert 4 xi).insert 2 (UInt64.ofNat m)) [] :: rest)) := by
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) heven
                (evalArgs_nil _) rfl rfl ?_
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by unfold env2; arg_eval) (by arg_eval) hsub) ?_
              exact star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by arg_eval) (by arg_eval) hror) (.refl _)
            have hcall := reaches_call (context := context) (lbl := 2) (pos := 2)
              (env := ((env2 slot.address w1).insert 4 xi).insert 2 (UInt64.ofNat m)) (rest := rest)
              (k := clock) hfn rfl (by body_pos) rfl
              (evalArgs2 (by unfold env2; arg_eval) (by arg_eval))
              hok.get rfl (get_traps (ctx := context) hok.get hac.arrRead hgeX hm64 _ clock)
            have hcomb := Sem.Reaches.star hpre hcall
            rwa [show clock + 1 + 0 = clock + 1 by omega] at hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 4. `wrapSet` (`.trap` and `.ok`) -/

theorem wrapSet_spec_trapN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSet t.boxed))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .set vs)
    (heval : Own.Plain.evalArr H .set vs = .trap) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧ ArrTrapOutcome P fn (env3 w0 w1 w2) mem context := by
  match vs, heval with
  | [a, iv, v], heval =>
    obtain ⟨w0, w1, w2, rfl, hw0, hw1, _⟩ := listRel_3 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      cases hnat : (Own.pmodel H).asNat (.val iv) with
      | none => simp [hasP, hnat] at heval
      | some idx =>
        have hivIn : iv.natIn H = some idx := by rw [← Own.PVal.asNat_val]; exact hnat
        obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
        rw [hasP, hnat] at heval
        simp only [List.length_map] at heval
        by_cases hlt : idx < fs.length
        · exfalso
          simp only [hlt, ↓reduceIte, Own.pmodel, ← List.map_set, Own.Plain.pvals_map] at heval
          cases hus : fs.set idx v with
          | nil =>
            have hlen0 : (fs.set idx v).length = 0 := by rw [hus]; rfl
            rw [List.length_set] at hlen0; omega
          | cons u us' =>
            rw [hus] at heval
            unfold Own.Plain.placeArr at heval
            dsimp only at heval
            have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
              intro α o; cases o <;> simp [Sem.Result.ofOption]
            cases hin : Own.Plain.inPlace H .set [a, iv, v] with
            | some p =>
              rw [hin] at heval; dsimp only at heval
              unfold Own.Plain.placeInPlace at heval
              cases hre : reuseCell H p.1 (Own.Plain.arrBody (u :: us')) with
              | none => rw [hre] at heval; cases heval
              | some q => rw [hre] at heval; exact hofOpt heval
            | none =>
              rw [hin] at heval; dsimp only at heval
              unfold Own.Plain.placeCopy at heval
              cases hi : Own.Plain.incList H (u :: us') with
              | none => rw [hi] at heval; cases heval
              | some H₁ => rw [hi] at heval; exact hofOpt heval
        · have hge : fs.length ≤ idx := by omega
          obtain ⟨xi, m, hsub, hror, hm64, hm1, hm2⟩ := natDecode_word h hw1 hivIn
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨rfl, rfl, rfl, hodd⟩ |
            ⟨l, refs, cap, body, slot, xs, rfl, _, _, rfl, _, _, _, _, rfl, heven, hac, hrelA⟩
          · refine ⟨1, w1, w2, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
            exact Sem.Reaches.star
              (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) hodd
                (evalArgs_nil _) rfl rfl (.refl _))
              (reaches_trap_blk hfn rfl rfl rfl)
          · have hgeX : xs.length ≤ m := by
              have hlen := hac.arrRead.len_lt
              have := listRel_len hrelA
              by_cases hi : idx < 2 ^ 63
              · rw [hm1 hi]; omega
              · have := hm2 (by omega); omega
            refine ⟨slot.address, w1, w2, rfl, fun rest => ⟨1, fun clock => ?_⟩⟩
            have hpre : Sem.Star (semStep P)
                (State.mk mem context (Frame.mk fn 0 0 (env3 slot.address w1 w2) [] :: rest)) 0
                (State.mk mem context (Frame.mk fn 2 2
                  (((env3 slot.address w1 w2).insert 6 xi).insert 3 (UInt64.ofNat m)) [] :: rest)) := by
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) heven
                (evalArgs_nil _) rfl rfl ?_
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by unfold env3; arg_eval) (by arg_eval) hsub) ?_
              exact star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by arg_eval) (by arg_eval) hror) (.refl _)
            have hcall := reaches_call (context := context) (lbl := 2) (pos := 2)
              (env := ((env3 slot.address w1 w2).insert 6 xi).insert 3 (UInt64.ofNat m)) (rest := rest)
              (k := clock) hfn rfl (by body_pos) rfl
              (evalArgs3 (by unfold env3; arg_eval) (by arg_eval) (by unfold env3; arg_eval))
              hok.set rfl (set_traps (ctx := context) hok.set hac.arrRead hgeX hm64 _ clock)
            have hcomb := Sem.Reaches.star hpre hcall
            rwa [show clock + 1 + 0 = clock + 1 by omega] at hcomb
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

theorem wrapSet_spec_okN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSet t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .set).args vs) ≤ external k)
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .set vs)
    (heval : Own.Plain.evalArr H .set vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) .boxed .set H H' res addresses mem
        (arrNextExternal external .set vs res) context base bump limit slots := by
  match vs, heval with
  | [a, iv, v], heval =>
    obtain ⟨w0, w1, w2, rfl, hw0, hw1, hw2⟩ := listRel_3 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      cases hnat : (Own.pmodel H).asNat (.val iv) with
      | none => simp [hasP, hnat] at heval
      | some idx =>
        have hivIn : iv.natIn H = some idx := by rw [← Own.PVal.asNat_val]; exact hnat
        obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
        rw [hasP, hnat] at heval
        simp only [List.length_map] at heval
        by_cases hlt : idx < fs.length
        · simp only [hlt, ↓reduceIte, Own.pmodel, ← List.map_set, Own.Plain.pvals_map] at heval
          obtain ⟨xi, m, hsub, hror, hm64, hm1, hm2⟩ := natDecode_word h hw1 hivIn
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨_, rfl, _, _⟩ |
            ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
          · cases hlt
          · have hltX : idx < xs.length := by rw [← listRel_len hrelA]; exact hlt
            rw [hm1 (by have := hacA.arrRead.len_lt; omega)] at hror
            obtain rfl := natIn_lit_of_lt hivIn (by have := hacA.arrRead.len_lt; omega)
            let e2 := ((env3 slotA.address w1 w2).insert 6 xi).insert 3 (UInt64.ofNat idx)
            have hto2 : ∀ rest, Sem.Star (semStep P)
                (State.mk mem context (Frame.mk fn 0 0 (env3 slotA.address w1 w2) [] :: rest)) 0
                (State.mk mem context (Frame.mk fn 2 2 e2 [] :: rest)) := by
              intro rest
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) heven
                (evalArgs_nil _) rfl rfl ?_
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by unfold env3; arg_eval) (by arg_eval) hsub) ?_
              exact star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by arg_eval) (by arg_eval) hror) (.refl _)
            have hcons' : ∀ k, refsIn k [.loc l, v] ≤ external k := by
              simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
            have hvMem : v ∈ [.loc l, .lit (.nat idx), v] := by simp
            let us := bodyA.fields.set idx v
            have husNe : 0 < us.length := by simp [us]; omega
            have husCons : ∃ u0 us', us = u0 :: us' := List.exists_cons_of_ne_nil (by intro e; simp [e] at husNe)
            obtain ⟨u0, us', husEq⟩ := husCons
            have hsetRefs : ∀ k, refsIn k us + refsIn k [bodyA.fields[idx]] =
                refsIn k bodyA.fields + refsIn k [v] := fun k =>
              Own.Plain.refsIn_set k v (List.getElem?_eq_getElem hlt)
            have hrelUs : ListRel (fun u uW => valueWord addresses u = some uW) us (xs.set idx w2) :=
              listRel_set hrelA hw2
            have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := by
              intro u hu
              rcases List.mem_or_eq_of_mem_set hu with hm | heq
              · exact bounded_of_live_field hHok hcA hm
              · rw [heq]; exact hbnd v hvMem
            have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
            have hlLt : l < H.size := Own.Proof.cell?_some hcA
            by_cases huniq : refs = 1
            · -- UNIQUE IN-PLACE `set`
              subst huniq
              have hinp : Own.Plain.inPlace H .set [.loc l, .lit (.nat idx), v] =
                  some (l, [bodyA.fields[idx]]) := by
                simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, List.getElem?_eq_getElem hlt]
              have hplace : Own.Plain.placeInPlace H us l [bodyA.fields[idx]] = .ok (res, H') := by
                have h1 : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := heval
                rw [husEq] at h1
                simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
              unfold Own.Plain.placeInPlace at hplace
              cases hreuse : reuseCell H l (Own.Plain.arrBody us) with
              | none => simp [hreuse] at hplace
              | some p =>
                rcases p with ⟨r1, H₁⟩
                simp only [hreuse] at hplace
                cases hdrop : dropAll H₁ [bodyA.fields[idx]] with
                | none => simp [hdrop, Sem.Result.ofOption] at hplace
                | some H₂ =>
                  simp only [hdrop, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                    Prod.mk.injEq] at hplace
                  obtain ⟨rfl, rfl⟩ := hplace
                  obtain ⟨rfl, hH₁eq⟩ := Own.Rc.reuseCell_of_some hcA hreuse
                  obtain ⟨hedge0, hextL1⟩ := unique_edgeCount_zero h.idle.balance hcA (by
                    have := hcons' l; simp [refsIn] at this; omega)
                  have hvNeL : v ≠ .loc l := by
                    intro heq; subst heq
                    have := hcons' l; simp [refsIn] at this; omega
                  have hnoSelfUs : ∀ u ∈ us, u ≠ .loc l := by
                    intro u hu
                    rcases List.mem_or_eq_of_mem_set hu with hm | rfl
                    · exact arrElem_ne_self hHok hcA hm
                    · exact hvNeL
                  have hflUs : ∀ child, .loc child ∈ us →
                      ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
                    intro child hm
                    have hneL : child ≠ l := fun e => hnoSelfUs (.loc child) hm (by rw [e])
                    have hchLive : ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
                      rcases List.mem_or_eq_of_mem_set hm with hm' | hm'
                      · exact h.idle.fields_live l 1 bodyA child hcA hm'
                      · have hdv := hdup v hvMem; rw [← hm'] at hdv
                        cases hch : H.cell? child with
                        | none => simp [CanDup, dynCount, hch] at hdv
                        | some c => cases c with
                          | dead => simp [CanDup, dynCount, hch] at hdv
                          | live cr cm cb => cases cm with
                            | static => simp [CanDup, dynCount, hch] at hdv
                            | dyn => exact ⟨cr, cb, rfl⟩
                    obtain ⟨cr, cb, hch⟩ := hchLive
                    have hchLt : child < H.size := Own.Proof.cell?_some hch
                    exact ⟨cr, cb, by rw [hH₁eq, reusedHeap_cell_at hlLt child,
                      ite_eq_right (Nat.ne_of_lt hchLt), ite_eq_right hneL]; exact hch⟩
                  let ext1 : Nat → Nat := fun k =>
                    arrNextExternal external .set [.loc l, .lit (.nat idx), v] (.loc H.size) k +
                      refsIn k [bodyA.fields[idx]]
                  have hbal1 : Balance H₁ ext1 [] := by
                    intro k
                    have hb0 := h.idle.balance k
                    simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                      List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
                    rw [hH₁eq, dynCount_reusedHeap hlLt k]
                    have heqE : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k +
                        refsIn k bodyA.fields = edgeCount H k + refsIn k us :=
                      edgeCount_reusedHeap (b := Own.Plain.arrBody us) hcA k
                    have hsr := hsetRefs k
                    have hhc := hcons' k
                    by_cases hk1 : k = H.size
                    · subst hk1
                      have hdz := Own.Rc.dynCount_fresh H
                      rw [hdz] at hb0
                      have hrf : refsIn H.size bodyA.fields = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; subst heq
                        have : H.size < H.size := bounded_of_live_field hHok hcA hu; omega
                      have hru : refsIn H.size us = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; subst heq
                        have : H.size < H.size := hvbUs _ hu; omega
                      have hro : refsIn H.size [bodyA.fields[idx]] = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
                        have hbm := bounded_of_live_field hHok hcA (List.getElem_mem hlt)
                        rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                      have hrl : refsIn H.size [.loc l, v] = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with hu1 | hu2
                        · rw [hu1] at heq; cases heq; omega
                        · rw [hu2] at heq; have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                      simp only [↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                        Own.Plain.arrSig, arrResTokens, hro, hrl, Nat.sub_zero, Nat.add_zero]
                      simp only [refsIn, ↓reduceIte, Nat.add_zero]
                      omega
                    · by_cases hk2 : l = k
                      · subst hk2
                        have hrf : refsIn l bodyA.fields = 0 :=
                          Own.Plain.refsIn_zero_of_avoid (fun u hu => arrElem_ne_self hHok hcA hu)
                        have hru : refsIn l us = 0 :=
                          Own.Plain.refsIn_zero_of_avoid hnoSelfUs
                        have hro : refsIn l [bodyA.fields[idx]] = 0 := by
                          apply Own.Plain.refsIn_zero_of_avoid
                          intro u hu; simp only [List.mem_singleton] at hu; rw [hu]
                          exact arrElem_ne_self hHok hcA (List.getElem_mem hlt)
                        have hne' : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk1 rfl
                        have hcl_l : refsIn l [.loc l, v] = 1 := by simp [refsIn, hvNeL]
                        have hres_l : refsIn l [.loc H.size] = 0 := by simp [refsIn, hne']
                        simp only [hk1, ↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                          Own.Plain.arrSig, arrResTokens, hcl_l, hres_l, hro, Nat.add_zero]
                        omega
                      · have hne1 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk1 rfl
                        have hne2 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk2 rfl
                        have hk2' : ¬ k = l := Ne.symm hk2
                        simp only [hk1, hk2', ↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                          Own.Plain.arrSig, arrResTokens]
                        have hcons_k : refsIn k [v] ≤ external k := by
                          simpa [refsIn, hne2] using hhc
                        have hcl_k : refsIn k [.loc l, v] = refsIn k [v] := by simp [refsIn, hne2]
                        have hres_k : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne1]
                        rw [hcl_k, hres_k, Nat.add_zero]
                        omega
                  obtain ⟨sIdx, hsIdx⟩ := mem_getElem?_of_mem hsmA
                  obtain ⟨hsetRet, hac1⟩ := set_unique_boxed (x := w2) (ctx := context) hok.set hacA hltX
                  have hfr1 := memFrame_arrElem_write (x := w2) hacA (Nat.lt_of_lt_of_le hltX hacA.shell.size_le)
                  have hfr1_8 : MemFrame mem (mem.write .w64 (elemAddr slotA.address .boxed idx) w2)
                      (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                    obtain ⟨hja, hjb⟩ := hacA.shell.elem_toNat (Nat.lt_of_lt_of_le hltX hacA.shell.size_le)
                    have hfit := hacA.shell.fit; have hbw : X86.Width.w64.bytes = ElemKind.boxed.bytes := rfl
                    refine (MemFrame.write mem .w64 (elemAddr slotA.address .boxed idx) w2 (by rw [hja]; omega)).mono ?_
                    intro y hy; unfold Span at hy; rw [hja] at hy; have : arrayPayloadOffset = 24 := rfl; omega
                  obtain ⟨hready1, hprot1⟩ := h.replace_unique_arr hHok hcA trivial husNe hreuse hsIdx hskA haA
                    hac1 hrelUs hvbUs hnoSelfUs hfr1 hflUs hbal1
                  have hlive1 : ∀ l' r' m' b', l' < H.size → H₁.cell? l' = some (.live r' m' b') →
                      ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
                    intro l' r' m' b' hl' hc'
                    rw [hH₁eq, reusedHeap_cell_at hlLt l'] at hc'
                    by_cases heq : l' = l
                    · subst heq; simp [Nat.ne_of_lt hl'] at hc'
                    · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
                  have hak1 := h.unique_inplace_arrKindsPreserved hsmA hskA hfr1_8 hlive1
                  have hnew1 : LiveArrKind (placeAddr addresses H.size slotA.address)
                      (mem.write .w64 (elemAddr slotA.address .boxed idx) w2) H.size .boxed :=
                    LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac1
                  have holdW : valueWord (placeAddr addresses H.size slotA.address) bodyA.fields[idx] =
                      some xs[idx] := by
                    rw [placeAddr_old (bounded_of_live_field hHok hcA (List.getElem_mem hlt))]
                    exact listRel_get hrelA idx hlt hltX
                  obtain ⟨H₂', mem2, slots2, lists2, cd, hkept2, hdrop', hready2, hprot2, htag2, hdecRet⟩ :=
                    decArr_release_unified_tags_kept hok.dec hready1 holdW
                  have hHeq : H₂' = H₂ := Option.some.inj (hdrop'.symm.trans hdrop)
                  subst hHeq
                  have hak2 := decArr_compose_arrKinds hak1 hdrop' htag2
                  have hnew2 : LiveArrKind (placeAddr addresses H.size slotA.address) mem2 H.size .boxed :=
                    decArr_preserve_newKind hready2 (by
                      simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                        ↓reduceIte]
                      omega) hnew1 htag2
                  refine ⟨slotA.address, w1, w2, rfl, Or.inl ⟨slotA.address, mem2, bump,
                    placeAddr addresses H.size slotA.address, slots2, lists2, cd + 2, ?_, hready2, (ReservedKept.set hsIdx (fun hk => by rw [hskA] at hk; cases hk) _).trans hkept2,
                    placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                    hak2, hnew2, hprot2.readable.trans hprot1.readable, hprot2.writable.trans hprot1.writable⟩⟩
                  refine returns1_of_star (lbl := 2)
                    (env' := (e2.insert 4 slotA.address).insert 5 xs[idx])
                    hfn rfl rfl (by arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
                  refine star_call2_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval) (by unfold e2 env3; arg_eval))
                    hok.set rfl hsetRet ?_ (by omega)
                  exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
            · -- SHARED COPYING `set`
              have hsh : 1 < refs := by omega
              have hinp : Own.Plain.inPlace H .set [.loc l, .lit (.nat idx), v] = none := by
                simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, show refs ≠ 1 by omega]
              have hplace : Own.Plain.placeCopy H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := by
                have h1 : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := heval
                rw [husEq] at h1
                simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
              have hresEq : res = .loc H.size := by
                unfold Own.Plain.placeCopy at hplace
                cases hi : Own.Plain.incList H us with
                | none => simp [hi] at hplace
                | some HP =>
                  simp only [hi] at hplace
                  obtain ⟨hszP, _⟩ := incList_cell_exact hi hHok
                  cases hd : dropAll (HP.alloc .rc (Own.Plain.arrBody us)).2
                      (Own.Plain.consumedVals (Own.Plain.arrSig .set).args [.loc l, .lit (.nat idx), v]) with
                  | none => simp [hd, Sem.Result.ofOption] at hplace
                  | some _ =>
                    rw [hd] at hplace
                    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                      Prod.mk.injEq, Own.Heap.alloc] at hplace
                    rw [← hplace.1]; exact congrArg RVal.loc hszP
              subst hresEq
              have hdupF : ∀ u ∈ bodyA.fields, CanDup H u := fun u hu =>
                (h.arr_elems_canDup hHok has u hu).1
              have hnoSelfF : ∀ u ∈ bodyA.fields, u ≠ .loc l := fun u hu =>
                arrElem_ne_self hHok hcA hu
              refine ⟨slotA.address, w1, w2, rfl, ?_⟩
              rcases UnifiedAllocatorReady.incList_or_fails hok.fns.incs hok.fns.inc bodyA.fields xs h
                  hrelA hdupF with
                ⟨H₁, mem0, hinc1, hall1, h1, hprot0⟩ |
                ⟨pre, z, suf, memF, hsplit, hpre, hptrPre, _, hcbPre, hfail⟩
              · have hptrF := h.listRel_hptr hrelA hdupF
                have ⟨hAlAp, hCbAp⟩ := h.listRel_countWords_apart hrelA hdupF
                have htag0 := h.incAll_liveTagPreserved hrelA hdupF hall1 hHok hinc1
                by_cases hroom : AllocRoom bump limit lists .boxed xs.length
                · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
                  obtain ⟨b, mem2, bump', lists', hsetRet, hcb, hca', halloc', _, _, _, _, hpost, hstep⟩ :=
                    set_shared_boxed_step (x := w2) hok.set hok.fns h.toArrayAllocator hacA hsh hallocA hltX hroom
                      hall1 hptrF (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfF y hy⟩)
                  obtain ⟨hsz1, hc1⟩ := incList_cell_exact hinc1 hHok
                  have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok hinc1).1
                  have hlNoSelf : refsIn l bodyA.fields = 0 :=
                    Own.Plain.refsIn_zero_of_avoid hnoSelfF
                  have hc1A : H₁.cell? l = some (.live refs .dyn bodyA) := by
                    rw [hc1 l, hcA]; simp [hlNoSelf]
                  have hflUs1 : ∀ child, .loc child ∈ us →
                      ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
                    intro child hm
                    have hch0 : ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
                      rcases List.mem_or_eq_of_mem_set hm with hm' | hm'
                      · exact h.idle.fields_live l refs bodyA child hcA hm'
                      · have hdv := hdup v hvMem; rw [← hm'] at hdv
                        cases hch : H.cell? child with
                        | none => simp [CanDup, dynCount, hch] at hdv
                        | some c => cases c with
                          | dead => simp [CanDup, dynCount, hch] at hdv
                          | live cr cm cb => cases cm with
                            | static => simp [CanDup, dynCount, hch] at hdv
                            | dyn => exact ⟨cr, cb, rfl⟩
                    obtain ⟨cr, cb, hch⟩ := hch0
                    exact ⟨cr + refsIn child bodyA.fields, cb, by rw [hc1 child, hch]⟩
                  let Hw := setCell (H₁.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA)
                  let extW : Nat → Nat := fun k =>
                    arrNextExternal external .set [.loc l, .lit (.nat idx), v] (.loc H.size) k +
                      refsIn k [bodyA.fields[idx]]
                  have hbalW : Balance Hw extW [] := by
                    intro k
                    have hb1 := h1.idle.balance k
                    simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                      List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
                    have hl1Lt : l < (H₁.alloc .rc (Own.Plain.arrBody us)).2.size := by
                      rw [Own.Proof.alloc_size, hsz1]; omega
                    have hhc := hcons' k
                    have hsr := hsetRefs k
                    have hdynW : dynCount Hw k =
                        if k = H.size then 1
                        else if l = k then refs - 1
                        else dynCount H₁ k := by
                      unfold Hw dynCount
                      rw [Own.Rc.setCell_cell _ l _ hl1Lt k]
                      by_cases hlk : l = k
                      · subst hlk; simp [Nat.ne_of_lt hlLt]
                      · simp only [hlk, ↓reduceIte]
                        by_cases hk : k = H.size
                        · subst hk; simp only [↓reduceIte]
                          rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]
                          rfl
                        · simp only [hk, ↓reduceIte]
                          by_cases hlt' : k < H.size
                          · rw [(Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega)]
                          · have hNone : H₁.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                            rw [alloc_cell_none (by omega), hNone]
                    have hedgeW : edgeCount Hw k = edgeCount H₁ k + refsIn k us := by
                      unfold Hw
                      have hcAllocL : (H₁.alloc .rc (Own.Plain.arrBody us)).2.cell? l =
                          some (.live refs .dyn bodyA) := by
                        rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l (by omega), hc1A]
                      rw [Own.Rc.edgeCount_set_count hcAllocL k, Own.Rc.edgeCount_alloc]
                      rfl
                    rw [hdynW, hedgeW]
                    by_cases hk : k = H.size
                    · subst hk
                      have hdz : dynCount H₁ H.size = 0 := by rw [← hsz1]; exact Own.Rc.dynCount_fresh H₁
                      rw [hdz] at hb1
                      have hru : refsIn H.size us = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; subst heq; have : H.size < H.size := hvbUs _ hu; omega
                      have hro : refsIn H.size [bodyA.fields[idx]] = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
                        have hbm := bounded_of_live_field hHok hcA (List.getElem_mem hlt)
                        rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                      have hrl : refsIn H.size [.loc l, v] = 0 := by
                        apply Own.Plain.refsIn_zero_of_avoid
                        intro u hu heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with hu1 | hu2
                        · rw [hu1] at heq; cases heq; omega
                        · rw [hu2] at heq; have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                      simp only [↓reduceIte, extW, arrNextExternal, Own.Plain.consumedVals,
                        Own.Plain.arrSig, arrResTokens, hru, hro, hrl, Nat.sub_zero, Nat.add_zero]
                      simp only [refsIn, ↓reduceIte, Nat.add_zero]
                      omega
                    · by_cases hlk : l = k
                      · subst hlk
                        have hd1l : dynCount H₁ l = refs := by simp [dynCount, hc1A]
                        rw [hd1l, hlNoSelf, Nat.add_zero] at hb1
                        have hne' : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk rfl
                        have hro : refsIn l [bodyA.fields[idx]] = 0 := by
                          apply Own.Plain.refsIn_zero_of_avoid
                          intro u hu; simp only [List.mem_singleton] at hu; rw [hu]
                          exact arrElem_ne_self hHok hcA (List.getElem_mem hlt)
                        have hcl_l : refsIn l [.loc l, v] = 1 + refsIn l [v] := by simp [refsIn]
                        have hres_l : refsIn l [.loc H.size] = 0 := by simp [refsIn, hne']
                        rw [hro, hlNoSelf, Nat.add_zero, Nat.zero_add] at hsr
                        simp only [hk, ↓reduceIte, extW, arrNextExternal, Own.Plain.consumedVals,
                          Own.Plain.arrSig, arrResTokens, hro, hcl_l, hres_l, Nat.add_zero]
                        rw [hcl_l] at hhc
                        omega
                      · have hne1 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
                        have hne2 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
                        have hcl_k : refsIn k [.loc l, v] = refsIn k [v] := by simp [refsIn, hne2]
                        have hres_k : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne1]
                        rw [hcl_k] at hhc
                        simp only [hk, hlk, ↓reduceIte, extW, arrNextExternal, Own.Plain.consumedVals,
                          Own.Plain.arrSig, arrResTokens, hcl_k, hres_k, Nat.add_zero]
                        omega
                  obtain ⟨slotsW, hkeptW, hreadyW⟩ := h1.install_fresh_arr_dec_kept hHok1 trivial hc1A hsh haA hca'
                    ⟨hctorA, hneA, hrelA⟩ trivial husNe hstep halloc' hcb hrelUs
                    (by simpa [hsz1] using hvbUs) hpost hflUs1 hbalW
                  have hliveW : ∀ l' r' m' b', l' < H₁.size → Hw.cell? l' = some (.live r' m' b') →
                      ∃ r0 m0 b0, H₁.cell? l' = some (.live r0 m0 b0) := by
                    intro l' r' m' b' hl' hc'
                    have hhl : l < (H₁.alloc .rc (Own.Plain.arrBody us)).2.size := by rw [Own.Proof.alloc_size]; omega
                    unfold Hw at hc'; rw [Own.Rc.setCell_cell _ l (.live (refs - 1) .dyn bodyA) hhl l'] at hc'
                    by_cases hll : l = l'
                    · subst hll; exact ⟨refs, .dyn, bodyA, hc1A⟩
                    · simp only [hll, ↓reduceIte] at hc'
                      rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩
                  have hakW1 := h1.allocStep_dec_arrKindsPreserved hsmA hstep hpost hliveW
                  rw [hsz1] at hreadyW hakW1
                  have hakW := incList_compose_arrKinds hHok hinc1 htag0 hakW1
                    (fun l' r' m' b' hl' hc' => hliveW l' r' m' b' (by omega) hc')
                  have hnewW : LiveArrKind (placeAddr addresses H.size b) mem2 H.size .boxed :=
                    LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
                  have holdW : valueWord (placeAddr addresses H.size b) bodyA.fields[idx] = some xs[idx] := by
                    rw [placeAddr_old (bounded_of_live_field hHok hcA (List.getElem_mem hlt))]
                    exact listRel_get hrelA idx hlt hltX
                  obtain ⟨H₂, mem3, slots3, lists3, cd, hkept3, hdropOld, hready3, hprot3, htag3, hdecRet⟩ :=
                    decArr_release_unified_tags_kept hok.dec hreadyW holdW
                  have hHeq : H₂ = H' := set_shared_heap_eq hHok hcA hsh hlt hinc1 hdropOld hplace
                  subst hHeq
                  have hak3 := decArr_compose_arrKinds hakW hdropOld htag3
                  have hnew3 : LiveArrKind (placeAddr addresses H.size b) mem3 H.size .boxed :=
                    decArr_preserve_newKind hready3 (by
                      simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                        ↓reduceIte]
                      omega) hnewW htag3
                  refine Or.inl ⟨b, mem3, bump', placeAddr addresses H.size b, slots3, lists3,
                    (3 * xs.length + 6) + 1 + (cd + 1), ?_, hready3, hkeptW.trans hkept3, placeAddr_new _ _ _,
                    fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                    hak3, hnew3,
                    hprot3.readable.trans (hpost.readable.trans hprot0.readable),
                    hprot3.writable.trans (hpost.writable.trans hprot0.writable)⟩
                  refine returns1_of_star (lbl := 2)
                    (env' := (e2.insert 4 b).insert 5 xs[idx])
                    hfn rfl rfl (by arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
                  refine star_call2_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval) (by unfold e2 env3; arg_eval))
                    hok.set rfl hsetRet ?_ (by omega)
                  exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
                · -- Arena refused!
                  refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨2 * xs.length + 5, fun clock => ?_⟩)
                  have href := refused_of_not_room hacA.len_le_maxCap hroom
                  have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
                    (reaches_call hfn rfl (by body_pos) rfl
                      (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval) (by unfold e2 env3; arg_eval))
                      hok.set rfl
                      (set_shared_boxed_refuses hok.set hok.fns h.toArrayAllocator hacA hsh hltX href
                        hall1 hptrF (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfF y hy⟩) _ clock))
                  simpa [Nat.add_assoc] using hcomb
              · -- Saturation during `Ops.incs`!
                refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨2 * pre.length + 3, fun clock => ?_⟩)
                have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
                  (reaches_call hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval) (by unfold e2 env3; arg_eval))
                    hok.set rfl
                    (set_shared_boxed_inc_fails hok.set hok.fns hacA hsh hltX hsplit hpre hptrPre
                      (hcbPre slotA l hsmA hskA hnoSelfF) hfail _ clock))
                simpa [Nat.add_assoc] using hcomb
        · simp [hlt] at heval
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 5. `wrapPush` -/

theorem wrapPush_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapPush t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .push).args vs) ≤ external k)
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .push vs)
    (heval : Own.Plain.evalArr H .push vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) .boxed .push H H' res addresses mem
        (arrNextExternal external .push vs res) context base bump limit slots := by
  match vs, heval with
  | [a, v], heval =>
    obtain ⟨w0, w1, rfl, hw0, hw1⟩ := listRel_2 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
      rw [hasP] at heval
      simp only [Own.pmodel] at heval
      have hmapApp : fs.map Own.PVal.val ++ [Own.PVal.val v] = (fs ++ [v]).map Own.PVal.val := by
        simp
      rw [hmapApp, Own.Plain.pvals_map] at heval
      let us := fs ++ [v]
      have husNe : 0 < us.length := by simp [us]
      have hcons' : ∀ k, refsIn k [a, v] ≤ external k := by
        simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
      have hvMem : v ∈ [a, v] := by simp
      rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
        ⟨rfl, rfl, rfl, hodd⟩ |
        ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
      · -- EMPTY `a` → block 1: allocate fresh capacity-1 boxed cell holding `[v]`
        refine ⟨1, w1, rfl, ?_⟩
        have hplace : Own.Plain.placeCopy H .push [.ctor0 (Fir.arrInfo 0), v] [v] = .ok (res, H') := by
          simpa [Own.Plain.placeArr, Own.Plain.inPlace] using heval
        unfold Own.Plain.placeCopy at hplace
        cases hi : Own.Plain.incList H [v] with
        | none => simp [hi] at hplace
        | some H₁ =>
          simp only [hi, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
          rw [dropAll_nonloc_cons (fun _ hc => by cases hc)] at hplace
          have hhi' : Own.Plain.incList H ([] ++ [v]) = some H₁ := by simpa using hi
          rw [dropAll_cancel_inc_alloc (rest := []) hHok rfl (by simpa using hi)] at hplace
          simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨hsz1, _⟩ := incList_cell_exact hi hHok
          obtain ⟨rfl, rfl⟩ := hplace
          have hresEq : (H₁.alloc .rc (Own.Plain.arrBody [v])).1 = .loc H.size := by
            simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
          rw [hresEq]
          have h1cap : 1 ≤ ElemKind.boxed.maxCap := by decide
          have hto1 : ∀ rest, Sem.Star (semStep P)
              (State.mk mem context (Frame.mk fn 0 0 (env2 1 w1) [] :: rest)) 0
              (State.mk mem context (Frame.mk fn 1 0 (env2 1 w1) [] :: rest)) := fun rest =>
            star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hodd
              (evalArgs_nil _) rfl rfl (.refl _)
          by_cases hroom : AllocRoom bump limit lists .boxed 1
          · obtain ⟨b, m1, bump', lists', hallocRet, hD⟩ :=
              alloc_returns hok.fns.alloc hok.fns.classFor hok.fns.classWords h.toArrayAllocator h1cap hroom
            have hcap1 : 0 < ElemKind.boxed.capOfClass (allocClass .boxed 1) :=
              Nat.lt_of_lt_of_le (by omega) (allocClass_spec .boxed h1cap).2.2
            obtain ⟨hwElem, hwSz, _⟩ := hD.cell.push_writes hcap1 w1
            have hcb := hD.cell.pushElem hcap1 (ElemKind.boxed_fits w1)
            simp only [List.nil_append, List.length_nil, Nat.zero_add] at hwElem hwSz hcb
            have h24 : elemAddr b .boxed 0 = b + 24 := by unfold elemAddr arrayPayloadOffset; simp
            rw [h24] at hwElem hwSz hcb
            let m2 := m1.write .w64 (b + 24) w1
            let m3 := m2.write .w64 (b + 8) 1
            have hfr1 := memFrame_arrElem_write (x := w1) hD.cell hcap1
            rw [h24] at hfr1
            have hfr2 : MemFrame m2 m3 (CellBytes b (allocClass .boxed 1)) := by
              have h8 := hD.cell.shell.off8; have h24' := hD.cell.shell.classBytes_ge_24; have hfit := hD.cell.shell.fit
              refine (MemFrame.write m2 .w64 (b + 8) 1 (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
              intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩
            have hpost : MemFrame mem m3 (fun y => AllocBytes context lists y ∨ CellBytes b (allocClass .boxed 1) y) :=
              hD.frame.trans ((hfr1.trans hfr2).mono (fun _ hy => Or.inr hy))
            have hal3 : ArrayAllocator m3 context base bump' limit lists' :=
              hD.alloc.frame (hfr1.trans hfr2) (fun y hy => hD.allocated.not_allocBytes hD.alloc y hy.1 hy.2)
            have hfl1 : ∀ child, .loc child ∈ [v] → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
              intro child hm; rw [List.mem_singleton] at hm
              have hdv := hdup v hvMem; rw [← hm] at hdv
              cases hch : H.cell? child with
              | none => simp [CanDup, dynCount, hch] at hdv
              | some c => cases c with
                | dead => simp [CanDup, dynCount, hch] at hdv
                | live cr cm cb => cases cm with
                  | static => simp [CanDup, dynCount, hch] at hdv
                  | dyn => exact ⟨cr, cb, rfl⟩
            have hbal' : Balance (H.alloc .rc (Own.Plain.arrBody [v])).2
                (arrNextExternal external .push [.ctor0 (Fir.arrInfo 0), v] (.loc H.size)) [] := by
              intro k; have hb0 := h.idle.balance k
              simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
              rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
              have hhc := hcons' k
              by_cases hk : k = H.size
              · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0
                have hrv : refsIn H.size [v] = 0 := by
                  apply Own.Plain.refsIn_zero_of_avoid
                  intro u hu heq; rw [List.mem_singleton] at hu; rw [hu] at heq
                  have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                have hcl : refsIn H.size [.ctor0 (Fir.arrInfo 0), v] = 0 := by simpa [refsIn] using hrv
                simp only [↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                  arrResTokens, Own.Plain.arrBody, hrv, hcl, Nat.sub_zero]
                simp only [refsIn, ↓reduceIte, Nat.add_zero]; omega
              · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
                have hcl : refsIn k [.ctor0 (Fir.arrInfo 0), v] = refsIn k [v] := by simp [refsIn]
                have hres : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne']
                rw [hcl] at hhc
                simp only [hk, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                  arrResTokens, Own.Plain.arrBody, hcl, hres, Nat.add_zero]; omega
            obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial (by simp) hD.step hal3 hcb
              (.cons hw1 .nil) (fun u hu => by rw [List.mem_singleton] at hu; rw [hu]; exact hbnd v hvMem)
              hpost hfl1 hbal'
            have hak' := h.allocStep_arrKindsPreserved (H' := (H.alloc .rc (Own.Plain.arrBody [v])).2)
              hD.step hpost (fun l' r' m' b' hl' hc' => by
                rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
            have hnewKind : LiveArrKind (placeAddr addresses H.size b) m3 H.size .boxed :=
              LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
            refine Or.inl ⟨b, m3, bump', placeAddr addresses H.size b, slots', lists', 3, ?_, hready', hkept',
              placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
              hak', hnewKind, hpost.readable, hpost.writable⟩
            refine returns1_of_star (lbl := 1) (env' := (env2 1 w1).insert 2 b) hfn rfl rfl (by arg_eval)
              (fun rest => star_trans0 (hto1 rest) ?_)
            refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
              hok.fns.alloc rfl hallocRet ?_ rfl
            refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval (off := 24) (by env_lookup))
              (by unfold env2; arg_eval) hwElem ?_
            exact star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup))
              (by arg_eval) hwSz (.refl _)
          · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨3, fun clock => ?_⟩)
            have href := refused_of_not_room h1cap hroom
            have := Sem.Reaches.star (c := 0) (hto1 rest)
              (reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
                hok.fns.alloc rfl
                (alloc_refuses hok.fns.alloc hok.fns.classFor hok.fns.classWords h.toArrayAllocator
                  (by decide) href _ clock))
            simpa [Nat.add_assoc] using this
      · -- NON-EMPTY `a` → block 2 (`t.boxed.push`)
        refine ⟨slotA.address, w1, rfl, ?_⟩
        have hto2 : ∀ rest, Sem.Star (semStep P)
            (State.mk mem context (Frame.mk fn 0 0 (env2 slotA.address w1) [] :: rest)) 0
            (State.mk mem context (Frame.mk fn 2 0 (env2 slotA.address w1) [] :: rest)) := fun rest =>
          star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) heven
            (evalArgs_nil _) rfl rfl (.refl _)
        have hrelUs : ListRel (fun u uW => valueWord addresses u = some uW) us (xs ++ [w1]) :=
          listRel_append hrelA (.cons hw1 .nil)
        have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := by
          intro u hu
          rcases List.mem_append.mp hu with hm | hm
          · exact bounded_of_live_field hHok hcA hm
          · simp only [List.mem_singleton] at hm; rw [hm]; exact hbnd v hvMem
        have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
        have hlLt : l < H.size := Own.Proof.cell?_some hcA
        have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
        by_cases huniq : refs = 1
        · -- UNIQUE `push` (room or grow)
          subst huniq
          have hinp : Own.Plain.inPlace H .push [.loc l, v] = some (l, []) := by
            simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA]
          have hplace : Own.Plain.placeInPlace H us l [] = .ok (res, H') := by
            have h1 : Own.Plain.placeArr H .push [.loc l, v] us = .ok (res, H') := heval
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; rw [e] at husNe; simp at husNe)
            rw [husEq] at h1
            simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
          unfold Own.Plain.placeInPlace at hplace
          cases hreuse : reuseCell H l (Own.Plain.arrBody us) with
          | none => simp [hreuse] at hplace
          | some p =>
            rcases p with ⟨r1, H₁⟩
            simp only [hreuse, dropAll, Option.map_some, Sem.Result.ofOption,
              Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            obtain ⟨rfl, hH₁eq⟩ := Own.Rc.reuseCell_of_some hcA hreuse
            obtain ⟨hedge0, hextL1⟩ := unique_edgeCount_zero h.idle.balance hcA (by
              have := hcons' l; simp [refsIn] at this; omega)
            have hvNeL : v ≠ .loc l := by
              intro heq; subst heq
              have := hcons' l; simp [refsIn] at this; omega
            have hnoSelfUs : ∀ u ∈ us, u ≠ .loc l := by
              intro u hu
              rcases List.mem_append.mp hu with hm | hm
              · exact arrElem_ne_self hHok hcA hm
              · simp only [List.mem_singleton] at hm; subst hm; exact hvNeL
            have hflUs : ∀ child, .loc child ∈ us →
                ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
              intro child hm
              have hneL : child ≠ l := fun e => hnoSelfUs (.loc child) hm (by rw [e])
              have hchLive : ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
                rcases List.mem_append.mp hm with hm' | hm'
                · exact h.idle.fields_live l 1 bodyA child hcA hm'
                · simp only [List.mem_singleton] at hm'
                  have hdv := hdup v hvMem; rw [← hm'] at hdv
                  cases hch : H.cell? child with
                  | none => simp [CanDup, dynCount, hch] at hdv
                  | some c => cases c with
                    | dead => simp [CanDup, dynCount, hch] at hdv
                    | live cr cm cb => cases cm with
                      | static => simp [CanDup, dynCount, hch] at hdv
                      | dyn => exact ⟨cr, cb, rfl⟩
              obtain ⟨cr, cb, hch⟩ := hchLive
              have hchLt : child < H.size := Own.Proof.cell?_some hch
              exact ⟨cr, cb, by rw [hH₁eq, reusedHeap_cell_at hlLt child,
                ite_eq_right (Nat.ne_of_lt hchLt), ite_eq_right hneL]; exact hch⟩
            have hbal1 : Balance H₁ (arrNextExternal external .push [.loc l, v] (.loc H.size)) [] := by
              intro k
              have hb0 := h.idle.balance k
              simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
              rw [hH₁eq, dynCount_reusedHeap hlLt k]
              have heqE : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k +
                  refsIn k bodyA.fields = edgeCount H k + refsIn k us :=
                edgeCount_reusedHeap (b := Own.Plain.arrBody us) hcA k
              have hhc := hcons' k
              have happ : refsIn k us = refsIn k bodyA.fields + refsIn k [v] := Own.Rc.refsIn_append _ _ _
              by_cases hk1 : k = H.size
              · subst hk1
                have hdz := Own.Rc.dynCount_fresh H; rw [hdz] at hb0
                have hrf : refsIn H.size bodyA.fields = 0 := by
                  apply Own.Plain.refsIn_zero_of_avoid
                  intro u hu heq; subst heq
                  have : H.size < H.size := bounded_of_live_field hHok hcA hu; omega
                have hrv : refsIn H.size [v] = 0 := by
                  apply Own.Plain.refsIn_zero_of_avoid
                  intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
                  have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                have hrl : refsIn H.size [.loc l, v] = 0 := by
                  rw [show refsIn H.size [.loc l, v] = refsIn H.size [v] from by
                    simp [refsIn, show l ≠ H.size by omega]]
                  exact hrv
                simp only [↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                  arrResTokens, hrl, Nat.sub_zero]
                simp only [refsIn, ↓reduceIte, Nat.add_zero]
                omega
              · by_cases hk2 : l = k
                · subst hk2
                  have hrf : refsIn l bodyA.fields = 0 :=
                    Own.Plain.refsIn_zero_of_avoid (fun u hu => arrElem_ne_self hHok hcA hu)
                  have hrvl : refsIn l [v] = 0 := by simp [refsIn, hvNeL]
                  have hne' : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk1 rfl
                  simp only [hk1, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                    Own.Plain.arrSig, arrResTokens, refsIn, hne', hvNeL]
                  omega
                · have hne1 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk1 rfl
                  have hne2 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk2 rfl
                  have hk2' : ¬ k = l := Ne.symm hk2
                  have hcl_k : refsIn k [.loc l, v] = refsIn k [v] := by simp [refsIn, hne2]
                  have hres_k : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne1]
                  rw [hcl_k] at hhc
                  simp only [hk1, hk2', ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                    Own.Plain.arrSig, arrResTokens, hcl_k, hres_k, Nat.add_zero]
                  omega
            by_cases hroom : xs.length < cap
            · -- Subcase A: Unique with room!
              obtain ⟨sIdx, hsIdx⟩ := mem_getElem?_of_mem hsmA
              obtain ⟨hpushRet, hac1⟩ := push_unique_room (x := w1) (ctx := context) hok.push hacA hroom
                (ElemKind.boxed_fits w1)
              have hfr1 := memFrame_arrElem_write (x := w1) hacA hroom
              have hfr2 : MemFrame (mem.write .w64 (elemAddr slotA.address .boxed xs.length) w1)
                  ((mem.write .w64 (elemAddr slotA.address .boxed xs.length) w1).write .w64
                    (slotA.address + 8) (UInt64.ofNat (xs.length + 1))) (CellBytes slotA.address slotA.cls) := by
                have h8 := hacA.shell.off8
                have h24 := hacA.shell.classBytes_ge_24
                have hfit := hacA.shell.fit
                refine (MemFrame.write _ .w64 (slotA.address + 8) _
                  (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
                intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
                exact ⟨by omega, by omega⟩
              have hfr8 : MemFrame mem ((mem.write .w64 (elemAddr slotA.address .boxed xs.length) w1).write .w64
                  (slotA.address + 8) (UInt64.ofNat (xs.length + 1)))
                  (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                obtain ⟨hja, hjb⟩ := hacA.shell.elem_toNat hroom
                have hfit := hacA.shell.fit; have h24 := hacA.shell.classBytes_ge_24
                have hbw : X86.Width.w64.bytes = ElemKind.boxed.bytes := rfl
                refine ((MemFrame.write mem .w64 (elemAddr slotA.address .boxed xs.length) w1
                  (by rw [hja]; omega)).mono (fun y hy => by
                    unfold Span at hy; rw [hja] at hy; have : arrayPayloadOffset = 24 := rfl; omega)).trans
                  ((MemFrame.write _ .w64 (slotA.address + 8) _
                    (by rw [hacA.shell.off8]; simp [X86.Width.bytes]; omega)).mono (fun y hy => by
                      unfold Span at hy; rw [hacA.shell.off8] at hy; simp [X86.Width.bytes] at hy; omega))
              obtain ⟨hready1, hprot1⟩ := h.replace_unique_arr hHok hcA trivial husNe hreuse hsIdx hskA haA
                hac1 hrelUs hvbUs hnoSelfUs (hfr1.trans hfr2) hflUs hbal1
              have hlive1 : ∀ l' r' m' b', l' < H.size → H₁.cell? l' = some (.live r' m' b') →
                  ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
                intro l' r' m' b' hl' hc'
                rw [hH₁eq, reusedHeap_cell_at hlLt l'] at hc'
                by_cases heq : l' = l
                · subst heq; simp [Nat.ne_of_lt hl'] at hc'
                · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
              have hak1 := h.unique_inplace_arrKindsPreserved hsmA hskA hfr8 hlive1
              have hnew1 : LiveArrKind (placeAddr addresses H.size slotA.address) _ H.size .boxed :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac1
              refine Or.inl ⟨slotA.address, _, bump, placeAddr addresses H.size slotA.address, _, lists, 1,
                ?_, hready1, (ReservedKept.set hsIdx (fun hk => by rw [hskA] at hk; cases hk) _), placeAddr_new _ _ _,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak1, hnew1,
                hprot1.readable, hprot1.writable⟩
              refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address w1).insert 3 slotA.address)
                hfn rfl rfl (by arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval)) hok.push rfl
                hpushRet (.refl _) rfl
            · -- Subcase B: Unique and full (`xs.length = cap`) -> grow or refuse!
              have hcapEq : cap = xs.length := by have := hacA.shell.size_le; omega
              subst hcapEq
              by_cases hcan : xs.length < ElemKind.boxed.maxCap ∧
                  AllocRoom bump limit lists .boxed (growCap .boxed xs.length)
              · obtain ⟨hltCap, hgrowRoom⟩ := hcan
                have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
                obtain ⟨b, mem', bump', lists', hpushRet, hcb, halloc', _, hkeep, hfr, hstep⟩ :=
                  push_grow_step hok.push hok.fns h.toArrayAllocator hacA hallocA hltCap
                    (ElemKind.boxed_fits w1) hgrowRoom
                simp only [copyCharges_boxed] at hpushRet
                obtain ⟨slots', hkept', hready'⟩ := h.grow_unique_arr_kept hHok hcA hsmA hskA haA trivial husNe hreuse
                  hstep halloc' hcb hrelUs hvbUs hfr hflUs hbal1
                have hak' : ArrKindsPreserved H H₁ addresses (placeAddr addresses H.size b) mem mem' := by
                  rw [hH₁eq]
                  exact h.grow_unique_arrKindsPreserved (newBody := Own.Plain.arrBody us)
                    hsmA hskA hlLt hstep halloc' hkeep hfr
                have hnew' : LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed :=
                  LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
                refine Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots',
                  pushFree lists' slotA.cls slotA.address, xs.length + 5, ?_, hready', hkept',
                  placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                  hak', hnew', hfr.readable, hfr.writable⟩
                refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address w1).insert 3 b)
                  hfn rfl rfl (by arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval)) hok.push rfl
                  hpushRet (.refl _) (by omega)
              · -- Refused!
                have href : Refused bump limit lists .boxed (growCap .boxed xs.length) := by
                  by_cases hltCap : xs.length < ElemKind.boxed.maxCap
                  · exact refused_of_not_room (growCap_spec .boxed hltCap).2 (fun hr => hcan ⟨hltCap, hr⟩)
                  · have hle := hacA.len_le_maxCap
                    have heq : xs.length = ElemKind.boxed.maxCap := by omega
                    left; unfold growCap; rw [heq]
                    have hmc : 0 < ElemKind.boxed.maxCap := by
                      unfold ElemKind.maxCap maxWordCap arrayHeaderWords
                      rw [IxCC.Rt.Rc.maxCellWords_eq]; decide
                    split <;> omega
                refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨4, fun clock => ?_⟩)
                have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
                  (reaches_call hfn rfl (by body_pos) rfl
                    (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval)) hok.push rfl
                    (push_grow_refuses hok.push hok.fns h.toArrayAllocator hacA href _ clock))
                simpa [Nat.add_assoc] using hcomb
        · -- SHARED COPYING `push`
          have hsh : 1 < refs := by omega
          have hinp : Own.Plain.inPlace H .push [.loc l, v] = none := by
            simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, show refs ≠ 1 by omega]
          have hplace : Own.Plain.placeCopy H .push [.loc l, v] us = .ok (res, H') := by
            have h1 : Own.Plain.placeArr H .push [.loc l, v] us = .ok (res, H') := heval
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; rw [e] at husNe; simp at husNe)
            rw [husEq] at h1
            simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
          have hresEq : res = .loc H.size := by
            unfold Own.Plain.placeCopy at hplace
            cases hi : Own.Plain.incList H us with
            | none => simp [hi] at hplace
            | some HP =>
              simp only [hi] at hplace
              obtain ⟨hszP, _⟩ := incList_cell_exact hi hHok
              cases hd : dropAll (HP.alloc .rc (Own.Plain.arrBody us)).2
                  (Own.Plain.consumedVals (Own.Plain.arrSig .push).args [.loc l, v]) with
              | none => simp [hd, Sem.Result.ofOption] at hplace
              | some _ =>
                rw [hd] at hplace
                simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                  Prod.mk.injEq, Own.Heap.alloc] at hplace
                rw [← hplace.1]; exact congrArg RVal.loc hszP
          subst hresEq
          have hdupF : ∀ u ∈ bodyA.fields, CanDup H u := fun u hu =>
            (h.arr_elems_canDup hHok has u hu).1
          have hnoSelfF : ∀ u ∈ bodyA.fields, u ≠ .loc l := fun u hu =>
            arrElem_ne_self hHok hcA hu
          rcases UnifiedAllocatorReady.incList_or_fails hok.fns.incs hok.fns.inc bodyA.fields xs h
              hrelA hdupF with
            ⟨H₁, mem0, hinc1, hall1, h1, hprot0⟩ |
            ⟨pre, z, suf, memF, hsplit, hpre, hptrPre, _, hcbPre, hfail⟩
          · have hptrF := h.listRel_hptr hrelA hdupF
            have ⟨hAlAp, hCbAp⟩ := h.listRel_countWords_apart hrelA hdupF
            have htag0 := h.incAll_liveTagPreserved hrelA hdupF hall1 hHok hinc1
            by_cases hcan : xs.length < ElemKind.boxed.maxCap ∧
                AllocRoom bump limit lists .boxed (xs.length + 1)
            · obtain ⟨hltCap, hroom⟩ := hcan
              have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
              obtain ⟨b, mem2, bump', lists', hpushRet, hcb, hca', halloc', _, _, _, _, hpost, hstep⟩ :=
                push_shared_boxed_step (x := w1) hok.push hok.fns h.toArrayAllocator hacA hsh hallocA hltCap hroom
                  hall1 hptrF (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfF y hy⟩)
              obtain ⟨hsz1, hc1⟩ := incList_cell_exact hinc1 hHok
              have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok hinc1).1
              have hlNoSelf : refsIn l bodyA.fields = 0 :=
                Own.Plain.refsIn_zero_of_avoid hnoSelfF
              have hc1A : H₁.cell? l = some (.live refs .dyn bodyA) := by
                rw [hc1 l, hcA]; simp [hlNoSelf]
              have hflUs1 : ∀ child, .loc child ∈ us →
                  ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
                intro child hm
                have hch0 : ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
                  rcases List.mem_append.mp hm with hm' | hm'
                  · exact h.idle.fields_live l refs bodyA child hcA hm'
                  · simp only [List.mem_singleton] at hm'
                    have hdv := hdup v hvMem; rw [← hm'] at hdv
                    cases hch : H.cell? child with
                    | none => simp [CanDup, dynCount, hch] at hdv
                    | some c => cases c with
                      | dead => simp [CanDup, dynCount, hch] at hdv
                      | live cr cm cb => cases cm with
                        | static => simp [CanDup, dynCount, hch] at hdv
                        | dyn => exact ⟨cr, cb, rfl⟩
                obtain ⟨cr, cb, hch⟩ := hch0
                exact ⟨cr + refsIn child bodyA.fields, cb, by rw [hc1 child, hch]⟩
              let Hw := setCell (H₁.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA)
              have hHeq : Hw = H' := push_shared_heap_eq hHok hcA hsh hinc1 hplace
              have hbalW : Balance Hw (arrNextExternal external .push [.loc l, v] (.loc H.size)) [] := by
                intro k
                have hb1 := h1.idle.balance k
                simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                  List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
                have hl1Lt : l < (H₁.alloc .rc (Own.Plain.arrBody us)).2.size := by
                  rw [Own.Proof.alloc_size, hsz1]; omega
                have hhc := hcons' k
                have happ : refsIn k us = refsIn k bodyA.fields + refsIn k [v] := Own.Rc.refsIn_append _ _ _
                have hdynW : dynCount Hw k =
                    if k = H.size then 1
                    else if l = k then refs - 1
                    else dynCount H₁ k := by
                  unfold Hw dynCount
                  rw [Own.Rc.setCell_cell _ l _ hl1Lt k]
                  by_cases hlk : l = k
                  · subst hlk; simp [Nat.ne_of_lt hlLt]
                  · simp only [hlk, ↓reduceIte]
                    by_cases hk : k = H.size
                    · subst hk; simp only [↓reduceIte]
                      rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]; rfl
                    · simp only [hk, ↓reduceIte]
                      by_cases hlt' : k < H.size
                      · rw [(Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega)]
                      · have hNone : H₁.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                        rw [alloc_cell_none (by omega), hNone]
                have hedgeW : edgeCount Hw k = edgeCount H₁ k + refsIn k us := by
                  unfold Hw
                  have hcAllocL : (H₁.alloc .rc (Own.Plain.arrBody us)).2.cell? l =
                      some (.live refs .dyn bodyA) := by
                    rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l (by omega), hc1A]
                  rw [Own.Rc.edgeCount_set_count hcAllocL k, Own.Rc.edgeCount_alloc]; rfl
                rw [hdynW, hedgeW]
                by_cases hk : k = H.size
                · subst hk
                  have hdz : dynCount H₁ H.size = 0 := by rw [← hsz1]; exact Own.Rc.dynCount_fresh H₁
                  rw [hdz] at hb1
                  have hru : refsIn H.size us = 0 := by
                    apply Own.Plain.refsIn_zero_of_avoid
                    intro u hu heq; subst heq; have : H.size < H.size := hvbUs _ hu; omega
                  have hrl : refsIn H.size [.loc l, v] = 0 := by
                    apply Own.Plain.refsIn_zero_of_avoid
                    intro u hu heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with hu1 | hu2
                    · rw [hu1] at heq; cases heq; omega
                    · rw [hu2] at heq; have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                  simp only [↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                    arrResTokens, hru, hrl, Nat.sub_zero, Nat.add_zero]
                  simp only [refsIn, ↓reduceIte, Nat.add_zero]
                  omega
                · by_cases hlk : l = k
                  · subst hlk
                    have hd1l : dynCount H₁ l = refs := by simp [dynCount, hc1A]
                    rw [hd1l, hlNoSelf, Nat.add_zero] at hb1
                    have hne' : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk rfl
                    have hcl_l : refsIn l [.loc l, v] = 1 + refsIn l [v] := by simp [refsIn]
                    have hres_l : refsIn l [.loc H.size] = 0 := by simp [refsIn, hne']
                    rw [hcl_l] at hhc
                    simp only [hk, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                      Own.Plain.arrSig, arrResTokens, hcl_l, hres_l, happ, hlNoSelf, Nat.zero_add, Nat.add_zero]
                    omega
                  · have hne1 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
                    have hne2 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
                    have hcl_k : refsIn k [.loc l, v] = refsIn k [v] := by simp [refsIn, hne2]
                    have hres_k : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne1]
                    rw [hcl_k] at hhc
                    simp only [hk, hlk, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                      Own.Plain.arrSig, arrResTokens, hcl_k, hres_k, happ, Nat.add_zero]
                    omega
              obtain ⟨slotsW, hkeptW, hreadyW⟩ := h1.install_fresh_arr_dec_kept hHok1 trivial hc1A hsh haA hca'
                ⟨hctorA, hneA, hrelA⟩ trivial husNe hstep halloc' hcb hrelUs
                (by simpa [hsz1] using hvbUs) hpost hflUs1 hbalW
              have hliveW : ∀ l' r' m' b', l' < H₁.size → Hw.cell? l' = some (.live r' m' b') →
                  ∃ r0 m0 b0, H₁.cell? l' = some (.live r0 m0 b0) := by
                intro l' r' m' b' hl' hc'
                have hhl : l < (H₁.alloc .rc (Own.Plain.arrBody us)).2.size := by rw [Own.Proof.alloc_size]; omega
                unfold Hw at hc'; rw [Own.Rc.setCell_cell _ l (.live (refs - 1) .dyn bodyA) hhl l'] at hc'
                by_cases hll : l = l'
                · subst hll; exact ⟨refs, .dyn, bodyA, hc1A⟩
                · simp only [hll, ↓reduceIte] at hc'
                  rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩
              have hakW1 := h1.allocStep_dec_arrKindsPreserved hsmA hstep hpost hliveW
              rw [hsz1] at hreadyW hakW1
              have hakW := incList_compose_arrKinds hHok hinc1 htag0 hakW1
                (fun l' r' m' b' hl' hc' => hliveW l' r' m' b' (by omega) hc')
              have hnewW : LiveArrKind (placeAddr addresses H.size b) mem2 H.size .boxed :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
              rw [← hHeq]
              refine Or.inl ⟨b, mem2, bump', placeAddr addresses H.size b, slotsW, lists',
                (3 * xs.length + 6) + 1, ?_, hreadyW, hkeptW, placeAddr_new _ _ _,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hakW, hnewW,
                hpost.readable.trans hprot0.readable, hpost.writable.trans hprot0.writable⟩
              refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address w1).insert 3 b)
                hfn rfl rfl (by arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval)) hok.push rfl
                hpushRet (.refl _) (by omega)
            · -- Refused!
              have href : Refused bump limit lists .boxed (xs.length + 1) :=
                refused_of_not_can (by intro ⟨h1, h2⟩; exact hcan ⟨by omega, h2⟩)
              refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨2 * xs.length + 5, fun clock => ?_⟩)
              have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
                (reaches_call hfn rfl (by body_pos) rfl
                  (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval)) hok.push rfl
                  (push_shared_boxed_refuses hok.push hok.fns h.toArrayAllocator hacA hsh href
                    hall1 hptrF (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfF y hy⟩) _ clock))
              simpa [Nat.add_assoc] using hcomb
          · -- Saturation during `Ops.incs`!
            refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨2 * pre.length + 3, fun clock => ?_⟩)
            have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
              (reaches_call hfn rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval)) hok.push rfl
                (push_shared_boxed_inc_fails hok.push hok.fns hacA hsh hsplit hpre hptrPre
                  (hcbPre slotA l hsmA hskA hnoSelfF) hfail _ clock))
            simpa [Nat.add_assoc] using hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 6. `wrapPop` -/

theorem wrapPop_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapPop t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .pop).args vs) ≤ external k)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .pop vs)
    (heval : Own.Plain.evalArr H .pop vs = .ok (res, H')) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) .boxed .pop H H' res addresses mem
        (arrNextExternal external .pop vs res) context base bump limit slots := by
  match vs, heval with
  | [a], heval =>
    obtain ⟨w0, rfl, hw0⟩ := listRel_1 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
      rw [hasP] at heval
      simp only [Own.pmodel] at heval
      have hmapDL : (fs.map Own.PVal.val).dropLast = fs.dropLast.map Own.PVal.val := by
        simp [List.dropLast_eq_take]
      rw [hmapDL, Own.Plain.pvals_map] at heval
      have hcons' : ∀ k, refsIn k [a] ≤ external k := by
        simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
      rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
        ⟨rfl, rfl, rfl, hodd⟩ |
        ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
      · -- EMPTY `a` -> return `1`
        simp only [List.dropLast_nil, Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig] at heval
        rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at heval
        simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        have hext : arrNextExternal external .pop [.ctor0 (Fir.arrInfo 0)] (.ctor0 (Fir.arrInfo 0)) = external := by
          funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
        refine ⟨1, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_,
          h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
          ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
        refine returns1_of_star (lbl := 1) (env' := env1 1) hfn rfl rfl (by arg_eval) (fun rest => ?_)
        exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval) hodd
          (evalArgs_nil _) rfl rfl (.refl _)
      · -- NON-EMPTY `a`
        refine ⟨slotA.address, rfl, ?_⟩
        have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
        have hszR := size_returns (ctx := context) hok.size hacA.arrRead
        by_cases h1 : xs.length = 1
        · -- Size 1 -> drop `a`, return `1`!
          have hdl : bodyA.fields.dropLast = [] := by
            rw [List.dropLast_eq_take]; simp [hlenEq, h1]
          rw [hdl] at heval
          simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig] at heval
          cases hdrop : dropAll H [.loc l] with
          | none => simp [hdrop, Sem.Result.ofOption] at heval
          | some H₂ =>
            simp only [hdrop, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
              Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hextEq : (fun k => arrNextExternal external .pop [.loc l] (.ctor0 (Fir.arrInfo 0)) k +
                refsIn k [.loc l]) = external := by
              funext k; have hhc := hcons' k
              simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens]
              have h0 : refsIn k [.ctor0 (Fir.arrInfo 0)] = 0 := by simp [refsIn]
              rw [h0, Nat.add_zero]; omega
            obtain ⟨H₂', mem', slots', lists', cd, hkept', hdrop', hready', hprot', htag', hdecRet⟩ :=
              decArr_release_unified_tags_kept hok.dec (h.congr_external hextEq.symm) haA
            have hHeq : H₂' = H₂ := Option.some.inj (hdrop'.symm.trans hdrop)
            subst hHeq
            refine Or.inl ⟨1, mem', bump, addresses, slots', lists', cd + 2, ?_, hready', hkept',
              valueWord_emptyArr addresses, fun _ _ => rfl,
              TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag', trivial,
              hprot'.readable, hprot'.writable⟩
            refine returns1_of_star (lbl := 3) (env' := (env1 slotA.address).insert 1 (UInt64.ofNat 1))
              hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval) heven
              (evalArgs_nil _) rfl rfl ?_
            refine star_call1_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
              (evalArgs1 (by unfold env1; arg_eval)) hok.size rfl hszR ?_ (by omega)
            rw [h1]
            refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
              (evalArgs_nil _) rfl rfl ?_
            exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
              (evalArgs1 (by unfold env1; arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
        · -- Size ≥ 2 -> block 4 (`t.boxed.pop`, then `dec`)
          have hge2 : 2 ≤ xs.length := by omega
          have hxsNe : xs ≠ [] := by intro e; rw [e] at hge2; simp at hge2
          have hfsNe : bodyA.fields ≠ [] := by intro e; rw [e] at hneA; simp at hneA
          have husNe : 0 < bodyA.fields.dropLast.length := by simp [hlenEq]; omega
          have hne1 : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 1) = false := by
            have hlenLt := hacA.arrRead.len_lt
            rw [cond_eq_w64]
            exact beq_false_of_ne (fun hq => by
              have := congrArg UInt64.toNat hq
              rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
          let e4 := (env1 slotA.address).insert 1 (UInt64.ofNat xs.length)
          have hto4 : ∀ rest, Sem.Star (semStep P)
              (State.mk mem context (Frame.mk fn 0 0 (env1 slotA.address) [] :: rest)) 1
              (State.mk mem context (Frame.mk fn 4 0 e4 [] :: rest)) := fun rest =>
            star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval) heven
              (evalArgs_nil _) rfl rfl
              (star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env1; arg_eval)) hok.size rfl hszR
                (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne1
                  (evalArgs_nil _) rfl rfl (.refl _))
                rfl)
          have hrelDL : ListRel (fun u uW => valueWord addresses u = some uW)
              bodyA.fields.dropLast xs.dropLast := listRel_dropLast hrelA
          have hvbDL : ∀ u ∈ bodyA.fields.dropLast, Own.Plain.Bounded H.size u := by
            intro u hu
            rw [List.dropLast_eq_take] at hu
            exact bounded_of_live_field hHok hcA (List.mem_of_mem_take hu)
          have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
          have hlLt : l < H.size := Own.Proof.cell?_some hcA
          by_cases huniq : refs = 1
          · -- UNIQUE `pop`
            subst huniq
            have hlast : bodyA.fields.getLast? = some (bodyA.fields.getLast hfsNe) :=
              List.getLast?_eq_some_getLast hfsNe
            have hinp : Own.Plain.inPlace H .pop [.loc l] = some (l, [bodyA.fields.getLast hfsNe]) := by
              simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, hlast]
            have hplace : Own.Plain.placeInPlace H bodyA.fields.dropLast l [bodyA.fields.getLast hfsNe] =
                .ok (res, H') := by
              have h1 : Own.Plain.placeArr H .pop [.loc l] bodyA.fields.dropLast = .ok (res, H') := heval
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.dropLast)
                (by intro e; rw [e] at husNe; simp at husNe)
              rw [husEq] at h1
              simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
            unfold Own.Plain.placeInPlace at hplace
            cases hreuse : reuseCell H l (Own.Plain.arrBody bodyA.fields.dropLast) with
            | none => simp [hreuse] at hplace
            | some p =>
              rcases p with ⟨r1, H₁⟩
              simp only [hreuse] at hplace
              cases hdrop : dropAll H₁ [bodyA.fields.getLast hfsNe] with
              | none => simp [hdrop, Sem.Result.ofOption] at hplace
              | some H₂ =>
                simp only [hdrop, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                  Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                obtain ⟨rfl, hH₁eq⟩ := Own.Rc.reuseCell_of_some hcA hreuse
                obtain ⟨hedge0, hextL1⟩ := unique_edgeCount_zero h.idle.balance hcA (by
                  have := hcons' l; simp [refsIn] at this; omega)
                have hnoSelfDL : ∀ u ∈ bodyA.fields.dropLast, u ≠ .loc l := fun u hu => by
                  rw [List.dropLast_eq_take] at hu
                  exact arrElem_ne_self hHok hcA (List.mem_of_mem_take hu)
                have hsplitF : bodyA.fields = bodyA.fields.dropLast ++ [bodyA.fields.getLast hfsNe] := by
                  have haux : ∀ (xs : List RVal) (h : xs ≠ []), xs = xs.dropLast ++ [xs.getLast h] := by
                    intro xs
                    induction xs with
                    | nil => intro h; exact absurd rfl h
                    | cons a as ih =>
                      cases as with
                      | nil => intro _; rfl
                      | cons b bs =>
                        intro _
                        have hne' : b :: bs ≠ [] := by simp
                        have := ih hne'
                        simp only [List.dropLast_cons_of_ne_nil hne', List.getLast_cons hne', List.cons_append]
                        exact congrArg (a :: ·) this
                  exact haux bodyA.fields hfsNe
                have hrefSplit : ∀ k, refsIn k bodyA.fields =
                    refsIn k bodyA.fields.dropLast + refsIn k [bodyA.fields.getLast hfsNe] := fun k => by
                  conv => lhs; rw [hsplitF]
                  exact Own.Rc.refsIn_append _ _ _
                have hflDL : ∀ child, .loc child ∈ bodyA.fields.dropLast →
                    ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
                  intro child hm
                  have hneL : child ≠ l := fun e => hnoSelfDL (.loc child) hm (by rw [e])
                  rw [List.dropLast_eq_take] at hm
                  obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l 1 bodyA child hcA (List.mem_of_mem_take hm)
                  have hchLt : child < H.size := Own.Proof.cell?_some hch
                  exact ⟨cr, cb, by rw [hH₁eq, reusedHeap_cell_at hlLt child,
                    ite_eq_right (Nat.ne_of_lt hchLt), ite_eq_right hneL]; exact hch⟩
                let ext1 : Nat → Nat := fun k =>
                  arrNextExternal external .pop [.loc l] (.loc H.size) k +
                    refsIn k [bodyA.fields.getLast hfsNe]
                have hbal1 : Balance H₁ ext1 [] := by
                  intro k
                  have hb0 := h.idle.balance k
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                    List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
                  rw [hH₁eq, dynCount_reusedHeap hlLt k]
                  have heqE : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast)) k +
                      refsIn k bodyA.fields = edgeCount H k + refsIn k bodyA.fields.dropLast :=
                    edgeCount_reusedHeap (b := Own.Plain.arrBody bodyA.fields.dropLast) hcA k
                  have hsp := hrefSplit k
                  have hhc := hcons' k
                  by_cases hk1 : k = H.size
                  · subst hk1
                    have hdz := Own.Rc.dynCount_fresh H; rw [hdz] at hb0
                    have hrf : refsIn H.size bodyA.fields = 0 := by
                      apply Own.Plain.refsIn_zero_of_avoid
                      intro u hu heq; subst heq
                      have : H.size < H.size := bounded_of_live_field hHok hcA hu; omega
                    have hrl : refsIn H.size [.loc l] = 0 := by simp [refsIn, show l ≠ H.size by omega]
                    have hres : refsIn H.size [.loc H.size] = 1 := by simp [refsIn]
                    simp only [↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                      Own.Plain.arrSig, arrResTokens, hrl, hres, Nat.sub_zero]
                    omega
                  · by_cases hk2 : l = k
                    · subst hk2
                      have hrf : refsIn l bodyA.fields = 0 :=
                        Own.Plain.refsIn_zero_of_avoid (fun u hu => arrElem_ne_self hHok hcA hu)
                      have hne' : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk1 rfl
                      have hrl : refsIn l [.loc l] = 1 := by simp [refsIn]
                      have hres : refsIn l [.loc H.size] = 0 := by simp [refsIn, hne']
                      simp only [hk1, ↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                        Own.Plain.arrSig, arrResTokens, hrl, hres, Nat.add_zero]
                      omega
                    · have hne1 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk1 rfl
                      have hne2 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk2 rfl
                      have hk2' : ¬ k = l := Ne.symm hk2
                      have hrl : refsIn k [.loc l] = 0 := by simp [refsIn, hne2]
                      have hres : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne1]
                      simp only [hk1, hk2', ↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                        Own.Plain.arrSig, arrResTokens, hrl, hres, Nat.sub_zero, Nat.add_zero]
                      omega
                obtain ⟨sIdx, hsIdx⟩ := mem_getElem?_of_mem hsmA
                obtain ⟨hpopRet, hac1⟩ := pop_unique_boxed (ctx := context) hok.pop hacA hxsNe
                have hfr1 := memFrame_arrSize_write (val := UInt64.ofNat (xs.length - 1)) hacA
                have hfr8 : MemFrame mem (mem.write .w64 (slotA.address + 8) (UInt64.ofNat (xs.length - 1)))
                    (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                  have h8 := hacA.shell.off8; have h24 := hacA.shell.classBytes_ge_24; have hfit := hacA.shell.fit
                  refine (MemFrame.write mem .w64 (slotA.address + 8) (UInt64.ofNat (xs.length - 1))
                    (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
                  intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy; omega
                obtain ⟨hready1, hprot1⟩ := h.replace_unique_arr hHok hcA trivial husNe hreuse hsIdx hskA haA
                  hac1 hrelDL hvbDL hnoSelfDL hfr1 hflDL hbal1
                have hlive1 : ∀ l' r' m' b', l' < H.size → H₁.cell? l' = some (.live r' m' b') →
                    ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
                  intro l' r' m' b' hl' hc'
                  rw [hH₁eq, reusedHeap_cell_at hlLt l'] at hc'
                  by_cases heq : l' = l
                  · subst heq; simp [Nat.ne_of_lt hl'] at hc'
                  · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
                have hak1 := h.unique_inplace_arrKindsPreserved hsmA hskA hfr8 hlive1
                have hnew1 : LiveArrKind (placeAddr addresses H.size slotA.address)
                    (mem.write .w64 (slotA.address + 8) (UInt64.ofNat (xs.length - 1))) H.size .boxed :=
                  LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac1
                have hlastW : valueWord (placeAddr addresses H.size slotA.address) (bodyA.fields.getLast hfsNe) =
                    some (xs.getLast hxsNe) := by
                  rw [placeAddr_old (bounded_of_live_field hHok hcA (List.getLast_mem hfsNe)),
                    List.getLast_eq_getElem, List.getLast_eq_getElem]
                  have := listRel_get hrelA (bodyA.fields.length - 1) (by omega) (by omega)
                  simpa [hlenEq, arrElemRel] using this
                obtain ⟨H₂', mem2, slots2, lists2, cd, hkept2, hdrop', hready2, hprot2, htag2, hdecRet⟩ :=
                  decArr_release_unified_tags_kept hok.dec hready1 hlastW
                have hHeq : H₂' = H₂ := Option.some.inj (hdrop'.symm.trans hdrop)
                subst hHeq
                have hak2 := decArr_compose_arrKinds hak1 hdrop' htag2
                have hnew2 : LiveArrKind (placeAddr addresses H.size slotA.address) mem2 H.size .boxed :=
                  decArr_preserve_newKind hready2 (by
                    simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                      ↓reduceIte]
                    omega) hnew1 htag2
                refine Or.inl ⟨slotA.address, mem2, bump, placeAddr addresses H.size slotA.address,
                  slots2, lists2, cd + 3, ?_, hready2, (ReservedKept.set hsIdx (fun hk => by rw [hskA] at hk; cases hk) _).trans hkept2, placeAddr_new _ _ _,
                  fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak2, hnew2,
                  hprot2.readable.trans hprot1.readable, hprot2.writable.trans hprot1.writable⟩
                refine returns1_of_star (lbl := 4)
                  (env' := (e4.insert 2 slotA.address).insert 3 (xs.getLast hxsNe))
                  hfn rfl rfl (by arg_eval) (fun rest => ?_)
                have htail : Sem.Star (semStep P)
                    (State.mk mem context (Frame.mk fn 4 0 e4 [] :: rest)) (cd + 2)
                    (State.mk mem2 context (Frame.mk fn 4 2 ((e4.insert 2 slotA.address).insert 3 (xs.getLast hxsNe)) [] :: rest)) := by
                  refine star_call2_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by unfold e4 env1; arg_eval)) hok.pop rfl hpopRet ?_ (by omega)
                  exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
                exact star_cast ((hto4 rest).trans htail) (by omega)
          · -- SHARED `pop`
            have hsh : 1 < refs := by omega
            have hinp : Own.Plain.inPlace H .pop [.loc l] = none := by
              simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, show refs ≠ 1 by omega]
            have hplace : Own.Plain.placeCopy H .pop [.loc l] bodyA.fields.dropLast = .ok (res, H') := by
              have h1 : Own.Plain.placeArr H .pop [.loc l] bodyA.fields.dropLast = .ok (res, H') := heval
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.dropLast)
                (by intro e; rw [e] at husNe; simp at husNe)
              rw [husEq] at h1
              simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
            have hresEq : res = .loc H.size := by
              unfold Own.Plain.placeCopy at hplace
              cases hi : Own.Plain.incList H bodyA.fields.dropLast with
              | none => simp [hi] at hplace
              | some HP =>
                simp only [hi] at hplace
                obtain ⟨hszP, _⟩ := incList_cell_exact hi hHok
                cases hd : dropAll (HP.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2
                    (Own.Plain.consumedVals (Own.Plain.arrSig .pop).args [.loc l]) with
                | none => simp [hd, Sem.Result.ofOption] at hplace
                | some _ =>
                  rw [hd] at hplace
                  simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                    Prod.mk.injEq, Own.Heap.alloc] at hplace
                  rw [← hplace.1]; exact congrArg RVal.loc hszP
            subst hresEq
            have hdupDL : ∀ u ∈ bodyA.fields.dropLast, CanDup H u := fun u hu => by
              rw [List.dropLast_eq_take] at hu
              exact (h.arr_elems_canDup hHok has u (List.mem_of_mem_take hu)).1
            have hnoSelfDL : ∀ u ∈ bodyA.fields.dropLast, u ≠ .loc l := fun u hu => by
              rw [List.dropLast_eq_take] at hu
              exact arrElem_ne_self hHok hcA (List.mem_of_mem_take hu)
            have hrelTake : ListRel (fun u uW => valueWord addresses u = some uW)
                bodyA.fields.dropLast (xs.take (xs.length - 1)) := by
              rw [← List.dropLast_eq_take]; exact hrelDL
            rcases UnifiedAllocatorReady.incList_or_fails hok.fns.incs hok.fns.inc
                bodyA.fields.dropLast (xs.take (xs.length - 1)) h hrelTake hdupDL with
              ⟨H₁, mem0, hinc1, hall1, h1, hprot0⟩ |
              ⟨pre, z, suf, memF, hsplit, hpre, hptrPre, _, hcbPre, hfail⟩
            · have hptrDL := h.listRel_hptr hrelTake hdupDL
              have ⟨hAlAp, hCbAp⟩ := h.listRel_countWords_apart hrelTake hdupDL
              have htag0 := h.incAll_liveTagPreserved hrelTake hdupDL hall1 hHok hinc1
              by_cases hroom : AllocRoom bump limit lists .boxed (xs.length - 1)
              · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
                obtain ⟨b, mem2, bump', lists', hpopRet, hcb, hca', halloc', _, _, _, _, hpost, hstep⟩ :=
                  pop_shared_boxed_step hok.pop hok.fns h.toArrayAllocator hacA hsh hallocA hxsNe hroom
                    hall1 hptrDL (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfDL y hy⟩)
                obtain ⟨hsz1, hc1⟩ := incList_cell_exact hinc1 hHok
                have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok hinc1).1
                have hlNoSelf : refsIn l bodyA.fields.dropLast = 0 :=
                  Own.Plain.refsIn_zero_of_avoid hnoSelfDL
                have hc1A : H₁.cell? l = some (.live refs .dyn bodyA) := by
                  rw [hc1 l, hcA]; simp [hlNoSelf]
                have hflDL1 : ∀ child, .loc child ∈ bodyA.fields.dropLast →
                    ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
                  intro child hm
                  rw [List.dropLast_eq_take] at hm
                  obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l refs bodyA child hcA (List.mem_of_mem_take hm)
                  exact ⟨cr + refsIn child bodyA.fields.dropLast, cb, by rw [hc1 child, hch]⟩
                let Hw := setCell (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
                  (.live (refs - 1) .dyn bodyA)
                have hHeq : Hw = H' := pop_shared_heap_eq hHok hcA hsh hinc1 hplace
                have hbalW : Balance Hw (arrNextExternal external .pop [.loc l] (.loc H.size)) [] := by
                  intro k
                  have hb1 := h1.idle.balance k
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                    List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
                  have hl1Lt : l < (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.size := by
                    rw [Own.Proof.alloc_size, hsz1]; omega
                  have hhc := hcons' k
                  have hdynW : dynCount Hw k =
                      if k = H.size then 1
                      else if l = k then refs - 1
                      else dynCount H₁ k := by
                    unfold Hw dynCount
                    rw [Own.Rc.setCell_cell _ l _ hl1Lt k]
                    by_cases hlk : l = k
                    · subst hlk; simp [Nat.ne_of_lt hlLt]
                    · simp only [hlk, ↓reduceIte]
                      by_cases hk : k = H.size
                      · subst hk; simp only [↓reduceIte]
                        rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]; rfl
                      · simp only [hk, ↓reduceIte]
                        by_cases hlt' : k < H.size
                        · rw [(Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega)]
                        · have hNone : H₁.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                          rw [alloc_cell_none (by omega), hNone]
                  have hedgeW : edgeCount Hw k = edgeCount H₁ k + refsIn k bodyA.fields.dropLast := by
                    unfold Hw
                    have hcAllocL : (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.cell? l =
                        some (.live refs .dyn bodyA) := by
                      rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l (by omega), hc1A]
                    rw [Own.Rc.edgeCount_set_count hcAllocL k, Own.Rc.edgeCount_alloc]; rfl
                  rw [hdynW, hedgeW]
                  by_cases hk : k = H.size
                  · subst hk
                    have hdz : dynCount H₁ H.size = 0 := by rw [← hsz1]; exact Own.Rc.dynCount_fresh H₁
                    rw [hdz] at hb1
                    have hru : refsIn H.size bodyA.fields.dropLast = 0 := by
                      apply Own.Plain.refsIn_zero_of_avoid
                      intro u hu heq; subst heq; have : H.size < H.size := hvbDL _ hu; omega
                    simp only [↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                      arrResTokens, refsIn, hru]; omega
                  · by_cases hlk : l = k
                    · subst hlk
                      have hd1l : dynCount H₁ l = refs := by simp [dynCount, hc1A]
                      rw [hd1l, hlNoSelf, Nat.add_zero] at hb1
                      have hne' : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk rfl
                      simp only [hk, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                        Own.Plain.arrSig, arrResTokens, refsIn, hne', hlNoSelf] at hhc ⊢
                      omega
                    · have hne1 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
                      have hne2 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
                      simp only [hk, hlk, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                        Own.Plain.arrSig, arrResTokens, refsIn, hne1, hne2] at hhc ⊢
                      omega
                obtain ⟨slotsW, hkeptW, hreadyW⟩ := h1.install_fresh_arr_dec_kept hHok1 trivial hc1A hsh haA hca'
                  ⟨hctorA, hneA, hrelA⟩ trivial husNe hstep halloc' hcb hrelDL
                  (by simpa [hsz1] using hvbDL) hpost hflDL1 hbalW
                have hliveW : ∀ l' r' m' b', l' < H₁.size → Hw.cell? l' = some (.live r' m' b') →
                    ∃ r0 m0 b0, H₁.cell? l' = some (.live r0 m0 b0) := by
                  intro l' r' m' b' hl' hc'
                  have hhl : l < (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.size := by
                    rw [Own.Proof.alloc_size]; omega
                  unfold Hw at hc'; rw [Own.Rc.setCell_cell _ l (.live (refs - 1) .dyn bodyA) hhl l'] at hc'
                  by_cases hll : l = l'
                  · subst hll; exact ⟨refs, .dyn, bodyA, hc1A⟩
                  · simp only [hll, ↓reduceIte] at hc'
                    rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩
                have hakW1 := h1.allocStep_dec_arrKindsPreserved hsmA hstep hpost hliveW
                rw [hsz1] at hreadyW hakW1
                have hakW := incList_compose_arrKinds hHok hinc1 htag0 hakW1
                  (fun l' r' m' b' hl' hc' => hliveW l' r' m' b' (by omega) hc')
                have hnewW : LiveArrKind (placeAddr addresses H.size b) mem2 H.size .boxed :=
                  LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
                obtain ⟨mem3, slots3, lists3, cd, hkept3, hready3, htag3, hrd3, hwr3, hdecRet⟩ :=
                  dec_noop_imm hok hreadyW
                have hak3 : ArrKindsPreserved H Hw addresses (placeAddr addresses H.size b) mem mem3 := by
                  intro l' r' m' b' k' hl' hc' hk'
                  obtain ⟨addr1, ha1, hload1⟩ := hakW l' r' m' b' k' hl' hc' hk'
                  exact ⟨addr1, ha1, (htag3 l' r' m' b' addr1 hc' ha1).trans hload1⟩
                have hnew3 : LiveArrKind (placeAddr addresses H.size b) mem3 H.size .boxed :=
                  decArr_preserve_newKind hready3 (by
                    simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                      ↓reduceIte]
                    omega) hnewW htag3
                rw [← hHeq]
                refine Or.inl ⟨b, mem3, bump', placeAddr addresses H.size b, slots3, lists3,
                  (3 * xs.length + 3) + 2 + (cd + 1), ?_, hready3, hkeptW.trans hkept3, placeAddr_new _ _ _,
                  fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak3, hnew3,
                  hrd3.trans (hpost.readable.trans hprot0.readable),
                  hwr3.trans (hpost.writable.trans hprot0.writable)⟩
                refine returns1_of_star (lbl := 4) (env' := (e4.insert 2 b).insert 3 1)
                  hfn rfl rfl (by arg_eval) (fun rest => ?_)
                have htail : Sem.Star (semStep P)
                    (State.mk mem context (Frame.mk fn 4 0 e4 [] :: rest))
                    ((3 * xs.length + 3) + 1 + (cd + 1))
                    (State.mk mem3 context (Frame.mk fn 4 2 ((e4.insert 2 b).insert 3 1) [] :: rest)) := by
                  refine star_call2_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by unfold e4 env1; arg_eval)) hok.pop rfl hpopRet ?_ (by omega)
                  exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
                exact star_cast ((hto4 rest).trans htail) (by omega)
              · -- Refused!
                have href := refused_of_not_room (by have := hacA.len_le_maxCap; omega) hroom
                refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨2 * (xs.length - 1) + 6, fun clock => ?_⟩)
                have hcomb := Sem.Reaches.star (c := 1) (hto4 rest)
                  (reaches_call hfn rfl (by body_pos) rfl
                    (evalArgs1 (by unfold e4 env1; arg_eval)) hok.pop rfl
                    (pop_shared_boxed_refuses hok.pop hok.fns h.toArrayAllocator hacA hsh hxsNe href
                      hall1 hptrDL (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfDL y hy⟩) _ clock))
                rw [show clock + (2 * (xs.length - 1) + 6) = (clock + 2 * (xs.length - 1) + 4 + 1) + 1 by omega]
                exact hcomb
            · -- Saturation!
              refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨2 * pre.length + 4, fun clock => ?_⟩)
              have hcomb := Sem.Reaches.star (c := 1) (hto4 rest)
                (reaches_call hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold e4 env1; arg_eval)) hok.pop rfl
                  (pop_shared_boxed_inc_fails hok.pop hok.fns hacA hsh hxsNe hsplit hpre hptrPre
                    (hcbPre slotA l hsmA hskA hnoSelfDL) hfail _ clock))
              rw [show clock + (2 * pre.length + 4) = (clock + 2 * pre.length + 2 + 1) + 1 by omega]
              exact hcomb
  | [], heval | _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 7. `wrapReplicate` -/

/-- Applying the same `storeCount` to two memories related by `MemFrame m1 m2 t` preserves
`MemFrame` (when `CountWord a` is disjoint from `t`). -/
private theorem memFrame_storeCount_both {m1 m2 : Memory} {t : Nat → Prop} {a c : Word}
    (h : MemFrame m1 m2 t) (hafit : a.toNat + 8 ≤ 2 ^ 64) :
    MemFrame (storeCount m1 a c) (storeCount m2 a c) t where
  readable := by simp [storeCount, Memory.write, h.readable]
  writable := by simp [storeCount, Memory.write, h.writable]
  bytes x hx := by
    by_cases hcw : CountWord a x.toNat
    · unfold CountWord at hcw
      have h4 : (a + 4).toNat = a.toNat + 4 := addr_toNat (i := 4) (by omega)
      have hlt : x.toNat - (a.toNat + 4) < 4 := by omega
      have hxe : x = (a + 4) + UInt64.ofNat (x.toNat - (a.toNat + 4)) := by
        apply UInt64.toNat_inj.mp
        rw [addr_toNat (by rw [h4]; omega), h4]; omega
      rw [hxe]
      simp only [storeCount, Memory.write, X86.Width.bytes]
      rw [X86.Memory.writeLittle_bytes m2 (a + 4) c (by omega) hlt,
        X86.Memory.writeLittle_bytes m1 (a + 4) c (by omega) hlt]
    · have hf1 := storeCount_frame m1 a c hafit
      have hf2 := storeCount_frame m2 a c hafit
      rw [hf2.outside x (by unfold CountWord at hcw; omega),
        hf1.outside x (by unfold CountWord at hcw; omega)]
      exact h.bytes x hx

/-- `wrapReplicate` boxed loop (blocks 3..4 → 5) unified over BOTH immediates and live
heap values `v`! Tracks a parallel pre-allocation `UnifiedAllocatorReady H_j addresses mem0_j ...`
related to the post-allocation loop memory `mem` by `MemFrame mem0_j mem (AllocBytes context lists ∨ CellBytes b cls)`. -/
private theorem wrapReplicate_loop {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapReplicate t.boxed))
    {addresses : AddressMap} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    {b w1 : Word} {cls cap n : Nat} {v : RVal}
    (hnCap : n ≤ cap) (hnPos : 0 < n) (hw1 : valueWord addresses v = some w1)
    (_hstep : AllocStep bump lists cls b bump' lists')
    (hsub : ∀ c a, a ∈ lists' c → a ∈ lists c)
    (hvb : Own.Plain.Bounded bump.toNat v ∨ True)
    (hallocDisj : ∀ s ∈ slots, s.kind ≠ .free →
      s.address.toNat + classBytes s.cls ≤ b.toNat ∨ b.toNat + classBytes cls ≤ s.address.toNat)
    (hallocB : Allocated base bump' lists' b (classBytes cls)) :
    ∀ (rem j : Nat) (H : Heap nc) (ext : Nat → Nat) (mem0 mem : Memory) (e : Env),
      j + rem = n → 1 ≤ j →
      HeapOk H →
      UnifiedAllocatorReady H addresses mem0 ext context base bump limit slots lists →
      CanDup H v →
      MemFrame mem0 mem (fun y => AllocBytes context lists y ∨ CellBytes b cls y) →
      ArrayAllocator mem context base bump' limit lists' →
      e[1]? = some w1 → e[2]? = some (UInt64.ofNat n) → e[3]? = some b →
      ArrShell mem b 1 cls cap .boxed 0 →
      ElemsAt mem b .boxed 0 (List.replicate j w1) →
      (∃ (H' : Heap nc) (mem0' mem' : Memory) (e' : Env),
        Own.Plain.incList H (List.replicate rem v) = some H' ∧
        H'.size = H.size ∧ HeapOk H' ∧
        UnifiedAllocatorReady H' addresses mem0' (fun k => ext k + refsIn k (List.replicate rem v))
          context base bump limit slots lists ∧
        LiveTagPreserved H' addresses mem0 mem0' ∧
        MemFrame mem0' mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls y) ∧
        ArrayAllocator mem' context base bump' limit lists' ∧
        e'[2]? = some (UInt64.ofNat n) ∧ e'[3]? = some b ∧
        ArrShell mem' b 1 cls cap .boxed 0 ∧
        ElemsAt mem' b .boxed 0 (List.replicate n w1) ∧
        mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context (Frame.mk fn 3 0 (e.insert 4 (UInt64.ofNat j)) [] :: rest))
          (2 * rem)
          (State.mk mem' context (Frame.mk fn 5 0 e' [] :: rest))) ∨
      (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
        Sem.Reaches (semStep P)
          (State.mk mem context (Frame.mk fn 3 0 (e.insert 4 (UInt64.ofNat j)) [] :: rest))
          (clock + c) (.resource .heap)) := by
  intro rem
  induction rem with
  | zero =>
    intro j H ext mem0 mem e hj _ hHok hready _ hfr halloc _ he2 he3 hsh hel
    have hje : j = n := by omega
    subst hje
    have hfalse : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat j) = false := by
      rw [cond_ult_w64]; simp
    left
    refine ⟨H, mem0, mem, e.insert 4 (UInt64.ofNat j), rfl, rfl, hHok,
      hready.congr_external (by funext k; simp [refsIn]),
      fun _ _ _ _ _ _ _ => rfl, hfr, halloc,
      by env_lookup, by env_lookup, hsh, hel, rfl, rfl, fun rest => ?_⟩
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hfalse
      (evalArgs_nil _) rfl rfl (.refl _)
  | succ rem ih =>
    intro j H ext mem0 mem e hj _ hHok hready hdup hfr halloc he1 he2 he3 hsh hel
    have hcapLt := hsh.cap_lt
    have hjLt : j < n := by omega
    have htrue : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat n) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjLt
    -- Check `CountWord w1` disjointness when `w1` is a pointer!
    have hptrInfo : Cond.holds .tnz .w64 w1 1 = false →
        w1.toNat + 8 ≤ 2 ^ 64 ∧
        (∀ y, CountWord w1 y → ¬ AllocBytes context lists y ∧ ¬ CellBytes b cls y) := by
      intro heven
      obtain ⟨lv, rv, bv, slotV, _, _, hsmV, hskV, hsaV, hcellV⟩ :=
        hready.val_word_ptr_fit hw1 hdup heven
      rw [← hsaV]
      have hvV := hready.idle.slot_valid slotV hsmV
      have h8V := hready.idle.slot_bytes_pos hsmV
      have hbd := hready.idle.bounds
      have hneFree : slotV.kind ≠ .free := by rw [hskV]; intro hc; cases hc
      have hallocV := hready.idle.slot_allocated hsmV hneFree
      refine ⟨by omega, fun y hy => ⟨?_, ?_⟩⟩
      · unfold CountWord at hy
        exact hallocV.not_allocBytes hready.toArrayAllocator y (by omega) (by omega)
      · unfold CountWord at hy; unfold CellBytes
        rcases hallocDisj slotV hsmV hneFree with hd | hd <;> omega
    rcases hready.inc_or_fails hok.fns.inc hw1 hdup with
      ⟨H₁, mem0', hincH, hincStep, hready1, _, _⟩ | hfail0
    · -- `inc` succeeded on `(H, mem0)`! Transfer `IncStep` across `hfr` to `mem`!
      have htagStep : LiveTagPreserved H₁ addresses mem0 mem0' :=
        hready.incAll_liveTagPreserved (.cons hw1 .nil) (fun _ hu => by simp at hu; subst hu; exact hdup)
          (IncAll.cons hincStep (IncAll.nil _)) hHok (by simp [Own.Plain.incList, hincH])
      obtain ⟨mem1, hincM, hfr1, halloc1, hsh1, hel1, hrd1, hwr1⟩ :
          ∃ mem1, Returns0 P t.boxed.ops.inc (incEnv w1) mem context 0 mem1 ∧
            MemFrame mem0' mem1 (fun y => AllocBytes context lists y ∨ CellBytes b cls y) ∧
            ArrayAllocator mem1 context base bump' limit lists' ∧
            ArrShell mem1 b 1 cls cap .boxed 0 ∧
            ElemsAt mem1 b .boxed 0 (List.replicate j w1) ∧
            mem1.readable = mem.readable ∧ mem1.writable = mem.writable := by
        rcases hincStep with ⟨hodd, rfl⟩ | ⟨cnt, heven, hld0, hslt, rfl⟩ |
            ⟨cnt, cnt', heven, hld0, hnslt, hneMax, hadd, hwr0⟩
        · exact ⟨mem, inc_returns hok.fns.inc (Or.inl ⟨hodd, rfl⟩), hfr, halloc, hsh, hel, rfl, rfl⟩
        · obtain ⟨hw1Fit, hcwDisj⟩ := hptrInfo heven
          have h4 : (w1 + 4).toNat = w1.toNat + 4 := addr_toNat (i := 4) (by omega)
          have hldM : loadWord mem .w32 .zero (w1 + 4) = some cnt :=
            hfr.load hld0 (by rw [h4]; simp [X86.Width.bytes]; omega) (fun y y1 y2 hy => by
              rw [h4] at y1 y2; simp [X86.Width.bytes] at y2
              rcases hy with hy | hy
              · exact (hcwDisj y ⟨y1, y2⟩).1 hy
              · exact (hcwDisj y ⟨y1, y2⟩).2 hy)
          exact ⟨mem, inc_returns hok.fns.inc (Or.inr (Or.inl ⟨cnt, heven, hldM, hslt, rfl⟩)),
            hfr, halloc, hsh, hel, rfl, rfl⟩
        · obtain ⟨hw1Fit, hcwDisj⟩ := hptrInfo heven
          have hmem0'Eq : mem0' = storeCount mem0 w1 cnt' := by
            unfold Memory.write? at hwr0
            split at hwr0
            · exact (Except.ok.inj hwr0).symm
            · cases hwr0
          subst hmem0'Eq
          have h4 : (w1 + 4).toNat = w1.toNat + 4 := addr_toNat (i := 4) (by omega)
          have hldM : loadWord mem .w32 .zero (w1 + 4) = some cnt :=
            hfr.load hld0 (by rw [h4]; simp [X86.Width.bytes]; omega) (fun y y1 y2 hy => by
              rw [h4] at y1 y2; simp [X86.Width.bytes] at y2
              rcases hy with hy | hy
              · exact (hcwDisj y ⟨y1, y2⟩).1 hy
              · exact (hcwDisj y ⟨y1, y2⟩).2 hy)
          have hwrM : mem.write? .w32 (w1 + 4) cnt' = .ok (storeCount mem w1 cnt') :=
            hfr.write?_ok hwr0
          have hstepM : IncStep mem w1 (storeCount mem w1 cnt') :=
            Or.inr (Or.inr ⟨cnt, cnt', heven, hldM, hnslt, hneMax, hadd, hwrM⟩)
          have hfrCW : MemFrame mem (storeCount mem w1 cnt') (CountWord w1) := by
            have hf := storeCount_frame mem w1 cnt' hw1Fit
            exact ⟨hf.readable, hf.writable, fun y hy => hf.outside y (by unfold CountWord at hy; omega)⟩
          have halloc1' : ArrayAllocator (storeCount mem w1 cnt')
              context base bump' limit lists' :=
            halloc.frame hfrCW (fun y hy hAl' => by
              have hAl : AllocBytes context lists y := by
                rcases hAl' with hctx | ⟨c, a, ha, ha1, ha2⟩
                · exact Or.inl hctx
                · exact Or.inr ⟨c, a, hsub c a ha, ha1, ha2⟩
              exact (hcwDisj y hy).1 hAl)
          have h24b := hsh.classBytes_ge_24
          have hsh1' : ArrShell (storeCount mem w1 cnt') b 1 cls cap .boxed 0 :=
            hfrCW.arrShell hsh (fun y y1 y2 hy => (hcwDisj y hy).2 ⟨y1, by omega⟩)
          have hel1' : ElemsAt (storeCount mem w1 cnt') b .boxed 0
              (List.replicate j w1) := by
            intro idx hidx
            have hold := hel idx hidx
            obtain ⟨hia, hib⟩ := hsh.elem_toNat (j := idx) (by simp at hidx; omega)
            have hfitB := hsh.fit
            have hbw : ElemKind.boxed.width.bytes = ElemKind.boxed.bytes := rfl
            exact hfrCW.valAt hold (by simp only [Nat.zero_add]; rw [hia, hbw]; omega) (fun y y1 y2 hy => by
              simp only [Nat.zero_add] at y1 y2
              rw [hia] at y1 y2; rw [hbw] at y2; exact (hcwDisj y hy).2 ⟨by omega, by omega⟩)
          exact ⟨storeCount mem w1 cnt', inc_returns hok.fns.inc hstepM,
            memFrame_storeCount_both hfr hw1Fit, halloc1', hsh1', hel1', hfrCW.readable, hfrCW.writable⟩
      -- Now store `w1` at `elemAddr b .boxed j`!
      obtain ⟨hja, hjb⟩ := hsh1.elem_toNat (j := j) (by omega)
      have hfit := hsh1.fit
      have hbw : X86.Width.w64.bytes = ElemKind.boxed.bytes := rfl
      have hwr : mem1.write? .w64 (elemAddr b .boxed j) w1 =
          .ok (mem1.write .w64 (elemAddr b .boxed j) w1) := write?_ok (fun c hc => by
        have := hsh1.access (arrayPayloadOffset + ElemKind.boxed.bytes * j + c) (by omega)
        have hadd : elemAddr b .boxed j + UInt64.ofNat c =
            b + UInt64.ofNat (arrayPayloadOffset + ElemKind.boxed.bytes * j + c) := by
          apply UInt64.toNat_inj.mp
          rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
        rw [hadd]; exact this.2)
      let mem2 := mem1.write .w64 (elemAddr b .boxed j) w1
      have hfrW := MemFrame.write mem1 .w64 (elemAddr b .boxed j) w1 (by rw [hja]; omega)
      have hfrSt : MemFrame mem1 mem2 (CellBytes b cls) :=
        hfrW.mono (fun y hy => by unfold Span at hy; rw [hja] at hy; exact ⟨by omega, by omega⟩)
      have hfr2 : MemFrame mem0' mem2 (fun y => AllocBytes context lists y ∨ CellBytes b cls y) :=
        hfr1.trans (hfrSt.mono (fun _ hy => Or.inr hy))
      have halloc2 : ArrayAllocator mem2 context base bump' limit lists' :=
        halloc1.frame hfrSt (fun y hy => hallocB.not_allocBytes halloc1 y hy.1 hy.2)
      have hsh2 : ArrShell mem2 b 1 cls cap .boxed 0 :=
        hfrW.arrShell hsh1 (fun y y1 y2 hy => by
          unfold Span at hy; rw [hja] at hy; unfold arrayPayloadOffset at hy; omega)
      have hel2 : ElemsAt mem2 b .boxed 0 (List.replicate (j + 1) w1) := by
        intro idx hidx
        simp only [List.length_replicate] at hidx
        rw [List.getElem_replicate, Nat.zero_add]
        by_cases hji : idx = j
        · subst hji
          exact valAt_write (by rw [hbw]; exact hsh1.readable_at (by omega))
        · have hold := hel1 idx (by simp; omega)
          rw [List.getElem_replicate, Nat.zero_add] at hold
          obtain ⟨hia, hib⟩ := hsh1.elem_toNat (j := idx) (by omega)
          have hbw2 : ElemKind.boxed.width.bytes = ElemKind.boxed.bytes := rfl
          exact hfrW.valAt hold (by rw [hia, hbw2]; omega) (fun y y1 y2 hy => by
            unfold Span at hy; rw [hja] at hy; rw [hbw] at hy; rw [hia] at y1 y2; rw [hbw2] at y2
            have hne : idx < j := by omega
            have : ElemKind.boxed.bytes * idx + ElemKind.boxed.bytes ≤ ElemKind.boxed.bytes * j := by
              show 8 * idx + 8 ≤ 8 * j; omega
            omega)
      obtain ⟨hsz1, hc1⟩ := inc1_cell_exact hincH hHok
      have hHok1 : HeapOk H₁ := by
        intro loc r m bd hcl
        rw [hc1 loc] at hcl
        cases h0 : H.cell? loc with
        | none => simp [h0] at hcl
        | some c => cases c with
          | dead => simp [h0] at hcl
          | live r0 m0 b0 => cases m0 with
            | static => simp [h0] at hcl; rcases hcl with ⟨rfl, rfl, rfl⟩; exact hHok loc r0 .static b0 h0
            | dyn => simp [h0] at hcl; rcases hcl with ⟨rfl, rfl, rfl⟩
                     have := hHok loc r0 .dyn b0 h0; exact ⟨rfl, by omega, this.2.2⟩
      have hdup1 : CanDup H₁ v := by
        cases v with
        | lit _ | ctor0 _ | erased => trivial
        | loc lv =>
          simp only [CanDup, dynCount] at hdup ⊢
          rw [hc1 lv]
          cases h0 : H.cell? lv with
          | none => simp [h0] at hdup
          | some c => cases c with
            | dead => simp [h0] at hdup
            | live r0 m0 b0 => cases m0 with
              | static => simp [h0] at hdup
              | dyn => simp [h0] at hdup ⊢; omega
      let e' := (e.insert 4 (UInt64.ofNat j)).insert 5 (UInt64.ofNat (j + 1))
      have hstepPre : ∀ rest, Sem.Star (semStep P)
          (State.mk mem context (Frame.mk fn 3 0 (e.insert 4 (UInt64.ofNat j)) [] :: rest)) 2
          (State.mk mem2 context (Frame.mk fn 3 0 (e'.insert 4 (UInt64.ofNat (j + 1))) [] :: rest)) := by
        intro rest
        refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) htrue
          (evalArgs_nil _) rfl rfl ?_
        refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
          (evalArgs1 (by arg_eval)) hok.fns.inc rfl hincM ?_ (by omega)
        refine star_store hfn rfl (by body_pos) rfl
          (elemAt_eval (by env_lookup) (by env_lookup) (by omega)) (by arg_eval) hwr ?_
        refine star_assign hfn rfl (by body_pos) rfl
          (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 j 1 (by omega))) ?_
        exact star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
      rcases ih (j + 1) H₁ (fun k => ext k + refsIn k [v]) mem0' mem2 e' (by omega) (by omega)
          hHok1 hready1 hdup1 hfr2 halloc2 (by unfold e'; env_lookup) (by unfold e'; env_lookup)
          (by unfold e'; env_lookup) hsh2 hel2 with
        ⟨H', mem0'', mem', eEnd, hincRest, hszRest, hHok', hready', htagRest, hfr', halloc', he2', he3',
          hsh', hel', hrd', hwr', hrun'⟩ | hfailRest
      · left
        have hincAll : Own.Plain.incList H (List.replicate (rem + 1) v) = some H' := by
          simp only [List.replicate_succ, Own.Plain.incList, hincH, bind, Option.bind]; exact hincRest
        have hextEq : (fun k => ext k + refsIn k [v] + refsIn k (List.replicate rem v)) =
            (fun k => ext k + refsIn k (List.replicate (rem + 1) v)) := by
          funext k; simp only [List.replicate_succ, refsIn]; omega
        have htagAll : LiveTagPreserved H' addresses mem0 mem0'' := by
          intro l' r' m' b' addr' hc' ha'
          obtain ⟨_, hcRest⟩ := incList_cell_exact hincRest hHok1
          rw [hcRest l'] at hc'
          cases h1c : H₁.cell? l' with
          | none => simp [h1c] at hc'
          | some c1 => cases c1 with
            | dead => simp [h1c] at hc'
            | live r1 m1 b1 =>
              have hrec : LiveTagPreserved H' addresses mem0' mem0'' := htagRest
              cases m1 with
              | static =>
                simp [h1c] at hc'; rcases hc' with ⟨rfl, rfl, rfl⟩
                exact (hrec l' r1 .static b1 addr' (by rw [hcRest l', h1c]) ha').trans
                  (htagStep l' r1 .static b1 addr' h1c ha')
              | dyn =>
                simp [h1c] at hc'; rcases hc' with ⟨rfl, rfl, rfl⟩
                exact (hrec l' _ .dyn b1 addr' (by rw [hcRest l', h1c]) ha').trans
                  (htagStep l' r1 .dyn b1 addr' h1c ha')
        refine ⟨H', mem0'', mem', eEnd, hincAll, hszRest.trans hsz1, hHok',
          hready'.congr_external hextEq, htagAll, hfr', halloc', he2', he3', hsh', hel',
          hrd'.trans (hfrSt.readable.trans hrd1),
          hwr'.trans (hfrSt.writable.trans hwr1),
          fun rest => ?_⟩
        have hcomb := (hstepPre rest).trans (hrun' rest)
        simpa [Nat.mul_succ, Nat.add_comm] using hcomb
      · right
        intro rest
        obtain ⟨c, hc⟩ := hfailRest rest
        refine ⟨c + 2, fun clock => ?_⟩
        have := Sem.Reaches.star (hstepPre rest) (hc clock)
        rwa [show clock + c + 2 = clock + (c + 2) by omega] at this
    · -- `inc_or_fails` failed on `(H, mem0)` because `v = .loc lv` is saturated at `maxCount`!
      right
      intro rest
      refine ⟨1, fun clock => ?_⟩
      -- Show `w1` is saturated in `mem` as well via `hfr`!
      have hfailM : Sem.Reaches (semStep P)
          (State.mk mem context (Frame.mk t.boxed.ops.inc 0 0 (incEnv w1) [] ::
            Frame.mk fn 4 1 (e.insert 4 (UInt64.ofNat j)) [] :: rest))
          clock (.resource .heap) := by
        have hbadCaller : ∀ m, Sem.Reaches (semStep P)
            (State.mk m context [Frame.mk fn 99 0 e []]) 0 .stuck := fun m => by
          refine .final ?_
          have h99 : (wrapReplicate t.boxed).blocks[99]? = none :=
            Array.getElem?_eq_none (by simp [wrapReplicate])
          have hs : semStep P (State.mk m context [Frame.mk fn 99 0 e []]) = .stuck := by
            simp [semStep, step, Step.toSem, hfn, h99]
          rw [hs]; exact .stuck
        cases v with
        | lit _ | ctor0 _ | erased =>
          exfalso
          have hodd := valueWord_nonloc_odd hw1 (fun _ hc => by cases hc)
          have hstep0 : IncStep mem0 w1 mem0 := Or.inl ⟨hodd, rfl⟩
          have hret := inc_returns (ctx := context) hok.fns.inc hstep0
          have hst := hret (Frame.mk fn 99 0 e []) [] rfl
          have hre := hfail0 [Frame.mk fn 99 0 e []] 0
          have hdet := hre.det (Sem.Reaches.star hst (hbadCaller mem0))
          cases hdet
        | loc lv =>
          have hdy : 0 < dynCount H lv := hdup
          cases hcl : H.cell? lv with
          | none => simp [dynCount, hcl] at hdy
          | some c => cases c with
            | dead => simp [dynCount, hcl] at hdy
            | live rc cm bd => cases cm with
              | static => simp [dynCount, hcl] at hdy
              | dyn =>
                obtain ⟨_, slotV, hsmV, hskV, haV, hcellV⟩ := hready.idle.live_slot hcl
                have hweq : w1 = slotV.address := Option.some.inj (hw1.symm.trans haV)
                subst hweq
                have heven := hcellV.pointer_branch
                obtain ⟨hw1Fit, hcwDisj⟩ := hptrInfo heven
                have hrcMax : rc = maxCount := by
                  by_cases hsat : rc = maxCount
                  · exact hsat
                  · exfalso
                    have hpos := hcellV.positive; have hmax := hcellV.bounded
                    have h16 := hcellV.classBytes_ge_16; have hfitV := hcellV.fit
                    have hwr0 : mem0.write? .w32 (slotV.address + 4) (UInt64.ofNat rc) =
                        .ok (storeCount mem0 slotV.address (UInt64.ofNat rc)) :=
                      write?_ok (fun idx hidx => by
                        have h4 : idx < 4 := by simp [X86.Width.bytes] at hidx; omega
                        rw [Procs.cell_offset4]; exact (hcellV.access (4 + idx) (by omega)).2)
                    have hstep0 : IncStep mem0 slotV.address (storeCount mem0 slotV.address (UInt64.ofNat rc)) := by
                      have hb32 : (2 : Nat) ^ X86.Width.w32.bits = 2 ^ 32 := rfl
                      have hneM : Cond.holds .eq .w32 (UInt64.ofNat (rc - 1)) (UInt64.ofNat (maxCount - 1)) = false := by
                        rw [cond_eq_ofNat .w32 (by unfold maxCount at hmax; rw [hb32]; omega)
                          (by unfold maxCount; rw [hb32]; omega)]
                        simp; omega
                      have hadd1 : BinOp.eval .add .w32 (UInt64.ofNat (rc - 1)) 1 = some (UInt64.ofNat rc) := by
                        rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
                          binOp_add_ofNat .w32 (by unfold maxCount at hmax; rw [hb32]; omega)]
                        congr 2; omega
                      exact Or.inr (Or.inr ⟨UInt64.ofNat (rc - 1), UInt64.ofNat rc, heven,
                        hcellV.count_load, hcellV.rc_not_slt_zero, hneM, hadd1, hwr0⟩)
                    have hret := inc_returns (ctx := context) hok.fns.inc hstep0
                    have hst := hret (Frame.mk fn 99 0 e []) [] rfl
                    have hre := hfail0 [Frame.mk fn 99 0 e []] 0
                    have hdet := hre.det (Sem.Reaches.star hst (hbadCaller _))
                    cases hdet
                subst hrcMax
                have h4 : (slotV.address + 4).toNat = slotV.address.toNat + 4 := addr_toNat (i := 4) (by omega)
                have hldM : loadWord mem .w32 .zero (slotV.address + 4) = some (UInt64.ofNat (maxCount - 1)) :=
                  hfr.load hcellV.count_load (by rw [h4]; simp [X86.Width.bytes]; omega) (fun y y1 y2 hy => by
                    rw [h4] at y1 y2; simp [X86.Width.bytes] at y2
                    rcases hy with hy | hy
                    · exact (hcwDisj y ⟨y1, y2⟩).1 hy
                    · exact (hcwDisj y ⟨y1, y2⟩).2 hy)
                have heqMax : Cond.holds .eq .w32 (UInt64.ofNat (maxCount - 1))
                    (UInt64.ofNat (maxCount - 1)) = true := by simp [Cond.holds]
                have hrunInc : Sem.Star (semStep P)
                    (State.mk mem context (Frame.mk t.boxed.ops.inc 0 0 (incEnv slotV.address) [] ::
                      Frame.mk fn 4 1 (e.insert 4 (UInt64.ofNat j)) [] :: rest)) 0
                    (State.mk mem context (Frame.mk t.boxed.ops.inc 4 0
                      ((incEnv slotV.address).insert 1 (UInt64.ofNat (maxCount - 1))) [] ::
                      Frame.mk fn 4 1 (e.insert 4 (UInt64.ofNat j)) [] :: rest)) := by
                  unfold incEnv
                  refine star_br_false_fwd hok.fns.inc rfl rfl rfl rfl (by arg_eval) (by arg_eval) heven
                    (evalArgs_nil _) rfl rfl ?_
                  refine star_assign hok.fns.inc rfl (by decide) rfl
                    (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hldM) ?_
                  refine star_br_false_fwd hok.fns.inc rfl rfl rfl rfl (by arg_eval) (by arg_eval)
                    hcellV.rc_not_slt_zero (evalArgs_nil _) rfl rfl ?_
                  exact star_br_true_fwd hok.fns.inc rfl rfl rfl rfl (by arg_eval) (by arg_eval) heqMax
                    (evalArgs_nil _) rfl rfl (.refl _)
                exact Sem.Reaches.star (c := 0) hrunInc
                  (reaches_fail (lbl := 4) (pos := 0) hok.fns.inc rfl rfl rfl)
      have hpre : Sem.Star (semStep P)
          (State.mk mem context (Frame.mk fn 3 0 (e.insert 4 (UInt64.ofNat j)) [] :: rest)) 0
          (State.mk mem context (Frame.mk fn 4 0 (e.insert 4 (UInt64.ofNat j)) [] :: rest)) :=
        star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) htrue
          (evalArgs_nil _) rfl rfl (.refl _)
      exact Sem.Reaches.star (c := 0) hpre
        (reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hok.fns.inc rfl hfailM)

theorem wrapReplicate_specN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapReplicate t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .replicate).args vs) ≤ external k)
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (heval : Own.Plain.evalArr H .replicate vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) .boxed .replicate H H' res addresses mem
        (arrNextExternal external .replicate vs res) context base bump limit slots := by
  match vs, heval with
  | [nv, v], heval =>
    obtain ⟨w0, w1, rfl, hw0, hw1⟩ := listRel_2 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hnat : (Own.pmodel H).asNat (.val nv) with
    | none => simp [hnat] at heval
    | some n =>
      have hnvIn : nv.natIn H = some n := by rw [← Own.PVal.asNat_val]; exact hnat
      obtain ⟨xn, m, hsub, hror, hm64, hm1, hm2⟩ := natDecode_word h hw0 hnvIn
      rw [hnat] at heval
      simp only [Own.pmodel, ← List.map_replicate, Own.Plain.pvals_map] at heval
      have hcons' : ∀ k, refsIn k [v] ≤ external k := by
        simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
      refine ⟨w0, w1, rfl, ?_⟩
      by_cases hbig : 2 ^ 63 ≤ n
      · -- A natural held in a leaf cell decodes to `m ≥ 2^63`, above every capacity.
        have hmBig := hm2 hbig
        have hnz : Cond.holds .eq .w64 (UInt64.ofNat m) (UInt64.ofNat 0) = false := by
          rw [cond_eq_w64]
          exact beq_false_of_ne (fun hq => by
            have := congrArg UInt64.toNat hq
            rw [u64_toNat_ofNat_lt hm64, u64_toNat_ofNat_lt (by decide)] at this; omega)
        let e2 := ((env2 w0 w1).insert 6 xn).insert 2 (UInt64.ofNat m)
        have hto2 : ∀ rest, Sem.Star (semStep P)
            (State.mk mem context (Frame.mk fn 0 0 (env2 w0 w1) [] :: rest)) 0
            (State.mk mem context (Frame.mk fn 2 0 e2 [] :: rest)) := fun rest =>
          star_assign hfn rfl (by body_pos) rfl
            (rhs_bin_eval (by unfold env2; arg_eval) (by arg_eval) hsub)
            (star_assign hfn rfl (by body_pos) rfl
              (rhs_bin_eval (by arg_eval) (by arg_eval) hror)
              (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
                (evalArgs_nil _) rfl rfl (.refl _)))
        have href := refused_of_not_can (bump := bump) (limit := limit) (lists := lists)
          (k := .boxed) (n := m) (fun hc => by have := ElemKind.maxCap_lt .boxed; have := hc.1; omega)
        refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨3, fun clock => ?_⟩)
        have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
          (reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by unfold e2; arg_eval))
            hok.fns.alloc rfl
            (alloc_refuses hok.fns.alloc hok.fns.classFor hok.fns.classWords h.toArrayAllocator
              hm64 href _ clock))
        simpa [Nat.add_assoc] using hcomb
      have hn63 : n < 2 ^ 63 := by omega
      rw [hm1 hn63] at hror
      obtain rfl := natIn_lit_of_lt hnvIn hn63
      have hn64 : n < 2 ^ 64 := by omega
      have hvMem : v ∈ [.lit (.nat n), v] := by simp
      cases n with
      | zero =>
        -- `n = 0`: drop `v`, return `1`
        simp only [List.replicate_zero, Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig] at heval
        cases hdrop : dropAll H [v] with
        | none => simp [hdrop, Sem.Result.ofOption] at heval
        | some H₂ =>
          simp only [hdrop, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
            Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have hextEq : (fun k => arrNextExternal external .replicate [.lit (.nat 0), v]
              (.ctor0 (Fir.arrInfo 0)) k + refsIn k [v]) = external := by
            funext k; have hhc := hcons' k
            simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens]
            have h0 : refsIn k [.ctor0 (Fir.arrInfo 0)] = 0 := by simp [refsIn]
            rw [h0, Nat.add_zero]; omega
          obtain ⟨H₂', mem', slots', lists', cd, hkept', hdrop', hready', hprot', htag', hdecRet⟩ :=
            decArr_release_unified_tags_kept hok.dec (h.congr_external hextEq.symm) hw1
          have hHeq : H₂' = H₂ := Option.some.inj (hdrop'.symm.trans hdrop)
          subst hHeq
          refine Or.inl ⟨1, mem', bump, addresses, slots', lists', cd + 1, ?_, hready', hkept',
            valueWord_emptyArr addresses, fun _ _ => rfl,
            decArr_compose_arrKinds (ArrKindsPreserved.refl H addresses mem) hdrop' htag',
            trivial, hprot'.readable, hprot'.writable⟩
          refine returns1_of_star (lbl := 1) (env' := ((env2 w0 w1).insert 6 xn).insert 2 (UInt64.ofNat 0))
            hfn rfl rfl (by arg_eval) (fun rest => ?_)
          refine star_assign hfn rfl (by body_pos) rfl
            (rhs_bin_eval (by unfold env2; arg_eval) (by arg_eval) hsub) ?_
          refine star_assign hfn rfl (by body_pos) rfl
            (rhs_bin_eval (by arg_eval) (by arg_eval) hror) ?_
          refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
            (evalArgs_nil _) rfl rfl ?_
          exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
            (evalArgs1 (by unfold env2; arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
      | succ k =>
        -- `n = k + 1 > 0`: allocate boxed array (blocks 2..5)!
        have hnz : Cond.holds .eq .w64 (UInt64.ofNat (k + 1)) (UInt64.ofNat 0) = false := by
          rw [cond_eq_w64]
          exact beq_false_of_ne (fun hq => by
            have := congrArg UInt64.toNat hq
            rw [u64_toNat_ofNat_lt hn64, u64_toNat_ofNat_lt (by decide)] at this; omega)
        let e2 := ((env2 w0 w1).insert 6 xn).insert 2 (UInt64.ofNat (k + 1))
        have hto2 : ∀ rest, Sem.Star (semStep P)
            (State.mk mem context (Frame.mk fn 0 0 (env2 w0 w1) [] :: rest)) 0
            (State.mk mem context (Frame.mk fn 2 0 e2 [] :: rest)) := fun rest =>
          star_assign hfn rfl (by body_pos) rfl
            (rhs_bin_eval (by unfold env2; arg_eval) (by arg_eval) hsub)
            (star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hror)
              (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnz
                (evalArgs_nil _) rfl rfl (.refl _)))
        have hplace : Own.Plain.placeCopy H .replicate [.lit (.nat (k + 1)), v]
            (List.replicate (k + 1) v) = .ok (res, H') := by
          simpa [List.replicate_succ, Own.Plain.placeArr, Own.Plain.inPlace] using heval
        by_cases hcan : k + 1 ≤ ElemKind.boxed.maxCap ∧
            AllocRoom bump limit lists .boxed (k + 1)
        · obtain ⟨hcapLe, hroom⟩ := hcan
          obtain ⟨b, m1, bump', lists', hallocRet, hd⟩ :=
            alloc_returns hok.fns.alloc hok.fns.classFor hok.fns.classWords h.toArrayAllocator hcapLe hroom
          obtain ⟨_, _, hcapK⟩ := allocClass_spec .boxed hcapLe
          have h0lt : 0 < ElemKind.boxed.capOfClass (allocClass .boxed (k + 1)) := by omega
          obtain ⟨hw0Elem, _, _⟩ := hd.cell.push_writes (by simpa using h0lt) w1
          have h24 : elemAddr b .boxed 0 = b + 24 := by unfold elemAddr arrayPayloadOffset; simp
          let m2 := m1.write .w64 (elemAddr b .boxed 0) w1
          obtain ⟨h0a, h0b⟩ := hd.cell.shell.elem_toNat h0lt
          have hfit0 := hd.cell.shell.fit
          have hbw : X86.Width.w64.bytes = ElemKind.boxed.bytes := rfl
          have hfrW0 := MemFrame.write m1 .w64 (elemAddr b .boxed 0) w1 (by rw [h0a]; omega)
          have hfr12 := memFrame_arrElem_write (x := w1) hd.cell h0lt
          have hfrM2 : MemFrame mem m2 (fun y => AllocBytes context lists y ∨
              CellBytes b (allocClass .boxed (k + 1)) y) :=
            hd.frame.trans (hfr12.mono (fun _ hy => Or.inr hy))
          have halloc2 : ArrayAllocator m2 context base bump' limit lists' :=
            hd.alloc.frame hfr12 (fun y hy => hd.allocated.not_allocBytes hd.alloc y hy.1 hy.2)
          have hsh2 : ArrShell m2 b 1 (allocClass .boxed (k + 1))
              (ElemKind.boxed.capOfClass (allocClass .boxed (k + 1))) .boxed 0 :=
            hfrW0.arrShell hd.cell.shell (fun y y1 y2 hy => by
              unfold Span at hy; rw [h0a] at hy; unfold arrayPayloadOffset at hy; omega)
          have hel2 : ElemsAt m2 b .boxed 0 (List.replicate 1 w1) := by
            intro idx hidx
            simp only [List.length_replicate] at hidx
            have hidx0 : idx = 0 := by omega
            subst hidx0
            simp only [List.getElem_replicate, Nat.zero_add]
            exact valAt_write (by rw [hbw]; exact hd.cell.shell.readable_at (by omega))
          have hallocDisj : ∀ s ∈ slots, s.kind ≠ .free →
              s.address.toNat + classBytes s.cls ≤ b.toNat ∨
              b.toNat + classBytes (allocClass .boxed (k + 1)) ≤ s.address.toNat := by
            intro s hs hnf
            exact (hd.keeps s.address (classBytes s.cls) (h.idle.slot_allocated hs hnf)).2
          let e3 := e2.insert 3 b
          have hpreLoop : ∀ rest, Sem.Star (semStep P)
              (State.mk mem context (Frame.mk fn 0 0 (env2 w0 w1) [] :: rest)) 3
              (State.mk m2 context (Frame.mk fn 3 0 (e3.insert 4 (UInt64.ofNat 1)) [] :: rest)) := by
            intro rest
            refine star_trans0 (hto2 rest) ?_
            refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
              (evalArgs1 (by unfold e2; arg_eval)) hok.fns.alloc rfl hallocRet ?_ rfl
            simp only [List.length_nil, h24] at hw0Elem
            refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval (off := 24) (by env_lookup))
              (by unfold e2 env2; arg_eval) hw0Elem ?_
            exact star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
          rcases wrapReplicate_loop hok hfn hcapK (by omega) hw1 hd.step hd.sub (Or.inr trivial)
              hallocDisj hd.allocated k 1 H external mem m2 e3 (by omega) (by omega) hHok h
              (hdup v hvMem) hfrM2 halloc2 (by unfold e3 e2 env2; env_lookup)
              (by unfold e3 e2; env_lookup) (by unfold e3; env_lookup) hsh2 hel2 with
            ⟨H₀, mem0', m3, eEnd, hincK, hsz0, hHok0, hready0, htagLoop, hfr3, halloc3, he2End, he3End,
              hsh3, hel3, hrd3, hwr3, hloopRun⟩ | hloopFail
          · -- Loop succeeded! Write size `k + 1` at `b + 8` and finish!
            have hwrSz : m3.write? .w64 (b + 8) (UInt64.ofNat (k + 1)) =
                .ok (m3.write .w64 (b + 8) (UInt64.ofNat (k + 1))) :=
              hsh3.write_ok (off := 8) (w := .w64) (by have := hsh3.classBytes_ge_24; simp [X86.Width.bytes]; omega) _
            let m4 := m3.write .w64 (b + 8) (UInt64.ofNat (k + 1))
            have h8b := hsh3.off8; have h24b := hsh3.classBytes_ge_24; have hfitB := hsh3.fit
            have hfrWsz := MemFrame.write m3 .w64 (b + 8) (UInt64.ofNat (k + 1))
              (by rw [h8b]; simp [X86.Width.bytes]; omega)
            have hfrSz : MemFrame m3 m4 (CellBytes b (allocClass .boxed (k + 1))) :=
              hfrWsz.mono (fun y hy => by
                unfold Span at hy; rw [h8b] at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)
            have halloc4 : ArrayAllocator m4 context base bump' limit lists' :=
              halloc3.frame hfrSz (fun y hy => hd.allocated.not_allocBytes halloc3 y hy.1 hy.2)
            have hfr4 : MemFrame mem0' m4 (fun y => AllocBytes context lists y ∨
                CellBytes b (allocClass .boxed (k + 1)) y) :=
              hfr3.trans (hfrSz.mono (fun _ hy => Or.inr hy))
            have hcell4 : ArrCell m4 b 1 (allocClass .boxed (k + 1))
                (ElemKind.boxed.capOfClass (allocClass .boxed (k + 1))) .boxed
                (List.replicate (k + 1) w1) := by
              have hsh4 : ArrShell m4 b 1 (allocClass .boxed (k + 1))
                  (ElemKind.boxed.capOfClass (allocClass .boxed (k + 1))) .boxed
                  (List.replicate (k + 1) w1).length := by
                refine ⟨hsh3.aligned, hsh3.nonzero, hsh3.cls_lo, hsh3.cls_hi, hsh3.refs_pos, hsh3.refs_le,
                  hsh3.fit, by simp; exact hcapK, hsh3.cap_fit,
                  fun j hj => by simpa [m4, Memory.write] using hsh3.access j hj,
                  hfrWsz.wordAt hsh3.header_word (by omega)
                    (fun y h1 h2 hy => by unfold Span at hy; rw [h8b] at hy; simp [X86.Width.bytes] at hy; omega),
                  by simp only [List.length_replicate]; exact wordAt_write64 (fun i hi => hsh3.size_word.readable i hi),
                  hfrWsz.wordAt hsh3.cap_word (by rw [hsh3.off16]; omega)
                    (fun y h1 h2 hy => by unfold Span at hy; rw [h8b] at hy; rw [hsh3.off16] at h1 h2; simp [X86.Width.bytes] at hy; omega)⟩
              refine ⟨hsh4, ?_, fun x hx => ElemKind.boxed_fits x⟩
              intro idx hidx
              have hold := hel3 idx hidx
              simp only [Nat.zero_add] at hold
              obtain ⟨hia, hib⟩ := hsh3.elem_toNat (j := idx) (by simp at hidx; omega)
              have hbw2 : ElemKind.boxed.width.bytes = ElemKind.boxed.bytes := rfl
              exact hfrWsz.valAt hold (by rw [hia, hbw2]; omega)
                (fun y y1 y2 hy => by
                  unfold Span at hy; rw [h8b] at hy; rw [hia] at y1 y2
                  simp [X86.Width.bytes] at hy; unfold arrayPayloadOffset at y1; omega)
            -- Connect `(H₀.alloc .rc (arrBody (replicate (k + 1) v))).2` to `H'` via `dropAll_cancel_inc_alloc`!
            unfold Own.Plain.placeCopy at hplace
            cases hincAll : Own.Plain.incList H (List.replicate (k + 1) v) with
            | none => simp [hincAll] at hplace
            | some H₁ =>
              simp only [hincAll, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
              rw [List.replicate_succ] at hincAll
              rw [dropAll_cancel_inc_alloc hHok hincK hincAll] at hplace
              simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                Prod.mk.injEq] at hplace
              obtain ⟨hsz1, _⟩ := incList_cell_exact hincAll hHok
              obtain ⟨rfl, rfl⟩ := hplace
              have hresEq : (H₁.alloc .rc (Own.Plain.arrBody (List.replicate (k + 1) v))).1 = .loc H.size := by
                simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
              obtain ⟨_, hc0⟩ := incList_cell_exact hincK hHok
              have hfl0 : ∀ child, .loc child ∈ List.replicate (k + 1) v →
                  ∃ cr cb, H₀.cell? child = some (.live cr .dyn cb) := by
                intro child hm
                have hve : RVal.loc child = v := List.eq_of_mem_replicate hm
                have hdv := hdup v hvMem; rw [← hve] at hdv
                cases hch : H.cell? child with
                | none => simp [CanDup, dynCount, hch] at hdv
                | some c => cases c with
                  | dead => simp [CanDup, dynCount, hch] at hdv
                  | live cr cm cb => cases cm with
                    | static => simp [CanDup, dynCount, hch] at hdv
                    | dyn => exact ⟨cr + refsIn child (List.replicate k v), cb, by rw [hc0 child, hch]⟩
              have hvb0 : ∀ u ∈ List.replicate (k + 1) v, Own.Plain.Bounded H₀.size u := by
                intro u hu; rw [hsz0, List.eq_of_mem_replicate hu]; exact hbnd v hvMem
              have hbal' : Balance (H₀.alloc .rc (Own.Plain.arrBody (List.replicate (k + 1) v))).2
                  (arrNextExternal external .replicate [.lit (.nat (k + 1)), v] (.loc H.size)) [] := by
                intro loc
                have hb0 := hready0.idle.balance loc
                simp only [Option.toList_none, List.nil_append, unifiedCursorTokens,
                  List.map_nil, List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
                rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
                have hhc := hcons' loc
                by_cases hk : loc = H.size
                · subst hk
                  have hdz : dynCount H₀ H.size = 0 := by rw [← hsz0]; exact Own.Rc.dynCount_fresh H₀
                  rw [hdz] at hb0
                  have hru : refsIn H.size (List.replicate (k + 1) v) = 0 := by
                    apply Own.Plain.refsIn_zero_of_avoid
                    intro u hu heq; subst heq
                    have hbm : H.size < H₀.size := hvb0 _ hu; omega
                  have hrv0 : refsIn H.size [v] = 0 := by
                    apply Own.Plain.refsIn_zero_of_avoid
                    intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
                    have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                  have hres1 : refsIn H.size [.loc H.size] = 1 := by simp [refsIn]
                  simp only [hsz0, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                    Own.Plain.arrSig, arrResTokens, Own.Plain.arrBody, hru, hrv0, hres1, Nat.sub_zero]
                  omega
                · have hne' : ¬ RVal.loc H.size = RVal.loc loc := fun e => by cases e; exact hk rfl
                  have hres0 : refsIn loc [.loc H.size] = 0 := by simp [refsIn, hne']
                  have hrep : refsIn loc (List.replicate (k + 1) v) =
                      refsIn loc [v] + refsIn loc (List.replicate k v) := by
                    rw [List.replicate_succ]; simp [refsIn]
                  simp only [hsz0, hk, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals,
                    Own.Plain.arrSig, arrResTokens, Own.Plain.arrBody, hrep, hres0, Nat.add_zero]
                  omega
              obtain ⟨slots', hkept', hready'⟩ := hready0.install_fresh_arr_kept hHok0 trivial (by simp) hd.step halloc4 hcell4
                (listRel_replicate (R := fun u w => valueWord addresses u = some w) hw1 (k + 1))
                hvb0 hfr4 hfl0 hbal'
              have hak1 := hready0.allocStep_arrKindsPreserved
                (H' := (H₀.alloc .rc (Own.Plain.arrBody (List.replicate (k + 1) v))).2)
                hd.step hfr4 (fun l' r' m' b' hl' hc' => by
                  rw [(Own.Proof.Ext.alloc .rc H₀ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
              rw [hsz0] at hready' hak1
              have hak' := incList_compose_arrKinds hHok hincK htagLoop hak1
                (fun l' r' m' b' hl' hc' => by
                  rw [(Own.Proof.Ext.alloc .rc H₀ _).2 l' (by omega)] at hc'; exact ⟨r', m', b', hc'⟩)
              have hnew' : LiveArrKind (placeAddr addresses H.size b) m4 H.size .boxed :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcell4
              rw [hresEq]
              refine Or.inl ⟨b, m4, bump', placeAddr addresses H.size b, slots', lists', 3 + 2 * k,
                ?_, hready', hkept', placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                hak', hnew',
                hfrSz.readable.trans (hrd3.trans hfrM2.readable),
                hfrSz.writable.trans (hwr3.trans hfrM2.writable)⟩
              refine returns1_of_star (lbl := 5) (env' := eEnd) hfn rfl rfl (by arg_eval) (fun rest => ?_)
              have h12 := (hpreLoop rest).trans (hloopRun rest)
              exact h12.trans (star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 he3End)
                (by arg_eval) hwrSz (.refl _))
          · -- Loop hit refcount saturation!
            refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
            obtain ⟨c, hc⟩ := hloopFail rest
            refine ⟨c + 3, fun clock => ?_⟩
            have := Sem.Reaches.star (hpreLoop rest) (hc clock)
            rwa [show clock + c + 3 = clock + (c + 3) by omega] at this
        · -- `alloc (k + 1)` refused!
          have href := refused_of_not_can hcan
          refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨3, fun clock => ?_⟩)
          have hcomb := Sem.Reaches.star (c := 0) (hto2 rest)
            (reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by unfold e2; arg_eval))
              hok.fns.alloc rfl
              (alloc_refuses hok.fns.alloc hok.fns.classFor hok.fns.classWords h.toArrayAllocator
                hn64 href _ clock))
          simpa [Nat.add_assoc] using hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 8. `wrapExtract` -/

/-- `extractList` reads its bounds only up to the list's length, so a decoded bound (equal below
`2^63`, at least `2^63` above it) gives the same slice of a list shorter than `2^63`. -/
theorem extractList_decoded {α : Type} (xs : List α) {s t s' t' : Nat} (hlen : xs.length < 2 ^ 63)
    (hs1 : s < 2 ^ 63 → s' = s) (hs2 : 2 ^ 63 ≤ s → 2 ^ 63 ≤ s')
    (ht1 : t < 2 ^ 63 → t' = t) (ht2 : 2 ^ 63 ≤ t → 2 ^ 63 ≤ t') :
    Src.ArraySpec.extractList xs s t = Src.ArraySpec.extractList xs s' t' := by
  unfold Src.ArraySpec.extractList
  have hmin : min t xs.length = min t' xs.length := by
    by_cases ht : t < 2 ^ 63
    · rw [ht1 ht]
    · have := ht2 (by omega); omega
  rw [hmin]
  by_cases hs : s < 2 ^ 63
  · rw [hs1 hs]
  · have := hs2 (by omega)
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), List.take_nil,
      List.take_nil]

theorem wrapExtract_specN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapExtract t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .extract vs)
    (heval : Own.Plain.evalArr H .extract vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) .boxed .extract H H' res addresses mem
        (arrNextExternal external .extract vs res) context base bump limit slots := by
  match vs, heval with
  | [a, stV, spV], heval =>
    obtain ⟨w0, w1, w2, rfl, hw0, hw1, hw2⟩ := listRel_3 hrel
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasP : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasP] at heval
    | some ps =>
      cases hst : (Own.pmodel H).asNat (.val stV) with
      | none => simp [hasP, hst] at heval
      | some start =>
        cases hsp : (Own.pmodel H).asNat (.val spV) with
        | none => simp [hasP, hst, hsp] at heval
        | some stop =>
          have hstIn : stV.natIn H = some start := by rw [← Own.PVal.asNat_val]; exact hst
          have hspIn : spV.natIn H = some stop := by rw [← Own.PVal.asNat_val]; exact hsp
          obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
          rw [hasP, hst, hsp] at heval
          simp only [Own.pmodel] at heval
          have hmapEx : Src.ArraySpec.extractList (fs.map Own.PVal.val) start stop =
              (Src.ArraySpec.extractList fs start stop).map Own.PVal.val := by
            simp [Src.ArraySpec.extractList]
          rw [hmapEx, Own.Plain.pvals_map] at heval
          obtain ⟨x1, start, hsub1, hror1, hst64, hst1, hst2⟩ := natDecode_word h hw1 hstIn
          obtain ⟨x2, stop, hsub2, hror2, hsp64, hsp1, hsp2⟩ := natDecode_word h hw2 hspIn
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨rfl, rfl, rfl, hodd⟩ |
            ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
          · -- Empty array -> return `1`
            simp only [Src.ArraySpec.extractList, List.length_nil, Nat.min_zero, Nat.zero_sub,
              List.drop_nil, List.take_nil, Own.Plain.placeArr, Own.Plain.consumedVals,
              Own.Plain.arrSig, dropAll, Option.map_some, Sem.Result.ofOption,
              Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hext : arrNextExternal external .extract [.ctor0 (Fir.arrInfo 0), stV, spV]
                (.ctor0 (Fir.arrInfo 0)) = external :=
              arrNextExternal_same rfl (fun _ => by simp [arrResTokens, Own.Plain.arrSig, refsIn])
            refine ⟨1, w1, w2, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_,
              h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
              ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
            refine returns1_of_star (lbl := 1) (env' := env3 1 w1 w2) hfn rfl rfl (by arg_eval) (fun rest => ?_)
            exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) hodd
              (evalArgs_nil _) rfl rfl (.refl _)
          · -- Non-empty array
            refine ⟨slotA.address, w1, w2, rfl, ?_⟩
            have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
            have hlenLt := hacA.arrRead.len_lt
            rw [extractList_decoded bodyA.fields (by omega) hst1 hst2 hsp1 hsp2] at heval
            clear hst1 hst2 hsp1 hsp2 hstIn hspIn
            have hszR := size_returns (ctx := context) hok.size hacA.arrRead
            have hselMin : (if Cond.holds .ult .w64 (UInt64.ofNat stop) (UInt64.ofNat xs.length)
                then UInt64.ofNat stop else UInt64.ofNat xs.length) =
                UInt64.ofNat (min stop xs.length) := by
              rw [cond_ult_w64, u64_toNat_ofNat_lt hsp64, u64_toNat_ofNat_lt (by omega)]
              by_cases hc : stop < xs.length
              · simp [hc, Nat.min_eq_left (Nat.le_of_lt hc)]
              · simp [hc, Nat.min_eq_right (Nat.le_of_not_lt hc)]
            let e2 := ((((((env3 slotA.address w1 w2).insert 3 (UInt64.ofNat xs.length)).insert 8 x1).insert 4
              (UInt64.ofNat start)).insert 9 x2).insert 5 (UInt64.ofNat stop)).insert 6
              (UInt64.ofNat (min stop xs.length))
            have hpre2 : ∀ rest, Sem.Star (semStep P)
                (State.mk mem context (Frame.mk fn 0 0 (env3 slotA.address w1 w2) [] :: rest)) 1
                (State.mk mem context (Frame.mk fn 2 6 e2 [] :: rest)) := by
              intro rest
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) heven
                (evalArgs_nil _) rfl rfl ?_
              refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env3; arg_eval)) hok.size rfl hszR ?_ rfl
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by unfold env3; arg_eval) (by arg_eval) hsub1) ?_
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by arg_eval) (by arg_eval) hror1) ?_
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by unfold env3; arg_eval) (by arg_eval) hsub2) ?_
              refine star_assign hfn rfl (by body_pos) rfl
                (rhs_bin_eval (by arg_eval) (by arg_eval) hror2) ?_
              exact star_assign (val := UInt64.ofNat (min stop xs.length)) hfn rfl (by body_pos) rfl (by
                rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
                exact congrArg some hselMin) (.refl _)
            by_cases hnonempty : start < min stop xs.length
            · -- Non-empty slice -> block 3 -> `extract_boxed_unified`!
              have hbrTrue : Cond.holds .ult .w64 (UInt64.ofNat start)
                  (UInt64.ofNat (min stop xs.length)) = true := by
                rw [cond_ult_w64, u64_toNat_ofNat_lt hst64, u64_toNat_ofNat_lt (by omega)]
                exact decide_eq_true hnonempty
              have husNe : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length := by
                unfold Src.ArraySpec.extractList; simp [hlenEq]; omega
              have hplace : Own.Plain.placeCopy H .extract [.loc l, stV, spV]
                  (Src.ArraySpec.extractList bodyA.fields start stop) = .ok (res, H') := by
                have h1 : Own.Plain.placeArr H .extract [.loc l, stV, spV]
                    (Src.ArraySpec.extractList bodyA.fields start stop) = .ok (res, H') := heval
                obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                  (l := Src.ArraySpec.extractList bodyA.fields start stop) (by intro e; rw [e] at husNe; simp at husNe)
                rw [husEq] at h1
                simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
              rcases h.extract_boxed_unified_kept hok hHok hcA hsmA hskA haA hacA hrelA hst64 hsp64 husNe with
                ⟨H₁, b, mem', bump', slots', lists', cEx, hkept', hinc1, hexRet, hready', hak', hnewKind, hsz1, _, hrd', hwr'⟩ |
                hfailEx
              · unfold Own.Plain.placeCopy at hplace
                simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll,
                  Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hresEq : (H₁.alloc .rc (Own.Plain.arrBody
                    (Src.ArraySpec.extractList bodyA.fields start stop))).1 = .loc H.size := by
                  simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
                rw [hresEq]
                have hextEq : (fun k => external k + refsIn k [.loc H.size]) =
                    arrNextExternal external .extract [.loc l, stV, spV]
                      (.loc H.size) := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists',
                  cEx + 2, ?_, hready'.congr_external hextEq, hkept', placeAddr_new _ _ _,
                  fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩
                refine returns1_of_star (lbl := 3) (env' := e2.insert 7 b) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                have h1 := (hpre2 rest).trans (star_br_true_fwd hfn rfl rfl rfl rfl
                  (by unfold e2; arg_eval) (by unfold e2; arg_eval) hbrTrue (evalArgs_nil _) rfl rfl
                  (star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval) (by unfold e2; arg_eval))
                    hok.extract rfl hexRet (.refl _) rfl))
                rw [show cEx + 2 = 1 + (cEx + 1) by omega]; exact h1
              · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
                obtain ⟨c, hc⟩ := hfailEx ({ fn, label := 3, pos := 1, env := e2, dsts := [7] } :: rest)
                refine ⟨c + 2, fun clock => ?_⟩
                have h1 := (hpre2 rest).trans (star_br_true_fwd hfn rfl rfl rfl rfl
                  (by unfold e2; arg_eval) (by unfold e2; arg_eval) hbrTrue (evalArgs_nil _) rfl rfl (.refl _))
                have hrc := reaches_call hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval) (by unfold e2; arg_eval))
                  hok.extract rfl (hc clock)
                have := Sem.Reaches.star (c := 1) h1 hrc
                rwa [show clock + c + 1 + 1 = clock + (c + 2) by omega] at this
            · -- Empty slice -> block 4 -> return `1`!
              have hbrFalse : Cond.holds .ult .w64 (UInt64.ofNat start)
                  (UInt64.ofNat (min stop xs.length)) = false := by
                rw [cond_ult_w64, u64_toNat_ofNat_lt hst64, u64_toNat_ofNat_lt (by omega)]
                exact decide_eq_false hnonempty
              have husNil : Src.ArraySpec.extractList bodyA.fields start stop = [] := by
                unfold Src.ArraySpec.extractList
                have : min stop bodyA.fields.length - start = 0 := by omega
                simp [this]
              rw [husNil] at heval
              simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll,
                Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              have hext : arrNextExternal external .extract [.loc l, stV, spV]
                  (.ctor0 (Fir.arrInfo 0)) = external :=
                arrNextExternal_same rfl (fun _ => by simp [arrResTokens, Own.Plain.arrSig, refsIn])
              refine Or.inl ⟨1, mem, bump, addresses, slots, lists, 1, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
                valueWord_emptyArr addresses, fun _ _ => rfl,
                ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩
              refine returns1_of_star (lbl := 4) (env' := e2) hfn rfl rfl (by arg_eval) (fun rest => ?_)
              exact (hpre2 rest).trans (star_br_false_fwd hfn rfl rfl rfl rfl
                (by unfold e2; arg_eval) (by unfold e2; arg_eval) hbrFalse (evalArgs_nil _) rfl rfl (.refl _))
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 9. `wrapCopySlice` -/

/-- `select ult a b a b` is the minimum of two words below `2^64`. -/
theorem select_ult_min {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if Cond.holds .ult .w64 (UInt64.ofNat a) (UInt64.ofNat b) then UInt64.ofNat a
      else UInt64.ofNat b) = UInt64.ofNat (min a b) := by
  rw [cond_ult_w64, u64_toNat_ofNat_lt ha, u64_toNat_ofNat_lt hb]
  by_cases hc : a < b
  · simp [hc, Nat.min_eq_left (Nat.le_of_lt hc)]
  · simp [hc, Nat.min_eq_right (Nat.le_of_not_lt hc)]

/-- The decode relation of `natDecode_word` is closed under addition. -/
theorem natDecode_add {a a' b b' : Nat} (ha1 : a < 2 ^ 63 → a' = a) (ha2 : 2 ^ 63 ≤ a → 2 ^ 63 ≤ a')
    (hb1 : b < 2 ^ 63 → b' = b) (hb2 : 2 ^ 63 ≤ b → 2 ^ 63 ≤ b') :
    (a + b < 2 ^ 63 → a' + b' = a + b) ∧ (2 ^ 63 ≤ a + b → 2 ^ 63 ≤ a' + b') := by
  refine ⟨fun h => by rw [ha1 (by omega), hb1 (by omega)], fun h => ?_⟩
  rcases Nat.lt_or_ge a (2 ^ 63) with ha | ha
  · rcases Nat.lt_or_ge b (2 ^ 63) with hb | hb
    · rw [ha1 ha, hb1 hb]; exact h
    · have := hb2 hb; omega
  · have := ha2 ha; omega

/-- Clamping both the start and the length of `extractList xs a (a + b)` to `|xs|` gives the same
slice. -/
theorem extractList_clamp {α : Type} (xs : List α) (a b : Nat) :
    Src.ArraySpec.extractList xs a (a + b) =
      Src.ArraySpec.extractList xs (min a xs.length) (min a xs.length + min b xs.length) := by
  unfold Src.ArraySpec.extractList
  rcases Nat.lt_or_ge a xs.length with ha | ha
  · rw [Nat.min_eq_left (Nat.le_of_lt ha)]
    have : min (a + b) xs.length - a = min (a + min b xs.length) xs.length - a := by omega
    rw [this]
  · rw [List.drop_eq_nil_of_le ha, List.drop_eq_nil_of_le (by omega), List.take_nil, List.take_nil]

/-- `copySliceList` on lists shorter than `2^63` reads its offsets and length only through the
decode relation of `natDecode_word`. -/
theorem copySliceList_decoded {α : Type} (src dest : List α) {s d l s' d' l' : Nat}
    (hS : src.length < 2 ^ 63) (hD : dest.length < 2 ^ 63)
    (hs1 : s < 2 ^ 63 → s' = s) (hs2 : 2 ^ 63 ≤ s → 2 ^ 63 ≤ s')
    (hd1 : d < 2 ^ 63 → d' = d) (hd2 : 2 ^ 63 ≤ d → 2 ^ 63 ≤ d')
    (hl1 : l < 2 ^ 63 → l' = l) (hl2 : 2 ^ 63 ≤ l → 2 ^ 63 ≤ l') :
    Src.ArraySpec.copySliceList src s dest d l = Src.ArraySpec.copySliceList src s' dest d' l' := by
  unfold Src.ArraySpec.copySliceList
  have hm : min l (src.length - s) = min l' (src.length - s') := by
    rcases Nat.lt_or_ge s (2 ^ 63) with hs | hs
    · rw [hs1 hs]
      rcases Nat.lt_or_ge l (2 ^ 63) with hl | hl
      · rw [hl1 hl]
      · have := hl2 hl; omega
    · have := hs2 hs; omega
  obtain ⟨hsl1, hsl2⟩ := natDecode_add hs1 hs2 hl1 hl2
  obtain ⟨hdm1, hdm2⟩ := natDecode_add (b := min l (src.length - s)) (b' := min l (src.length - s))
    hd1 hd2 (fun _ => rfl) id
  rw [extractList_decoded dest (s := 0) (s' := 0) hD (fun _ => rfl) (fun h => absurd h (by omega))
      hd1 hd2,
    extractList_decoded src hS hs1 hs2 hsl1 hsl2,
    extractList_decoded dest (t := dest.length) (t' := dest.length) hD hdm1 hdm2 (fun _ => rfl) id,
    hm]

theorem wrapCopySlice_specN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapCopySlice t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .copySlice).args vs) ≤ external k)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .copySlice vs)
    (heval : Own.Plain.evalArr H .copySlice vs = .ok (res, H')) :
    ∃ w0 w1 w2 w3 w4, ws = [w0, w1, w2, w3, w4] ∧
      ArrCallOutcomeK P fn (env5 w0 w1 w2 w3 w4) .boxed .copySlice H H' res addresses mem
        (arrNextExternal external .copySlice vs res) context base bump limit slots := by
  match vs, heval with
  | [src, sOffV, dst, dOffV, lenV], heval =>
    obtain ⟨w0, w1, w2, w3, w4, rfl, hw0, hw1, hw2, hw3, hw4⟩ := listRel_5 hrel
    obtain ⟨hkSrc, hkDst⟩ := hkIn
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasS : (Own.pmodel H).asArr (.val src) with
    | none => simp [hasS] at heval
    | some psS =>
      cases hso : (Own.pmodel H).asNat (.val sOffV) with
      | none => simp [hasS, hso] at heval
      | some sOff =>
        cases hasD : (Own.pmodel H).asArr (.val dst) with
        | none => simp [hasS, hso, hasD] at heval
        | some psD =>
          cases hdo : (Own.pmodel H).asNat (.val dOffV) with
          | none => simp [hasS, hso, hasD, hdo] at heval
          | some dOff =>
            cases hln : (Own.pmodel H).asNat (.val lenV) with
            | none => simp [hasS, hso, hasD, hdo, hln] at heval
            | some len =>
              have hsoIn : sOffV.natIn H = some sOff := by rw [← Own.PVal.asNat_val]; exact hso
              have hdoIn : dOffV.natIn H = some dOff := by rw [← Own.PVal.asNat_val]; exact hdo
              have hlnIn : lenV.natIn H = some len := by rw [← Own.PVal.asNat_val]; exact hln
              obtain ⟨fsS, hS, rfl⟩ := Own.Plain.pmodel_asArr_val hasS
              obtain ⟨fsD, hD, rfl⟩ := Own.Plain.pmodel_asArr_val hasD
              rw [hasS, hso, hasD, hdo, hln] at heval
              simp only [Own.pmodel] at heval
              have hmapCS : Src.ArraySpec.copySliceList (fsS.map Own.PVal.val) sOff
                  (fsD.map Own.PVal.val) dOff len =
                  (Src.ArraySpec.copySliceList fsS sOff fsD dOff len).map Own.PVal.val := by
                simp [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList]
              rw [hmapCS, Own.Plain.pvals_map] at heval
              obtain ⟨x1, sOff', hsub1, hror1, hso64, hso1, hso2⟩ := natDecode_word h hw1 hsoIn
              obtain ⟨x3, dOff', hsub3, hror3, hdo64, hdo1, hdo2⟩ := natDecode_word h hw3 hdoIn
              obtain ⟨x4, len', hsub4, hror4, hln64, hln1, hln2⟩ := natDecode_word h hw4 hlnIn
              clear hsoIn hdoIn hlnIn
              have hcons' : ∀ k, refsIn k [dst] ≤ external k := by
                simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
              rcases boxed_arr_eq_kind h hHok (hc0 dst (by simp)) hw2 hD hkDst with
                ⟨rfl, rfl, rfl, hoddD⟩ |
                ⟨lD, refsD, capD, bodyD, slotD, zs, rfl, hcD, hctorD, rfl, hneD, hsmD, hskD, haD, rfl, hevenD, hacD, hrelD⟩
              · -- `dst` is EMPTY!
                rw [copySliceList_empty_dst] at heval
                rcases boxed_arr_eq_kind h hHok (hc0 src (by simp)) hw0 hS hkSrc with
                  ⟨rfl, rfl, rfl, hoddS⟩ |
                  ⟨lS, refsS, capS, bodyS, slotS, ys, rfl, hcS, hctorS, rfl, hneS, hsmS, hskS, haS, rfl, hevenS, hacS, hrelS⟩
                · -- Both `dst` and `src` empty -> block 0 -> 1 -> 2 -> return `1`
                  simp only [Src.ArraySpec.extractList, List.length_nil, Nat.min_zero, Nat.zero_sub,
                    List.drop_nil, List.take_nil, Own.Plain.placeArr, Own.Plain.consumedVals,
                    Own.Plain.arrSig] at heval
                  rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at heval
                  simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                    Prod.mk.injEq] at heval
                  obtain ⟨rfl, rfl⟩ := heval
                  have hext : arrNextExternal external .copySlice
                      [.ctor0 (Fir.arrInfo 0), sOffV, .ctor0 (Fir.arrInfo 0),
                       dOffV, lenV] (.ctor0 (Fir.arrInfo 0)) = external := by
                    funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                  refine ⟨1, w1, 1, w3, w4, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_,
                    h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
                    ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
                  refine returns1_of_star (lbl := 2) (env' := env5 1 w1 1 w3 w4) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                  refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hoddD
                    (evalArgs_nil _) rfl rfl ?_
                  exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hoddS
                    (evalArgs_nil _) rfl rfl (.refl _)
                · -- `dst` empty, `src` non-empty -> block 0 -> 1 -> 3 -> (4 or 8)
                  refine ⟨slotS.address, w1, 1, w3, w4, rfl, ?_⟩
                  have hlenS : bodyS.fields.length = ys.length := listRel_len hrelS
                  have hlenLtS := hacS.arrRead.len_lt
                  have hszS := size_returns (ctx := context) hok.size hacS.arrRead
                  obtain ⟨hsl1, hsl2⟩ := natDecode_add hso1 hso2 hln1 hln2
                  rw [extractList_decoded bodyS.fields (by omega) hso1 hso2 hsl1 hsl2, extractList_clamp,
                    hlenS] at heval
                  clear hsl1 hsl2 hso1 hso2 hdo1 hdo2 hln1 hln2
                  obtain ⟨s1, hs1⟩ : ∃ s1, min sOff' ys.length = s1 := ⟨_, rfl⟩
                  obtain ⟨l1, hl1⟩ : ∃ l1, min len' ys.length = l1 := ⟨_, rfl⟩
                  rw [hs1, hl1] at heval
                  have hs164 : s1 < 2 ^ 64 := by omega
                  have hsum64 : s1 + l1 < 2 ^ 64 := by omega
                  have hselS := select_ult_min hso64 (b := ys.length) (by omega)
                  have hselL := select_ult_min hln64 (b := ys.length) (by omega)
                  rw [hs1] at hselS
                  rw [hl1] at hselL
                  have hselMin := select_ult_min hsum64 (b := ys.length) (by omega)
                  let e3 := (((((((((env5 slotS.address w1 1 w3 w4).insert 5 (UInt64.ofNat ys.length)).insert 17
                    x1).insert 18 (UInt64.ofNat sOff')).insert 19 x4).insert 20 (UInt64.ofNat len')).insert 6
                    (UInt64.ofNat s1)).insert 7 (UInt64.ofNat l1)).insert 8
                    (UInt64.ofNat (s1 + l1))).insert 9 (UInt64.ofNat (min (s1 + l1) ys.length))
                  have hpre3 : ∀ rest, Sem.Star (semStep P)
                      (State.mk mem context (Frame.mk fn 0 0 (env5 slotS.address w1 1 w3 w4) [] :: rest)) 1
                      (State.mk mem context (Frame.mk fn 3 9 e3 [] :: rest)) := by
                    intro rest
                    refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hoddD
                      (evalArgs_nil _) rfl rfl ?_
                    refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenS
                      (evalArgs_nil _) rfl rfl ?_
                    refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                      (evalArgs1 (by unfold env5; arg_eval)) hok.size rfl hszS ?_ rfl
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub1) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by arg_eval) (by arg_eval) hror1) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub4) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by arg_eval) (by arg_eval) hror4) ?_
                    refine star_assign (val := UInt64.ofNat s1) hfn rfl (by body_pos) rfl (by
                      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
                      exact congrArg some hselS) ?_
                    refine star_assign (val := UInt64.ofNat l1) hfn rfl (by body_pos) rfl (by
                      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
                      exact congrArg some hselL) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 s1 l1 hsum64)) ?_
                    exact star_assign (val := UInt64.ofNat (min (s1 + l1) ys.length)) hfn rfl (by body_pos) rfl (by
                      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
                      exact congrArg some hselMin) (.refl _)
                  by_cases hnonempty : s1 < min (s1 + l1) ys.length
                  · -- Non-empty extract -> block 4
                    have hbrTrue : Cond.holds .ult .w64 (UInt64.ofNat s1)
                        (UInt64.ofNat (min (s1 + l1) ys.length)) = true := by
                      rw [cond_ult_w64, u64_toNat_ofNat_lt hs164, u64_toNat_ofNat_lt (by omega)]
                      exact decide_eq_true hnonempty
                    have husNe : 0 < (Src.ArraySpec.extractList bodyS.fields s1 (s1 + l1)).length := by
                      unfold Src.ArraySpec.extractList; simp [hlenS]; omega
                    have hplace : Own.Plain.placeCopy H .copySlice
                        [.loc lS, sOffV, .ctor0 (Fir.arrInfo 0), dOffV, lenV]
                        (Src.ArraySpec.extractList bodyS.fields s1 (s1 + l1)) = .ok (res, H') := by
                      have h1 : Own.Plain.placeArr H .copySlice
                          [.loc lS, sOffV, .ctor0 (Fir.arrInfo 0), dOffV, lenV]
                          (Src.ArraySpec.extractList bodyS.fields s1 (s1 + l1)) = .ok (res, H') := heval
                      obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                        (l := Src.ArraySpec.extractList bodyS.fields s1 (s1 + l1))
                        (by intro e; rw [e] at husNe; simp at husNe)
                      rw [husEq] at h1
                      simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
                    rcases h.extract_boxed_unified_kept hok hHok hcS hsmS hskS haS hacS hrelS hs164 hsum64 husNe with
                      ⟨H₁, b, mem', bump', slots', lists', cEx, hkept', hinc1, hexRet, hready', hak', hnewKind, hsz1, _, hrd', hwr'⟩ |
                      hfailEx
                    · unfold Own.Plain.placeCopy at hplace
                      simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
                      rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at hplace
                      simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                        Prod.mk.injEq] at hplace
                      obtain ⟨rfl, rfl⟩ := hplace
                      have hresEq : (H₁.alloc .rc (Own.Plain.arrBody
                          (Src.ArraySpec.extractList bodyS.fields s1 (s1 + l1)))).1 = .loc H.size := by
                        simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
                      rw [hresEq]
                      have hextEq : (fun k => external k + refsIn k [.loc H.size]) =
                          arrNextExternal external .copySlice
                            [.loc lS, sOffV, .ctor0 (Fir.arrInfo 0), dOffV, lenV]
                            (.loc H.size) := by
                        funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                      refine Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists',
                        cEx + 2, ?_, hready'.congr_external hextEq, hkept', placeAddr_new _ _ _,
                        fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩
                      refine returns1_of_star (lbl := 4) (env' := e3.insert 10 b) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                      have h1 := (hpre3 rest).trans (star_br_true_fwd hfn rfl rfl rfl rfl
                        (by unfold e3; arg_eval) (by unfold e3; arg_eval) hbrTrue (evalArgs_nil _) rfl rfl
                        (star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                          (evalArgs3 (by unfold e3 env5; arg_eval) (by unfold e3; arg_eval) (by unfold e3; arg_eval))
                          hok.extract rfl hexRet (.refl _) rfl))
                      rw [show cEx + 2 = 1 + (cEx + 1) by omega]; exact h1
                    · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
                      obtain ⟨c, hc⟩ := hfailEx ({ fn, label := 4, pos := 1, env := e3, dsts := [10] } :: rest)
                      refine ⟨c + 2, fun clock => ?_⟩
                      have h1 := (hpre3 rest).trans (star_br_true_fwd hfn rfl rfl rfl rfl
                        (by unfold e3; arg_eval) (by unfold e3; arg_eval) hbrTrue (evalArgs_nil _) rfl rfl (.refl _))
                      have hrc := reaches_call hfn rfl (by body_pos) rfl
                        (evalArgs3 (by unfold e3 env5; arg_eval) (by unfold e3; arg_eval) (by unfold e3; arg_eval))
                        hok.extract rfl (hc clock)
                      have := Sem.Reaches.star (c := 1) h1 hrc
                      rwa [show clock + c + 1 + 1 = clock + (c + 2) by omega] at this
                  · -- Empty extract -> block 8 -> return `1`
                    have hbrFalse : Cond.holds .ult .w64 (UInt64.ofNat s1)
                        (UInt64.ofNat (min (s1 + l1) ys.length)) = false := by
                      rw [cond_ult_w64, u64_toNat_ofNat_lt hs164, u64_toNat_ofNat_lt (by omega)]
                      exact decide_eq_false hnonempty
                    have husNil : Src.ArraySpec.extractList bodyS.fields s1 (s1 + l1) = [] := by
                      unfold Src.ArraySpec.extractList
                      have : min (s1 + l1) bodyS.fields.length - s1 = 0 := by omega
                      simp [this]
                    rw [husNil] at heval
                    simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig] at heval
                    rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at heval
                    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                      Prod.mk.injEq] at heval
                    obtain ⟨rfl, rfl⟩ := heval
                    have hext : arrNextExternal external .copySlice
                        [.loc lS, sOffV, .ctor0 (Fir.arrInfo 0), dOffV, lenV]
                        (.ctor0 (Fir.arrInfo 0)) = external := by
                      funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                    refine Or.inl ⟨1, mem, bump, addresses, slots, lists, 1, ?_,
                      h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
                      ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩
                    refine returns1_of_star (lbl := 8) (env' := e3) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                    exact (hpre3 rest).trans (star_br_false_fwd hfn rfl rfl rfl rfl
                      (by unfold e3; arg_eval) (by unfold e3; arg_eval) hbrFalse (evalArgs_nil _) rfl rfl (.refl _))
              · -- `dst` is NON-EMPTY!
                rcases boxed_arr_eq_kind h hHok (hc0 src (by simp)) hw0 hS hkSrc with
                  ⟨rfl, rfl, rfl, hoddS⟩ |
                  ⟨lS, refsS, capS, bodyS, slotS, ys, rfl, hcS, hctorS, rfl, hneS, hsmS, hskS, haS, rfl, hevenS, hacS, hrelS⟩
                · -- `src` empty, `dst` non-empty -> block 0 -> 5 -> 6: extract(dst, 0, |dst|) + dec(dst)
                  refine ⟨1, w1, slotD.address, w3, w4, rfl, ?_⟩
                  rw [copySliceList_empty_src] at heval
                  have hplace : Own.Plain.placeCopy H .copySlice
                      [.ctor0 (Fir.arrInfo 0), sOffV, .loc lD, dOffV, lenV]
                      bodyD.fields = .ok (res, H') := by
                    have h1 : Own.Plain.placeArr H .copySlice
                        [.ctor0 (Fir.arrInfo 0), sOffV, .loc lD, dOffV, lenV]
                        bodyD.fields = .ok (res, H') := heval
                    obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyD.fields)
                      (by intro e; rw [e] at hneD; simp at hneD)
                    rw [husEq] at h1
                    simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
                  have hlenD : bodyD.fields.length = zs.length := listRel_len hrelD
                  have hlenLtD := hacD.arrRead.len_lt
                  have hszD := size_returns (ctx := context) hok.size hacD.arrRead
                  have husEx : Src.ArraySpec.extractList bodyD.fields 0 zs.length = bodyD.fields := by
                    rw [← hlenD]; exact extractList_all _
                  rcases h.extract_boxed_unified_kept hok hHok hcD hsmD hskD haD hacD hrelD (start := 0)
                      (stop := zs.length) (by decide) (by omega) (by rw [husEx]; exact hneD) with
                    ⟨H₁, b, mem1, bump', slots1, lists1, cEx, hkept1, hinc1, hexRet, hready1, hak1, hnew1, hsz1, _, hrd1, hwr1⟩ |
                    hfailEx
                  · rw [husEx] at hinc1 hready1 hak1
                    have hlDLt : lD < H.size := Own.Proof.cell?_some hcD
                    have hvalD : valueWord (placeAddr addresses H.size b) (.loc lD) = some slotD.address := by
                      rw [placeAddr_old (by show lD < H.size; omega)]; exact haD
                    have hextEq : (fun k => external k + refsIn k [.loc H.size]) =
                        (fun k => arrNextExternal external .copySlice
                          [.ctor0 (Fir.arrInfo 0), sOffV, .loc lD, dOffV, lenV]
                          (.loc H.size) k + refsIn k [.loc lD]) := by
                      funext k; have hhc := hcons' k
                      simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                        arrResTokens, refsIn] at hhc ⊢; omega
                    obtain ⟨H₂, mem2, slots2, lists2, cd, hkept2, hdropD, hready2, hprot2, htag2, hdecRet⟩ :=
                      decArr_release_unified_tags_kept hok.dec (hready1.congr_external hextEq) hvalD
                    unfold Own.Plain.placeCopy at hplace
                    simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig, hdropD,
                      Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                    obtain ⟨rfl, rfl⟩ := hplace
                    have hresEq : (H₁.alloc .rc (Own.Plain.arrBody bodyD.fields)).1 = .loc H.size := by
                      simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
                    rw [hresEq]
                    have hak2 := decArr_compose_arrKinds hak1 hdropD htag2
                    have hnew2 : LiveArrKind (placeAddr addresses H.size b) mem2 H.size .boxed :=
                      decArr_preserve_newKind hready2 (by
                        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                          ↓reduceIte]
                        omega) hnew1 htag2
                    refine Or.inl ⟨b, mem2, bump', placeAddr addresses H.size b, slots2, lists2,
                      cEx + cd + 3, ?_, hready2, hkept1.trans hkept2, placeAddr_new _ _ _,
                      fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak2, hnew2,
                      hprot2.readable.trans hrd1, hprot2.writable.trans hwr1⟩
                    refine returns1_of_star (lbl := 6)
                      (env' := ((env5 1 w1 slotD.address w3 w4).insert 11 (UInt64.ofNat zs.length)).insert 12 b)
                      hfn rfl rfl (by arg_eval) (fun rest => ?_)
                    refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenD
                      (evalArgs_nil _) rfl rfl ?_
                    refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hoddS
                      (evalArgs_nil _) rfl rfl ?_
                    refine star_call1_wrap (c' := cEx + cd + 2) hfn rfl (by body_pos) rfl
                      (evalArgs1 (by unfold env5; arg_eval)) hok.size rfl hszD ?_ (by omega)
                    refine star_call1_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                      (evalArgs3 (by unfold env5; arg_eval) (by arg_eval) (by arg_eval))
                      hok.extract rfl hexRet ?_ (by omega)
                    exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                      (evalArgs1 (by unfold env5; arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
                  · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
                    let e6 := (env5 1 w1 slotD.address w3 w4).insert 11 (UInt64.ofNat zs.length)
                    obtain ⟨c, hc⟩ := hfailEx ({ fn, label := 6, pos := 2, env := e6, dsts := [12] } :: rest)
                    refine ⟨c + 2, fun clock => ?_⟩
                    have hpre6 : Sem.Star (semStep P)
                        (State.mk mem context (Frame.mk fn 0 0 (env5 1 w1 slotD.address w3 w4) [] :: rest)) 1
                        (State.mk mem context (Frame.mk fn 6 1 e6 [] :: rest)) := by
                      refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenD
                        (evalArgs_nil _) rfl rfl ?_
                      refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hoddS
                        (evalArgs_nil _) rfl rfl ?_
                      exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                        (evalArgs1 (by unfold env5; arg_eval)) hok.size rfl hszD (.refl _) rfl
                    have hrc := reaches_call hfn rfl (by body_pos) rfl
                      (evalArgs3 (by unfold e6 env5; arg_eval) (by arg_eval) (by unfold e6; arg_eval))
                      hok.extract rfl (hc clock)
                    have := Sem.Reaches.star (c := 1) hpre6 hrc
                    rwa [show clock + c + 1 + 1 = clock + (c + 2) by omega] at this
                · -- Both `src` and `dst` non-empty -> block 0 -> 5 -> 7 -> `copySlice_boxed_unified`!
                  refine ⟨slotS.address, w1, slotD.address, w3, w4, rfl, ?_⟩
                  rw [copySliceList_decoded bodyS.fields bodyD.fields
                    (by rw [listRel_len hrelS]; exact hacS.arrRead.len_lt)
                    (by rw [listRel_len hrelD]; exact hacD.arrRead.len_lt)
                    hso1 hso2 hdo1 hdo2 hln1 hln2] at heval
                  let us := Src.ArraySpec.copySliceList bodyS.fields sOff' bodyD.fields dOff' len'
                  have hextD : 1 ≤ external lD := by have := hcons' lD; simp [refsIn] at this; exact this
                  rcases h.copySlice_boxed_unified_kept hok hHok hcS hsmS hskS haS hacS hrelS
                      hcD hsmD hskD haD hacD hrelD hneD hextD hso64 hdo64 hln64 with
                    ⟨H₁, H₃, b, mem', bump', slots', lists', cCS, hkept', hinc1, hdrop3, hcsRet, hready3,
                      hak', hnewKind, hsz1, _, hrd', hwr'⟩ | hfailCS
                  · have husNe : 0 < us.length := by
                      dsimp only [us]
                      simp only [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList,
                        List.length_append, List.length_take, List.length_drop]
                      omega
                    have hplace : Own.Plain.placeCopy H .copySlice
                        [.loc lS, sOffV, .loc lD, dOffV, lenV] us =
                        .ok (res, H') := by
                      have h1 : Own.Plain.placeArr H .copySlice
                          [.loc lS, sOffV, .loc lD, dOffV, lenV] us =
                          .ok (res, H') := heval
                      obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us)
                        (by intro e; rw [e] at husNe; simp at husNe)
                      rw [husEq] at h1
                      simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
                    unfold Own.Plain.placeCopy at hplace
                    dsimp only [us] at hplace
                    simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig, hdrop3,
                      Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                    obtain ⟨rfl, rfl⟩ := hplace
                    have hresEq : (H₁.alloc .rc (Own.Plain.arrBody us)).1 = .loc H.size := by
                      simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
                    rw [hresEq]
                    have hextEq : (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size]) =
                        arrNextExternal external .copySlice
                          [.loc lS, sOffV, .loc lD, dOffV, lenV]
                          (.loc H.size) := by
                      funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                    refine Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists',
                      cCS + 1, ?_, hready3.congr_external hextEq, hkept', placeAddr_new _ _ _,
                      fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩
                    refine returns1_of_star (lbl := 7)
                      (env' := (((((((env5 slotS.address w1 slotD.address w3 w4).insert 21 x1).insert 13
                        (UInt64.ofNat sOff')).insert 22 x3).insert 14 (UInt64.ofNat dOff')).insert 23 x4).insert 15
                        (UInt64.ofNat len')).insert 16 b)
                      hfn rfl rfl (by arg_eval) (fun rest => ?_)
                    refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenD
                      (evalArgs_nil _) rfl rfl ?_
                    refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenS
                      (evalArgs_nil _) rfl rfl ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub1) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by arg_eval) (by arg_eval) hror1) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub3) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by arg_eval) (by arg_eval) hror3) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub4) ?_
                    refine star_assign hfn rfl (by body_pos) rfl
                      (rhs_bin_eval (by arg_eval) (by arg_eval) hror4) ?_
                    exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                      (evalArgs5 (by unfold env5; arg_eval) (by arg_eval) (by unfold env5; arg_eval)
                        (by arg_eval) (by arg_eval))
                      hok.copySlice rfl hcsRet (.refl _) (by omega)
                  · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
                    let e7 := ((((((env5 slotS.address w1 slotD.address w3 w4).insert 21 x1).insert 13
                      (UInt64.ofNat sOff')).insert 22 x3).insert 14 (UInt64.ofNat dOff')).insert 23 x4).insert 15
                      (UInt64.ofNat len')
                    obtain ⟨c, hc⟩ := hfailCS ({ fn, label := 7, pos := 7, env := e7, dsts := [16] } :: rest)
                    refine ⟨c + 1, fun clock => ?_⟩
                    have hpre7 : Sem.Star (semStep P)
                        (State.mk mem context (Frame.mk fn 0 0 (env5 slotS.address w1 slotD.address w3 w4) [] :: rest)) 0
                        (State.mk mem context (Frame.mk fn 7 6 e7 [] :: rest)) := by
                      refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenD
                        (evalArgs_nil _) rfl rfl ?_
                      refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval) hevenS
                        (evalArgs_nil _) rfl rfl ?_
                      refine star_assign hfn rfl (by body_pos) rfl
                        (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub1) ?_
                      refine star_assign hfn rfl (by body_pos) rfl
                        (rhs_bin_eval (by arg_eval) (by arg_eval) hror1) ?_
                      refine star_assign hfn rfl (by body_pos) rfl
                        (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub3) ?_
                      refine star_assign hfn rfl (by body_pos) rfl
                        (rhs_bin_eval (by arg_eval) (by arg_eval) hror3) ?_
                      refine star_assign hfn rfl (by body_pos) rfl
                        (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) hsub4) ?_
                      exact star_assign hfn rfl (by body_pos) rfl
                        (rhs_bin_eval (by arg_eval) (by arg_eval) hror4) (.refl _)
                    have hrc := reaches_call hfn rfl (by body_pos) rfl
                      (evalArgs5 (by unfold e7 env5; arg_eval) (by unfold e7; arg_eval)
                        (by unfold e7 env5; arg_eval) (by unfold e7; arg_eval) (by unfold e7; arg_eval))
                      hok.copySlice rfl (hc clock)
                    simpa [Nat.add_assoc] using Sem.Reaches.star (c := 0) hpre7 hrc
  | [], heval | [_], heval | [_, _], heval | [_, _, _], heval | [_, _, _, _], heval
  | _ :: _ :: _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## 10. `wrapAppend` -/

theorem wrapAppend_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapAppend t.boxed))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .append).args vs) ≤ external k)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .append vs)
    (heval : Own.Plain.evalArr H .append vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) .boxed .append H H' res addresses mem
        (arrNextExternal external .append vs res) context base bump limit slots := by
  match vs, heval with
  | [a, b], heval =>
    obtain ⟨w0, w1, rfl, hw0, hw1⟩ := listRel_2 hrel
    obtain ⟨hkA, hkB⟩ := hkIn
    simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
    cases hasA : (Own.pmodel H).asArr (.val a) with
    | none => simp [hasA] at heval
    | some psA =>
      cases hasB : (Own.pmodel H).asArr (.val b) with
      | none => simp [hasA, hasB] at heval
      | some psB =>
        obtain ⟨fsA, hA, rfl⟩ := Own.Plain.pmodel_asArr_val hasA
        obtain ⟨fsB, hB, rfl⟩ := Own.Plain.pmodel_asArr_val hasB
        rw [hasA, hasB] at heval
        simp only [Own.pmodel, ← List.map_append, Own.Plain.pvals_map] at heval
        have hcons' : ∀ k, refsIn k [a] ≤ external k := by
          simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
        rcases boxed_arr_eq_kind h hHok (hc0 a (by simp)) hw0 hA hkA with
          ⟨rfl, rfl, rfl, hoddA⟩ |
          ⟨lA, refsA, capA, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, hevenA, hacA, hrelA⟩
        · -- `a` is EMPTY!
          simp only [List.nil_append] at heval
          rcases boxed_arr_eq_kind h hHok (hc0 b (by simp)) hw1 hB hkB with
            ⟨rfl, rfl, rfl, hoddB⟩ |
            ⟨lB, refsB, capB, bodyB, slotB, ys, rfl, hcB, hctorB, rfl, hneB, hsmB, hskB, haB, rfl, hevenB, hacB, hrelB⟩
          · -- Both empty -> block 0 -> 1 -> 2 -> return `1`
            simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig] at heval
            rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at heval
            simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
              Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hext : arrNextExternal external .append [.ctor0 (Fir.arrInfo 0), .ctor0 (Fir.arrInfo 0)]
                (.ctor0 (Fir.arrInfo 0)) = external := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
            refine ⟨1, 1, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_,
              h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
              ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
            refine returns1_of_star (lbl := 2) (env' := env2 1 1) hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hoddA
              (evalArgs_nil _) rfl rfl ?_
            exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hoddB
              (evalArgs_nil _) rfl rfl (.refl _)
          · -- `a` empty, `b` non-empty -> block 0 -> 1 -> 3: size(b), extract(b, 0, |b|)
            refine ⟨1, slotB.address, rfl, ?_⟩
            have hplace : Own.Plain.placeCopy H .append [.ctor0 (Fir.arrInfo 0), .loc lB] bodyB.fields =
                .ok (res, H') := by
              have h1 : Own.Plain.placeArr H .append [.ctor0 (Fir.arrInfo 0), .loc lB] bodyB.fields =
                  .ok (res, H') := heval
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyB.fields) (by intro e; rw [e] at hneB; simp at hneB)
              rw [husEq] at h1
              simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
            have hlenB : bodyB.fields.length = ys.length := listRel_len hrelB
            have hlenLtB := hacB.arrRead.len_lt
            have hszB := size_returns (ctx := context) hok.size hacB.arrRead
            have husEx : Src.ArraySpec.extractList bodyB.fields 0 ys.length = bodyB.fields := by
              rw [← hlenB]; exact extractList_all _
            rcases h.extract_boxed_unified_kept hok hHok hcB hsmB hskB haB hacB hrelB (start := 0)
                (stop := ys.length) (by decide) (by omega) (by rw [husEx]; exact hneB) with
              ⟨H₁, bPtr, mem', bump', slots', lists', cEx, hkept', hinc1, hexRet, hready', hak', hnewKind, hsz1, _, hrd', hwr'⟩ |
              hfailEx
            · rw [husEx] at hinc1 hready' hak'
              unfold Own.Plain.placeCopy at hplace
              simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
              rw [dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc)] at hplace
              simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              have hresEq : (H₁.alloc .rc (Own.Plain.arrBody bodyB.fields)).1 = .loc H.size := by
                simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
              rw [hresEq]
              have hextEq : (fun k => external k + refsIn k [.loc H.size]) =
                  arrNextExternal external .append [.ctor0 (Fir.arrInfo 0), .loc lB] (.loc H.size) := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
              refine Or.inl ⟨bPtr, mem', bump', placeAddr addresses H.size bPtr, slots', lists',
                cEx + 2, ?_, hready'.congr_external hextEq, hkept', placeAddr_new _ _ _,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩
              refine returns1_of_star (lbl := 3)
                (env' := ((env2 1 slotB.address).insert 2 (UInt64.ofNat ys.length)).insert 3 bPtr)
                hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hoddA
                (evalArgs_nil _) rfl rfl ?_
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenB
                (evalArgs_nil _) rfl rfl ?_
              refine star_call1_wrap (c' := cEx + 1) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszB ?_ (by omega)
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold env2; arg_eval) (by arg_eval) (by arg_eval))
                hok.extract rfl hexRet (.refl _) (by omega)
            · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
              let e3 := (env2 1 slotB.address).insert 2 (UInt64.ofNat ys.length)
              obtain ⟨c, hc⟩ := hfailEx ({ fn, label := 3, pos := 2, env := e3, dsts := [3] } :: rest)
              refine ⟨c + 2, fun clock => ?_⟩
              have hpre3 : Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0 (env2 1 slotB.address) [] :: rest)) 1
                  (State.mk mem context (Frame.mk fn 3 1 e3 [] :: rest)) := by
                refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hoddA
                  (evalArgs_nil _) rfl rfl ?_
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenB
                  (evalArgs_nil _) rfl rfl ?_
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszB (.refl _) rfl
              have hrc := reaches_call hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold e3 env2; arg_eval) (by arg_eval) (by unfold e3; arg_eval))
                hok.extract rfl (hc clock)
              have := Sem.Reaches.star (c := 1) hpre3 hrc
              rwa [show clock + c + 1 + 1 = clock + (c + 2) by omega] at this
        · -- `a` is NON-EMPTY!
          rcases boxed_arr_eq_kind h hHok (hc0 b (by simp)) hw1 hB hkB with
            ⟨rfl, rfl, rfl, hoddB⟩ |
            ⟨lB, refsB, capB, bodyB, slotB, ys, rfl, hcB, hctorB, rfl, hneB, hsmB, hskB, haB, rfl, hevenB, hacB, hrelB⟩
          · -- `a` non-empty, `b` empty -> block 0 -> 4 -> 5: size(a), extract(a, 0, |a|), dec(a)
            refine ⟨slotA.address, 1, rfl, ?_⟩
            simp only [List.append_nil] at heval
            have hplace : Own.Plain.placeCopy H .append [.loc lA, .ctor0 (Fir.arrInfo 0)] bodyA.fields =
                .ok (res, H') := by
              have h1 : Own.Plain.placeArr H .append [.loc lA, .ctor0 (Fir.arrInfo 0)] bodyA.fields =
                  .ok (res, H') := heval
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields) (by intro e; rw [e] at hneA; simp at hneA)
              rw [husEq] at h1
              simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
            have hlenA : bodyA.fields.length = xs.length := listRel_len hrelA
            have hlenLtA := hacA.arrRead.len_lt
            have hszA := size_returns (ctx := context) hok.size hacA.arrRead
            have husEx : Src.ArraySpec.extractList bodyA.fields 0 xs.length = bodyA.fields := by
              rw [← hlenA]; exact extractList_all _
            rcases h.extract_boxed_unified_kept hok hHok hcA hsmA hskA haA hacA hrelA (start := 0)
                (stop := xs.length) (by decide) (by omega) (by rw [husEx]; exact hneA) with
              ⟨H₁, bPtr, mem1, bump', slots1, lists1, cEx, hkept1, hinc1, hexRet, hready1, hak1, hnew1, hsz1, _, hrd1, hwr1⟩ |
              hfailEx
            · rw [husEx] at hinc1 hready1 hak1
              have hlALt : lA < H.size := Own.Proof.cell?_some hcA
              have hvalA : valueWord (placeAddr addresses H.size bPtr) (.loc lA) = some slotA.address := by
                rw [placeAddr_old (by show lA < H.size; omega)]; exact haA
              have hextEq : (fun k => external k + refsIn k [.loc H.size]) =
                  (fun k => arrNextExternal external .append [.loc lA, .ctor0 (Fir.arrInfo 0)]
                    (.loc H.size) k + refsIn k [.loc lA]) := by
                funext k; have hhc := hcons' k
                simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                  arrResTokens, refsIn] at hhc ⊢; omega
              obtain ⟨H₂, mem2, slots2, lists2, cd, hkept2, hdropA, hready2, hprot2, htag2, hdecRet⟩ :=
                decArr_release_unified_tags_kept hok.dec (hready1.congr_external hextEq) hvalA
              unfold Own.Plain.placeCopy at hplace
              simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig, hdropA,
                Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              have hresEq : (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields)).1 = .loc H.size := by
                simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
              rw [hresEq]
              have hak2 := decArr_compose_arrKinds hak1 hdropA htag2
              have hnew2 : LiveArrKind (placeAddr addresses H.size bPtr) mem2 H.size .boxed :=
                decArr_preserve_newKind hready2 (by
                  simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                    ↓reduceIte]
                  omega) hnew1 htag2
              refine Or.inl ⟨bPtr, mem2, bump', placeAddr addresses H.size bPtr, slots2, lists2,
                cEx + cd + 3, ?_, hready2, hkept1.trans hkept2, placeAddr_new _ _ _,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak2, hnew2,
                hprot2.readable.trans hrd1, hprot2.writable.trans hwr1⟩
              refine returns1_of_star (lbl := 5)
                (env' := ((env2 slotA.address 1).insert 4 (UInt64.ofNat xs.length)).insert 5 bPtr)
                hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenA
                (evalArgs_nil _) rfl rfl ?_
              refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hoddB
                (evalArgs_nil _) rfl rfl ?_
              refine star_call1_wrap (c' := cEx + cd + 2) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszA ?_ (by omega)
              refine star_call1_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold env2; arg_eval) (by arg_eval) (by arg_eval))
                hok.extract rfl hexRet ?_ (by omega)
              exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env2; arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
            · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
              let e5 := (env2 slotA.address 1).insert 4 (UInt64.ofNat xs.length)
              obtain ⟨c, hc⟩ := hfailEx ({ fn, label := 5, pos := 2, env := e5, dsts := [5] } :: rest)
              refine ⟨c + 2, fun clock => ?_⟩
              have hpre5 : Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0 (env2 slotA.address 1) [] :: rest)) 1
                  (State.mk mem context (Frame.mk fn 5 1 e5 [] :: rest)) := by
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenA
                  (evalArgs_nil _) rfl rfl ?_
                refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hoddB
                  (evalArgs_nil _) rfl rfl ?_
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszA (.refl _) rfl
              have hrc := reaches_call hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold e5 env2; arg_eval) (by arg_eval) (by unfold e5; arg_eval))
                hok.extract rfl (hc clock)
              have := Sem.Reaches.star (c := 1) hpre5 hrc
              rwa [show clock + c + 1 + 1 = clock + (c + 2) by omega] at this
          · -- Both non-empty -> block 0 -> 4 -> 6: size(a), size(b), copySlice(b, 0, a, |a|, |b|)
            refine ⟨slotA.address, slotB.address, rfl, ?_⟩
            have hlenA : bodyA.fields.length = xs.length := listRel_len hrelA
            have hlenB : bodyB.fields.length = ys.length := listRel_len hrelB
            have hlenLtA := hacA.arrRead.len_lt
            have hlenLtB := hacB.arrRead.len_lt
            have hszA := size_returns (ctx := context) hok.size hacA.arrRead
            have hszB := size_returns (ctx := context) hok.size hacB.arrRead
            have hextA : 1 ≤ external lA := by have := hcons' lA; simp [refsIn] at this; exact this
            have husEq : Src.ArraySpec.copySliceList bodyB.fields 0 bodyA.fields xs.length ys.length =
                bodyA.fields ++ bodyB.fields := by
              rw [← hlenA, ← hlenB]; exact copySliceList_append _ _
            rcases h.copySlice_boxed_unified_kept hok hHok hcB hsmB hskB haB hacB hrelB
                hcA hsmA hskA haA hacA hrelA hneA hextA (sOff := 0) (dOff := xs.length) (len := ys.length)
                (by decide) (by omega) (by omega) with
              ⟨H₁, H₃, bPtr, mem', bump', slots', lists', cCS, hkept', hinc1, hdrop3, hcsRet, hready3,
                hak', hnewKind, hsz1, _, hrd', hwr'⟩ | hfailCS
            · rw [husEq] at hinc1 hdrop3
              have husNe : 0 < (bodyA.fields ++ bodyB.fields).length := by simp; omega
              have hplace : Own.Plain.placeCopy H .append [.loc lA, .loc lB] (bodyA.fields ++ bodyB.fields) =
                  .ok (res, H') := by
                have h1 : Own.Plain.placeArr H .append [.loc lA, .loc lB] (bodyA.fields ++ bodyB.fields) =
                    .ok (res, H') := heval
                obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields ++ bodyB.fields) (by intro e; rw [e] at husNe; simp at husNe)
                rw [husEq] at h1
                simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
              unfold Own.Plain.placeCopy at hplace
              simp only [hinc1, Own.Plain.consumedVals, Own.Plain.arrSig, hdrop3,
                Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              have hresEq : (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ bodyB.fields))).1 = .loc H.size := by
                simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
              rw [hresEq]
              have hextEq : (fun k => external k - refsIn k [.loc lA] + refsIn k [.loc H.size]) =
                  arrNextExternal external .append [.loc lA, .loc lB] (.loc H.size) := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
              refine Or.inl ⟨bPtr, mem', bump', placeAddr addresses H.size bPtr, slots', lists',
                cCS + 3, ?_, hready3.congr_external hextEq, hkept', placeAddr_new _ _ _,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩
              refine returns1_of_star (lbl := 6)
                (env' := (((env2 slotA.address slotB.address).insert 6 (UInt64.ofNat xs.length)).insert 7
                  (UInt64.ofNat ys.length)).insert 8 bPtr)
                hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenA
                (evalArgs_nil _) rfl rfl ?_
              refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenB
                (evalArgs_nil _) rfl rfl ?_
              refine star_call1_wrap (c' := cCS + 2) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszA ?_ (by omega)
              refine star_call1_wrap (c' := cCS + 1) hfn rfl (by body_pos) rfl
                (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszB ?_ (by omega)
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs5 (by unfold env2; arg_eval) (by arg_eval) (by unfold env2; arg_eval)
                  (by arg_eval) (by arg_eval))
                hok.copySlice rfl hcsRet (.refl _) (by omega)
            · refine ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)
              let e6 := ((env2 slotA.address slotB.address).insert 6 (UInt64.ofNat xs.length)).insert 7
                (UInt64.ofNat ys.length)
              obtain ⟨c, hc⟩ := hfailCS ({ fn, label := 6, pos := 3, env := e6, dsts := [8] } :: rest)
              refine ⟨c + 3, fun clock => ?_⟩
              have hpre6 : Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0 (env2 slotA.address slotB.address) [] :: rest)) 2
                  (State.mk mem context (Frame.mk fn 6 2 e6 [] :: rest)) := by
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenA
                  (evalArgs_nil _) rfl rfl ?_
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hevenB
                  (evalArgs_nil _) rfl rfl ?_
                refine star_call1_wrap (c' := 1) hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszA ?_ (by omega)
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold env2; arg_eval)) hok.size rfl hszB (.refl _) rfl
              have hrc := reaches_call hfn rfl (by body_pos) rfl
                (evalArgs5 (by unfold e6 env2; arg_eval) (by arg_eval) (by unfold e6 env2; arg_eval)
                  (by unfold e6; arg_eval) (by unfold e6; arg_eval))
                hok.copySlice rfl (hc clock)
              have := Sem.Reaches.star (c := 2) hpre6 hrc
              rwa [show clock + c + 1 + 2 = clock + (c + 3) by omega] at this
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Master Dispatch Theorem (`arr_wrapper_spec` — 12/12 `Src.ArrOp`s) -/

/-- The 10 non-list array operations do not inspect `lc`. -/
theorem evalArr_lc_irrel {H : Heap nc} {op : Src.ArrOp} {vs : List RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hne1 : op ≠ .ofList) (hne2 : op ≠ .toList) :
    Own.Plain.evalArr H op vs lc = Own.Plain.evalArr H op vs none := by
  have hev : op.eval (Own.pmodel H lc) (vs.map .val) = op.eval (Own.pmodel H none) (vs.map .val) := by
    cases op with
    | ofList => exact absurd rfl hne1
    | toList => exact absurd rfl hne2
    | empty => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | replicate => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | size => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | get => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | set => match vs with | [_, _, _] => rfl | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
    | push => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | pop => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | append => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | extract => match vs with | [_, _, _] => rfl | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
    | copySlice =>
      match vs with
      | [_, _, _, _, _] => rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
    | toLimbs => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | ofLimbs => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
  unfold Own.Plain.evalArr
  cases h : op.eval (Own.pmodel H lc) (vs.map .val) with
  | trap | stuck | timeout | resource _ => rw [← hev, h]
  | ok pv =>
    rw [← hev, h]
    cases pv with
    | val _ | arr _ => rfl
    | list ps =>
      have hop := (Own.Plain.eval_list_vals h).1
      exact absurd hop hne2

/-- Helper: convert `ArrArgsRel` with all-`none` widths into `ListRel (valueWord addresses)`. -/
private theorem arrArgsRel_allNone {addresses : AddressMap} :
    ∀ {ows : List (Option X86.Width)} {vs : List RVal} {ws : List Word},
      (∀ ow ∈ ows, ow = none) →
      ArrArgsRel addresses ows vs ws →
      ListRel (fun v u => valueWord addresses v = some u) vs ws
  | [], [], [], _, .nil => .nil
  | ow :: ows, v :: vs, w :: ws, hall, .cons h ht => by
    have hnone : ow = none := hall ow List.mem_cons_self
    subst hnone
    exact .cons h (arrArgsRel_allNone (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ht)

/-- **Master soundness theorem for the certified static-kind RC array wrappers against
`Own.Plain.evalArr` (the 12 list `Src.ArrOp`s × all 5 `ElemKind`s: `.boxed`, `.packed .w8`,
`.w16`, `.w32`, `.w64`; and `toLimbs` at `.packed .w64`).**
For any `k : ElemKind` and `op` accepted by `routeArrOp k op = true` installed in `P` via
`ArrWrapperOk` with matching `ListLayout` (`hll`, `hlc`, `htoListPin` when `op = .toList`):
1. If `Own.Plain.evalArr H op vs lc = .ok (res, H')`, calling `wrapId k op` either returns a
   machine word representing `res` at `arrOpRetWidth k op` in a `UnifiedAllocatorReady` heap for
   the exact post-heap `H'` (preserving `ArrKindsPreserved` and establishing `ArrResKindOk`), OR
   halts with `.resource .heap`.
2. If `Own.Plain.evalArr H op vs lc = .trap`, calling `wrapId k op` halts with `.trap`. -/
theorem arr_wrapper_specN {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    {k : ElemKind} {op : Src.ArrOp} (hsup : routeArrOp k op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤ external k')
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses (arrOpParamWidths k op) vs ws)
    (hkIn : ArrInputsKindOk H lc addresses mem k op vs) :
    ∃ fn wf, wrapId k op = some fn ∧ P.funcs[fn]? = some wf ∧
      (∀ {res H'}, Own.Plain.evalArr H op vs lc = .ok (res, H') →
        ∃ entryEnv, bindParams {} wf.params ws = some entryEnv ∧
          ArrCallOutcomeK P fn entryEnv k op H H' res addresses mem
            (arrNextExternal external op vs res) context base bump limit slots) ∧
      (Own.Plain.evalArr H op vs lc = .trap →
        ∃ entryEnv, bindParams {} wf.params ws = some entryEnv ∧
          ArrTrapOutcome P fn entryEnv mem context) := by
  have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
    intro α o; cases o <;> simp [Sem.Result.ofOption]
  have hevalNeTrap : ∀ {op' : Src.ArrOp}, op'.mayTrap = false →
      ∀ args, op'.eval (Own.pmodel H lc) args ≠ .trap := by
    intro op' hmt args
    cases op' with
    | get | set => cases hmt
    | empty => match args with | [c] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asNat c <;> simp | [] | _ :: _ :: _ => simp [Src.ArrOp.eval]
    | replicate => match args with | [n, v] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asNat n <;> simp | [] | [_] | _ :: _ :: _ :: _ => simp [Src.ArrOp.eval]
    | size => match args with | [a] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> simp | [] | _ :: _ :: _ => simp [Src.ArrOp.eval]
    | push => match args with | [a, v] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> simp | [] | [_] | _ :: _ :: _ :: _ => simp [Src.ArrOp.eval]
    | pop => match args with | [a] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> simp | [] | _ :: _ :: _ => simp [Src.ArrOp.eval]
    | append => match args with | [a, b] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> cases (Own.pmodel H lc).asArr b <;> simp | [] | [_] | _ :: _ :: _ :: _ => simp [Src.ArrOp.eval]
    | extract => match args with | [a, s, t] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> cases (Own.pmodel H lc).asNat s <;> cases (Own.pmodel H lc).asNat t <;> simp | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [Src.ArrOp.eval]
    | copySlice => match args with | [a, s, d, t, l] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> cases (Own.pmodel H lc).asNat s <;> cases (Own.pmodel H lc).asArr d <;> cases (Own.pmodel H lc).asNat t <;> cases (Own.pmodel H lc).asNat l <;> simp | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [Src.ArrOp.eval]
    | ofList => match args with | [l] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asList l <;> simp | [] | _ :: _ :: _ => simp [Src.ArrOp.eval]
    | toList => match args with | [a] => simp only [Src.ArrOp.eval]; cases (Own.pmodel H lc).asArr a <;> simp | [] | _ :: _ :: _ => simp [Src.ArrOp.eval]
    | toLimbs | ofLimbs => exact fun h => absurd (Src.ArrOp.eval_trap h) (by decide)
  have hnoTrap : ∀ {op' : Src.ArrOp}, op'.mayTrap = false →
      Own.Plain.evalArr H op' vs lc ≠ .trap := by
    intro op' hmt he
    unfold Own.Plain.evalArr at he
    cases hop : op'.eval (Own.pmodel H lc) (vs.map .val) with
    | trap => exact hevalNeTrap hmt _ hop
    | stuck | timeout | resource _ => simp [hop] at he
    | ok pv =>
      simp only [hop] at he
      cases pv with
      | val u => exact hofOpt he
      | arr ps =>
        cases hpv : Own.Plain.pvals ps with
        | none => simp [hpv] at he
        | some us =>
          simp only [hpv, Own.Plain.placeArr] at he
          cases us with
          | nil => exact hofOpt he
          | cons u us' =>
            cases hin : Own.Plain.inPlace H op' vs with
            | some p =>
              simp only [hin, Own.Plain.placeInPlace] at he
              cases hre : reuseCell H p.1 (Own.Plain.arrBody (u :: us')) with
              | none => simp [hre] at he
              | some q => simp only [hre] at he; exact hofOpt he
            | none =>
              simp only [hin, Own.Plain.placeCopy] at he
              cases hi : Own.Plain.incList H (u :: us') with
              | none => simp [hi] at he
              | some H₁ => simp only [hi] at he; exact hofOpt he
      | list ps =>
        cases hlc' : lc with
        | none => simp [hlc'] at he
        | some nc =>
          simp only [hlc'] at he
          cases hpv : Own.Plain.pvals ps with
          | none => simp [hpv] at he
          | some us =>
            simp only [hpv] at he
            cases hal : allocList nc.1 nc.2 H us with
            | none => simp [hal] at he
            | some pr => simp only [hal] at he; exact hofOpt he
  cases k with
  | boxed =>
    obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperBoxed op (hsup : supportedArrOp op = true)
    have hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws :=
      arrArgsRel_allNone (by cases op <;> simp [arrOpParamWidths]) hargs
    refine ⟨fn, wf, hwid, hfn, ?_, ?_⟩
    · intro res H' heval
      cases op with
      | toLimbs | ofLimbs => simp [routeArrOp, supportedArrOp] at hsup
      | toList =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        have hsome := htoListPin rfl
        cases hlcEq : lc with
        | none => simp [hlcEq] at hsome
        | some nc =>
          obtain ⟨nilC, consC⟩ := nc; subst hlcEq
          obtain ⟨w0, rfl, hout⟩ := wrapToList_spec hok hll (k := .boxed) hfn hlc h hHok hc0 hrel heval
            (fun a ha => by subst ha; exact hkIn)
          exact ⟨env1 w0, bindParams_1, hout⟩
      | ofList =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        obtain ⟨w0, rfl, hout⟩ := wrapOfList_spec hok hll (k := .boxed) hfn hlc h hHok hrel heval
          (fun pw h => by cases h)
        exact ⟨env1 w0, bindParams_1, hout⟩
      | empty =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, rfl, hout⟩ := wrapEmpty_spec (k := .boxed) hfn h hrel heval
        exact ⟨env1 w0, bindParams_1, hout⟩
      | replicate =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, rfl, hout⟩ := wrapReplicate_specN hok hfn h hHok hcons hdup hbnd hrel heval
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
      | size =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, rfl, hout⟩ := wrapSize_spec (k := .boxed) hok hfn h hHok hc0 hrel heval
        exact ⟨env1 w0, bindParams_1, hout⟩
      | get =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, rfl, hout⟩ := wrapGet_spec_okN hok hfn h hHok hc0 hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) heval
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
      | set =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, w2, rfl, hout⟩ := wrapSet_spec_okN hok hfn h hHok hc0 hcons hdup hbnd hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 <;> exact hkIn) heval
        exact ⟨env3 w0 w1 w2, bindParams_3, hout⟩
      | push =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, rfl, hout⟩ := wrapPush_spec hok hfn h hHok hc0 hcons hdup hbnd hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) heval
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
      | pop =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, rfl, hout⟩ := wrapPop_spec hok hfn h hHok hc0 hcons hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t <;> exact hkIn) heval
        exact ⟨env1 w0, bindParams_1, hout⟩
      | append =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, rfl, hout⟩ := wrapAppend_spec hok hfn h hHok hc0 hcons hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) heval
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
      | extract =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, w2, rfl, hout⟩ := wrapExtract_specN hok hfn h hHok hc0 hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 <;> exact hkIn) heval
        exact ⟨env3 w0 w1 w2, bindParams_3, hout⟩
      | copySlice =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, w2, w3, w4, rfl, hout⟩ := wrapCopySlice_specN hok hfn h hHok hc0 hcons hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 with | nil => exact hkIn | cons d t4 => cases t4 with | nil => exact hkIn | cons e t5 => cases t5 <;> exact hkIn) heval
        exact ⟨env5 w0 w1 w2 w3 w4, bindParams_5, hout⟩
    · intro htrap
      cases op with
      | toLimbs | ofLimbs => simp [routeArrOp, supportedArrOp] at hsup
      | empty | replicate | size | push | pop | append | extract | copySlice | ofList | toList =>
        exact absurd htrap (hnoTrap rfl)
      | get =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at htrap
        obtain ⟨w0, w1, rfl, hout⟩ := wrapGet_spec_trapN hok hfn h hHok hc0 hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) htrap
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
      | set =>
        simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
        rw [evalArr_lc_irrel (by decide) (by decide)] at htrap
        obtain ⟨w0, w1, w2, rfl, hout⟩ := wrapSet_spec_trapN hok hfn h hHok hc0 hrel
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 <;> exact hkIn) htrap
        exact ⟨env3 w0 w1 w2, bindParams_3, hout⟩
  | packed pw =>
    cases op with
    | ofLimbs => simp [routeArrOp, supportedArrOp] at hsup
    | toLimbs =>
      cases pw with
      | w64 =>
        obtain ⟨fn, hwid, hfn⟩ := hok.wrapperPacked .w64 .toLimbs rfl
        refine ⟨fn, wrapToLimbs (t.forKind (.packed .w64)), hwid, hfn, ?_,
          fun htrap => absurd htrap (hnoTrap rfl)⟩
        intro res H' heval
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, rfl, hout⟩ := wrapToLimbsK_spec hok hfn h hHok hargs heval
        exact ⟨env1 w0, bindParams_1, hout⟩
      | w8 | w16 | w32 => simp [routeArrOp, supportedArrOp] at hsup
    | empty =>
      obtain ⟨fn, wf, hwidB, hwf, hfn⟩ := hok.wrapperBoxed .empty rfl
      have hwid : wrapId (.packed pw) .empty = some fn := (hok.wrapperPacked pw .empty).trans hwidB
      simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      have hrel := arrArgsRel_allNone (by simp [arrOpParamWidths]) hargs
      refine ⟨fn, wrapEmpty, hwid, hfn, ?_, fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, rfl, hout⟩ := wrapEmpty_spec (k := .packed pw) hfn h hrel heval
      exact ⟨env1 w0, bindParams_1, hout⟩
    | size =>
      obtain ⟨fn, wf, hwidB, hwf, hfn⟩ := hok.wrapperBoxed .size rfl
      have hwid : wrapId (.packed pw) .size = some fn := (hok.wrapperPacked pw .size).trans hwidB
      simp only [arrOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      have hrel := arrArgsRel_allNone (by simp [arrOpParamWidths]) hargs
      refine ⟨fn, wrapSize t.boxed, hwid, hfn, ?_, fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, rfl, hout⟩ := wrapSize_spec (k := .packed pw) hok hfn h hHok hc0 hrel heval
      exact ⟨env1 w0, bindParams_1, hout⟩
    | toList =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .toList
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      have hrel := arrArgsRel_allNone (by simp [arrOpParamWidths]) hargs
      refine ⟨fn, wrapToList (t.forKind (.packed pw)) ll, hwid, hfn, ?_, fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      have hsome := htoListPin rfl
      cases hlcEq : lc with
      | none => simp [hlcEq] at hsome
      | some nc =>
        obtain ⟨nilC, consC⟩ := nc; subst hlcEq
        obtain ⟨w0, rfl, hout⟩ := wrapToList_spec hok hll (k := .packed pw) hfn hlc h hHok hc0 hrel heval
          (fun a ha => by subst ha; exact hkIn)
        exact ⟨env1 w0, bindParams_1, hout⟩
    | ofList =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .ofList
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      have hrel := arrArgsRel_allNone (by simp [arrOpParamWidths]) hargs
      refine ⟨fn, wrapOfList (t.forKind (.packed pw)), hwid, hfn, ?_, fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      obtain ⟨w0, rfl, hout⟩ := wrapOfList_spec hok hll (k := .packed pw) hfn hlc h hHok hrel heval
        (fun pw' hpw vL hvL => by cases hpw; subst hvL; exact hkIn pw rfl)
      exact ⟨env1 w0, bindParams_1, hout⟩
    | get =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .get
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapGetRawK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_, ?_⟩
      · intro res H' heval
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, rfl, hout⟩ := wrapGetRawK_spec_ok hok hfn h hHok hc0 hargs
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) heval
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
      · intro htrap
        rw [evalArr_lc_irrel (by decide) (by decide)] at htrap
        obtain ⟨w0, w1, rfl, hout⟩ := wrapGetRawK_spec_trap hok hfn h hHok hc0 hargs
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) htrap
        exact ⟨env2 w0 w1, bindParams_2, hout⟩
    | set =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .set
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapSetRawK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_, ?_⟩
      · intro res H' heval
        rw [evalArr_lc_irrel (by decide) (by decide)] at heval
        obtain ⟨w0, w1, w2, rfl, hout⟩ := wrapSetRawK_spec_ok hok hfn h hHok hc0 hcons hargs
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 <;> exact hkIn) heval
        exact ⟨env3 w0 w1 w2, bindParams_3, hout⟩
      · intro htrap
        rw [evalArr_lc_irrel (by decide) (by decide)] at htrap
        obtain ⟨w0, w1, w2, rfl, hout⟩ := wrapSetRawK_spec_trap hok hfn h hHok hc0 hargs
          (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 <;> exact hkIn) htrap
        exact ⟨env3 w0 w1 w2, bindParams_3, hout⟩
    | push =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .push
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapPushRawK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_,
        fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, w1, rfl, hout⟩ := wrapPushRawK_spec hok hfn h hHok hc0 hcons hargs
        (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) heval
      exact ⟨env2 w0 w1, by simp [wrapPushRawK, wrapPushK, ElemKind.isBoxed, bindParams_2], hout⟩
    | pop =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .pop
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapPopK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_,
        fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, rfl, hout⟩ := wrapPopK_packed_spec hok hfn h hHok hc0 hcons hargs
        (by cases vs with | nil => exact hkIn | cons a t => cases t <;> exact hkIn) heval
      exact ⟨env1 w0, by simp [wrapPopK, ElemKind.isBoxed, bindParams_1], hout⟩
    | replicate =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .replicate
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapReplicateRawK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_,
        fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, w1, rfl, hout⟩ := wrapReplicateRawK_spec hok hfn h hHok hargs heval
      exact ⟨env2 w0 w1, bindParams_2, hout⟩
    | extract =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .extract
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapExtractRawK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_,
        fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, w1, w2, rfl, hout⟩ := wrapExtractRawK_spec hok hfn h hHok hc0 hargs
        (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 <;> exact hkIn) heval
      exact ⟨env3 w0 w1 w2, bindParams_3, hout⟩
    | copySlice =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .copySlice
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapCopySliceRawK (t.forKind (.packed pw)) (.packed pw), hwid, hfn, ?_,
        fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, w1, w2, w3, w4, rfl, hout⟩ := wrapCopySliceRawK_spec hok hfn h hHok hc0 hcons hargs
        (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 with | nil => exact hkIn | cons c t3 => cases t3 with | nil => exact hkIn | cons d t4 => cases t4 with | nil => exact hkIn | cons e t5 => cases t5 <;> exact hkIn) heval
      exact ⟨env5 w0 w1 w2 w3 w4, bindParams_5, hout⟩
    | append =>
      obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .append
      simp only [packedOpWrapperFunc, Option.some.injEq] at hwf; subst hwf
      refine ⟨fn, wrapAppend (t.forKind (.packed pw)), hwid, hfn, ?_,
        fun htrap => absurd htrap (hnoTrap rfl)⟩
      intro res H' heval
      rw [evalArr_lc_irrel (by decide) (by decide)] at heval
      obtain ⟨w0, w1, rfl, hout⟩ := wrapAppend_packed_spec hok hfn h hHok hc0 hcons hargs
        (by cases vs with | nil => exact hkIn | cons a t => cases t with | nil => exact hkIn | cons b t2 => cases t2 <;> exact hkIn) heval
      exact ⟨env2 w0 w1, bindParams_2, hout⟩

/-! ## Today's statements, at the default mode

Each is its `N` sibling (stated for either mode) at the default mode. -/

theorem wrapGet_spec_ok {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapGet t.boxed))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .get vs)
    (heval : Own.Plain.evalArr H .get vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) .boxed .get H H' res addresses mem
        (arrNextExternal external .get vs res) context base bump limit slots :=
  wrapGet_spec_okN hok hfn h hHok hc0 hrel hkIn heval

theorem wrapGet_spec_trap {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapGet t.boxed))
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .get vs)
    (heval : Own.Plain.evalArr H .get vs = .trap) :
    ∃ w0 w1, ws = [w0, w1] ∧ ArrTrapOutcome P fn (env2 w0 w1) mem context :=
  wrapGet_spec_trapN hok hfn h hHok hc0 hrel hkIn heval

theorem wrapSet_spec_trap {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSet t.boxed))
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .set vs)
    (heval : Own.Plain.evalArr H .set vs = .trap) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧ ArrTrapOutcome P fn (env3 w0 w1 w2) mem context :=
  wrapSet_spec_trapN hok hfn h hHok hc0 hrel hkIn heval

theorem wrapSet_spec_ok {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSet t.boxed))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .set).args vs) ≤ external k)
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .set vs)
    (heval : Own.Plain.evalArr H .set vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) .boxed .set H H' res addresses mem
        (arrNextExternal external .set vs res) context base bump limit slots :=
  wrapSet_spec_okN hok hfn h hHok hc0 hcons hdup hbnd hrel hkIn heval

theorem wrapReplicate_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapReplicate t.boxed))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .replicate).args vs) ≤ external k)
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (heval : Own.Plain.evalArr H .replicate vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) .boxed .replicate H H' res addresses mem
        (arrNextExternal external .replicate vs res) context base bump limit slots :=
  wrapReplicate_specN hok hfn h hHok hcons hdup hbnd hrel heval

theorem wrapExtract_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapExtract t.boxed))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .extract vs)
    (heval : Own.Plain.evalArr H .extract vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) .boxed .extract H H' res addresses mem
        (arrNextExternal external .extract vs res) context base bump limit slots :=
  wrapExtract_specN hok hfn h hHok hc0 hrel hkIn heval

theorem wrapCopySlice_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId} (hfn : P.funcs[fn]? = some (wrapCopySlice t.boxed))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .copySlice).args vs) ≤ external k)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem .boxed .copySlice vs)
    (heval : Own.Plain.evalArr H .copySlice vs = .ok (res, H')) :
    ∃ w0 w1 w2 w3 w4, ws = [w0, w1, w2, w3, w4] ∧
      ArrCallOutcomeK P fn (env5 w0 w1 w2 w3 w4) .boxed .copySlice H H' res addresses mem
        (arrNextExternal external .copySlice vs res) context base bump limit slots :=
  wrapCopySlice_specN hok hfn h hHok hc0 hcons hrel hkIn heval

theorem arr_wrapper_spec {P : Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    {k : ElemKind} {op : Src.ArrOp} (hsup : routeArrOp k op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤ external k')
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses (arrOpParamWidths k op) vs ws)
    (hkIn : ArrInputsKindOk H lc addresses mem k op vs) :
    ∃ fn wf, wrapId k op = some fn ∧ P.funcs[fn]? = some wf ∧
      (∀ {res H'}, Own.Plain.evalArr H op vs lc = .ok (res, H') →
        ∃ entryEnv, bindParams {} wf.params ws = some entryEnv ∧
          ArrCallOutcomeK P fn entryEnv k op H H' res addresses mem
            (arrNextExternal external op vs res) context base bump limit slots) ∧
      (Own.Plain.evalArr H op vs lc = .trap →
        ∃ entryEnv, bindParams {} wf.params ws = some entryEnv ∧
          ArrTrapOutcome P fn entryEnv mem context) :=
  arr_wrapper_specN hok hll hlc hsup htoListPin h hHok hc0 hcons hdup hbnd hargs hkIn

end IxCC.Rt.Rc.Array
