import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Rt.Rc.Array.Proof.UnifiedLimbs
import IxCC.Rt.Rc.Array.Proof.PushUniq

/-! # Certified Specifications of Pillar 3 Static Uniqueness Wrappers (`wrapSetUniq`, `wrapEnsureUniq`)

Proves the unified-heap LIR specifications for the 10 Pillar 3 static uniqueness runtime wrappers
(`ArrayUniq.arrUniqProcs`, slots `+107..116`):
* `arr_wrapSetUniq_spec`: exact drop-in counterpart to `arr_wrapper_spec` for `op = .set` when the
  array operand is statically known to be unique (or an immediate that traps on `set`). Eliminates
  the `rc == 0` check and cold `Ops.set` copy branch in both boxed (`wrapSetUniqBoxed`) and packed
  (`wrapSetUniqRawK`) wrappers.
* `arr_wrapEnsureUniq_spec`: certifies `wrapEnsureUniq (sfns.forKind k) k` against
  `Own.Plain.evalEnsureUnique` for all 5 `ElemKind`s (odd empty array → no-op, `refs = 1` → no-op,
  `refs > 1` → `Ops.size` + `Ops.extract(a, 0, len)` + `Gen.decArr(a)`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Rc.Array.Ops
open IxCC.Lir
open IxCC.X86 (Memory)
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc

/-! ## Local Helpers -/

private theorem listRel_3 {α β : Type} {R : α → β → Prop} {a b c : α} {ws : List β}
    (h : ListRel R [a, b, c] ws) :
    ∃ x y z, ws = [x, y, z] ∧ R a x ∧ R b y ∧ R c z := by
  cases h with
  | cons h1 h => cases h with
    | cons h2 h => cases h with
      | cons h3 h => cases h with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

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

private theorem truncate_w64 (x : Word) : X86.Width.truncate .w64 x = x := by
  simp only [X86.Width.truncate]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  change x.toNat &&& (2 ^ 64 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toNat_lt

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

private theorem packed_arr_eq_kind {H : Heap nc} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {pw : X86.Width} {a : RVal} {wA : Word} {vs : List RVal}
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hwA : valueWord addresses a = some wA)
    (has : a.asArr H = some vs)
    (hkA : ∀ l, a = .loc l → LiveArrKind addresses mem l (.packed pw)) :
    (a = .ctor0 (Fir.arrInfo 0) ∧ vs = [] ∧ wA = 1 ∧ Cond.holds .tnz .w64 wA 1 = true) ∨
    (∃ l refs cap bodyA slotA xs,
      a = .loc l ∧ H.cell? l = some (.live refs .dyn bodyA) ∧
      bodyA.ctor = Fir.arrInfo bodyA.fields.length ∧ vs = bodyA.fields ∧ 0 < bodyA.fields.length ∧
      slotA ∈ slots ∧ slotA.kind = .live l ∧ addresses l = some slotA.address ∧
      wA = slotA.address ∧ Cond.holds .tnz .w64 wA 1 = false ∧
      ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs ∧
      ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs) := by
  rcases arrCell_of_asArr h hHok hc0 hwA has with
    h0 | ⟨l, refs, cap, k0, bodyA, slotA, xs, _, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
  · exact Or.inl h0
  · have hkEq : k0 = .packed pw := LiveArrKind.eq_of_arrCell haA hacA (hkA l rfl)
    subst hkEq
    exact Or.inr ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl,
      heven, hacA, hrelA⟩

private theorem packed_reuse_balance {H : Heap nc} {external : Nat → Nat}
    {l : Nat} {bodyA : Body} {us : List RVal} {pw : X86.Width} {addresses : AddressMap} {ws : List Word}
    (hbal : Balance H external [])
    (hcA : H.cell? l = some (.live 1 .dyn bodyA))
    (hextL : 1 ≤ external l)
    (hrelA : ∀ k, refsIn k bodyA.fields = 0)
    (hrelU : ListRel (arrElemRel addresses (.packed pw)) us ws) :
    Balance (Own.Rc.reusedHeap H l (Own.Plain.arrBody us))
      (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) [] := by
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  have ⟨hedgeL, hext1⟩ : edgeCount H l = 0 ∧ external l = 1 := by
    have hb := hbal l
    simp only [dynCount, hcA, refsIn, Nat.add_zero] at hb; omega
  intro k
  have hb0 := hbal k
  simp only [refsIn, Nat.add_zero] at hb0 ⊢
  rw [dynCount_reusedHeap hlLt k]
  have hru := listRel_arrElemRel_packed_refsIn hrelU k
  have hra := hrelA k
  have hedge : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k = edgeCount H k := by
    have h0 := edgeCount_reusedHeap (b := Own.Plain.arrBody us) hcA k
    simp only [Own.Plain.arrBody, hru, hra, Nat.add_zero] at h0
    exact h0
  rw [hedge]
  by_cases hk : k = H.size
  · subst hk
    rw [Own.Rc.dynCount_fresh H] at hb0
    have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
    simp only [↓reduceIte, hneL] at hb0 ⊢; omega
  · by_cases hkl : k = l
    · subst hkl
      have hneSz : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
      simp only [hk, ↓reduceIte, hneSz, Nat.add_zero] at hb0 ⊢; omega
    · have hneSz : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
      have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hkl rfl
      simp only [hk, hkl, ↓reduceIte, hneSz, hneL, Nat.add_zero] at hb0 ⊢; omega

private theorem uniq_set_store {mem : Memory} {a x : Word} {cls cap : Nat} {k : ElemKind}
    {xs : List Word} (h : ArrCell mem a 1 cls cap k xs) {j : Nat} (hj : j < xs.length) :
    mem.write? k.width (elemAddr a k j) x = .ok (mem.write k.width (elemAddr a k j) x) := by
  obtain ⟨hja, hjb⟩ := h.shell.elem_toNat (j := j) (by have := h.shell.size_le; omega)
  have hbw : k.width.bytes = k.bytes := rfl
  have hfit := h.shell.fit
  exact write?_ok (fun b hb => by
    have := h.shell.access (arrayPayloadOffset + k.bytes * j + b) (by omega)
    have hadd : elemAddr a k j + UInt64.ofNat b =
        a + UInt64.ofNat (arrayPayloadOffset + k.bytes * j + b) := by
      apply UInt64.toNat_inj.mp
      rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
    rw [hadd]; exact this.2)

private theorem uniq_decArr_compose_arrKinds {H H₁ H₂ : Heap nc} {addresses addresses' : AddressMap}
    {mem mem1 mem2 : Memory} {v : RVal}
    (hak1 : ArrKindsPreserved H H₁ addresses addresses' mem mem1)
    (hd2 : dropAll H₁ [v] = some H₂)
    (htag2 : LiveTagPreserved H₂ addresses' mem1 mem2) :
    ArrKindsPreserved H H₂ addresses addresses' mem mem2 := by
  intro l' r' m' b' k' hl' hc2' hk'
  obtain ⟨r1, hc1'⟩ := dropAll_live_of_live hd2 hc2'
  obtain ⟨addr1, ha1, hload1⟩ := hak1 l' r1 m' b' k' hl' hc1' hk'
  exact ⟨addr1, ha1, (htag2 l' r' m' b' addr1 hc2' ha1).trans hload1⟩

private theorem uniq_decArr_preserve_newKind {H₂ : Heap nc} {addresses' : AddressMap}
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
  | some c =>
    cases c with
    | dead => simp [dynCount, hc2] at hdy
    | live r2 m2 b2 =>
      cases m2 with
      | static => simp [dynCount, hc2] at hdy
      | dyn =>
        obtain ⟨addr, ha, hld⟩ := hnew1
        exact ⟨addr, ha, (htag2 lNew r2 .dyn b2 addr hc2 ha).trans hld⟩

private theorem cond_uge_w64 (a b : Word) :
    Cond.holds .uge .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp only [Cond.holds, truncate_w64]
  cases h : decide (b.toNat ≤ a.toNat) <;>
    simp [UInt64.le_iff_toNat_le] at h ⊢ <;> omega

private theorem cond_eq_w32_zero_of_gt1 {refs : Nat} (hgt : 1 < refs) (hbnd : refs ≤ maxCount) :
    Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) 0 = false := by
  unfold maxCount at hbnd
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
  simp only [Cond.holds, htr, htr0, beq_eq_false_iff_ne]
  intro hEq
  have := congrArg UInt64.toNat hEq
  rw [hr] at this
  simp at this
  omega

private theorem valueWord_odd_iff_nonloc {addresses : AddressMap}
    {H : Heap nc} {mem : Memory} {external : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} (hw : valueWord addresses v = some w)
    (hext : ∀ l, v = .loc l → 1 ≤ external l) :
    (Cond.holds .tnz .w64 w 1 = true ∧ ∀ l, v ≠ .loc l) ∨
    (Cond.holds .tnz .w64 w 1 = false ∧ ∃ l, v = .loc l) := by
  cases v with
  | loc l =>
    right
    refine ⟨?_, l, rfl⟩
    simp only [valueWord] at hw
    have hbal := h.idle.balance l
    have hpos : 0 < dynCount H l := by
      have := hext l rfl
      have : refsIn l ([] : List RVal) = 0 := rfl
      omega
    have ⟨r, b, hcL⟩ : ∃ r b, H.cell? l = some (.live r .dyn b) := by
      cases hc : H.cell? l with
      | none => simp [dynCount, hc] at hpos
      | some c => cases c with
        | dead => simp [dynCount, hc] at hpos
        | live r m b => cases m with
          | static => simp [dynCount, hc] at hpos
          | dyn => exact ⟨r, b, rfl⟩
    obtain ⟨_, sl, hsl, hsk⟩ := h.idle.placed l r .dyn b hcL
    obtain ⟨_, _, _, haSl, _⟩ := h.idle.slot_live sl hsl l hsk
    rw [haSl, Option.some.injEq] at hw; subst hw
    have hal : sl.address.toNat % 8 = 0 := (h.idle.slot_valid sl hsl).2.2.1
    simp only [Cond.holds, truncate_w64, bne_eq_false_iff_eq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    change sl.address.toNat &&& 1 = 0
    rw [Nat.and_one_is_mod]; omega
  | lit litv =>
    left
    refine ⟨?_, fun _ hc => by cases hc⟩
    cases litv with
    | nat n =>
      simp only [valueWord, natWord] at hw
      split at hw
      · cases hw
        simp only [Cond.holds, truncate_w64, bne_iff_ne]
        intro hEq
        have h1 := congrArg UInt64.toNat hEq
        rw [UInt64.toNat_and, UInt64.toNat_ofNat'] at h1
        change ((2 * n + 1) % 2 ^ 64) &&& 1 = 0 at h1
        rw [Nat.and_one_is_mod] at h1
        omega
      · cases hw
    | str _ => simp [valueWord] at hw
  | ctor0 c =>
    left
    refine ⟨?_, fun _ hc => by cases hc⟩
    simp only [valueWord] at hw
    split at hw
    · cases hw
      simp only [Cond.holds, truncate_w64, ctor0Word, bne_iff_ne]
      intro hEq
      have h1 := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_and, UInt64.toNat_ofNat'] at h1
      change ((2 * c.tag + 1) % 2 ^ 64) &&& 1 = 0 at h1
      rw [Nat.and_one_is_mod] at h1
      omega
    · cases hw
  | erased =>
    left
    refine ⟨?_, fun _ hc => by cases hc⟩
    simp only [valueWord, Option.some.injEq] at hw; subst hw
    decide

private theorem arrArgsRel_boxed' {addresses : AddressMap} {ws_spec : List (Option X86.Width)}
    {vs : List RVal} {ws : List Word}
    (h : ArrArgsRel addresses ws_spec vs ws) (hall : ws_spec.all (·.isNone) = true) :
    ListRel (fun v u => valueWord addresses v = some u) vs ws := by
  induction h with
  | nil => exact .nil
  | @cons ow ows v vs' w ws' h1 hrest ih =>
    cases ow with
    | none =>
      simp only [List.all_cons, Option.isNone_none, Bool.true_and] at hall
      exact .cons h1 (ih hall)
    | some _ => simp at hall

/-! ## Section 1: `wrapSetUniqBoxed` (`.trap` and `.ok`) -/

theorem wrapSetUniqBoxed_spec_trap {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (_hok : ArrWrapperOk P t wrapId ll) {fn : FunId}
    (hfn : P.funcs[fn]? = some (ArrayUniq.wrapSetUniqBoxed t.boxed.ops.dec))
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
        have hidxIn : iv.natIn H = some idx := by rw [← Own.PVal.asNat_val]; exact hnat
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
            rw [hus] at heval; unfold Own.Plain.placeArr at heval; dsimp only at heval
            have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
              intro α o; cases o <;> simp [Sem.Result.ofOption]
            cases hin : Own.Plain.inPlace H .set [a, iv, v] with
            | some p =>
              rw [hin] at heval; dsimp only at heval; unfold Own.Plain.placeInPlace at heval
              cases hre : reuseCell H p.1 (Own.Plain.arrBody (u :: us')) with
              | none => rw [hre] at heval; cases heval
              | some q => rw [hre] at heval; exact hofOpt heval
            | none =>
              rw [hin] at heval; dsimp only at heval; unfold Own.Plain.placeCopy at heval
              cases hi : Own.Plain.incList H (u :: us') with
              | none => rw [hi] at heval; cases heval
              | some H₁ => rw [hi] at heval; exact hofOpt heval
        · have hge : fs.length ≤ idx := by omega
          obtain ⟨x, m, hsub, hror, hm64, hm1, hm2⟩ := natDecode_word h hw1 hidxIn
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨rfl, rfl, rfl, hodd⟩ |
            ⟨l, refs, cap, body, slot, xs, rfl, _, _, rfl, _, _, _, _, rfl, heven, hac, hrelA⟩
          · refine ⟨1, w1, w2, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
            exact Sem.Reaches.star
              (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) hodd
                rfl rfl rfl (.refl _))
              (reaches_trap_blk hfn rfl rfl rfl)
          · have hgeX : xs.length ≤ m := by
              have hl := listRel_len hrelA
              have hlenLt := hac.arrRead.len_lt
              by_cases hb : idx < 2 ^ 63
              · rw [hm1 hb]; omega
              · have := hm2 (by omega); omega
            have hlenLt := hac.arrRead.len_lt
            have huge : Cond.holds .uge .w64 (UInt64.ofNat m) (UInt64.ofNat xs.length) = true := by
              rw [cond_uge_w64, u64_toNat_ofNat_lt hm64, u64_toNat_ofNat_lt (by omega)]
              exact decide_eq_true hgeX
            refine ⟨slot.address, w1, w2, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
            exact Sem.Reaches.star
              (star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) heven
                rfl rfl rfl
                (star_assign hfn rfl (by body_pos) rfl
                  (rhs_bin_eval (by unfold env3; arg_eval) (by arg_eval) hsub)
                  (star_assign hfn rfl (by body_pos) rfl
                  (rhs_bin_eval (by arg_eval) (by arg_eval) hror)
                  (star_assign hfn rfl (by body_pos) rfl
                    (rhs_load_eval (cellAddr_eval_8 (by unfold env3; env_lookup)) hac.arrRead.size)
                    (star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) huge
                      rfl rfl rfl (.refl _))))))
              (reaches_trap_blk hfn rfl rfl rfl)
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

theorem wrapSetUniqBoxed_spec_ok {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : FunId}
    (hfn : P.funcs[fn]? = some (ArrayUniq.wrapSetUniqBoxed t.boxed.ops.dec))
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
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (heval : Own.Plain.evalArr H .set vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) .boxed .set H H' res addresses mem
        (arrNextExternal external .set vs res) context base bump limit slots vs := by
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
        have hidxIn : iv.natIn H = some idx := by rw [← Own.PVal.asNat_val]; exact hnat
        obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
        rw [hasP, hnat] at heval
        simp only [List.length_map] at heval
        by_cases hlt : idx < fs.length
        · simp only [hlt, ↓reduceIte, Own.pmodel, ← List.map_set, Own.Plain.pvals_map] at heval
          rcases boxed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hw0 has hkIn with
            ⟨_, rfl, _, _⟩ |
            ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
          · cases hlt
          · have hltX : idx < xs.length := by rw [← listRel_len hrelA]; exact hlt
            have hlenLt := hacA.arrRead.len_lt
            obtain rfl := natIn_lit_of_lt hidxIn (by omega)
            obtain ⟨x, _, hsub, hror, _, hm1, _⟩ := natDecode_word h hw1 hidxIn
            rw [hm1 (by omega)] at hror
            obtain ⟨bU, hcU⟩ := huniqA (.loc l) [.lit (.nat idx), v] l rfl rfl
            rw [hcA] at hcU; cases hcU
            have hidx64 : idx < 2 ^ 64 := by omega
            have hnotUge : Cond.holds .uge .w64 (UInt64.ofNat idx) (UInt64.ofNat xs.length) = false := by
              rw [cond_uge_w64, u64_toNat_ofNat_lt hidx64, u64_toNat_ofNat_lt (by omega)]
              exact decide_eq_false (by omega)
            have hcons' : ∀ k, refsIn k [.loc l, v] ≤ external k := by
              simpa [Own.Plain.consumedVals, Own.Plain.arrSig] using hcons
            have hvMem : v ∈ [.loc l, .lit (.nat idx), v] := by simp
            let us := bodyA.fields.set idx v
            have husNe : 0 < us.length := by simp [us]; omega
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; simp [e] at husNe)
            have hsetRefs : ∀ k, refsIn k us + refsIn k [bodyA.fields[idx]] =
                refsIn k bodyA.fields + refsIn k [v] := fun k =>
              Own.Plain.refsIn_set k v (List.getElem?_eq_getElem hlt)
            have hrelUs : ListRel (fun u uW => valueWord addresses u = some uW) us (xs.set idx w2) :=
              listRel_set hrelA hw2
            have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := by
              intro u hu
              rcases List.mem_or_eq_of_mem_set hu with hm | heq
              · cases huEq : u with
                | loc ch =>
                  rw [huEq] at hm
                  obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l 1 bodyA ch hcA hm
                  exact Own.Proof.cell?_some hch
                | lit _ | ctor0 _ | erased => trivial
              · rw [heq]; exact hbnd v hvMem
            have hlLt : l < H.size := Own.Proof.cell?_some hcA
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
                have ⟨hedge0, hextL1⟩ : edgeCount H l = 0 ∧ external l = 1 := by
                  have hb := h.idle.balance l
                  have hc1 := hcons' l
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                    List.flatten_nil, dynCount, hcA, refsIn, ↓reduceIte, Nat.add_zero] at hb hc1
                  omega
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
                    have hrf : refsIn H.size bodyA.fields = 0 :=
                      Own.Plain.refsIn_zero_of_avoid fun u hu heq => by
                        subst heq; exact absurd (bounded_of_live_field hHok hcA hu) (Nat.lt_irrefl _)
                    have hru : refsIn H.size us = 0 :=
                      Own.Plain.refsIn_zero_of_avoid fun u hu heq => by
                        subst heq; exact absurd (hvbUs _ hu) (Nat.lt_irrefl _)
                    have hro : refsIn H.size [bodyA.fields[idx]] = 0 :=
                      Own.Plain.refsIn_zero_of_avoid fun u hu heq => by
                        simp only [List.mem_singleton] at hu; rw [hu] at heq
                        have hbm := bounded_of_live_field hHok hcA (List.getElem_mem hlt)
                        rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
                    have hrl : refsIn H.size [.loc l, v] = 0 :=
                      Own.Plain.refsIn_zero_of_avoid fun u hu heq => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with hu1 | hu2
                        · rw [hu1] at heq; cases heq; omega
                        · rw [hu2] at heq; have hbm := hbnd v hvMem; rw [heq] at hbm; exact Nat.lt_irrefl _ hbm
                    simp only [↓reduceIte, ext1, arrNextExternal, Own.Plain.consumedVals,
                      Own.Plain.arrSig, arrResTokens, hro, hrl, Nat.sub_zero, Nat.add_zero]
                    simp only [refsIn, ↓reduceIte, Nat.add_zero]
                    omega
                  · by_cases hk2 : l = k
                    · subst hk2
                      have hrf : refsIn l bodyA.fields = 0 :=
                        Own.Plain.refsIn_zero_of_avoid (fun u hu => arrElem_ne_self hHok hcA hu)
                      have hru : refsIn l us = 0 := Own.Plain.refsIn_zero_of_avoid hnoSelfUs
                      have hro : refsIn l [bodyA.fields[idx]] = 0 :=
                        Own.Plain.refsIn_zero_of_avoid fun u hu => by
                          simp only [List.mem_singleton] at hu; rw [hu]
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
                      have hcons_k : refsIn k [v] ≤ external k := by simpa [refsIn, hne2] using hhc
                      have hcl_k : refsIn k [.loc l, v] = refsIn k [v] := by simp [refsIn, hne2]
                      have hres_k : refsIn k [.loc H.size] = 0 := by simp [refsIn, hne1]
                      rw [hcl_k, hres_k, Nat.add_zero]
                      omega
                obtain ⟨sIdx, hsLt, hsEq⟩ := List.getElem_of_mem hsmA
                have hsIdx : slots[sIdx]? = some slotA := hsEq ▸ List.getElem?_eq_getElem hsLt
                have hac1 : ArrCell (mem.write .w64 (elemAddr slotA.address .boxed idx) w2)
                    slotA.address 1 slotA.cls cap .boxed (xs.set idx w2) :=
                  hacA.setElem hltX (ElemKind.boxed_fits w2)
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
                let mem1 := mem.write .w64 (elemAddr slotA.address .boxed idx) w2
                let e2 := (((((env3 slotA.address w1 w2).insert 6 x).insert 3 (UInt64.ofNat idx)).insert 4
                  (UInt64.ofNat xs.length)).insert 5 xs[idx])
                have hto2 : ∀ rest : List Lir.Frame, Sem.Star (semStep P)
                    (State.mk mem context ({ fn, label := 0, pos := 0, env := env3 slotA.address w1 w2 } :: rest)) 0
                    (State.mk mem1 context ({ fn, label := 2, pos := 2, env := e2 } :: rest)) := by
                  intro rest
                  refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) heven
                    rfl rfl rfl ?_
                  refine star_assign hfn rfl (by body_pos) rfl
                    (rhs_bin_eval (by unfold env3; arg_eval) (by arg_eval) hsub) ?_
                  refine star_assign hfn rfl (by body_pos) rfl
                    (rhs_bin_eval (by arg_eval) (by arg_eval) hror) ?_
                  refine star_assign hfn rfl (by body_pos) rfl
                    (rhs_load_eval (cellAddr_eval_8 (by unfold env3; env_lookup)) hacA.arrRead.size) ?_
                  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnotUge
                    rfl rfl rfl ?_
                  refine star_assign hfn rfl (by body_pos) rfl
                    (rhs_load_eval (elemAt_eval (by unfold env3; env_lookup) (by env_lookup)
                      (hacA.arrRead.elem_bound hltX)) (hacA.elem_load hltX)) ?_
                  refine star_store hfn rfl (by body_pos) rfl
                    (elemAt_eval (by unfold env3; env_lookup) (by env_lookup)
                      (hacA.arrRead.elem_bound hltX)) (by unfold env3; arg_eval)
                    (uniq_set_store hacA hltX) (.refl _)
                rcases valueWord_odd_iff_nonloc hready1 holdW (fun ch hch => by
                    simp [ext1, hch, refsIn]) with ⟨hoddOld, hnlOld⟩ | ⟨hevenOld, _⟩
                · -- Overwritten element is immediate (odd): skip `decFn`, return in block 5 (0 charges!)
                  have hdropId : dropAll H₁ [bodyA.fields[idx]] = some H₁ := dropAll_nonloc hnlOld
                  rw [hdropId] at hdrop; cases hdrop
                  have hextEq : ext1 = arrNextExternal external .set [.loc l, .lit (.nat idx), v] (.loc H.size) := by
                    funext k
                    have hzero : refsIn k [bodyA.fields[idx]] = 0 := by
                      cases hfx : bodyA.fields[idx] with
                      | loc ch => exact absurd hfx (hnlOld ch)
                      | lit _ | ctor0 _ | erased => simp [refsIn]
                    simp [ext1, hzero]
                  refine ⟨slotA.address, w1, w2, rfl, Or.inl ⟨slotA.address, mem1, bump,
                    placeAddr addresses H.size slotA.address, _, lists, 0, ?_,
                    hready1.congr_external hextEq, (ReservedKept.set hsIdx (fun hk => by rw [hskA] at hk; cases hk) _), placeAddr_new _ _ _,
                    fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                    hak1, hnew1, hprot1.readable, hprot1.writable⟩⟩
                  refine returns1_of_star (lbl := 5) (env' := e2) hfn rfl rfl
                    (by unfold e2 env3; arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
                  exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold e2; arg_eval) (by arg_eval)
                    hoddOld rfl rfl rfl (.refl _)
                · -- Overwritten element is heap pointer (even): branch to block 3, call `decFn`, return!
                  obtain ⟨H₂', mem2, slots2, lists2, cd, hkept2, hdrop', hready2, hprot2, htag2, hdecRet⟩ :=
                    decArr_release_unified_tags_kept hok.dec hready1 holdW
                  have hHeq : H₂' = H₂ := Option.some.inj (hdrop'.symm.trans hdrop)
                  subst hHeq
                  have hak2 := uniq_decArr_compose_arrKinds hak1 hdrop' htag2
                  have hnew2 : LiveArrKind (placeAddr addresses H.size slotA.address) mem2 H.size .boxed :=
                    uniq_decArr_preserve_newKind hready2 (by
                      simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn,
                        ↓reduceIte]
                      omega) hnew1 htag2
                  refine ⟨slotA.address, w1, w2, rfl, Or.inl ⟨slotA.address, mem2, bump,
                    placeAddr addresses H.size slotA.address, slots2, lists2, cd + 1, ?_, hready2, (ReservedKept.set hsIdx (fun hk => by rw [hskA] at hk; cases hk) _).trans hkept2,
                    placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                    hak2, hnew2, hprot2.readable.trans hprot1.readable, hprot2.writable.trans hprot1.writable⟩⟩
                  refine returns1_of_star (lbl := 3) (env' := e2) hfn rfl rfl
                    (by unfold e2 env3; arg_eval) (fun rest => star_trans0 (hto2 rest) ?_)
                  refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold e2; arg_eval) (by arg_eval)
                    hevenOld rfl rfl rfl ?_
                  exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by unfold e2; arg_eval)) hok.dec rfl hdecRet (.refl _) (by omega)
        · simp [hlt] at heval
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Section 2: `wrapSetUniqRawK` (`.trap` and `.ok`) -/

theorem wrapSetUniqRawK_spec_trap {P : Lir.Program} {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (ArrayUniq.wrapSetUniqRawK (.packed pw)))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .set) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .set vs)
    (htrap : Own.Plain.evalArr H .set vs = .trap) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧ ArrTrapOutcome P fn (env3 w0 w1 w2) mem context := by
  match vs, htrap with
  | [a, idx, v], htrap =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwIdx h2 => cases h2 with
    | cons hwV h3 => cases h3 with | nil =>
      rename_i wA wIdx wV
      obtain ⟨j, rfl, hj64, rfl⟩ := hwIdx
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at htrap
      | some fs =>
        have hge : fs.length ≤ j := by
          by_cases hlt : j < fs.length
          · exfalso
            simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat,
              Own.PVal.asArr, has, Option.map_some, List.length_map, hlt, ↓reduceIte,
              ← List.map_set, Own.Plain.pvals_map, Own.Plain.placeArr] at htrap
            cases hu : fs.set j v with
            | nil =>
              have hlen0 : (fs.set j v).length = 0 := by rw [hu]; rfl
              rw [List.length_set] at hlen0; omega
            | cons u us =>
              simp only [hu] at htrap
              cases hin : Own.Plain.inPlace H .set [a, .lit (.nat j), v] with
              | some p =>
                simp only [hin, Own.Plain.placeInPlace] at htrap
                cases hre : reuseCell H p.1 (Own.Plain.arrBody (u :: us)) with
                | none => simp [hre] at htrap
                | some q =>
                  rw [hre] at htrap
                  cases hd : dropAll q.2 p.2 <;> simp [hd, Sem.Result.ofOption] at htrap
              | none =>
                simp only [hin, Own.Plain.placeCopy] at htrap
                cases hi : Own.Plain.incList H (u :: us) with
                | none => simp [hi] at htrap
                | some H₁ =>
                  rw [hi] at htrap
                  cases hd : dropAll (H₁.alloc .rc (Own.Plain.arrBody (u :: us))).2
                    (Own.Plain.consumedVals (Own.Plain.arrSig .set).args [a, .lit (.nat j), v]) <;>
                    simp [hd, Sem.Result.ofOption] at htrap
          · omega
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨rfl, rfl, rfl, hodd⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, _, _, _, _, rfl, heven, hacA, hrelA⟩
        · refine ⟨1, UInt64.ofNat j, wV, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
          exact Sem.Reaches.star
            (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
              hodd rfl rfl rfl (.refl _))
            (reaches_trap_blk hfn rfl rfl rfl)
        · have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hlenLt := hacA.arrRead.len_lt
          have huge : Cond.holds .uge .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
            rw [cond_uge_w64, u64_toNat_ofNat_lt hj64, u64_toNat_ofNat_lt (by omega)]
            exact decide_eq_true (by omega)
          refine ⟨slotA.address, UInt64.ofNat j, wV, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
          exact Sem.Reaches.star
            (star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
              heven rfl rfl rfl
              (star_assign hfn rfl (by body_pos) rfl
                (rhs_load_eval (cellAddr_eval_8 (by unfold env3; env_lookup)) hacA.arrRead.size)
                (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval) huge
                  rfl rfl rfl (.refl _))))
            (reaches_trap_blk hfn rfl rfl rfl)
  | [], htrap | [_], htrap | [_, _], htrap | _ :: _ :: _ :: _ :: _, htrap =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at htrap

theorem wrapSetUniqRawK_spec_ok {P : Lir.Program} {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (ArrayUniq.wrapSetUniqRawK (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .set).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .set) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .set vs)
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (heval : Own.Plain.evalArr H .set vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) (.packed pw) .set H H' res addresses mem
        (arrNextExternal external .set vs res) context base bump limit slots vs := by
  match vs, heval with
  | [a, idx, v], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwIdx h2 => cases h2 with
    | cons hwV h3 => cases h3 with | nil =>
      rename_i wA wIdx wV
      obtain ⟨j, rfl, hj64, rfl⟩ := hwIdx
      dsimp only [ArrResRel] at hwV
      have hfitsV : (ElemKind.packed pw).Fits wV := arrElemRel_packed_fits hwV
      have hnlV : ∀ l, v ≠ .loc l := arrElemRel_packed_not_loc hwV
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at heval
      | some fs =>
        have hjLt : j < fs.length := by
          by_cases hlt : j < fs.length
          · exact hlt
          · exfalso
            simp [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat,
              Own.PVal.asArr, has, hlt] at heval
        have hplace : Own.Plain.placeArr H .set [a, .lit (.nat j), v] (fs.set j v) = .ok (res, H') := by
          simpa [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr,
            has, hjLt, ← List.map_set, Own.Plain.pvals_map] using heval
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨_, rfl, _, _⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
        · simp at hjLt
        · obtain ⟨bU, hcU⟩ := huniqA (.loc l) [.lit (.nat j), v] l rfl rfl
          rw [hcA] at hcU; cases hcU
          have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hjX : j < xs.length := by omega
          have hlenLt := hacA.arrRead.len_lt
          have hnotUge : Cond.holds .uge .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = false := by
            rw [cond_uge_w64, u64_toNat_ofNat_lt hj64, u64_toNat_ofNat_lt (by omega)]
            exact decide_eq_false (by omega)
          have hrelSet : ListRel (arrElemRel addresses (.packed pw)) (bodyA.fields.set j v) (xs.set j wV) :=
            listRel_set hrelA hwV
          have hnlSet := listRel_arrElemRel_packed_nonloc hrelSet
          have hvbSet : ∀ u ∈ bodyA.fields.set j v, Own.Plain.Bounded H.size u := fun u hu => by
            cases hu_eq : u with
            | loc ch => exact absurd hu_eq (hnlSet u hu ch)
            | lit _ | ctor0 _ | erased => trivial
          have hneSet : 0 < (bodyA.fields.set j v).length := by simp; omega
          have hextL : 1 ≤ external l := by
            have := hcons l; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
          have hconsInPlace : Own.Plain.inPlace H .set [.loc l, .lit (.nat j), v] =
              some (l, [bodyA.fields[j]]) := by
            simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, List.getElem?_eq_getElem hjLt]
          obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.set j v)
            (by intro e; rw [e] at hneSet; simp at hneSet)
          rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
          simp only [← husEq, hconsInPlace, Own.Plain.placeInPlace] at hplace
          have hreEq : reuseCell H l (Own.Plain.arrBody (bodyA.fields.set j v)) =
              some (.loc H.size, Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v))) := by
            simp [reuseCell, Own.Rc.reusedHeap, hcA, Own.Heap.alloc]; exact Own.Rc.setCell_size H l .dead
          rw [hreEq] at hplace
          have hdropOld : dropAll (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v)))
              [bodyA.fields[j]] = some (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v))) :=
            dropAll_nonloc (arrElemRel_packed_not_loc (listRel_get hrelA j hjLt hjX))
          simp only [hdropOld, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          have hac' : ArrCell (mem.write pw (elemAddr slotA.address (.packed pw) j) wV)
              slotA.address 1 slotA.cls cap (.packed pw) (xs.set j wV) :=
            hacA.setElem hjX hfitsV
          let mem' := mem.write pw (elemAddr slotA.address (.packed pw) j) wV
          have hfr : MemFrame mem mem'
              (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
            have hs := hacA.shell
            obtain ⟨hja, hjb⟩ := hs.elem_toNat (show j < cap by have := hs.size_le; omega)
            have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
            have hfit := hs.fit; have hpl := hs.payload_le
            refine (MemFrame.write mem pw (elemAddr slotA.address (.packed pw) j) wV (by rw [hja]; omega)).mono ?_
            intro y hy; unfold Span at hy; rw [hja] at hy
            have : arrayPayloadOffset = 24 := rfl; omega
          have hbal' := packed_reuse_balance h.idle.balance hcA hextL
            (listRel_arrElemRel_packed_refsIn hrelA) hrelSet
          obtain ⟨sIdx, hsIdx, hsEq⟩ := List.getElem_of_mem hsmA
          have hready' := (h.replace_unique_arr hHok hcA trivial hneSet hreEq
            (hsEq ▸ List.getElem?_eq_getElem hsIdx) hskA haA hac' hrelSet hvbSet
            (fun u hu => hnlSet u hu l) (hfr.mono (fun y ⟨h1, h2⟩ => ⟨by omega, h2⟩))
            (fun ch hm => absurd rfl (hnlSet (.loc ch) hm ch)) hbal').1
          have hlive' : ∀ l' r' m' b', l' < H.size →
              (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v))).cell? l' = some (.live r' m' b') →
              ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
            intro l' r' m' b' hl' hc'
            rw [reusedHeap_cell_at (Own.Proof.cell?_some hcA) l'] at hc'
            by_cases heq : l' = l
            · subst heq; simp [Nat.ne_of_lt hl'] at hc'
            · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
          have hak' := h.unique_inplace_arrKindsPreserved hsmA hskA hfr hlive'
          have hnewKind : LiveArrKind (placeAddr addresses H.size slotA.address) mem' H.size (.packed pw) :=
            LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac'
          have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
              arrNextExternal external .set [.loc l, .lit (.nat j), v] (.loc H.size) := by
            funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
          refine ⟨slotA.address, UInt64.ofNat j, wV, rfl, Or.inl ⟨slotA.address, mem', bump,
            placeAddr addresses H.size slotA.address, _, lists, 0, ?_, hready'.congr_external hext, (ReservedKept.set (slots := slots) (idx := sIdx) (s := slotA) (hsEq ▸ List.getElem?_eq_getElem hsIdx) (fun hk => by rw [hskA] at hk; cases hk) _),
            placeAddr_new addresses H.size slotA.address,
            fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hfr.readable, hfr.writable⟩⟩
          let e1 := (env3 slotA.address (UInt64.ofNat j) wV).insert 3 (UInt64.ofNat xs.length)
          refine returns1_of_star (lbl := 2) (env' := e1) hfn rfl rfl (by unfold e1 env3; arg_eval) (fun rest => ?_)
          refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
            heven rfl rfl rfl ?_
          refine star_assign hfn rfl (by body_pos) rfl
            (rhs_load_eval (cellAddr_eval_8 (by unfold env3; env_lookup)) hacA.arrRead.size) ?_
          refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
            hnotUge rfl rfl rfl ?_
          exact star_store hfn rfl (by body_pos) rfl
            (elemAt_eval (by unfold env3; env_lookup) (by unfold env3; env_lookup)
              (hacA.arrRead.elem_bound hjX)) (by unfold env3; arg_eval)
            (uniq_set_store hacA hjX) (.refl _)
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Section 3: Unified `arr_wrapSetUniq_spec` (Drop-in for `arr_wrapper_spec` on `.set`) -/

/-- Drop-in counterpart to `arr_wrapper_spec` for `ArrayUniq.setUniqId l k` (`op = .set`):
requires `huniqA` (from `ArrayUniq.UOk` + `OwnedState.uniqOk`) and produces the exact same
`ArrCallOutcomeK` / `ArrTrapOutcome` contract as `arr_wrapper_spec`. -/
theorem arr_wrapSetUniq_spec {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {k : ElemKind} {fn : FunId}
    (hfn : P.funcs[fn]? = some (ArrayUniq.wrapSetUniqFunc t.boxed.ops.dec k))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ l', refsIn l' (Own.Plain.consumedVals (Own.Plain.arrSig .set).args vs) ≤ external l')
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses (arrOpParamWidths k .set) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem k .set vs)
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b)) :
    ∃ wObj,
      P.funcs[fn]? = some wObj ∧
      (∀ {res H'}, Own.Plain.evalArr H .set vs lc = .ok (res, H') →
        ∃ entryEnv, Lir.bindParams {} wObj.params ws = some entryEnv ∧
          ArrCallOutcomeK P fn entryEnv k .set H H' res addresses mem
            (arrNextExternal external .set vs res) context base bump limit slots vs) ∧
      (Own.Plain.evalArr H .set vs lc = .trap →
        ∃ entryEnv, Lir.bindParams {} wObj.params ws = some entryEnv ∧
          ArrTrapOutcome P fn entryEnv mem context) := by
  have hevIndep : Own.Plain.evalArr H .set vs lc = Own.Plain.evalArr H .set vs none :=
    evalArr_lc_irrel (by decide) (by decide)
  refine ⟨ArrayUniq.wrapSetUniqFunc t.boxed.ops.dec k, hfn, ?_, ?_⟩
  · intro res H' hev
    rw [hevIndep] at hev
    cases k with
    | boxed =>
      have hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws :=
        arrArgsRel_boxed' hargs (by simp [arrOpParamWidths])
      obtain ⟨w0, w1, w2, rfl, hout⟩ :=
        wrapSetUniqBoxed_spec_ok hok hfn h hHok hc0 hcons hdup hbnd hrel hkIn huniqA hev
      exact ⟨env3 w0 w1 w2, by simp [ArrayUniq.wrapSetUniqFunc, ArrayUniq.wrapSetUniqBoxed,
        Lir.bindParams, env3], hout⟩
    | packed pw =>
      obtain ⟨w0, w1, w2, rfl, hout⟩ :=
        wrapSetUniqRawK_spec_ok hfn h hHok hc0 hcons hargs hkIn huniqA hev
      exact ⟨env3 w0 w1 w2, by simp [ArrayUniq.wrapSetUniqFunc, ArrayUniq.wrapSetUniqRawK,
        Lir.bindParams, env3], hout⟩
  · intro htrap
    rw [hevIndep] at htrap
    cases k with
    | boxed =>
      have hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws :=
        arrArgsRel_boxed' hargs (by simp [arrOpParamWidths])
      obtain ⟨w0, w1, w2, rfl, hout⟩ :=
        wrapSetUniqBoxed_spec_trap hok hfn h hHok hc0 hrel hkIn htrap
      exact ⟨env3 w0 w1 w2, by simp [ArrayUniq.wrapSetUniqFunc, ArrayUniq.wrapSetUniqBoxed,
        Lir.bindParams, env3], hout⟩
    | packed pw =>
      obtain ⟨w0, w1, w2, rfl, hout⟩ :=
        wrapSetUniqRawK_spec_trap hfn h hHok hc0 hargs hkIn htrap
      exact ⟨env3 w0 w1 w2, by simp [ArrayUniq.wrapSetUniqFunc, ArrayUniq.wrapSetUniqRawK,
        Lir.bindParams, env3], hout⟩

/-! ## Section 4: `wrapEnsureUniq` (`arr_wrapEnsureUniq_spec`) -/

/-- Outcome of executing `wrapEnsureUniq (t.forKind k) k` on an array value `a` of kind `k`. -/
def ArrEnsureUniqOutcome (P : Lir.Program) (fn : FunId) (entryEnv : Env) (k : ElemKind)
    (H H' : Heap nc) (a res : RVal) (addresses : AddressMap) (mem : Memory)
    (external : Nat → Nat) (context base _bump limit : Word) (slots : List Slot) : Prop :=
  (∃ (resW : Word) (mem' : Memory) (bump' : Word) (addresses' : AddressMap)
      (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
    Returns1 P fn entryEnv mem context charges resW mem' ∧
    UnifiedAllocatorReady H' addresses' mem'
      (fun l' => external l' - refsIn l' [a] + refsIn l' [res])
      context base bump' limit slots' lists' ∧
    ReservedKept slots slots' ∧
    valueWord addresses' res = some resW ∧
    (∀ l', l' < H.size → addresses' l' = addresses l') ∧
    ArrKindsPreserved H H' addresses addresses' mem mem' ∧
    (∀ l', res = .loc l' → LiveArrKind addresses' mem' l' k) ∧
    mem'.readable = mem.readable ∧
    mem'.writable = mem.writable) ∨
  (∀ rest : List Lir.Frame, ∃ c : Nat, ∀ clock : Nat,
    Sem.Reaches (semStep P)
      (State.mk mem context ({ fn, label := 0, pos := 0, env := entryEnv } :: rest))
      (clock + c) (.resource .heap))

private theorem env1_eq (w : Word) : (({} : Env).insert 0 w) = ({} : Env).insert 0 w := rfl

/-- Certified specification of `wrapEnsureUniq (t.forKind k) k` for all 5 `ElemKind`s:
* empty array `.ctor0 (Fir.arrInfo 0)` (word `1`): odd check jumps directly to block 3 and returns `1`;
* unique dynamic array (`refs = 1`): `rc == 0` check jumps directly to block 3 and returns `a`;
* shared dynamic array (`refs > 1`): calls `t.size`, `Ops.extract k (a, 0, len)` (via
  `extract_boxed_unified` / `extract_packed_unified`), and `Gen.decArr a` (via
  `decArr_release_unified_tags`), returning the fresh unique clone `b` (or halting with
  `.resource .heap` on OOM / saturation). -/
theorem arr_wrapEnsureUniq_spec {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {k : ElemKind} {fn : FunId}
    (hfn : P.funcs[fn]? = some (ArrayUniq.wrapEnsureUniqFunc t k))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {a res : RVal} {wA : Word}
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ l', refsIn l' [a] ≤ external l')
    (hwA : valueWord addresses a = some wA)
    {fs : List RVal} (has : a.asArr H = some fs)
    (hkA : ∀ l, a = .loc l → LiveArrKind addresses mem l k)
    (heval : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 a) H 0 = .ok (res, H')) :
    ∃ wObj entryEnv,
      P.funcs[fn]? = some wObj ∧
      Lir.bindParams {} wObj.params [wA] = some entryEnv ∧
      ArrEnsureUniqOutcome P fn entryEnv k H H' a res addresses mem external context base bump limit
        slots := by
  have hget0 : (Src.NatMap.insert .leaf 0 a).get? 0 = some a := Src.NatMap.get?_insert_self ..
  let e0 : Env := ({} : Env).insert 0 wA
  have hbind : Lir.bindParams {} (ArrayUniq.wrapEnsureUniqFunc t k).params [wA] = some e0 := by
    simp [ArrayUniq.wrapEnsureUniqFunc, ArrayUniq.wrapEnsureUniq, Lir.bindParams, e0]
  refine ⟨ArrayUniq.wrapEnsureUniqFunc t k, e0, hfn, hbind, ?_⟩
  have hsameExt : (fun l' => external l' - refsIn l' [a] + refsIn l' [a]) = external := by
    funext l'; have := hcons l'; omega
  cases a with
  | lit _ | erased => simp [Own.RVal.asArr] at has
  | ctor0 c =>
    have hcArr : c.key = .arr := by
      simp only [Own.RVal.asArr] at has
      split at has
      · assumption
      · cases has
    have hcEq := hc0 c rfl hcArr; subst hcEq
    have hw1 : wA = 1 := Option.some.inj (hwA.symm.trans (valueWord_emptyArr addresses))
    subst hw1
    simp only [Own.Plain.evalEnsureUnique, hget0, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
    obtain ⟨rfl, rfl⟩ := heval
    refine Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_,
      h.congr_external hsameExt.symm, ReservedKept.refl slots, valueWord_emptyArr addresses,
      fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem,
      (fun _ hEq => by cases hEq), rfl, rfl⟩
    refine returns1_of_star (lbl := 3) (env' := e0.insert 4 1) hfn rfl rfl (by arg_eval) (fun rest => ?_)
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold e0; arg_eval) (by arg_eval)
      (by decide) (evalArgs1 (by unfold e0; arg_eval)) rfl rfl (.refl _)
  | loc l =>
    rw [Own.RVal.asArr_loc] at has
    have hliveK := hkA l rfl
    cases hcA : H.cell? l with
    | none => simp [hcA] at has
    | some cell =>
      cases cell with
      | dead => simp [hcA] at has
      | live refs m bodyA =>
        cases m with
        | static =>
          -- `UnifiedAllocatorReady` has no `.static` live cells!
          exact absurd (h.idle.placed l refs .static bodyA hcA).1 (by decide)
        | dyn =>
          have hkeyNat : bodyA.ctor.key = .arr ∧ Own.natCellAt nc .dyn bodyA = none := by
            simp only [hcA] at has
            split at has
            · next h => exact h
            · cases has
          have hkeyA : bodyA.ctor.key = .arr := hkeyNat.1
          have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
          obtain ⟨_, slotA, hsmA, hskA⟩ := h.idle.placed l refs .dyn bodyA hcA
          obtain ⟨refs', bodyA', hcA', haA, hcellU⟩ := h.idle.slot_live slotA hsmA l hskA
          rw [hcA] at hcA'; cases hcA'
          simp only [valueWord, haA, Option.some.injEq] at hwA; subst hwA
          cases hcellU with
            | ctor hne _ _ => exact absurd hkeyA hne
            | nat n hb _ _ hlc hnc =>
              subst hb hnc
              have hge := hlc.ge
              simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hkeyNat
            | arr hctorA hneA kCell _ cap xs hacA hrelA =>
              have hkEq : kCell = k := LiveArrKind.eq_of_arrCell haA hacA hliveK
              subst kCell
              have heven : Cond.holds .tnz .w64 slotA.address 1 = false := hacA.shell.pointer_branch
              by_cases huniq : refs = 1
              · -- Subcase A: already unique (`refs = 1`, `rc == 0`) → return `slotA.address` in block 3!
                subst huniq
                simp only [Own.Plain.evalEnsureUnique, hget0, hcA, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                refine Or.inl ⟨slotA.address, mem, bump, addresses, slots, lists, 0, ?_,
                  h.congr_external hsameExt.symm, ReservedKept.refl slots, by simp [valueWord, haA],
                  fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem,
                  fun l' hEq => by cases hEq; exact hliveK, rfl, rfl⟩
                let e1 := e0.insert 1 0
                refine returns1_of_star (lbl := 3) (env' := e1.insert 4 slotA.address) hfn rfl rfl
                  (by arg_eval) (fun rest => ?_)
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold e0; arg_eval) (by arg_eval)
                  heven rfl rfl rfl ?_
                refine star_assign hfn rfl (by body_pos) rfl
                  (rhs_load_eval (cellAddr_eval_4 (by unfold e0; env_lookup)) hacA.shell.count_load) ?_
                exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
                  (by decide) (evalArgs1 (by unfold e0; arg_eval)) rfl rfl (.refl _)
              · -- Subcase B: shared (`refs > 1`, `rc ≠ 0`) → `size` + `extract(0, len)` + `dec`!
                have hgt1 : 1 < refs := by omega
                have hrcNe0 : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) 0 = false :=
                  cond_eq_w32_zero_of_gt1 hgt1 hacA.shell.refs_le
                have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
                have hlenLt := hacA.arrRead.len_lt
                have hlen64 : xs.length < 2 ^ 64 := by omega
                have hexAll : Src.ArraySpec.extractList bodyA.fields 0 xs.length = bodyA.fields := by
                  rw [← hlenEq]; exact extractList_all bodyA.fields
                have hbodyEq : Own.Plain.arrBody bodyA.fields = bodyA := by
                  cases bodyA with | mk c fs =>
                    simp only at hctorA; simp [Own.Plain.arrBody, hctorA]
                have hneEx : 0 < (Src.ArraySpec.extractList bodyA.fields 0 xs.length).length := by
                  rw [hexAll]; exact hneA
                -- Extract `H₁` and `H'` from `evalEnsureUnique`
                have hevalClone :
                    (match Own.Plain.incList H bodyA.fields with
                     | some H₁ =>
                       let (r, H₂) := H₁.alloc .rc bodyA
                       Sem.Result.ofOption ((dropAll H₂ [.loc l]).map (r, ·))
                     | none => .stuck) = .ok (res, H') := by
                  simp only [Own.Plain.evalEnsureUnique, hget0, hcA] at heval
                  cases refs with
                  | zero => omega
                  | succ r' => cases r' with
                    | zero => omega
                    | succ _ =>
                      cases hi : Own.Plain.incList H bodyA.fields <;>
                        simpa only [Own.Plain.evalClone_eq, hi] using heval
                -- Run blocks 0 -> 1 -> 2 (`size`), then split on `k` (`.boxed` vs `.packed pw`) for `extract`!
                have hszIdEq : (t.forKind k).size = t.boxed.size := by cases k <;> rfl
                have hszRet : Returns1 P (t.forKind k).size (({} : Env).insert 0 slotA.address) mem context 0
                    (UInt64.ofNat xs.length) mem := by
                  rw [hszIdEq]; exact size_returns (ctx := context) hok.size hacA.arrRead
                have hszFn : P.funcs[(t.forKind k).size]? = some size := by
                  rw [hszIdEq]; exact hok.size
                have hdecFn : P.funcs[(t.forKind k).ops.dec]? = some Gen.decArr := by
                  cases k with
                  | boxed => exact hok.dec
                  | packed pw =>
                    change P.funcs[(t.packed pw).ops.dec]? = some Gen.decArr
                    rw [hok.packedDec pw]; exact hok.dec
                let e1 := e0.insert 1 (UInt64.ofNat (refs - 1))
                let e2 := e1.insert 2 (UInt64.ofNat xs.length)
                have htoEx : ∀ rest : List Lir.Frame, Sem.Star (semStep P)
                    (State.mk mem context ({ fn, label := 0, pos := 0, env := e0 } :: rest)) 1
                    (State.mk mem context ({ fn, label := 2, pos := 1, env := e2 } :: rest)) := by
                  intro rest
                  refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold e0; arg_eval) (by arg_eval)
                    heven rfl rfl rfl ?_
                  refine star_assign hfn rfl (by body_pos) rfl
                    (rhs_load_eval (cellAddr_eval_4 (by unfold e0; env_lookup)) hacA.shell.count_load) ?_
                  refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval)
                    hrcNe0 rfl rfl rfl ?_
                  exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs1 (by unfold e0; arg_eval)) hszFn rfl hszRet (.refl _) rfl
                -- Common continuation after `extract` succeeds or fails!
                have hExtract :
                    (∃ (H₁ : Heap nc) (b : Word) (mem1 : Memory) (bump1 : Word)
                        (slots1 : List Slot) (lists1 : Nat → List Word) (cex : Nat),
                      ReservedKept slots slots1 ∧
                      Own.Plain.incList H bodyA.fields = some H₁ ∧
                      Returns1 P (t.forKind k).extract (extractEnv slotA.address 0 xs.length) mem context cex b mem1 ∧
                      UnifiedAllocatorReady (H₁.alloc .rc bodyA).2 (placeAddr addresses H.size b) mem1
                        (fun l' => external l' + refsIn l' [.loc H.size])
                        context base bump1 limit slots1 lists1 ∧
                      ArrKindsPreserved H (H₁.alloc .rc bodyA).2 addresses (placeAddr addresses H.size b) mem mem1 ∧
                      LiveArrKind (placeAddr addresses H.size b) mem1 H.size k ∧
                      H₁.size = H.size ∧
                      mem1.readable = mem.readable ∧ mem1.writable = mem.writable) ∨
                    (∀ rest : List Lir.Frame, ∃ c : Nat, ∀ clock : Nat,
                      Sem.Reaches (semStep P)
                        (State.mk mem context
                          ({ fn := (t.forKind k).extract, label := 0, pos := 0,
                             env := extractEnv slotA.address 0 xs.length } :: rest))
                        (clock + c) (.resource .heap)) := by
                  cases k with
                  | boxed =>
                    have hrelB : ListRel (fun v u => valueWord addresses v = some u) bodyA.fields xs := hrelA
                    rcases h.extract_boxed_unified_kept hok hHok hcA hsmA hskA haA hacA hrelB
                        (by omega) hlen64 hneEx with
                      ⟨H₁, b, mem1, bump1, slots1, lists1, cex, hkept1, hinc1, hexRet, hready1, hak1,
                        hnew1, hsz1, _, hrd1, hwr1⟩ | hfailEx
                    · rw [hexAll] at hinc1 hready1 hak1
                      rw [hbodyEq] at hready1 hak1
                      exact Or.inl ⟨H₁, b, mem1, bump1, slots1, lists1, cex, hkept1, hinc1, hexRet,
                        hready1, hak1, hnew1, hsz1, hrd1, hwr1⟩
                    · exact Or.inr hfailEx
                  | packed pw =>
                    rcases h.extract_packed_unified_kept hok hHok hcA hsmA hskA hacA hrelA
                        (by omega) hlen64 hneEx with
                      ⟨b, mem1, bump1, slots1, lists1, cex, hkept1, hinc1, hexRet, hready1, hak1,
                        hnew1, _, hrd1, hwr1⟩ | hfailEx
                    · rw [hexAll] at hinc1 hready1 hak1
                      rw [hbodyEq] at hready1 hak1
                      exact Or.inl ⟨H, b, mem1, bump1, slots1, lists1, cex, hkept1, hinc1, hexRet,
                        hready1, hak1, hnew1, rfl, hrd1, hwr1⟩
                    · exact Or.inr hfailEx
                have hexFn : P.funcs[(t.forKind k).extract]? = some (Ops.extract (t.forKind k).ops k) := by
                  cases k with
                  | boxed => exact hok.extract
                  | packed pw => exact hok.packedExtract pw
                rcases hExtract with
                  ⟨H₁, b, mem1, bump1, slots1, lists1, cex, hkept1, hinc1, hexRet, hready1, hak1,
                    hnew1, hsz1, hrd1, hwr1⟩ | hfailEx
                · -- Extract succeeded: now run `decArr a` (`dropAll H₂ [.loc l]`) and return `b`!
                  rw [hinc1] at hevalClone
                  let H₂ := (H₁.alloc .rc bodyA).2
                  have hresLoc : (H₁.alloc .rc bodyA).1 = .loc H.size := by
                    rw [Own.Proof.alloc_fst, hsz1]
                  cases hdrop : dropAll H₂ [.loc l] with
                  | none => simp [H₂, hdrop, Sem.Result.ofOption] at hevalClone
                  | some H₃ =>
                    simp only [H₂, hdrop, hresLoc, Option.map_some, Sem.Result.ofOption,
                      Sem.Result.ok.injEq, Prod.mk.injEq] at hevalClone
                    obtain ⟨rfl, rfl⟩ := hevalClone
                    have hlLt : l < H.size := Own.Proof.cell?_some hcA
                    have haddrL' : valueWord (placeAddr addresses H.size b) (.loc l) = some slotA.address := by
                      simp [valueWord, placeAddr, Nat.ne_of_lt hlLt, haA]
                    have hextSplit : (fun l' => external l' + refsIn l' [.loc H.size]) =
                        (fun l' => (external l' - refsIn l' [.loc l] + refsIn l' [.loc H.size]) +
                          refsIn l' [.loc l]) := by
                      funext l'; have := hcons l'; omega
                    obtain ⟨H₃', mem2, slots2, lists2, cdec, hkept2, hdrop', hready2, hprot2, htag2,
                      hdecRet⟩ :=
                      decArr_release_unified_tags_kept hdecFn (hready1.congr_external hextSplit) haddrL'
                    have hHeq : H₃' = H₃ := Option.some.inj (hdrop'.symm.trans hdrop)
                    subst hHeq
                    have hak2 := uniq_decArr_compose_arrKinds hak1 hdrop' htag2
                    have hnew2 : LiveArrKind (placeAddr addresses H.size b) mem2 H.size k :=
                      uniq_decArr_preserve_newKind hready2 (by simp [refsIn]) hnew1 htag2
                    refine Or.inl ⟨b, mem2, bump1, placeAddr addresses H.size b, slots2, lists2,
                      cex + cdec + 3, ?_, hready2, hkept1.trans hkept2, placeAddr_new addresses H.size b,
                      fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                      hak2, fun l' hEq => by cases hEq; exact hnew2,
                      hprot2.readable.trans hrd1, hprot2.writable.trans hwr1⟩
                    let e3 := e2.insert 3 b
                    refine returns1_of_star (lbl := 3) (env' := e3.insert 4 b) hfn rfl rfl
                      (by arg_eval) (fun rest => ?_)
                    refine star_cast ((htoEx rest).trans (c' := cex + cdec + 2) ?_) (by omega)
                    refine star_call1_wrap (c' := cdec + 1) hfn rfl (by body_pos) rfl
                      (evalArgs3 (by unfold e2 e1 e0; arg_eval) (by arg_eval) (by unfold e2; arg_eval))
                      hexFn (by simp [Ops.extract, Lir.bindParams, extractEnv]) hexRet ?_ (by omega)
                    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                      (evalArgs1 (by unfold e2 e1 e0; arg_eval)) hdecFn rfl hdecRet ?_ (by omega)
                    exact star_jump_fwd hfn rfl rfl rfl rfl
                      (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
                · -- Extract failed with `.resource .heap` (OOM or RC saturation)
                  refine Or.inr (fun rest => ?_)
                  obtain ⟨cf, hcf⟩ := hfailEx ({ fn, label := 2, pos := 2, env := e2, dsts := [3] } :: rest)
                  refine ⟨cf + 2, fun clock => ?_⟩
                  have hcall := reaches_call (context := context) (lbl := 2) (pos := 1) (env := e2)
                    (rest := rest) (k := clock + cf) hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e2 e1 e0; arg_eval) (by arg_eval) (by unfold e2; arg_eval))
                    hexFn (by simp [Ops.extract, Lir.bindParams]; rfl) (hcf clock)
                  have hcomb := Sem.Reaches.star (htoEx rest) hcall
                  rwa [show clock + cf + 1 + 1 = clock + (cf + 2) by omega] at hcomb


/-! ## Section 5: the count-free push (`wrapPushUniqRawK`, `Ops.pushUniq`; lane D, D3)

The counterpart of `arr_wrapSetUniq_spec` for `push`: on a value that is an immediate or a cell
with one reference (`huniqA`), the count-free wrapper ends exactly as `arr_wrapper_spec` says the
counted one does (`wrapPushRawK_spec`'s empty, unique in-place, unique grown and refused paths;
its copying path is the one excluded by `huniqA`). -/

private theorem pushUniq_refused_of_not_room {bump limit : Word} {lists : Nat → List Word}
    {k : ElemKind} {n : Nat}
    (hcap : n ≤ k.maxCap) (hno : ¬ AllocRoom bump limit lists k n) : Refused bump limit lists k n := by
  right; refine ⟨hcap, ?_⟩
  unfold AllocRoom at hno
  cases hl : lists (allocClass k n) with
  | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hno (Or.inr hle))⟩
  | cons a as => exact absurd (Or.inl (by simp [hl])) hno

/-- `push` never traps. -/
theorem evalArr_push_ne_trap (H : Heap nc) (vs : List RVal) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) :
    Own.Plain.evalArr H .push vs lc ≠ .trap := by
  have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
    intro α o; cases o <;> simp [Sem.Result.ofOption]
  intro he
  unfold Own.Plain.evalArr at he
  cases hop : (Src.ArrOp.push).eval (Own.pmodel H lc) (vs.map .val) with
  | trap => exact absurd (Src.ArrOp.eval_trap hop) (by decide)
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
          cases hin : Own.Plain.inPlace H .push vs with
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
      have hop' := (Own.Plain.eval_list_vals hop).1
      cases hop'

/-- **The count-free push** on an immediate or a unique packed array: the empty array becomes a
fresh cell of capacity one; a cell with room is written in place; a full cell grows (or the arena
refuses). Exactly the outcomes of `wrapPushRawK_spec` on those inputs. -/
theorem wrapPushUniqRawK_spec_ok {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width} {pushFn : FunId}
    (hpu : P.funcs[pushFn]? = some (Ops.pushUniq (t.packed pw).ops (.packed pw)))
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapPushUniqRawK (t.forKind (.packed pw)) (.packed pw) pushFn))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .push).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .push) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .push vs)
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (heval : Own.Plain.evalArr H .push vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) (.packed pw) .push H H' res addresses mem
        (arrNextExternal external .push vs res) context base bump limit slots vs := by
  match vs, heval with
  | [a, v], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwV h2 => cases h2 with | nil =>
      rename_i wA wV
      dsimp only [ArrResRel] at hwV
      have hfitsV : (ElemKind.packed pw).Fits wV := arrElemRel_packed_fits hwV
      have hnlV : ∀ l, v ≠ .loc l := arrElemRel_packed_not_loc hwV
      have hrefsV : ∀ k, refsIn k [v] = 0 := fun k => by
        cases hv : v with | loc ch => exact absurd hv (hnlV ch) | lit _ | ctor0 _ | erased => simp [refsIn]
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has] at heval
      | some fs =>
        have hplace : Own.Plain.placeArr H .push [a, v] (fs ++ [v]) = .ok (res, H') := by
          simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has,
            Option.map_some] at heval
          rw [show List.map Own.PVal.val fs ++ [Own.PVal.val v] = (fs ++ [v]).map Own.PVal.val by simp,
            Own.Plain.pvals_map] at heval
          exact heval
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨rfl, rfl, rfl, hodd⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
        · -- Empty array `1` → block 1: alloc 1, store pw at +24, store 1 at +8
          have hnoInPlace : Own.Plain.inPlace H .push [.ctor0 (Fir.arrInfo 0), v] = none := rfl
          simp only [List.nil_append, Own.Plain.placeArr, hnoInPlace, Own.Plain.placeCopy] at hplace
          have hinc0 : Own.Plain.incList H [v] = some H :=
            listRel_arrElemRel_packed_incList (ListRel.cons hwV .nil)
          have hdrop0 : dropAll (H.alloc .rc (Own.Plain.arrBody [v])).2 [.ctor0 (Fir.arrInfo 0), v] =
              some (H.alloc .rc (Own.Plain.arrBody [v])).2 := by
            rw [dropAll_nonloc_cons (fun _ hc => by cases hc), dropAll_nonloc hnlV]
          simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hdrop0, Option.map_some,
            Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          have h1cap : 1 ≤ (ElemKind.packed pw).maxCap := by cases pw <;> decide
          have hto1 : ∀ rest : List Lir.Frame, Sem.Star (semStep P)
              (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 1 wV } :: rest)) 0
              (State.mk mem context ({ fn, label := 1, pos := 0, env := env2 1 wV } :: rest)) := fun rest =>
            star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hodd
              (Lir.evalArgs_nil _) rfl rfl (.refl _)
          by_cases hroom : AllocRoom bump limit lists (.packed pw) 1
          · obtain ⟨b, m1, bump', lists', hallocRet, hD⟩ :=
              alloc_returns (hok.packedFns pw).alloc (hok.packedFns pw).classFor
                (hok.packedFns pw).classWords h.toArrayAllocator h1cap hroom
            have hcap1 : 0 < (ElemKind.packed pw).capOfClass (allocClass (.packed pw) 1) :=
              Nat.lt_of_lt_of_le (by omega) (allocClass_spec (.packed pw) h1cap).2.2
            obtain ⟨hw1, hw2, _⟩ := hD.cell.push_writes hcap1 wV
            have hcb := hD.cell.pushElem hcap1 hfitsV
            simp only [List.nil_append] at hcb
            have h24 : elemAddr b (.packed pw) 0 = b + 24 := by
              unfold elemAddr arrayPayloadOffset; simp
            simp only [List.length_nil, Nat.zero_add, ElemKind.width] at hw1 hw2 hcb
            rw [h24] at hw1 hw2 hcb
            let m2 := m1.write pw (b + 24) wV
            let m3 := m2.write .w64 (b + 8) 1
            have hcls1 := allocClass_spec (.packed pw) h1cap
            have hbs := hD.cell.shell
            have hbfit := hbs.fit; have hb24 := hbs.classBytes_ge_24; have hpl := hbs.payload_le
            have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
            have h1bytes : (ElemKind.packed pw).bytes ≤
                (ElemKind.packed pw).bytes * ((ElemKind.packed pw).capOfClass (allocClass (.packed pw) 1)) :=
              Nat.le_mul_of_pos_right _ hcap1
            have hb24' : (b + 24).toNat = b.toNat + 24 := by simpa using addr_toNat (a := b) (i := 24) (by omega)
            have hfr1 : MemFrame m1 m2 (CellBytes b (allocClass (.packed pw) 1)) := by
              refine (MemFrame.write m1 pw (b + 24) wV (by rw [hb24']; unfold arrayPayloadOffset at hpl; omega)).mono ?_
              intro y hy; unfold Span at hy; rw [hb24'] at hy; unfold arrayPayloadOffset at hpl
              exact ⟨by omega, by omega⟩
            have hfr2 : MemFrame m2 m3 (CellBytes b (allocClass (.packed pw) 1)) := by
              refine (MemFrame.write m2 .w64 (b + 8) 1 (by rw [hbs.off8]; simp [X86.Width.bytes]; omega)).mono ?_
              intro y hy; unfold Span at hy; rw [hbs.off8] at hy; simp [X86.Width.bytes] at hy
              exact ⟨by omega, by omega⟩
            have hpost : MemFrame mem m3 (fun y => AllocBytes context lists y ∨
                CellBytes b (allocClass (.packed pw) 1) y) :=
              hD.frame.trans ((hfr1.trans hfr2).mono (fun y hy => Or.inr hy))
            have hal3 : ArrayAllocator m3 context base bump' limit lists' :=
              hD.alloc.frame (hfr1.trans hfr2) (fun y hy => hD.allocated.not_allocBytes hD.alloc y hy.1 hy.2)
            have hrel1 : ListRel (arrElemRel addresses (.packed pw)) [v] [wV] := .cons hwV .nil
            have hbal' : Balance (H.alloc .rc (Own.Plain.arrBody [v])).2
                (fun k => external k + refsIn k [.loc H.size]) [] := by
              intro k; have hb0 := h.idle.balance k
              simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
              rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
              by_cases hk : k = H.size
              · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hrefsV]; omega
              · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
                simp [hk, hne', Own.Plain.arrBody, hrefsV]; omega
            obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial (by simp) hD.step hal3 hcb hrel1
              (fun u hu => by rw [List.mem_singleton] at hu; subst hu; cases hu_eq : u with | loc ch => exact absurd hu_eq (hnlV ch) | _ => trivial)
              hpost (fun ch hm => by simp at hm; exact absurd hm.symm (hnlV ch)) hbal'
            have hak' := h.allocStep_arrKindsPreserved (H' := (H.alloc .rc (Own.Plain.arrBody [v])).2) hD.step hpost
              (fun l' r' m' b' hl' hc' => by
                rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
            have hnewKind : LiveArrKind (placeAddr addresses H.size b) m3 H.size (.packed pw) :=
              LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
            have hext : (fun k => external k + refsIn k [.loc H.size]) =
                arrNextExternal external .push [.ctor0 (Fir.arrInfo 0), v] (.loc H.size) := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
            refine ⟨1, wV, rfl, Or.inl ⟨b, m3, bump', placeAddr addresses H.size b, slots', lists', 3, ?_,
              hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
              fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hpost.readable, hpost.writable⟩⟩
            refine returns1_of_star (lbl := 1) (env' := (env2 1 wV).insert 2 b) hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_cast ((hto1 rest).trans (c' := 3) ?_) (by omega)
            refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
              (hok.packedFns pw).alloc rfl hallocRet ?_ (by omega)
            refine star_store hfn rfl (by body_pos) rfl
              (by simp [cellAddr, Addr.eval, dispWord]) (by unfold env2; arg_eval) hw1 ?_
            exact star_store hfn rfl (by body_pos) rfl
              (cellAddr_eval_8 (by env_lookup)) (by arg_eval) hw2 (.refl _)
          · have href := pushUniq_refused_of_not_room h1cap hroom
            refine ⟨1, wV, rfl, ArrCallOutcomeK.of_heap (fun rest => ⟨3, fun clock => ?_⟩)⟩
            have hcall := reaches_call (lbl := 1) (pos := 0) (env := env2 1 wV) (rest := rest)
              (k := clock + 2) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
              (hok.packedFns pw).alloc rfl
              (alloc_refuses (hok.packedFns pw).alloc (hok.packedFns pw).classFor
                (hok.packedFns pw).classWords h.toArrayAllocator (by decide) href _ clock)
            have hcomb := Sem.Reaches.star (hto1 rest) hcall
            rwa [show clock + 2 + 1 + 0 = clock + 3 by omega] at hcomb
        · -- Non-empty array `l`, unique (`huniqA`) → block 2: call `Ops.pushUniq (.packed pw)`
          obtain ⟨bU, hcU⟩ := huniqA (.loc l) [v] l rfl rfl
          rw [hcA] at hcU; cases hcU
          have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hrelPush : ListRel (arrElemRel addresses (.packed pw)) (bodyA.fields ++ [v]) (xs ++ [wV]) :=
            listRel_append hrelA (.cons hwV .nil)
          have hnlPush := listRel_arrElemRel_packed_nonloc hrelPush
          have hvbPush : ∀ u ∈ bodyA.fields ++ [v], Own.Plain.Bounded H.size u := fun u hu => by
            cases hu_eq : u with
            | loc ch => exact absurd hu_eq (hnlPush u hu ch)
            | lit _ | ctor0 _ | erased => trivial
          have hnePush : 0 < (bodyA.fields ++ [v]).length := by simp
          have hextL : 1 ≤ external l := by
            have := hcons l; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
          have hto2 : ∀ rest : List Lir.Frame, Sem.Star (semStep P)
              (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 slotA.address wV } :: rest)) 0
              (State.mk mem context ({ fn, label := 2, pos := 0, env := env2 slotA.address wV } :: rest)) := fun rest =>
            star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) heven
              (Lir.evalArgs_nil _) rfl rfl (.refl _)
          have hconsInPlace : Own.Plain.inPlace H .push [.loc l, v] = some (l, []) := by
            simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA]
          obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields ++ [v]) (by simp)
          rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
          have hreEq : reuseCell H l (Own.Plain.arrBody (bodyA.fields ++ [v])) =
              some (.loc H.size, Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields ++ [v]))) := by
            simp [reuseCell, Own.Rc.reusedHeap, hcA, Own.Heap.alloc]; exact Own.Rc.setCell_size H l .dead
          simp only [← husEq, hconsInPlace, Own.Plain.placeInPlace, hreEq, dropAll, Option.map_some,
            Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          have hbal' := packed_reuse_balance h.idle.balance hcA hextL
            (listRel_arrElemRel_packed_refsIn hrelA) hrelPush
          have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
              arrNextExternal external .push [.loc l, v] (.loc H.size) := by
            funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
          by_cases hroomCap : xs.length < cap
          · -- Unique in-place push, no count read
            obtain ⟨hpushRet, hac'⟩ := pushUniq_room (ctx := context) hpu hacA hroomCap hfitsV
            let mem' := (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) wV).write .w64
              (slotA.address + 8) (UInt64.ofNat (xs.length + 1))
            have hfr : MemFrame mem mem'
                (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
              have hs := hacA.shell
              obtain ⟨hja, hjb⟩ := hs.elem_toNat hroomCap
              have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
              have hfit := hs.fit; have hpl := hs.payload_le; have h24 := hs.classBytes_ge_24
              have hf1 : MemFrame mem (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) wV)
                  (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                refine (MemFrame.write mem pw (elemAddr slotA.address (.packed pw) xs.length) wV (by rw [hja]; omega)).mono ?_
                intro y hy; unfold Span at hy; rw [hja] at hy; have : arrayPayloadOffset = 24 := rfl; omega
              have hf2 : MemFrame (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) wV) mem'
                  (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                refine (MemFrame.write _ .w64 (slotA.address + 8) (UInt64.ofNat (xs.length + 1))
                  (by rw [hs.off8]; simp [X86.Width.bytes]; omega)).mono ?_
                intro y hy; unfold Span at hy; rw [hs.off8] at hy; simp [X86.Width.bytes] at hy; omega
              exact hf1.trans hf2
            obtain ⟨sIdx, hsIdx, hsEq⟩ := List.getElem_of_mem hsmA
            have hready' := (h.replace_unique_arr hHok hcA trivial hnePush hreEq
              (hsEq ▸ List.getElem?_eq_getElem hsIdx) hskA haA hac' hrelPush hvbPush
              (fun u hu => hnlPush u hu l) (hfr.mono (fun y ⟨h1, h2⟩ => ⟨by omega, h2⟩))
              (fun ch hm => absurd rfl (hnlPush (.loc ch) hm ch)) hbal').1
            have hlive' : ∀ l' r' m' b', l' < H.size →
                (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields ++ [v]))).cell? l' = some (.live r' m' b') →
                ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
              intro l' r' m' b' hl' hc'
              rw [reusedHeap_cell_at (Own.Proof.cell?_some hcA) l'] at hc'
              by_cases heq : l' = l
              · subst heq; simp [Nat.ne_of_lt hl'] at hc'
              · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
            have hak' := h.unique_inplace_arrKindsPreserved hsmA hskA hfr hlive'
            have hnewKind : LiveArrKind (placeAddr addresses H.size slotA.address) mem' H.size (.packed pw) :=
              LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac'
            refine ⟨slotA.address, wV, rfl, Or.inl ⟨slotA.address, mem', bump,
              placeAddr addresses H.size slotA.address, _, lists, 1, ?_, hready'.congr_external hext, (ReservedKept.set (slots := slots) (idx := sIdx) (s := slotA) (hsEq ▸ List.getElem?_eq_getElem hsIdx) (fun hk => by rw [hskA] at hk; cases hk) _),
              placeAddr_new addresses H.size slotA.address,
              fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hfr.readable, hfr.writable⟩⟩
            refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address wV).insert 3 slotA.address)
              hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_cast ((hto2 rest).trans (c' := 1) ?_) (by omega)
            exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
              (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
              hpu rfl hpushRet (.refl _) rfl
          · -- Unique full (`xs.length = cap`) → grow or refuse
            have hcapEq : cap = xs.length := by have := hacA.shell.size_le; omega
            subst hcapEq
            by_cases hcan : xs.length < (ElemKind.packed pw).maxCap ∧
                AllocRoom bump limit lists (.packed pw) (growCap (.packed pw) xs.length)
            · obtain ⟨hltMax, hroomG⟩ := hcan
              have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
              obtain ⟨b, mem', bump', lists', hpushRet, hcb, hal', _, hkeep, hpost, hstep⟩ :=
                pushUniq_grow_step hpu (hok.packedFns pw) h.toArrayAllocator
                  hacA hallocA hltMax hfitsV hroomG
              obtain ⟨slots', hkept', hready'⟩ := h.grow_unique_arr_kept hHok hcA hsmA hskA haA trivial hnePush
                hreEq hstep hal' hcb hrelPush hvbPush hpost
                (fun ch hm => absurd rfl (hnlPush (.loc ch) hm ch)) hbal'
              have hak' := h.grow_unique_arrKindsPreserved (newBody := Own.Plain.arrBody (bodyA.fields ++ [v]))
                hsmA hskA (Own.Proof.cell?_some hcA) hstep hal' hkeep hpost
              have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
              refine ⟨slotA.address, wV, rfl, Or.inl ⟨b, mem', bump',
                placeAddr addresses H.size b, slots', IxCC.Rt.Rc.Array.pushFree lists' slotA.cls slotA.address,
                copyCharges (.packed pw) xs.length + 5, ?_, hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind,
                hpost.readable, hpost.writable⟩⟩
              refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address wV).insert 3 b)
                hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_cast ((hto2 rest).trans (c' := copyCharges (.packed pw) xs.length + 5) ?_) (by omega)
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                hpu rfl hpushRet (.refl _) (by omega)
            · have href : Refused bump limit lists (.packed pw) (growCap (.packed pw) xs.length) := by
                by_cases hltMax : xs.length < (ElemKind.packed pw).maxCap
                · exact pushUniq_refused_of_not_room (growCap_spec (.packed pw) hltMax).2
                    (fun hr => hcan ⟨hltMax, hr⟩)
                · left
                  have heqMax : xs.length = (ElemKind.packed pw).maxCap := by
                    have := hacA.len_le_maxCap; omega
                  rw [heqMax]; cases pw <;> decide
              refine ⟨slotA.address, wV, rfl, ArrCallOutcomeK.of_heap
                  (fun rest => ⟨4, fun clock => ?_⟩)⟩
              have hcall := reaches_call (lbl := 2) (pos := 0) (env := env2 slotA.address wV) (rest := rest)
                (k := clock + 2 + 1) hfn rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                hpu rfl
                (pushUniq_grow_refuses hpu (hok.packedFns pw) h.toArrayAllocator hacA href _ clock)
              have hcomb := Sem.Reaches.star (hto2 rest) hcall
              rwa [show clock + 2 + 1 + 1 + 0 = clock + 4 by omega] at hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-- **Drop-in counterpart to `arr_wrapper_spec` for the count-free push** (`op = .push`, packed):
under `huniqA` (from the classification, `ArrayUniq.UOk` and `OwnedState.uniqOk`), the exact
`ArrCallOutcomeK` / `ArrTrapOutcome` contract of `arr_wrapper_spec` (the trap clause is vacuous:
`push` never traps). -/
theorem arr_wrapPushUniq_spec {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width} {pushFn fn : FunId}
    (hpu : P.funcs[pushFn]? = some (Ops.pushUniq (t.packed pw).ops (.packed pw)))
    (hfn : P.funcs[fn]? = some (wrapPushUniqRawK (t.forKind (.packed pw)) (.packed pw) pushFn))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ l', refsIn l' (Own.Plain.consumedVals (Own.Plain.arrSig .push).args vs) ≤ external l')
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .push) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .push vs)
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b)) :
    ∃ wObj,
      P.funcs[fn]? = some wObj ∧
      (∀ {res} {H' : Own.Heap nc}, Own.Plain.evalArr H .push vs lc = .ok (res, H') →
        ∃ entryEnv, Lir.bindParams {} wObj.params ws = some entryEnv ∧
          ArrCallOutcomeK P fn entryEnv (.packed pw) .push H H' res addresses mem
            (arrNextExternal external .push vs res) context base bump limit slots vs) ∧
      (Own.Plain.evalArr H .push vs lc = .trap →
        ∃ entryEnv, Lir.bindParams {} wObj.params ws = some entryEnv ∧
          ArrTrapOutcome P fn entryEnv mem context) := by
  have hevIndep : Own.Plain.evalArr H .push vs lc = Own.Plain.evalArr H .push vs none := by
    have hev : (Src.ArrOp.push).eval (Own.pmodel H lc) (vs.map .val) =
        (Src.ArrOp.push).eval (Own.pmodel H none) (vs.map .val) := by
      match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    unfold Own.Plain.evalArr
    cases hh : (Src.ArrOp.push).eval (Own.pmodel H lc) (vs.map .val) with
    | trap | stuck | timeout | resource _ => rw [← hev, hh]
    | ok pv =>
      rw [← hev, hh]
      cases pv with
      | val _ | arr _ => rfl
      | list ps => exact absurd (Own.Plain.eval_list_vals hh).1 (by decide)
  refine ⟨wrapPushUniqRawK (t.forKind (.packed pw)) (.packed pw) pushFn, hfn, ?_, ?_⟩
  · intro res H' hev
    rw [hevIndep] at hev
    obtain ⟨w0, w1, rfl, hout⟩ :=
      wrapPushUniqRawK_spec_ok hok hpu hfn h hHok hc0 hcons hargs hkIn huniqA hev
    exact ⟨env2 w0 w1, by simp [wrapPushUniqRawK, Lir.bindParams, env2], hout⟩
  · intro htrap
    exact absurd htrap (evalArr_push_ne_trap H vs lc)

end IxCC.Cfg.Rc.Proof.Array
