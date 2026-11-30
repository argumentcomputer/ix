import IxCC.Cfg.Rc.Proof.Array.NatSlowStep
import IxCC.Cfg.Rc.Proof.Array.ControlSteps

/-! # Unified-Heap `Nat` Switch & Projection Proofs (Obligations O7 & O9 of lane `nat-rc`)

Proves pattern matching on natural leaf cells (O7) and constructor projections under
`NatLower.noSuccProj` (O9) on the unified (array) heap (`UnifiedAllocatorReady`,
`ArrNatHeapCtorOk`), without any `noNat` assumption on the heap:

* **Section 1 (`NatCell` switch facts)**: `natCell_even` (pointer is even, `addr &&& 1 = 0`),
  `natCell_ne_one` (`addr ≠ 1`), and `natCell_tag_read` (16-bit tag load yields `tagLimbArray = 0x7F03 > Rt.maxTag`).
* **Section 2 (Obligation O7: `arrNat_dynamic_switch`)**: executes `Rt.Lower.switch` on any
  `.loc ℓ` scrutinee in an `ArrNatHeapCtorOk` heap, handling both constructor cells (`tagSwitch`)
  and natural leaf cells (`natSwitch` via `natCell_ne_one` + `natSwitch_reaches`, and `tagSwitch`
  default fallthrough via `natCell_even` + `natCell_tag_read` + `tagSwitch_even`).
* **Section 3 (Obligation O9: `arrNat_projection_step`)**: proves `noSuccProj_block` (extracting
  `P.known.natSucc ≠ some key` from `Cfg.Rc.NatLower.noSuccProj P = true`) and executes
  `Rt.Lower.proj` on `UnifiedAllocatorReady` + `ArrNatHeapCtorOk` heaps (natural leaf cells
  peel only to `natZero`/`natSucc`, which are excluded on the dynamic load branch). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc

/-! ## Section 1: `NatCell` Switch Facts (`natCell_even`, `natCell_ne_one`, `natCell_tag_read`) -/

theorem natCell_even {mem : X86.Memory} {addr : Lir.Word} {refs cls n : Nat}
    (h : NatCell mem addr refs cls n) : addr &&& 1 = 0 := by
  apply UInt64.toNat_inj.mp
  have hev : addr.toNat % 2 = 0 := by have := h.aligned; omega
  simpa [UInt64.toNat_and, Nat.and_one_is_mod] using hev

theorem natCell_ne_one {mem : X86.Memory} {addr : Lir.Word} {refs cls n : Nat}
    (h : NatCell mem addr refs cls n) : addr ≠ 1 := by
  intro heq
  have h1 := natCell_even h
  rw [heq] at h1
  exact absurd h1 (by decide)

theorem natCell_tag_read {mem : X86.Memory} {addr : Lir.Word} {refs cls n : Nat}
    (h : NatCell mem addr refs cls n) :
    mem.read? .w16 (addr + 2) = .ok (UInt64.ofNat X86.ELFRodata.tagLimbArray) := by
  obtain ⟨cap, size, hs⟩ := h.shell
  have hperm : ∀ i < X86.Width.w16.bytes, mem.readable (addr + 2 + UInt64.ofNat i) = true := by
    intro i hi
    have hi2 : i < 2 := hi
    have hoff : addr + 2 + UInt64.ofNat i = addr + UInt64.ofNat (2 + i) := by
      rw [UInt64.ofNat_add, ← UInt64.add_assoc]; rfl
    rw [hoff]
    exact (hs.access (2 + i) (by have := hs.classBytes_ge_24; omega)).1
  have hb2 : mem.bytes (addr + 2) = (((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8 := by
    simpa using hs.header_word.bytes 2 (by decide)
  have hb3 : mem.bytes (addr + 2 + 1) = (((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8 := by
    have hadd : addr + 2 + 1 = addr + UInt64.ofNat 3 := by
      rw [UInt64.add_assoc]; rfl
    rw [hadd]
    simpa using hs.header_word.bytes 3 (by decide)
  rw [Rt.Proof.read?_ok hperm]
  congr 1
  have hclsHi : cls ≤ maxClass := hs.cls_hi
  have hrefsPos : 0 < refs := hs.refs_pos
  have hrefsLe : refs ≤ maxCount := hs.refs_le
  have hcls256 : cls < 256 := by unfold maxClass at hclsHi; omega
  have htagLt : X86.ELFRodata.tagLimbArray < 65536 := by decide
  have hrcLt : refs - 1 < 2 ^ 32 := by unfold maxCount at hrefsLe; omega
  have hwNat : ((ElemKind.packed .w64).header cls refs).toNat =
      256 * cls + 65536 * X86.ELFRodata.tagLimbArray + 2 ^ 32 * (refs - 1) := by
    simp only [ElemKind.header, ElemKind.scan, ElemKind.tag, Rt.Rc.dynamicHeader, Rt.header,
      Rt.headerLow, UInt64.toNat_ofNat', Nat.zero_add]
    have hlt64 : 256 * cls + 65536 * X86.ELFRodata.tagLimbArray + 2 ^ 32 * (refs - 1) < 2 ^ 64 := by
      have htag : X86.ELFRodata.tagLimbArray = 0x7F03 := rfl
      omega
    exact Nat.mod_eq_of_lt hlt64
  have hlo2 : (((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8.toNat =
      X86.ELFRodata.tagLimbArray % 256 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hwNat, show (16 : Lir.Word).toNat % 64 = 16 from rfl,
      Nat.shiftRight_eq_div_pow]
    have hdiv : (256 * cls + 65536 * X86.ELFRodata.tagLimbArray + 2 ^ 32 * (refs - 1)) / 2 ^ 16 =
        X86.ELFRodata.tagLimbArray + 65536 * (refs - 1) := by omega
    rw [hdiv]
    omega
  have hlo3 : (((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8.toNat =
      X86.ELFRodata.tagLimbArray / 256 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hwNat, show (24 : Lir.Word).toNat % 64 = 24 from rfl,
      Nat.shiftRight_eq_div_pow]
    have hdiv : (256 * cls + 65536 * X86.ELFRodata.tagLimbArray + 2 ^ 32 * (refs - 1)) / 2 ^ 24 =
        X86.ELFRodata.tagLimbArray / 256 + 256 * (refs - 1) := by omega
    rw [hdiv]
    omega
  apply UInt64.toNat_inj.mp
  simp only [X86.Memory.read, X86.Width.bytes, X86.Memory.readLittle, Nat.mul_zero, Nat.mul_one,
    show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, UInt64.add_zero, hb2, hb3]
  have hval2 : ((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64.toNat =
      X86.ELFRodata.tagLimbArray % 256 := by
    simpa [UInt8.toNat_toUInt64] using hlo2
  have hval3 : ((((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8).toUInt64.toNat =
      X86.ELFRodata.tagLimbArray / 256 := by
    simpa [UInt8.toNat_toUInt64] using hlo3
  have hsh3 : (((((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8).toUInt64 <<< 8).toNat =
      256 * (X86.ELFRodata.tagLimbArray / 256) := by
    rw [UInt64.toNat_shiftLeft, hval3, show (8 : Lir.Word).toNat % 64 = 8 from rfl,
      Nat.shiftLeft_eq]
    have hlt3 : X86.ELFRodata.tagLimbArray / 256 * 2 ^ 8 < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt3]
    omega
  have hsh0 : (((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64 <<< 0) =
      ((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, show (0 : Lir.Word).toNat % 64 = 0 from rfl, Nat.shiftLeft_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hor0 : ((0 : Lir.Word) |||
      ((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64 <<< 0) =
      ((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64 := by
    rw [hsh0]; simp
  rw [hor0]
  have hdisj :
      ((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64.toNat +
      (((((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8).toUInt64 <<< 8).toNat =
      ((((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64) |||
      (((((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8).toUInt64 <<< 8)).toNat := by
    have hbit : ((((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64) |||
        (((((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8).toUInt64 <<< 8)).toNat =
        (((((ElemKind.packed .w64).header cls refs) >>> 16).toUInt8).toUInt64.toNat) |||
        ((((((ElemKind.packed .w64).header cls refs) >>> 24).toUInt8).toUInt64 <<< 8).toNat) :=
      UInt64.toNat_or _ _
    rw [hbit, hval2, hsh3]
    have hmod8 : (X86.ELFRodata.tagLimbArray % 256) ||| (256 * (X86.ELFRodata.tagLimbArray / 256)) =
        X86.ELFRodata.tagLimbArray % 256 + 256 * (X86.ELFRodata.tagLimbArray / 256) := by decide
    exact hmod8.symm
  rw [← hdisj, hval2, hsh3]
  have htagEq : (UInt64.ofNat X86.ELFRodata.tagLimbArray).toNat = X86.ELFRodata.tagLimbArray := rfl
  rw [htagEq]; omega

/-! ## Section 2: Obligation O7 — `Nat` Switch and Dynamic Switch on `ArrNatHeapCtorOk` -/

/-- `Dispatches` for any value `v` that is NOT a natural leaf cell, over an `ArrNatHeapCtorOk`
heap (masking both array cells and natural cells to `.dead`). -/
theorem arrNat_compatible_dispatches {T : RTables} {H : Own.Heap}
    {v : Own.RVal} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {key : Key.CtorKey} {fs : List Own.RVal} {e : Cfg.Edge}
    (hpins : pinsApart T.known = true) (hok : switchOk T alts d = true)
    (hv : ArrValueCtorOk T v) (hheap : ArrNatHeapCtorOk T H)
    (hnotNat : ∀ l rc m b, v = .loc l → H.cell? l = some (.live rc m b) → Own.natCell? m b = none)
    (hac : v.asCtor T.known H = some (key, fs))
    (hsel : Cfg.selectEdge key alts d = some e)
    (hneArr : key ≠ .arr) :
    Dispatches T H v alts := by
  have hvalOk : ValueCtorOk T v := by
    cases v with
    | lit _ | loc _ | erased => trivial
    | ctor0 c =>
      rcases hv with hokC | hArr
      · exact hokC
      · exfalso
        simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hac
        rw [hArr] at hac; exact hneArr hac.1.symm
  let maskCell : Own.Cell → Own.Cell
    | .dead => .dead
    | .live rc m b =>
      if b.ctor.key == .arr then .dead else .live rc m { ctor := b.ctor, fields := [] }
  let Hmask : Own.Heap := { cells := H.cells.map maskCell }
  have hHmask_cell : ∀ l, Hmask.cell? l = (H.cell? l).map maskCell := fun l => by
    simp [Hmask, Own.Heap.cell?, Array.getElem?_map]
  have hHmask_ok : HeapCtorOk T Hmask := by
    intro l rc m b hc
    rw [hHmask_cell] at hc
    cases h0 : H.cell? l with
    | none => simp [h0] at hc
    | some c0 =>
      rw [h0] at hc
      cases c0 with
      | dead => simp [maskCell] at hc
      | live rc0 m0 b0 =>
        simp only [Option.map_some, maskCell] at hc
        by_cases ha : (b0.ctor.key == .arr) = true
        · simp [ha] at hc
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc
          obtain ⟨rfl, rfl, rfl⟩ := hc
          rcases hheap l rc0 m0 b0 h0 with hAB | ⟨n, _, rfl⟩
          · rcases hAB.1 with ⟨hcok, hfl⟩ | ⟨harr, _⟩
            · exact ⟨hcok, hfl, fun _ hu => nomatch hu⟩
            · exfalso; rw [harr] at ha; simp [Fir.arrInfo] at ha
          · exfalso; simp [Own.natBody, Own.natInfo] at ha
  have hacMask : ∃ fs', v.asCtor T.known Hmask = some (key, fs') := by
    cases v with
    | lit l =>
      cases l with
      | str _ => simp [Own.RVal.asCtor] at hac
      | nat n => cases n <;> exact ⟨fs, hac⟩
    | ctor0 _ | erased => exact ⟨fs, hac⟩
    | loc ℓ =>
      simp only [Own.RVal.asCtor] at hac ⊢
      cases h0 : H.cell? ℓ with
      | none => simp [h0] at hac
      | some c0 =>
        cases c0 with
        | dead => simp [h0] at hac
        | live rc m b =>
          have hnn := hnotNat ℓ rc m b rfl h0
          simp only [h0, hnn, Option.some.injEq, Prod.mk.injEq] at hac
          obtain ⟨rfl, _⟩ := hac
          have hneB : (b.ctor.key == .arr) = false := beq_false_of_ne hneArr
          have hneNat : b.ctor ≠ Own.natInfo := fun he => by
            rw [he] at hneB; simp [Own.natInfo] at hneB
          rw [hHmask_cell, h0]
          exact ⟨[], by simp only [Option.map_some, maskCell, hneB, Bool.false_eq_true, ↓reduceIte,
            Own.natCell?_of_ne _ hneNat]⟩
  obtain ⟨fs', hacM⟩ := hacMask
  have hdisM := compatible_dispatches hpins hok hvalOk hHmask_ok hacM hsel
  have haccIff : ∀ k, Accepts T H k v ↔ Accepts T Hmask k v := by
    intro k
    unfold Accepts
    cases hk : keyKind T k with
    | none => rfl
    | some kk =>
      cases kk with
      | zero | succ | imm _ => rfl
      | cell t =>
        cases v with
        | lit _ | ctor0 _ | erased =>
          constructor <;> (rintro ⟨_, _, _, _, h, _⟩; cases h)
        | loc ℓ =>
          constructor
          · rintro ⟨ℓ', rc, m, b, hEq, hcell, htag⟩
            cases hEq
            have hcell' : H.cell? ℓ = some (.live rc m b) := hcell
            have hnn := hnotNat ℓ rc m b rfl hcell'
            have hneB : (b.ctor.key == .arr) = false := by
              simp only [Own.RVal.asCtor, hcell', hnn, Option.some.injEq, Prod.mk.injEq] at hac
              exact beq_false_of_ne (hac.1.symm ▸ hneArr)
            refine ⟨ℓ, rc, m, { ctor := b.ctor, fields := [] }, rfl, ?_, htag⟩
            show Hmask.cell? ℓ = _
            rw [hHmask_cell, hcell']
            simp only [Option.map_some, maskCell, hneB, Bool.false_eq_true, ↓reduceIte]
          · rintro ⟨ℓ', rc, m, b, hEq, hcell, htag⟩
            cases hEq
            have hcell' : Hmask.cell? ℓ = some (.live rc m b) := hcell
            rw [hHmask_cell] at hcell'
            cases h0 : H.cell? ℓ with
            | none => simp [h0] at hcell'
            | some c0 =>
              cases c0 with
              | dead => simp [h0, maskCell] at hcell'
              | live rc0 m0 b0 =>
                simp only [h0, Option.map_some, maskCell] at hcell'
                by_cases ha : (b0.ctor.key == .arr) = true
                · simp [ha] at hcell'
                · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Own.Cell.live.injEq] at hcell'
                  obtain ⟨rfl, rfl, rfl⟩ := hcell'
                  exact ⟨ℓ, rc0, m0, b0, rfl, h0, htag⟩
  refine ⟨hdisM.1, fun p hp c fs0 hac0 => ?_⟩
  rw [hac] at hac0
  simp only [Option.some.injEq, Prod.mk.injEq] at hac0
  obtain ⟨rfl, _⟩ := hac0
  rw [haccIff p.1]
  exact hdisM.2 p hp key fs' hacM

private theorem listRel_exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | [], [], .nil, _, hx => by cases hx
  | _ :: _, y :: _, .cons h hr, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨y', hy', h'⟩ := listRel_exists_right hr hx'
      exact ⟨y', List.mem_cons_of_mem _ hy', h'⟩

private theorem selectEdge_miss_all {c : Key.CtorKey} {d : Option Cfg.Edge} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)},
      (∀ p ∈ alts, p.1 ≠ c) → Cfg.selectEdge c alts d = d
  | [], _ => rfl
  | (k, e0) :: tl, hmiss => by
    have hne : k ≠ c := hmiss (k, e0) List.mem_cons_self
    simp only [Cfg.selectEdge, hne, ↓reduceIte]
    exact selectEdge_miss_all (fun p hp => hmiss p (List.mem_cons_of_mem _ hp))

private theorem keyKind_eq_succ_iff {T : RTables} {c k : Key.CtorKey} {kk : KeyKind}
    (hpins : pinsApart T.known = true) (hsucc : T.known.natSucc = some c)
    (hkk : keyKind T k = some kk) : k = c ↔ kk = .succ := by
  have hnz_ne : T.known.natZero ≠ some c := by
    cases hz : T.known.natZero with
    | none => simp
    | some z => intro hEq; cases hEq; simp [pinsApart, hz, hsucc] at hpins
  constructor
  · rintro rfl
    have hnzF : (T.known.natZero == some k) = false := beq_false_of_ne hnz_ne
    simp only [keyKind, hnzF, Bool.false_eq_true, ↓reduceIte, hsucc, beq_self_eq_true,
      Option.some.injEq] at hkk
    exact hkk.symm
  · rintro rfl
    unfold keyKind at hkk
    by_cases hz : (T.known.natZero == some k) = true
    · simp [hz] at hkk
    · simp only [hz] at hkk
      by_cases hs : (T.known.natSucc == some k) = true
      · rw [hsucc, beq_iff_eq, Option.some.injEq] at hs
        exact hs.symm
      · simp only [hs] at hkk
        cases hof : Fir.CtorInfo.ofKey T.ctors k with
        | none => simp [hof] at hkk
        | some info =>
          simp only [hof, Option.map_some] at hkk
          cases hfl : info.fieldless <;> simp [hfl] at hkk

private theorem selectEdge_succ_match {T : RTables} {C : List PBlock} {f : Fir.FunId} {src : Nat}
    {c : Key.CtorKey} (hpins : pinsApart T.known = true) (hsucc : T.known.natSucc = some c)
    {d : Option Cfg.Edge} {dd : Option PEdge}
    (hdd : (d = none ∧ dd = none) ∨
      ∃ e pe, d = some e ∧ dd = some pe ∧ EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src)) :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {es : List (KeyKind × PEdge)},
      ListRel (AltRel C f T src) alts es →
      ∀ {e : Cfg.Edge}, Cfg.selectEdge c alts d = some e →
      ∃ pe, pick3 (succEdge es) dd (zeroEdge es) = some pe ∧
        EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src)
  | [], [], .nil, e, hsel => by
    simp only [Cfg.selectEdge] at hsel
    rcases hdd with ⟨rfl, rfl⟩ | ⟨e', pe, rfl, rfl, hok, hback⟩
    · cases hsel
    · simp only [Option.some.injEq] at hsel; subst hsel
      exact ⟨pe, by simp [succEdge, pick3], hok, hback⟩
  | (k, e0) :: alts, (kk, pe0) :: es, .cons ⟨hkk, hok0, hback0⟩ hrest, e, hsel => by
    have hiff := keyKind_eq_succ_iff hpins hsucc hkk
    by_cases hkc : k = c
    · subst hkc
      have hkkS : kk = .succ := hiff.mp rfl
      subst hkkS
      simp only [Cfg.selectEdge, ↓reduceIte, Option.some.injEq] at hsel
      subst hsel
      exact ⟨pe0, by
        have hse : succEdge ((KeyKind.succ, pe0) :: es) = some pe0 := by
          simp [succEdge, List.find?, isSucc]
        simp [hse, pick3], hok0, hback0⟩
    · have hnotSucc : kk ≠ .succ := fun h => hkc (hiff.mpr h)
      have hisSF : isSucc (kk, pe0) = false := by cases kk <;> simp_all [isSucc]
      simp only [Cfg.selectEdge, hkc, ↓reduceIte] at hsel
      obtain ⟨pe, hpick, hok, hback⟩ := selectEdge_succ_match hpins hsucc hdd hrest hsel
      refine ⟨pe, ?_, hok, hback⟩
      have hse : succEdge ((kk, pe0) :: es) = succEdge es := by simp [succEdge, hisSF]
      rw [hse]
      cases hsuccRest : succEdge es with
      | some pe' => simp only [hsuccRest, pick3] at hpick ⊢; exact hpick
      | none =>
        cases dd with
        | some ped => simp only [hsuccRest, pick3] at hpick ⊢; exact hpick
        | none =>
          exfalso
          rcases hdd with ⟨rfl, _⟩ | ⟨_, _, _, hc, _, _⟩
          · have hmiss : ∀ p ∈ alts, p.1 ≠ c := by
              intro p hp heq
              obtain ⟨q, hq, hrelPq⟩ := listRel_exists_right hrest hp
              have hq1 : q.1 = .succ := (keyKind_eq_succ_iff hpins hsucc hrelPq.1).mp heq
              have hqS : isSucc q = true := by
                rcases q with ⟨qk, qpe⟩
                dsimp only at hq1; subst hq1; rfl
              have hneNone : es.find? isSucc ≠ none := by
                intro hfn
                have := List.find?_eq_none.mp hfn q hq
                simp [hqS] at this
              simp only [succEdge, Option.map_eq_none_iff] at hsuccRest
              exact hneNone hsuccRest
            rw [selectEdge_miss_all hmiss] at hsel
            cases hsel
          · cases hc

private theorem chainPick_miss {w : Lir.Word} {d : PEdge} :
    ∀ {ts : List (Lir.Arg × PEdge)},
      (∀ t ∈ ts, ∃ tw, t.1 = .imm tw ∧ w ≠ tw) →
      Rt.Proof.chainPick w ts d = d
  | [], _ => rfl
  | (a, pe) :: ts, hmiss => by
    obtain ⟨tw, h1, hne⟩ := hmiss (a, pe) List.mem_cons_self
    dsimp only at h1
    subst h1
    simp only [Rt.Proof.chainPick, Rt.Proof.immOf, Option.some.injEq, Ne.symm hne, ↓reduceIte]
    exact chainPick_miss (fun t ht => hmiss t (List.mem_cons_of_mem _ ht))

/-- **Obligation O7 (`arrNat_dynamic_switch`)**:
executes `Rt.Lower.switch` on ANY `.loc ℓ` scrutinee over `UnifiedAllocatorReady` +
`ArrNatHeapCtorOk` — covering both user constructor cells (`tagSwitch`) and natural leaf cells
(`NatCell`, via `natSwitch` using `natCell_ne_one` AND `tagSwitch` default fallthrough using
`natCell_even` + `natCell_tag_read` + `tagLimbArray > Rt.maxTag`). -/
theorem arrNat_dynamic_switch {T : RTables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : Src.NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' stF : St}
    (hrun : (switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st) (ho : Open st)
    (hg : Grows st' stF) (hC : Ext C stF)
    (hpins : pinsApart T.known = true) (hokSw : switchOk T alts d = true)
    (htags : ∀ c ∈ T.ctors, c.arity > 0 → c.tag ≤ Rt.maxTag)
    {addresses : AddressMap} {H : Own.Heap} {ctx base bump limit : Lir.Word} {mem : X86.Memory}
    {external : Nat → Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    {rest : List Lir.Frame} {D : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (hready : UnifiedAllocatorReady H addresses mem external ctx base bump limit slots lists)
    (hheap : ArrNatHeapCtorOk T H)
    (hρ : FusedWords addresses D sup ρ ρl) (hsup : sup ≤ st.fresh) (hxD : ¬ D x)
    {ℓ : Nat} (hv : ρ.get? x = some (.loc ℓ)) {c : Key.CtorKey} {fs : List Own.RVal}
    (hac : (Own.RVal.loc ℓ).asCtor T.known H = some (c, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e)
    (hneArr : c ≠ .arr) :
    ∃ pe le ρl', EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      FusedWords addresses D sup ρ ρl' ∧ ∀ y, y < sup → ρl'[y]? = ρl[y]? := by
  obtain ⟨wx, hrel, hwx⟩ := hρ.word hv hxD
  unfold switch at hrun
  obtain ⟨es, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨dd, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, hf₁, ho₁, hrel₁⟩ := alts_run (mapM_run h₁) hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, hf₂, ho₂, hdd⟩ := dflt_run h₃ hl₁
  have ho₂' := ho₂ (ho₁ ho)
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  have hfresh : st₂.fresh = st.fresh := hf₂.trans hf₁
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltIn C f T src alts es p q →
      EdgeOk C f T p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun p q h => ⟨h.1.2.1, h.1.2.2⟩
  cases hcell : H.cell? ℓ with
  | none => simp [Own.RVal.asCtor, hcell] at hac
  | some cell =>
    cases cell with
    | dead => simp [Own.RVal.asCtor, hcell] at hac
    | live rc mode b =>
      obtain ⟨rfl, _⟩ := hready.idle.placed ℓ rc mode b hcell
      obtain ⟨_, slot, _, _, placed, hlc⟩ := hready.idle.live_slot hcell
      have equal : slot.address = wx := Option.some.inj (placed.symm.trans hrel)
      cases hlc with
      | arr hctorArr _ _ _ _ _ =>
        exfalso
        have hnn : Own.natCell? .dyn b = none :=
          Own.natCell?_of_ctor_ne (by rw [hctorArr]; intro h; simp [Fir.arrInfo, Own.natInfo] at h)
        simp only [Own.RVal.asCtor, hcell, hnn, Option.some.injEq, Prod.mk.injEq] at hac
        exact hneArr (by rw [← hac.1, hctorArr]; rfl)
      | nat n hbody hnatCell =>
        rw [equal] at hnatCell
        have hbig : Rt.natLimit ≤ n := hnatCell.big
        have hnpos : 0 < n := by unfold Rt.natLimit at hbig; omega
        have hncSome : Own.natCell? .dyn b = some n := by rw [hbody]; exact Own.natCell?_natBody n
        have hsucc : T.known.natSucc = some c := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
          simp only [Own.RVal.asCtor, hcell, hncSome, Own.natPeel, Option.map_eq_some_iff,
            Prod.mk.injEq] at hac
          obtain ⟨k', hk', rfl, -⟩ := hac
          exact hk'
        have hne1 : wx ≠ 1 := natCell_ne_one hnatCell
        have heven : wx &&& 1 = 0 := natCell_even hnatCell
        have htag : mem.read? .w16 (wx + 2) = .ok (UInt64.ofNat X86.ELFRodata.tagLimbArray) :=
          natCell_tag_read hnatCell
        dsimp only at h₄
        split at h₄
        · obtain ⟨_, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
              (natSwitch x es dd).run st₂ = .ok ((), st') := by
            split at h₄
            · exact ⟨by assumption, h₄⟩
            · exfalso
              obtain ⟨_, s, h₅, -⟩ := run_bind h₄
              exact throw_not_ok _ _ (by rw [h₅]; rfl)
          obtain ⟨t, rfl⟩ := natSwitch_grows h₆
          have hg₂F : Grows st₂ stF := (grows_close ho₂' t).trans hg
          have hgF : Grows st₁ stF := hg₂.trans hg₂F
          obtain ⟨pe, hpick, hok, hback⟩ :=
            selectEdge_succ_match hpins hsucc (hdd hg₂F hC) (hrel₁ hgF hC) hsel
          have hnatPick : natPick wx (zeroEdge es) (succEdge es) dd = some pe := by
            simp only [natPick, hne1, ↓reduceIte]; exact hpick
          obtain ⟨le, hle, hr⟩ := natSwitch_reaches (mem := mem) (ctx := ctx) (rest := rest)
            hF hH h₆ hg hC hwx hnatPick
          exact ⟨pe, le, ρl, hok, hback, hle, hr, hρ, fun _ _ => rfl⟩
        · rename_i hnats
          have hnone : ∀ q ∈ es, q.1.isNat = false := by
            intro q hq
            cases hqn : q.1.isNat
            · rfl
            · exfalso; apply hnats
              simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
              exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
          have hg₂F : Grows st₂ stF := (tagSwitch_grows h₄ hl₂ ho₂').trans hg
          have hgF : Grows st₁ stF := hg₂.trans hg₂F
          have hrelF := hrel₁ hgF hC
          have hddF := hdd hg₂F hC
          have hnoAlt : ∀ p ∈ alts, p.1 ≠ c := by
            intro p hp heq
            obtain ⟨q, hq, hrelPq⟩ := listRel_exists_right hrelF hp
            have hqk : q.1 = .succ := (keyKind_eq_succ_iff hpins hsucc hrelPq.1).mp heq
            have := hnone q hq
            simp [hqk, KeyKind.isNat] at this
          have hdSome : d = some e := by
            rw [selectEdge_miss_all hnoAlt] at hsel; exact hsel
          rcases hddF with ⟨hnoneD, _⟩ | ⟨e', pe, hdEq, hddEq, hok, hback⟩
          · rw [hnoneD] at hdSome; cases hdSome
          · rw [hdSome, Option.some.injEq] at hdEq; subst hdEq; subst hddEq
            have himmMiss : ∀ t ∈ immTests es, ∃ tw, t.1 = .imm tw ∧ wx ≠ tw := by
              intro t ht
              simp only [immTests, List.mem_filterMap] at ht
              obtain ⟨q, hq, hqimm⟩ := ht
              obtain ⟨w', hw', hteq⟩ := immTest_some.1 hqimm
              obtain ⟨p, -, hrelPq⟩ := hrelF.exists_left hq
              have hkk : keyKind T p.1 = some (.imm w') := hrelPq.1.trans (congrArg some hw')
              obtain ⟨tag, rfl⟩ := keyKind_imm hkk
              refine ⟨ctor0Word tag, hteq.1, ?_⟩
              intro hEq
              have hodd := ctor0Word_odd tag
              have hev2 : wx.toNat % 2 = 0 := by have := hnatCell.aligned; omega
              rw [hEq] at hev2
              omega
            have hcellMiss : ∀ t ∈ cellTests es,
                ∃ tw, t.1 = .imm tw ∧ UInt64.ofNat X86.ELFRodata.tagLimbArray ≠ tw := by
              intro t ht
              simp only [cellTests, List.mem_filterMap] at ht
              obtain ⟨q, hq, hqcell⟩ := ht
              obtain ⟨tag, htagEq, hteq⟩ := cellTest_some.1 hqcell
              obtain ⟨p, -, hrelPq⟩ := hrelF.exists_left hq
              have hkk : keyKind T p.1 = some (.cell tag) := hrelPq.1.trans (congrArg some htagEq)
              have htagLe : tag ≤ Rt.maxTag := by
                unfold keyKind at hkk
                split at hkk
                · cases hkk
                · split at hkk
                  · cases hkk
                  · cases hof : Fir.CtorInfo.ofKey T.ctors p.1 with
                    | none => simp [hof] at hkk
                    | some info =>
                      simp only [hof, Option.map_some, Option.some.injEq] at hkk
                      cases hfl : info.fieldless with
                      | true => simp [hfl] at hkk
                      | false =>
                        simp only [hfl, Bool.false_eq_true, ↓reduceIte, KeyKind.cell.injEq] at hkk
                        subst hkk
                        unfold Fir.CtorInfo.ofKey at hof
                        cases hfind : T.ctors.find? (·.key == p.1) with
                        | none => simp [hfind] at hof
                        | some lamC =>
                          simp only [hfind, Option.map_some, Option.some.injEq] at hof
                          have hmem := List.mem_of_find?_eq_some hfind
                          have harPos : lamC.arity > 0 := by
                            have : info.arity > 0 := by
                              simp only [Fir.CtorInfo.fieldless, beq_eq_false_iff_ne] at hfl
                              omega
                            rw [← hof] at this; exact this
                          have htagEq' : info.tag = lamC.tag := by rw [← hof]
                          rw [htagEq']
                          exact htags lamC hmem harPos
              refine ⟨UInt64.ofNat tag, hteq.1, ?_⟩
              intro hEq
              have htoNat := congrArg UInt64.toNat hEq
              have h1 : (UInt64.ofNat X86.ELFRodata.tagLimbArray).toNat = X86.ELFRodata.tagLimbArray := rfl
              have h2 : (UInt64.ofNat tag).toNat = tag := by
                rw [UInt64.toNat_ofNat']; unfold Rt.maxTag at htagLe; exact Nat.mod_eq_of_lt (by omega)
              rw [h1, h2] at htoNat
              unfold Rt.maxTag at htagLe
              unfold X86.ELFRodata.tagLimbArray at htoNat
              omega
            have hpick : (if cellTests es = [] then chainOrPick wx (immTests es) (some pe)
                else chainOrPick (UInt64.ofNat X86.ELFRodata.tagLimbArray) (cellTests es) (some pe)) =
                some pe := by
              split
              · exact congrArg some (chainPick_miss himmMiss)
              · exact congrArg some (chainPick_miss hcellMiss)
            obtain ⟨le, ρl', hle, hρl', hr⟩ := tagSwitch_even (mem := mem) (ctx := ctx) (rest := rest)
              hF hH h₄ hl₂ ho₂' hg hC hwx heven htag hpick
            refine ⟨pe, le, ρl', hok, hback, hle, hr, ?_⟩
            rcases hρl' with rfl | rfl
            · exact ⟨hρ, fun _ _ => rfl⟩
            · exact ⟨hρ.marker (hfresh ▸ hsup) _, fun y hy =>
                Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (hfresh ▸ hsup)))⟩
      | ctor hneArrB _ hcellAt =>
        have hnn : Own.natCell? .dyn b = none := by
          rcases hheap ℓ rc .dyn b hcell with hAB | ⟨n, _, rfl⟩
          · rcases hAB.1 with ⟨hcok, _⟩ | ⟨harr, _⟩
            · exact Own.natCell?_of_ctor_ne (Own.ne_natInfo_of_nscalar (Own.ofKey_nscalar hcok.table))
            · exfalso; exact hneArrB (by rw [harr]; rfl)
          · exfalso; exact hneArrB rfl
        have hdis : Dispatches T H (.loc ℓ) alts :=
          arrNat_compatible_dispatches hpins hokSw trivial hheap
            (fun l' rc' m' b' hEq hc' => by
              cases hEq; rw [hcell] at hc'; cases hc'; exact hnn)
            hac hsel hneArr
        dsimp only at h₄
        split at h₄
        · rename_i hnats
          obtain ⟨hall, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
              (natSwitch x es dd).run st₂ = .ok ((), st') := by
            split at h₄
            · exact ⟨by assumption, h₄⟩
            · exfalso
              obtain ⟨_, s, h₅, -⟩ := run_bind h₄
              exact throw_not_ok _ _ (by rw [h₅]; rfl)
          obtain ⟨t, rfl⟩ := natSwitch_grows h₆
          have hgF : Grows st₁ stF := (hg₂.trans (grows_close ho₂' t)).trans hg
          have hallNat : ∀ q ∈ es, q.1.isNat = true := by
            have h' : ∀ (a : KeyKind) (b : PEdge), (a, b) ∈ es → a.isNat = true := by simpa using hall
            intro q hq; exact h' q.1 q.2 hq
          obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ es := by
            cases es with
            | nil => simp at hnats
            | cons q _ => exact ⟨q, by simp⟩
          obtain ⟨p₀, hp₀, hpq₀⟩ := (hrel₁ hgF hC).exists_left hq₀
          obtain ⟨n, impossible⟩ := hdis.1 p₀ hp₀ (by rw [hpq₀.1]; simp [hallNat q₀ hq₀])
          cases impossible
        · rename_i hnats
          have hnone : ∀ q ∈ es, q.1.isNat = false := by
            intro q hq
            cases hqn : q.1.isNat
            · rfl
            · exfalso; apply hnats
              simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
              exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
          have hg₂F : Grows st₂ stF := (tagSwitch_grows h₄ hl₂ ho₂').trans hg
          have hgF : Grows st₁ stF := hg₂.trans hg₂F
          have hrelM : ListRel (AltIn C f T src alts es) alts es := ListRel.with_mem (hrel₁ hgF hC)
          have hddF := hdd hg₂F hC
          simp only [Own.RVal.asCtor, hcell, hnn, Option.some.injEq, Prod.mk.injEq] at hac
          obtain ⟨rfl, -⟩ := hac
          rw [equal] at hcellAt
          have heven := live_pointer_even hcellAt
          have htag := live_tag_read hcellAt
          obtain ⟨pe, hpick, hok, hb⟩ : ∃ pe, (if cellTests es = [] then chainOrPick wx (immTests es) dd
              else chainOrPick (UInt64.ofNat b.ctor.tag) (cellTests es) dd) = some pe ∧ EdgeOk C f T e pe ∧
              e.back = decide (e.target ≤ src) := by
            by_cases hce : cellTests es = []
            · simp only [hce, ↓reduceIte]
              have hnoCell : ∀ q ∈ es, cellTest q = none := List.filterMap_eq_nil_iff.1 hce
              refine pick_tests hR (link_tests (g := immTest) (fun _ _ _ h => immTest_snd h)
                (fun p q hpq => ?_) hrelM) hddF hsel
              obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
              constructor
              · rintro ⟨a, pe, hga, ha⟩
                obtain ⟨w, hw, rfl, -⟩ := immTest_some.1 hga
                simp only [immOf, Option.some.injEq] at ha
                subst ha; rw [hw] at hk
                obtain ⟨t, rfl⟩ := keyKind_imm hk
                have := ctor0Word_odd t
                have h0 := and_one_toNat (ctor0Word t)
                rw [heven] at h0; simp at h0; omega
              · intro hpc
                have hAcc := (hdis.2 p hp b.ctor.key b.fields (by simp [Own.RVal.asCtor, hcell, hnn])).2 hpc
                obtain ⟨k, e'⟩ := q
                cases k with
                | imm w => simp only at hk; simp only [Accepts, hk, valWord] at hAcc; cases hAcc
                | cell t => exact absurd (hnoCell _ hq) (by simp [cellTest])
                | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
                | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
            · simp only [hce, ↓reduceIte]
              refine pick_tests hR (link_tests (g := cellTest) (fun _ _ _ h => cellTest_snd h)
                (fun p q hpq => ?_) hrelM) hddF hsel
              obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
              have hiff := hdis.2 p hp b.ctor.key b.fields (by simp [Own.RVal.asCtor, hcell, hnn])
              rw [← hiff]
              obtain ⟨k, e'⟩ := q
              simp only at hk
              cases k with
              | cell t =>
                simp only [Accepts, hk]
                constructor
                · rintro ⟨a, pe, hga, ha⟩
                  obtain ⟨t', ht', rfl, -⟩ := cellTest_some.1 hga
                  cases ht'; simp only [immOf, Option.some.injEq] at ha
                  exact ⟨ℓ, rc, .dyn, b, rfl, hcell, ha.symm⟩
                · rintro ⟨ℓ', rc', mode', b', hℓ, hcell', htag'⟩
                  cases hℓ
                  have hcell0 : H.cell? ℓ = some (.live rc' mode' b') := hcell'
                  rw [hcell] at hcell0; cases hcell0
                  exact ⟨_, _, rfl, by simp [immOf, htag']⟩
              | imm w =>
                simp only [Accepts, hk, valWord]
                constructor
                · rintro ⟨a, pe, hga, -⟩; simp [cellTest] at hga
                · intro h; cases h
              | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
              | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
          obtain ⟨le, ρl', hle, hρl', hr⟩ := tagSwitch_even (mem := mem) (ctx := ctx) (rest := rest)
            hF hH h₄ hl₂ ho₂' hg hC hwx heven htag hpick
          refine ⟨pe, le, ρl', hok, hb, hle, hr, ?_⟩
          rcases hρl' with rfl | rfl
          · exact ⟨hρ, fun _ _ => rfl⟩
          · exact ⟨hρ.marker (hfresh ▸ hsup) _, fun y hy =>
              Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (hfresh ▸ hsup)))⟩

/-! ## Section 3: Obligation O9 — Projection Under `noSuccProj` on `ArrNatHeapCtorOk` -/

/-- Extract the per-instruction `P.known.natSucc ≠ some key` fact from `NatLower.noSuccProj P = true`. -/
theorem noSuccProj_block {P : Cfg.Program} (hno : Cfg.Rc.NatLower.noSuccProj P = true)
    {f : Nat} (hr : f < P.size) {fd : Cfg.Fun} (hfd : P.fun? f = some fd)
    {blk : Nat} {block : Cfg.Block} (hblk : fd.blocks[blk]? = some block)
    {x y : Nat} {key : Key.CtorKey} {i : Nat}
    (hmem : Cfg.Instr.bind x (.proj y key i) ∈ block.body) :
    P.known.natSucc ≠ some key := by
  unfold Cfg.Rc.NatLower.noSuccProj at hno
  have hall := List.all_eq_true.mp hno f (List.mem_range.mpr hr)
  simp only [hfd] at hall
  have hblkAll := List.all_eq_true.mp hall block (List.mem_of_getElem? hblk)
  simp only [Bool.not_eq_true', List.any_eq_false] at hblkAll
  have hsp := hblkAll (.bind x (.proj y key i)) hmem
  simpa [Cfg.Rc.NatLower.succProj, beq_eq_false_iff_ne] using hsp

/-- **Obligation O9 (`arrNat_projection_step`)**:
executes `.bind x (.proj y key i)` on `UnifiedAllocatorReady` + `ArrNatHeapCtorOk` when
`T.known.natSucc ≠ some key` (guaranteed by `NatLower.noSuccProj`). A natural leaf cell
peels only to `natZero`/`natSucc` and is therefore ruled out on the dynamic constructor load
branch without any `noNat` assumption on the heap. -/
theorem arrNat_projection_step
    {T : RTables} {P : Cfg.Program} {lp : Lir.Program}
    (hctors : T.ctors = P.ctors) (hknown : T.known = P.known)
    (hnoArr : !P.ctors.any (·.key == .arr) = true)
    {addresses : AddressMap} {bound : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (lookup : P.fun? source.fn = some fd)
    (cursor : Cursor T P lp source target)
    {H : Own.Heap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hcompat : ArrNatHeapCtorOk T H)
    (words : FusedWords addresses (Rt.Proof.Fused T fd) bound source.env target.env)
    (hbound : Own.Plain.EnvBounded H.size source.env)
    (hctorsEnv : ArrFusedCtorOk T (Rt.Proof.Fused T fd) source.env)
    {x y : Nat} {key : Key.CtorKey} {i : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y key i) :: tail)
    (hnoSucc : T.known.natSucc ≠ some key)
    (real : x < bound) {value : Own.RVal}
    (effect : Own.evalRhs .rc P.tables source.env H (.proj y key i) = .ok (value, H))
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } 0
        { mem, ctx := context, stack := after :: callers } ∧
      Cursor T P lp { source with rest := tail, env := source.env.insert x value } after ∧
      FusedWords addresses (Rt.Proof.Fused T fd) bound (source.env.insert x value) after.env ∧
      Own.Plain.EnvBounded H.size (source.env.insert x value) ∧
      ArrFusedCtorOk T (Rt.Proof.Fused T fd) (source.env.insert x value) ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone T fd block { source with rest := tail, env := source.env.insert x value } := by
  obtain ⟨fd', block, fnObj, starts, off, C, st, stF, hfd, hblk, hF, hlay, hstart, hH, hlow, hC,
    hl, ho, hsup, ⟨pre, hbody⟩, hfn, hlbl, hpos⟩ := cursor
  rw [lookup] at hfd; cases hfd
  rw [head] at hlow hbody
  have hnotLast : (fusable T (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro hfs hempty
    subst hempty
    cases hfeq : fusable T (useCounts fd) block with
    | none => simp [hfeq] at hfs
    | some row =>
      obtain ⟨y', op', _, _, himp, _⟩ := fused_last hfeq hbody
      simp only [Cfg.Instr.bind.injEq] at himp
      cases himp.2
  obtain ⟨b1, st', hrun, hrestCase⟩ := rest_cons hlow hnotLast
  have hprojRun : (Rt.Lower.proj source.fn T x y key i).run st = .ok ((), st') ∧
      b1 = true ∧ (restAct source.fn T (useCounts fd) source.blk block tail).run st' = .ok ((), stF) := by
    have hrun' : (do Rt.Lower.proj source.fn T x y key i; pure true).run st = .ok (b1, st') := by
      simpa [Rt.Lower.instr] using hrun
    obtain ⟨u, st1, hp1, hp2⟩ := run_bind hrun'
    cases u
    simp only [StateT.run, pure] at hp2
    obtain ⟨rfl, rfl⟩ := hp2
    rcases hrestCase with ⟨_, hrestOk⟩ | ⟨hbF, _⟩
    · exact ⟨hp1, rfl, hrestOk⟩
    · cases hbF
  obtain ⟨hprojRun, hb1, hrestLow⟩ := hprojRun
  subst hb1
  obtain ⟨hgProj, hl', ho'⟩ := instr_mono hrun hl ho
  have hExtNext : Ext C st' := (rest_grows hrestLow hl' ho').ext hC
  have hhy : ¬ Rt.Proof.Fused T fd y :=
    Rt.Proof.instr_live hblk hbody y (by simp [Cfg.Check.rhsVars])
  obtain ⟨_, u, fs, hu, hac, hv⟩ := Rt.Proof.evalRhs_proj (by simpa [Own.evalRhs] using effect)
  obtain ⟨w, hvw, hreg⟩ := words.word hu hhy
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases Rt.Proof.proj_run hprojRun with ⟨hs, _, _⟩ | ⟨hs, hz, info, hk, _, rfl⟩
  · exact absurd hs hnoSucc
  · have hkeyNeArr : key ≠ .arr := by
      intro heq; subst heq
      rw [hctors] at hk
      unfold Fir.CtorInfo.ofKey at hk
      cases hf : P.ctors.find? (·.key == .arr) with
      | none => simp [hf] at hk
      | some c' =>
        have hany : P.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        simp [hany] at hnoArr
    have hsP : P.known.natSucc ≠ some key := by rwa [← hknown]
    have hzP : P.known.natZero ≠ some key := by rwa [← hknown]
    have hcell : ∃ ℓ rc m b, u = .loc ℓ ∧ H.cell? ℓ = some (.live rc m b) ∧
        Own.natCell? m b = none ∧ b.ctor.key = key ∧ fs = b.fields := by
      cases u with
      | lit l =>
        cases l with
        | nat n =>
          cases n with
          | zero =>
            simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
            obtain ⟨_, h, rfl, -⟩ := hac; exact absurd h hzP
          | succ n =>
            simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
            obtain ⟨_, h, rfl, -⟩ := hac; exact absurd h hsP
        | str _ => simp [valueWord] at hvw
      | ctor0 c' =>
        simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hac
        obtain ⟨-, rfl⟩ := hac; simp at hv
      | erased => simp [Own.RVal.asCtor] at hac
      | loc ℓ =>
        simp only [Own.RVal.asCtor] at hac
        cases hcl : H.cell? ℓ with
        | none => simp [hcl] at hac
        | some c =>
          cases c with
          | dead => simp [hcl] at hac
          | live rc m bd =>
            simp only [hcl] at hac
            cases hnc : Own.natCell? m bd with
            | some n =>
              simp only [hnc] at hac
              cases n with
              | zero =>
                simp only [Own.natPeel, Option.map_eq_some_iff, Prod.mk.injEq] at hac
                obtain ⟨_, h, rfl, -⟩ := hac; exact absurd h hzP
              | succ n =>
                simp only [Own.natPeel, Option.map_eq_some_iff, Prod.mk.injEq] at hac
                obtain ⟨_, h, rfl, -⟩ := hac; exact absurd h hsP
            | none =>
              simp only [hnc, Option.some.injEq, Prod.mk.injEq] at hac
              exact ⟨ℓ, rc, m, bd, rfl, hcl, hnc, hac.1, hac.2.symm⟩
    obtain ⟨ℓ, rc, m, bd, rfl, hcl, hnc, hkeyBd, rfl⟩ := hcell
    obtain ⟨rfl, _⟩ := ready.idle.placed ℓ rc m bd hcl
    obtain ⟨_, slot, _, _, ha, hlc⟩ := ready.idle.live_slot hcl
    have heqW : w = slot.address := Option.some.inj (hvw.symm.trans ha)
    subst heqW
    cases hlc with
    | arr hctorArr _ _ _ _ _ =>
      exfalso; apply hkeyNeArr; rw [← hkeyBd, hctorArr]; rfl
    | nat n hb _ =>
      exfalso; rw [hb] at hnc; simp [Own.natCell?_natBody] at hnc
    | ctor _ _ hliveCtor =>
      have hsc0 : bd.ctor.nscalar = 0 := by
        rcases hcompat ℓ rc .dyn bd hcl with hAB | ⟨n, _, rfl⟩
        · rcases hAB.1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩
          · exact Own.ofKey_nscalar hcok.table
          · exact absurd (by rw [← hkeyBd, harrBd]; rfl) hkeyNeArr
        · simp [Own.natCell?_natBody] at hnc
      have hsc : i < bd.ctor.nobj := by
        have := hliveCtor.arity
        have := (List.getElem?_eq_some_iff.mp hv).1
        omega
      obtain ⟨w', hrep', hbytes⟩ := hliveCtor.scanned hv hsc
      have hload : Lir.Rhs.eval target.env mem context
          (.load .w64 .zero (Rt.Lower.mem y (Rt.fieldOffset i))) = some w' := by
        rw [Rt.Proof.fieldOffset_nat]
        have haddr := Rt.Proof.eval_mem (ctx := context) hreg (8 + 8 * i)
        simp only [Lir.Rhs.eval, haddr, Option.bind_eq_bind, Option.bind_some, Lir.loadWord, hbytes.read64]
      have hvalBnd : Own.Plain.Bounded H.size value := by
        have hlt := Own.Proof.cell?_some hcl
        cases value with
        | lit _ | ctor0 _ | erased => trivial
        | loc ch =>
          have := (hHok ℓ rc .dyn bd hcl).2.2.2.2 ch (List.mem_of_getElem? hv)
          show ch < H.size; omega
      have hvalOk' : ArrValueCtorOk T value := by
        rcases hcompat ℓ rc .dyn bd hcl with hAB | ⟨n, _, rfl⟩
        · exact hAB.2 value (List.mem_of_getElem? hv)
        · simp [Own.natCell?_natBody] at hnc
      have hstar := straight_star (ρl := target.env) (ρl' := target.env.insert x w')
        (mem := mem) (ctx := context) (rest := callers) hF hH hExtNext ho
        (by simp [Lir.Stmt.isCall])
        (by simp only [Lir.execList, Lir.Stmt.exec, hload, Option.bind_eq_bind, Option.bind_some])
      let after : Lir.Frame :=
        { fn := source.fn, label := off + st.cur,
          pos := (Lir.Stmt.assign x (.load .w64 .zero (Rt.Lower.mem y (Rt.fieldOffset i))) :: st.acc).length,
          env := target.env.insert x w', dsts := [] }
      have hcur' : Cursor T P lp { source with rest := tail, env := source.env.insert x value } after :=
        ⟨fd, block, fnObj, starts, off, C, _, stF, lookup, hblk, hF, hlay, hstart, hH,
          hrestLow, hC, hl', ho', Nat.le_trans hsup hgProj.fresh,
          ⟨pre ++ [.bind x (.proj y key i)], by simpa [List.append_assoc] using hbody⟩,
          rfl, rfl, rfl⟩
      refine ⟨after, rfl, ?_, hcur', words.bind real hrep', hbound.insert x hvalBnd,
        hctorsEnv.bind x hvalOk', ?_⟩
      · rw [hinit, hfn, hlbl, hpos]
        exact hstar
      · intro block' hblk' init cond a b hf hempty
        rw [hblk] at hblk'; cases hblk'
        have ht : tail = [] := hempty
        subst ht
        exact False.elim ((hnotLast (by simp [hf])) rfl)

end IxCC.Cfg.Rc.Proof.Array
