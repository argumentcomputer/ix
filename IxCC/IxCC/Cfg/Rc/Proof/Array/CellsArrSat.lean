import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.BasicSteps

/-! # Saturating array-wrapper parameters (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Properties of `satVals` and `CellTables.satParams` at the packed array wrappers:
* `arrSatParams`: the saturating positions of each `(ElemKind, Src.ArrOp)` wrapper, matching
  `ArrayNative.runtimeSatParams` (`cellsTablesOf_satParams_arr`, `_setUniq`, `_pushUniq`).
* `evalArr_satVals`: for every operation other than `replicate` on arrays of length below `2^63`
  (guaranteed for every live array by `asArr_length_lt_natCellMin`), saturating flagged `.w64`
  index/bound arguments leaves `Own.Plain.evalArr` unchanged.
* `evalArr_satVals_replicate_lt`: for `replicate` with count `< 2^64`, saturating the count
  argument leaves `Own.Plain.evalArr` unchanged.
* `arrCallOutcomeK_replicate_big`: for packed `replicate` at the saturated count `2^64 - 1`, the
  wrapper stops with `.resource .heap` (`ArrCallOutcomeK.of_heap`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc (maxClass classWords maxCellWords maxCellWords_eq classWords_le_max)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc.Procs (AddressMap Slot)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-! ## Saturating parameter flags for array wrappers -/

/-- The saturating argument positions of the static-kind array wrapper for `(k, op)`: the raw
64-bit index, size and bound parameters of packed array wrappers (`ArrayNative.runtimeSatParams`).
-/
def arrSatParams (k : ElemKind) (op : Src.ArrOp) : List Bool :=
  match k, op with
  | .packed _, .replicate => [true, false]
  | .packed _, .get => [false, true]
  | .packed _, .set => [false, true, false]
  | .packed _, .extract => [false, true, true]
  | .packed _, .copySlice => [false, true, false, true, true]
  | _, _ => []

/-! ## Value and heap helpers -/

theorem mem_satVals {nc : Bool} {H : Own.Heap nc} :
    ∀ {ws : List (Option Src.Width)} {sats : List Bool} {vs : List Own.RVal} {u : Own.RVal},
      u ∈ satVals H ws sats vs → u ∈ vs ∨ ∃ n, u = .lit (.nat n)
  | _, _, [], _, hu => by cases hu
  | ws, sats, v :: vs, u, hu => by
    simp only [satVals, List.mem_cons] at hu
    rcases hu with rfl | hu
    · unfold satVal
      split
      · cases v.natIn H with
        | none => exact .inl List.mem_cons_self
        | some n => exact .inr ⟨min n (2 ^ 64 - 1), rfl⟩
      · exact .inl List.mem_cons_self
    · rcases mem_satVals hu with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-- A natural below `2^63` in `H` is already a literal (`natCell?` requires `2^63 ≤ n`). -/
theorem natIn_lt_natCellMin {nc : Bool} {H : Own.Heap nc} {v : Own.RVal} {n : Nat}
    (hn : v.natIn H = some n) (hlt : n < 2 ^ 63) : v = .lit (.nat n) := by
  cases v with
  | lit l =>
    cases l with
    | nat m => simp only [Own.RVal.natIn, Option.some.injEq] at hn; subst hn; rfl
    | str _ => simp [Own.RVal.natIn] at hn
  | loc ℓ =>
    cases nc with
    | false => simp [Own.RVal.natIn] at hn
    | true =>
      simp only [Own.RVal.natIn] at hn
      cases hc : H.cell? ℓ with
      | none => simp [hc] at hn
      | some c =>
        cases c with
        | dead => simp [hc] at hn
        | live _ m b =>
          simp only [hc] at hn
          have hge := (Own.natCell?_eq_some hn).2
          unfold Own.natCellMin at hge
          omega
  | ctor0 _ => simp [Own.RVal.natIn] at hn
  | erased => simp [Own.RVal.natIn] at hn

/-- Every live array in a `UnifiedAllocatorReady` heap has length below `2^63`. -/
theorem asArr_length_lt_natCellMin {nc : Bool} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    {v : Own.RVal} {xs : List Own.RVal} (ha : v.asArr H = some xs) : xs.length < 2 ^ 63 := by
  cases v with
  | ctor0 c =>
    simp only [Own.RVal.asArr] at ha
    split at ha
    · simp only [Option.some.injEq] at ha; subst ha; decide
    · cases ha
  | lit _ | erased => simp [Own.RVal.asArr] at ha
  | loc ℓ =>
    rw [Own.RVal.asArr_loc] at ha
    cases hc : H.cell? ℓ with
    | none => simp [hc] at ha
    | some c =>
      cases c with
      | dead => simp [hc] at ha
      | live refs mode b =>
        simp only [hc] at ha
        split at ha
        · rename_i hcond
          obtain ⟨hkey, hnotNat⟩ := hcond
          simp only [Option.some.injEq] at ha
          subst ha
          obtain ⟨_, slot, -, -, -, hlc⟩ := h.idle.live_slot hc
          cases hlc with
          | ctor hkey' _ _ => exact absurd hkey hkey'
          | nat n hbody _ _ hcell hnc =>
            subst hnc; subst hbody
            simp [Own.natCellAt, Own.natCell?, Own.natBody, hcell.ge] at hnotNat
          | arr _ _ k _ cap ws hcell hwords =>
            have hlen : b.fields.length = ws.length := hwords.length_eq
            have hle1 : ws.length ≤ cap := hcell.shell.size_le
            have hle2 : cap ≤ k.capOfClass slot.cls := hcell.shell.cap_fit
            have hcls : classWords slot.cls ≤ maxCellWords := classWords_le_max hcell.shell.cls_hi
            have hper : k.perWord ≤ 8 := by
              cases k with
              | boxed => decide
              | packed pw => cases pw <;> decide
            have hcap : k.capOfClass slot.cls ≤ 8 * maxCellWords := by
              unfold ElemKind.capOfClass
              exact Nat.le_trans (Nat.mul_le_mul_right _ hper)
                (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) hcls))
            rw [maxCellWords_eq] at hcap
            omega
        · cases ha

/-! ## Pure list-level saturation lemmas -/

private theorem extractList_sat {α : Type} (xs : List α) (s t : Nat) (hlen : xs.length < 2 ^ 63) :
    Src.ArraySpec.extractList xs (min s (2 ^ 64 - 1)) (min t (2 ^ 64 - 1)) =
      Src.ArraySpec.extractList xs s t := by
  unfold Src.ArraySpec.extractList
  have hminT : min (min t (2 ^ 64 - 1)) xs.length = min t xs.length := by omega
  rw [hminT]
  by_cases hs : s ≤ 2 ^ 64 - 1
  · have hsMin : min s (2 ^ 64 - 1) = s := by omega
    rw [hsMin]
  · have hsMin : min s (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
    rw [hsMin]
    have h1 : xs.length ≤ 2 ^ 64 - 1 := by omega
    have h2 : xs.length ≤ s := by omega
    rw [List.drop_eq_nil_of_le h1, List.drop_eq_nil_of_le h2]
    simp only [List.take_nil]

private theorem copySliceList_sat {α : Type} (xs : List α) (srcOff : Nat) (ys : List α)
    (destOff len : Nat) (hxs : xs.length < 2 ^ 63) (hys : ys.length < 2 ^ 63) :
    Src.ArraySpec.copySliceList xs (min srcOff (2 ^ 64 - 1)) ys (min destOff (2 ^ 64 - 1))
        (min len (2 ^ 64 - 1)) =
      Src.ArraySpec.copySliceList xs srcOff ys destOff len := by
  unfold Src.ArraySpec.copySliceList
  have h1 : Src.ArraySpec.extractList ys 0 (min destOff (2 ^ 64 - 1)) =
      Src.ArraySpec.extractList ys 0 destOff := by
    have := extractList_sat ys 0 destOff hys
    simpa using this
  have h2 : Src.ArraySpec.extractList xs (min srcOff (2 ^ 64 - 1))
        (min srcOff (2 ^ 64 - 1) + min len (2 ^ 64 - 1)) =
      Src.ArraySpec.extractList xs srcOff (srcOff + len) := by
    unfold Src.ArraySpec.extractList
    by_cases hs : srcOff ≤ 2 ^ 64 - 1
    · have hsMin : min srcOff (2 ^ 64 - 1) = srcOff := by omega
      rw [hsMin]
      have hmin : min (srcOff + min len (2 ^ 64 - 1)) xs.length =
          min (srcOff + len) xs.length := by omega
      rw [hmin]
    · have hsMin : min srcOff (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
      rw [hsMin]
      have hxs1 : xs.length ≤ 2 ^ 64 - 1 := by omega
      have hxs2 : xs.length ≤ srcOff := by omega
      rw [List.drop_eq_nil_of_le hxs1, List.drop_eq_nil_of_le hxs2]
      simp only [List.take_nil]
  have hk : min (min len (2 ^ 64 - 1)) (xs.length - min srcOff (2 ^ 64 - 1)) =
      min len (xs.length - srcOff) := by omega
  have h3 : Src.ArraySpec.extractList ys
        (min destOff (2 ^ 64 - 1) + min len (xs.length - srcOff)) ys.length =
      Src.ArraySpec.extractList ys (destOff + min len (xs.length - srcOff)) ys.length := by
    unfold Src.ArraySpec.extractList
    by_cases hd : destOff ≤ 2 ^ 64 - 1
    · have hdMin : min destOff (2 ^ 64 - 1) = destOff := by omega
      rw [hdMin]
    · have hdMin : min destOff (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
      rw [hdMin]
      have hys1 : ys.length ≤ 2 ^ 64 - 1 + min len (xs.length - srcOff) := by omega
      have hys2 : ys.length ≤ destOff + min len (xs.length - srcOff) := by omega
      rw [List.drop_eq_nil_of_le hys1, List.drop_eq_nil_of_le hys2]
      simp only [List.take_nil]
  rw [h1, h2, hk, h3]

/-! ## `evalArr`, `consumedVals`, `arrNextExternal`, and `ArrInputsKindOk` under `satVals` -/

theorem consumedVals_satVals {nc : Bool} (H : Own.Heap nc) (k : ElemKind) (op : Src.ArrOp)
    (vs : List Own.RVal) :
    Own.Plain.consumedVals (Own.Plain.arrSig op).args
        (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs) =
      Own.Plain.consumedVals (Own.Plain.arrSig op).args vs := by
  cases k with
  | boxed => simp [arrSatParams, satVals_nil_sats]
  | packed pw =>
    cases op with
    | replicate =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs'⟩⟩ <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
          Own.Plain.arrSig, Own.Plain.consumedVals]
    | get =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs'⟩⟩ <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
          Own.Plain.arrSig, Own.Plain.consumedVals]
    | set =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs'⟩⟩⟩ <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
          Own.Plain.arrSig, Own.Plain.consumedVals]
    | extract =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs'⟩⟩⟩ <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
          Own.Plain.arrSig, Own.Plain.consumedVals]
    | copySlice =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, vs'⟩⟩⟩⟩⟩ <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
          Own.Plain.arrSig, Own.Plain.consumedVals]
    | empty | size | push | pop | append | ofList | toList | toLimbs | ofLimbs =>
      simp [arrSatParams, satVals_nil_sats]

theorem arrNextExternal_satVals {nc : Bool} (H : Own.Heap nc) (external : Nat → Nat)
    (k : ElemKind) (op : Src.ArrOp) (vs : List Own.RVal) (res : Own.RVal) :
    arrNextExternal external op
        (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs) res =
      arrNextExternal external op vs res := by
  funext l
  simp only [arrNextExternal, consumedVals_satVals]

theorem arrInputsKindOk_satVals {nc : Bool} (H : Own.Heap nc)
    (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) (addresses : AddressMap) (mem : Memory)
    (k : ElemKind) (op : Src.ArrOp) (vs : List Own.RVal) :
    ArrInputsKindOk H lc addresses mem k op
        (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs) ↔
      ArrInputsKindOk H lc addresses mem k op vs := by
  cases k with
  | boxed => simp [arrSatParams, satVals_nil_sats]
  | packed pw =>
    cases op with
    | get =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs'⟩⟩ <;>
        simp [ArrInputsKindOk, arrExpectedParamWidths, arrOpParamWidths, arrSatParams,
          satVals, satVal]
    | set =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs'⟩⟩⟩ <;>
        simp [ArrInputsKindOk, arrExpectedParamWidths, arrOpParamWidths, arrSatParams,
          satVals, satVal]
    | extract =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs'⟩⟩⟩ <;>
        simp [ArrInputsKindOk, arrExpectedParamWidths, arrOpParamWidths, arrSatParams,
          satVals, satVal]
    | copySlice =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
        simp [ArrInputsKindOk, arrExpectedParamWidths, arrOpParamWidths, arrSatParams,
          satVals, satVal, ArrayNative.x86ToSrcWidth]
    | replicate =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs'⟩⟩ <;> simp [ArrInputsKindOk]
    | empty | size | push | pop | append | ofList | toList | toLimbs | ofLimbs =>
      simp [arrSatParams, satVals_nil_sats]

private theorem natIn_satVal_w64 {nc : Bool} (H : Own.Heap nc) (v : Own.RVal) :
    (satVal H (some .w64) true v).natIn H =
      (v.natIn H).map (fun n => min n (2 ^ 64 - 1)) := by
  unfold satVal
  simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
  cases hn : v.natIn H with
  | none => exact hn
  | some n => rfl

/-- **Saturation preserves `Own.Plain.evalArr`** for every operation other than `replicate` on
arrays of length below `2^63` (`asArr_length_lt_natCellMin`). -/
theorem evalArr_satVals {nc : Bool} {H : Own.Heap nc} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hne : op ≠ .replicate)
    (harrLen : ∀ v ∈ vs, ∀ xs, v.asArr H = some xs → xs.length < 2 ^ 63) :
    Own.Plain.evalArr H op (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs) lc =
      Own.Plain.evalArr H op vs lc := by
  cases k with
  | boxed => simp [arrSatParams, satVals_nil_sats]
  | packed pw =>
    cases op with
    | replicate => exact absurd rfl hne
    | empty | size | push | pop | append | ofList | toList | toLimbs | ofLimbs =>
      simp [arrSatParams, satVals_nil_sats]
    | get =>
      rcases vs with _ | ⟨a, _ | ⟨i, _ | _⟩⟩
      · simp [satVals]
      · simp [arrSatParams, satVals, satVal]
      · have hsat : satVals H (arrExpectedParamWidths (.packed pw) .get)
            (arrSatParams (.packed pw) .get) [a, i] = [a, satVal H (some .w64) true i] := by
          simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
            ArrayNative.x86ToSrcWidth]
        rw [hsat]
        unfold Own.Plain.evalArr
        simp only [List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, Own.PVal.asNat_val,
          natIn_satVal_w64, Own.Plain.consumedVals, Own.Plain.arrSig]
        cases ha : a.asArr H with
        | none => rfl
        | some xs =>
          have hxs : xs.length < 2 ^ 63 := harrLen a List.mem_cons_self xs ha
          cases hi : i.natIn H with
          | none => rfl
          | some n =>
            simp only [Option.map_some]
            by_cases hlt : n < xs.length
            · have hmin : min n (2 ^ 64 - 1) = n := by omega
              have hget : (xs.map Own.PVal.val)[n]? = some (.val xs[n]) := by simp [hlt]
              rw [hmin, hget]
            · have h1 : (xs.map Own.PVal.val)[n]? = none :=
                List.getElem?_eq_none (by simp; omega)
              have h2 : (xs.map Own.PVal.val)[min n (2 ^ 64 - 1)]? = none :=
                List.getElem?_eq_none (by simp; omega)
              rw [h1, h2]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
    | set =>
      rcases vs with _ | ⟨a, _ | ⟨i, _ | ⟨v, _ | _⟩⟩⟩
      · simp [satVals]
      · simp [arrSatParams, satVals, satVal]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
      · have hsat : satVals H (arrExpectedParamWidths (.packed pw) .set)
            (arrSatParams (.packed pw) .set) [a, i, v] = [a, satVal H (some .w64) true i, v] := by
          simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
            ArrayNative.x86ToSrcWidth]
        rw [hsat]
        cases ha : a.asArr H with
        | none =>
          simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, ha]
        | some xs =>
          have hxs : xs.length < 2 ^ 63 := harrLen a List.mem_cons_self xs ha
          cases hi : i.natIn H with
          | none =>
            have hsv : satVal H (some .w64) true i = i := by simp [satVal, hi]
            rw [hsv]
          | some n =>
            by_cases hlt : n < xs.length
            · have hiLit : i = .lit (.nat n) := natIn_lt_natCellMin hi (by omega)
              have hsv : satVal H (some .w64) true i = i := by
                rw [hiLit]
                simp only [satVal, Bool.true_and, beq_self_eq_true, ↓reduceIte, Own.RVal.natIn]
                have hmin : min n (2 ^ 64 - 1) = n := by omega
                rw [hmin]
              rw [hsv]
            · unfold Own.Plain.evalArr
              simp only [List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, ha,
                Option.map_some, Own.PVal.asNat_val, natIn_satVal_w64, hi, List.length_map]
              have h1 : ¬ n < xs.length := hlt
              have h2 : ¬ min n (2 ^ 64 - 1) < xs.length := by omega
              simp [h1, h2]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
    | extract =>
      rcases vs with _ | ⟨a, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩
      · simp [satVals]
      · simp [arrSatParams, satVals, satVal]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
      · have hsat : satVals H (arrExpectedParamWidths (.packed pw) .extract)
            (arrSatParams (.packed pw) .extract) [a, s, t] =
            [a, satVal H (some .w64) true s, satVal H (some .w64) true t] := by
          simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
            ArrayNative.x86ToSrcWidth]
        rw [hsat]
        unfold Own.Plain.evalArr
        simp only [List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, Own.PVal.asNat_val,
          natIn_satVal_w64]
        cases ha : a.asArr H with
        | none => rfl
        | some xs =>
          have hxs : xs.length < 2 ^ 63 := harrLen a List.mem_cons_self xs ha
          cases hs : s.natIn H with
          | none => rfl
          | some ns =>
            cases ht : t.natIn H with
            | none => rfl
            | some nt =>
              simp only [Option.map_some]
              rw [extractList_sat (xs.map Own.PVal.val) ns nt (by simp; exact hxs)]
              cases Own.Plain.pvals (Src.ArraySpec.extractList (xs.map Own.PVal.val) ns nt) with
              | none => rfl
              | some us =>
                simp only [Own.Plain.placeArr, Own.Plain.inPlace, Own.Plain.placeCopy,
                  Own.Plain.consumedVals, Own.Plain.arrSig]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
    | copySlice =>
      rcases vs with _ | ⟨src, _ | ⟨so, _ | ⟨dst, _ | ⟨doff, _ | ⟨len, _ | _⟩⟩⟩⟩⟩
      · simp [satVals]
      · simp [arrSatParams, satVals, satVal]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]
      · have hsat : satVals H (arrExpectedParamWidths (.packed pw) .copySlice)
            (arrSatParams (.packed pw) .copySlice) [src, so, dst, doff, len] =
            [src, satVal H (some .w64) true so, dst, satVal H (some .w64) true doff,
              satVal H (some .w64) true len] := by
          simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
            ArrayNative.x86ToSrcWidth]
        rw [hsat]
        unfold Own.Plain.evalArr
        simp only [List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, Own.PVal.asNat_val,
          natIn_satVal_w64]
        cases hsrc : src.asArr H with
        | none => rfl
        | some xs =>
          have hxs : xs.length < 2 ^ 63 := harrLen src List.mem_cons_self xs hsrc
          cases hso : so.natIn H with
          | none => rfl
          | some nso =>
            cases hdst : dst.asArr H with
            | none => rfl
            | some ys =>
              have hys : ys.length < 2 ^ 63 :=
                harrLen dst (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  ys hdst
              cases hdo : doff.natIn H with
              | none => rfl
              | some ndo =>
                cases hlen : len.natIn H with
                | none => rfl
                | some nlen =>
                  simp only [Option.map_some]
                  rw [copySliceList_sat (xs.map Own.PVal.val) nso (ys.map Own.PVal.val) ndo nlen
                    (by simp; exact hxs) (by simp; exact hys)]
                  cases Own.Plain.pvals (Src.ArraySpec.copySliceList (xs.map Own.PVal.val) nso
                      (ys.map Own.PVal.val) ndo nlen) with
                  | none => rfl
                  | some us =>
                    simp only [Own.Plain.placeArr, Own.Plain.inPlace, Own.Plain.placeCopy,
                      Own.Plain.consumedVals, Own.Plain.arrSig]
      · simp [Own.Plain.evalArr, Src.ArrOp.eval, satVals]

/-- For packed `replicate` with count `< 2^64`, saturating the count leaves `Own.Plain.evalArr`
unchanged (even when the count is held in a counted leaf cell in `[2^63, 2^64)`). -/
theorem evalArr_satVals_replicate_lt {nc : Bool} {H : Own.Heap nc} {pw : X86.Width}
    {vn v : Own.RVal} {n : Nat} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hn : vn.natIn H = some n) (hlt : n < 2 ^ 64) :
    Own.Plain.evalArr H .replicate
        (satVals H (arrExpectedParamWidths (.packed pw) .replicate)
          (arrSatParams (.packed pw) .replicate) [vn, v]) lc =
      Own.Plain.evalArr H .replicate [vn, v] lc := by
  have hmin : min n (2 ^ 64 - 1) = n := by omega
  have hsat : satVals H (arrExpectedParamWidths (.packed pw) .replicate)
      (arrSatParams (.packed pw) .replicate) [vn, v] = [.lit (.nat n), v] := by
    simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
      ArrayNative.x86ToSrcWidth, hn, hmin]
  rw [hsat]
  unfold Own.Plain.evalArr
  simp only [List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat_val]
  rw [hn]
  simp only [Own.RVal.natIn]
  cases Own.Plain.pvals (List.replicate n (Own.PVal.val v)) with
  | none => rfl
  | some us =>
    simp only [Own.Plain.placeArr, Own.Plain.inPlace, Own.Plain.placeCopy,
      Own.Plain.consumedVals, Own.Plain.arrSig]

/-! ## Packed `replicate` at the saturated count `2^64 - 1` -/

/-- **Packed `replicate` at the saturated count `2^64 - 1` stops with `.resource .heap`**: the
count exceeds every packed kind's `maxCap`, so `wrapReplicateRawK` calls `alloc` which refuses
with `.heap`, giving `ArrCallOutcomeK` via its stop arm (`ArrCallOutcomeK.of_heap`). -/
theorem arrCallOutcomeK_replicate_big {nc : Bool}
    {P : Lir.Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId}
    {ll : ListLayout} (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {H H' : Own.Heap nc} {addresses : AddressMap} {mem : Memory} {external external' : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {w1 : Word} {res : Own.RVal} {vs : List Own.RVal} :
    ∃ fn wf entryEnv,
      wrapId (.packed pw) .replicate = some fn ∧ P.funcs[fn]? = some wf ∧
      Lir.bindParams {} wf.params [UInt64.ofNat (2 ^ 64 - 1), w1] = some entryEnv ∧
      ArrCallOutcomeK P fn entryEnv (.packed pw) .replicate H H' res addresses mem external'
        context base bump limit slots vs := by
  obtain ⟨fn, wf, hwid, hwf, hfn⟩ := hok.wrapperPacked pw .replicate
  simp only [packedOpWrapperFunc, Option.some.injEq] at hwf
  subst hwf
  refine ⟨fn, wrapReplicateRawK (t.forKind (.packed pw)) (.packed pw),
    env2 (UInt64.ofNat (2 ^ 64 - 1)) w1, hwid, hfn,
    by simp [wrapReplicateRawK, Lir.bindParams, env2], ?_⟩
  have hn64 : 2 ^ 64 - 1 < 2 ^ 64 := by decide
  have hne0 : Lir.Cond.holds .eq .w64 (UInt64.ofNat (2 ^ 64 - 1)) (UInt64.ofNat 0) = false := by
    decide
  have hev0 : Lir.Arg.eval (env2 (UInt64.ofNat (2 ^ 64 - 1)) w1) (Rt.Rc.Procs.v 0) =
      some (UInt64.ofNat (2 ^ 64 - 1)) := by
    unfold env2 Rt.Rc.Procs.v
    simp only [Lir.Arg.eval]
    rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_self]
  have hto2 : ∀ rest : List Lir.Frame, Sem.Star (Lir.semStep P)
      (Lir.State.mk mem context
        (Lir.Frame.mk fn 0 0 (env2 (UInt64.ofNat (2 ^ 64 - 1)) w1) [] :: rest)) 0
      (Lir.State.mk mem context
        (Lir.Frame.mk fn 2 0 (env2 (UInt64.ofNat (2 ^ 64 - 1)) w1) [] :: rest)) := fun rest =>
    star_br_false_fwd hfn rfl rfl rfl rfl hev0 rfl hne0 (evalArgs_nil _) rfl rfl (.refl _)
  have href : Refused bump limit lists (.packed pw) (2 ^ 64 - 1) :=
    Or.inl (by cases pw <;> decide)
  refine ArrCallOutcomeK.of_heap (fun rest => ⟨3, fun clock => ?_⟩)
  have hcall := reaches_call (lbl := 2) (pos := 0)
    (env := env2 (UInt64.ofNat (2 ^ 64 - 1)) w1) (rest := rest) (k := clock + 2)
    hfn rfl (Nat.le_of_ble_eq_true rfl) rfl (evalArgs1 hev0)
    (hok.packedFns pw).alloc rfl
    (alloc_refuses (hok.packedFns pw).alloc (hok.packedFns pw).classFor
      (hok.packedFns pw).classWords h.toArrayAllocator hn64 href _ clock)
  have hcomb := Sem.Reaches.star (hto2 rest) hcall
  rwa [show clock + 2 + 1 + 0 = clock + 3 by omega] at hcomb

/-! ## `cellsTablesOf.satParams` projections -/

theorem cellsTablesOf_satParams_lt (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) {g : Nat}
    (hg : g < P.base.size) :
    (cellsTablesOf F P pairs slow).satParams g = [] := by
  simp only [cellsTablesOf_eq, NatCells.cellTables, layoutOf, hg, ↓reduceIte]

theorem cellsTablesOf_satParams_ge (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) {g : Nat}
    (hg : P.base.size ≤ g) :
    (cellsTablesOf F P pairs slow).satParams g = ArrayNative.runtimeSatParams (layoutOf P) g := by
  simp only [cellsTablesOf_eq, NatCells.cellTables, layoutOf, Nat.not_lt.mpr hg, ↓reduceIte]

private theorem base_le_arrBase (l : Layout) : l.sourceCount ≤ ArrayNative.arrBase l := by
  simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]
  omega

private def packedSatByIdx : Nat → List Bool
  | 0 => [true, false]
  | 1 => [false, true]
  | 2 => [false, true, false]
  | 6 => [false, true, true]
  | 7 => [false, true, false, true, true]
  | _ => []

private theorem runtimeSatParams_packed (l : Layout) (pw : X86.Width) (idx : Nat)
    (hidx : idx < 10) :
    ArrayNative.runtimeSatParams l (ArrayNative.arrPackedWrapperId l pw idx) =
      packedSatByIdx idx := by
  unfold ArrayNative.runtimeSatParams
  have hpk : ArrayNative.packedKindIndex pw < 4 := by cases pw <;> decide
  have h1 : ArrayNative.arrBase l + 67 ≤ ArrayNative.arrPackedWrapperId l pw idx := by
    simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega
  have h2 : ArrayNative.arrPackedWrapperId l pw idx < ArrayNative.arrBase l + 67 + 40 := by
    simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega
  have hmod : (ArrayNative.arrPackedWrapperId l pw idx - (ArrayNative.arrBase l + 67)) % 10 =
      idx := by
    simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega
  simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, hmod]
  match idx, hidx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  | _ + 10, h => omega

private theorem setUniqBase_eq (l : Layout) :
    ArrayUniq.setUniqBase l = ArrayNative.arrBase l + 107 := by
  simp only [ArrayUniq.setUniqBase, ArrayNative.arrBase, Lir.FunId]

private theorem runtimeSatParams_outside (l : Layout) (g : Nat)
    (h1 : g < ArrayNative.arrBase l + 67 ∨ ArrayNative.arrBase l + 107 ≤ g)
    (h2 : g < ArrayNative.arrBase l + 108 ∨ ArrayNative.arrBase l + 112 ≤ g) :
    ArrayNative.runtimeSatParams l g = [] := by
  unfold ArrayNative.runtimeSatParams
  rw [setUniqBase_eq l]
  have ha : ¬ (ArrayNative.arrBase l + 67 ≤ g ∧ g < ArrayNative.arrBase l + 67 + 40) := by omega
  have hb : ¬ (ArrayNative.arrBase l + 107 + 1 ≤ g ∧ g < ArrayNative.arrBase l + 107 + 5) := by
    omega
  simp [ha, hb]

/-- The `satParams` entry of `cellsTablesOf` at any static-kind array wrapper matches
`arrSatParams`, without unfolding `cellsTablesOf`. -/
theorem cellsTablesOf_satParams_arr (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow)
    {k : ElemKind} {op : Src.ArrOp} {callee : Nat} {nc : Bool}
    (hcid : ArrayNative.arrStaticOpId (layoutOf P) k op nc = some callee) :
    (cellsTablesOf F P pairs slow).satParams callee = arrSatParams k op := by
  have hsrc : P.base.size = (layoutOf P).sourceCount := rfl
  have hbase := base_le_arrBase (layoutOf P)
  cases k with
  | boxed =>
    simp only [ArrayNative.arrStaticOpId, Option.map_eq_some_iff] at hcid
    obtain ⟨idx, hidx, rfl⟩ := hcid
    have hlt : idx < 12 := by cases op <;> simp [arrOpIndex] at hidx <;> omega
    have hge : P.base.size ≤ ArrayNative.arrOpWrapperId (layoutOf P) idx := by
      simp only [ArrayNative.arrOpWrapperId]; omega
    rw [cellsTablesOf_satParams_ge F P pairs slow hge, runtimeSatParams_outside]
    · rfl
    · left; simp only [ArrayNative.arrOpWrapperId]; omega
    · left; simp only [ArrayNative.arrOpWrapperId]; omega
  | packed pw =>
    cases op with
    | empty =>
      simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid; subst hcid
      have hge : P.base.size ≤ ArrayNative.arrOpWrapperId (layoutOf P) 0 := by
        simp only [ArrayNative.arrOpWrapperId]; omega
      rw [cellsTablesOf_satParams_ge F P pairs slow hge, runtimeSatParams_outside]
      · rfl
      · left; simp only [ArrayNative.arrOpWrapperId]; omega
      · left; simp only [ArrayNative.arrOpWrapperId]; omega
    | size =>
      simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid; subst hcid
      have hge : P.base.size ≤ ArrayNative.arrOpWrapperId (layoutOf P) 2 := by
        simp only [ArrayNative.arrOpWrapperId]; omega
      rw [cellsTablesOf_satParams_ge F P pairs slow hge, runtimeSatParams_outside]
      · rfl
      · left; simp only [ArrayNative.arrOpWrapperId]; omega
      · left; simp only [ArrayNative.arrOpWrapperId]; omega
    | toLimbs =>
      cases pw with
      | w64 =>
        simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid; subst hcid
        have hge : P.base.size ≤ ArrayNative.toLimbsId (layoutOf P) := by
          simp only [ArrayNative.toLimbsId, Lir.FunId]; omega
        rw [cellsTablesOf_satParams_ge F P pairs slow hge, runtimeSatParams_outside]
        · rfl
        · right; simp only [ArrayNative.toLimbsId, Lir.FunId]; omega
        · right; simp only [ArrayNative.toLimbsId, Lir.FunId]; omega
      | w8 | w16 | w32 => simp [ArrayNative.arrStaticOpId] at hcid
    | ofLimbs =>
      cases pw with
      | w64 =>
        cases nc with
        | false => simp [ArrayNative.arrStaticOpId] at hcid
        | true =>
          simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid; subst hcid
          have hge : P.base.size ≤ ArrayNative.ofLimbsId (layoutOf P) := by
            simp only [ArrayNative.ofLimbsId, Lir.FunId]; omega
          rw [cellsTablesOf_satParams_ge F P pairs slow hge, runtimeSatParams_outside]
          · rfl
          · right; simp only [ArrayNative.ofLimbsId, Lir.FunId]; omega
          · right; simp only [ArrayNative.ofLimbsId, Lir.FunId]; omega
      | w8 | w16 | w32 => simp [ArrayNative.arrStaticOpId] at hcid
    | replicate | get | set | push | pop | append | extract | copySlice | ofList | toList =>
      simp only [ArrayNative.arrStaticOpId, Option.map_eq_some_iff] at hcid
      obtain ⟨idx, hidx, rfl⟩ := hcid
      have hlt : idx < 10 := by
        simp only [packedOpIndex, Option.some.injEq] at hidx; omega
      have hge : P.base.size ≤ ArrayNative.arrPackedWrapperId (layoutOf P) pw idx := by
        simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega
      rw [cellsTablesOf_satParams_ge F P pairs slow hge,
        runtimeSatParams_packed (layoutOf P) pw idx hlt]
      simp only [packedOpIndex, Option.some.injEq] at hidx
      subst hidx
      rfl

/-- The `satParams` entry of `cellsTablesOf` at `setUniqId` matches `arrSatParams k .set`. -/
theorem cellsTablesOf_satParams_setUniq (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) (k : ElemKind) :
    (cellsTablesOf F P pairs slow).satParams (ArrayUniq.setUniqId (layoutOf P) k) =
      arrSatParams k .set := by
  have hsrc : P.base.size = (layoutOf P).sourceCount := rfl
  have hbase := base_le_arrBase (layoutOf P)
  have hsb := setUniqBase_eq (layoutOf P)
  have hge : P.base.size ≤ ArrayUniq.setUniqId (layoutOf P) k := by
    simp only [ArrayUniq.setUniqId, hsb, Lir.FunId]; omega
  rw [cellsTablesOf_satParams_ge F P pairs slow hge]
  cases k with
  | boxed =>
    rw [runtimeSatParams_outside]
    · rfl
    · right; simp only [ArrayUniq.setUniqId, ArrayUniq.elemKindIndex, hsb, Lir.FunId]; omega
    · left; simp only [ArrayUniq.setUniqId, ArrayUniq.elemKindIndex, hsb, Lir.FunId]; omega
  | packed pw =>
    unfold ArrayNative.runtimeSatParams
    have hek : 1 ≤ ArrayUniq.elemKindIndex (.packed pw) ∧
        ArrayUniq.elemKindIndex (.packed pw) < 5 := by cases pw <;> decide
    have h1 : ¬ (ArrayNative.arrBase (layoutOf P) + 67 ≤
        ArrayUniq.setUniqId (layoutOf P) (.packed pw) ∧
        ArrayUniq.setUniqId (layoutOf P) (.packed pw) <
          ArrayNative.arrBase (layoutOf P) + 67 + 40) := by
      simp only [ArrayUniq.setUniqId, hsb, Lir.FunId]; omega
    have h2 : ArrayUniq.setUniqBase (layoutOf P) + 1 ≤
        ArrayUniq.setUniqId (layoutOf P) (.packed pw) ∧
        ArrayUniq.setUniqId (layoutOf P) (.packed pw) < ArrayUniq.setUniqBase (layoutOf P) + 5 := by
      simp only [ArrayUniq.setUniqId, hsb, Lir.FunId]; omega
    simp [h1, h2, arrSatParams]

/-- The `satParams` entry of `cellsTablesOf` at `pushUniqWrapId` matches `arrSatParams`. -/
theorem cellsTablesOf_satParams_pushUniq (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) (pw : X86.Width) :
    (cellsTablesOf F P pairs slow).satParams (ArrayNative.pushUniqWrapId (layoutOf P) pw) =
      arrSatParams (.packed pw) .push := by
  have hsrc : P.base.size = (layoutOf P).sourceCount := rfl
  have hbase := base_le_arrBase (layoutOf P)
  have hge : P.base.size ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega
  rw [cellsTablesOf_satParams_ge F P pairs slow hge, runtimeSatParams_outside]
  · rfl
  · right; simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega
  · right; simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega

end IxCC.Cfg.Rc.Proof.Array.Cells
