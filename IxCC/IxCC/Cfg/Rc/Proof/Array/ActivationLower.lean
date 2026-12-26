import IxCC.Cfg.Rc.Proof.Array.ActivationCore

/-! # Certified RC Array Consume & Stage-Transfer Lemmas (`IxCC.Cfg.Rc.Proof.Array.ActivationLower`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

theorem isImmShape_no_loc {nc : Bool} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc} {σ : Shape.Shape} {rv : RVal} {lv : Fir.Val}
    (himm : ArrayNative.isImmShape P cert σ = true)
    (hden : Own.Proof.Den H rv lv)
    (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ lv)
    (hcomp : ArrHeapCtorOk (arrTablesOf P pairs) H) :
    ∀ l, rv ≠ .loc l := by
  intro l hrv
  subst hrv
  obtain ⟨r, m, b, hc, hcase⟩ := Own.Proof.den_locN hden
  have hbody := hcomp l r m b hc
  have hnullBad : ∀ (c : Fir.CtorInfo) (fs : List Fir.Val),
      lv = .ctor c fs → ArrayNative.isNullaryCtorKey P c.key = true → False := by
    intro c fs hlv hk
    simp only [ArrayNative.isNullaryCtorKey, Bool.and_eq_true, bne_iff_ne] at hk
    obtain ⟨⟨⟨hneArr, _⟩, _⟩, hciMatch⟩ := hk
    cases hci : Fir.CtorInfo.ofKey P.base.ctors c.key with
    | none => simp [hci] at hciMatch
    | some ci =>
      simp only [hci, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hciMatch
      rcases hcase with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩
      · rw [hlv] at hEq; cases hEq
      · rw [hlv] at hEq
        cases hEq
        obtain ⟨hcok, hnf⟩ := hbody.nonArr_ctorOk hneArr
        have htab : Fir.CtorInfo.ofKey P.base.ctors b.ctor.key = some b.ctor := hcok.table
        rw [hci, Option.some.injEq] at htab
        subst htab
        exact absurd hciMatch.1.2 (by rw [hnf]; decide)
  cases σ with
  | irr =>
    cases hval
    rcases hcase with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ <;> cases hEq
  | «enum» ind =>
    simp only [ArrayNative.isImmShape] at himm
    cases he : cert.enum? ind with
    | none => simp [he] at himm
    | some ks =>
      simp only [he, List.all_eq_true] at himm
      cases hval with
      | «enum» he' hmem =>
        rw [he, Option.some.injEq] at he'; subst he'
        exact hnullBad _ [] rfl (himm _ hmem)
  | data d =>
    simp only [ArrayNative.isImmShape] at himm
    cases hd : cert.data? d with
    | none => simp [hd] at himm
    | some D =>
      simp only [hd, List.all_eq_true] at himm
      cases hval with
      | data hd' hmem _ =>
        rw [hd, Option.some.injEq] at hd'; subst hd'
        have hrow := himm _ hmem
        simp only [Bool.and_eq_true] at hrow
        exact hnullBad _ _ rfl hrow.2
  | any | nat | natLt _ | word _ | fn _ _ | inter _ _ | arr _ _ =>
    simp [ArrayNative.isImmShape] at himm

theorem arrConsume_inc_tagged (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hnone : L.varWidth f x = none)
    (hnotImm : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets allowReuse =
      .ok (marker P.base.size dummy (.inc x 1)) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, hnone, hnotImm, pure, Except.pure]

theorem arrConsume_inc_elided (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (helide : (L.varWidth f x).isSome = true ∨
      ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) := by
  rcases helide with h | h <;>
    simp [ArrayNative.consume, reserved_marker, decode_marker, h, pure, Except.pure]

theorem arrConsume_inc_raw (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hsome : (L.varWidth f x).isSome = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
  arrConsume_inc_elided P l L f dummy x uniqSets allowReuse (.inl hsome)

theorem arrConsume_dec_tagged (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hnone : L.varWidth f x = none)
    (hnotImm : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false)
    (hkeep : ArrayNative.staticDrop L uniqSets f x = false) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (marker P.base.size dummy (.dec x)) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, hnone, hnotImm, hkeep, pure, Except.pure]

/-- A release that is a static drop is lowered to a call of the free (lane D). -/
theorem arrConsume_dec_free (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hnone : L.varWidth f x = none)
    (hnotImm : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false)
    (hdrop : ArrayNative.staticDrop L uniqSets f x = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.call (ArrayNative.freeLeafId l) [.var x]))) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, hnone, hnotImm, hdrop, pure, Except.pure]

theorem arrConsume_dec_elided (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (helide : (L.varWidth f x).isSome = true ∨
      ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) := by
  rcases helide with h | h <;>
    simp [ArrayNative.consume, reserved_marker, decode_marker, h, pure, Except.pure]

theorem arrConsume_dec_raw (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hsome : (L.varWidth f x).isSome = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
  arrConsume_dec_elided P l L f dummy x uniqSets allowReuse (.inl hsome)

theorem arrConsume_not_reuse {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat} {i j : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f i uniqSets false = .ok j) (hr : isReuseOp P.base.size i = true) : False := by
  have hnotRes : reserved P.base.size i = false := by
    cases i with
    | bind _ rhs =>
      cases rhs with
      | fir fr =>
        cases fr with
        | call g _ =>
          simp only [isReuseOp, Bool.or_eq_true, beq_iff_eq] at hr
          simp only [reserved]
          rcases hr with hf | hf
          · subst hf
            simp [show ∀ n : Nat, ¬ (n + 2 = n) from fun n => by omega]
          · subst hf
            simp [show ∀ n : Nat, ¬ (n + 3 = n) from fun n => by omega]
        | _ => simp [isReuseOp] at hr
      | _ => simp [isReuseOp] at hr
  simp [ArrayNative.consume, hnotRes, hr, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at hc

theorem arrConsume_reset {P : Program} {l : Layout} {L : Raw.ArrLayout} {f slotReg x ci mask : Nat}
    {uniq : Bool} {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f (resetMarker P.base.size slotReg x ci mask uniq) uniqSets true = .ok out) :
    ∃ c, l.ctors[ci]? = some c ∧ c.key ≠ .arr ∧ c.tag ≤ Rt.maxTag ∧ c.arity ≤ Rt.maxFields ∧
      L.varWidth f slotReg = none ∧ L.varWidth f x = none ∧
      out = .bind slotReg (.fir (.call (if uniq then ArrayNative.arrResetUWrapper l ci else ArrayNative.arrResetWrapper l ci)
        [.var x, .lit (.nat mask)])) := by
  have hnotRes : reserved P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = false := by
    simp [resetMarker, reserved]
  have hru : isReuseOp P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = true :=
    isReuseOp_resetMarker ..
  have hdecR : decodeReset P.base.size (resetMarker P.base.size slotReg x ci mask uniq) =
      some (slotReg, x, ci, mask, uniq) := by
    cases uniq <;> simp [resetMarker, decodeReset]
  have hdecU : decodeReuse P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = none := by
    simp [resetMarker, decodeReuse]
  simp only [ArrayNative.consume, hnotRes, hru, hdecR, hdecU, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at hc
  cases hci : l.ctors[ci]? with
  | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
  | some c =>
    simp only [hci] at hc
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases htag : c.tag > Rt.maxTag
      · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [htag, ↓reduceIte] at hc
        by_cases har : c.arity > Rt.maxFields
        · simp [har, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [har, ↓reduceIte] at hc
          by_cases hraw : ((L.varWidth f slotReg).isSome || (L.varWidth f x).isSome) = true
          · simp [hraw, throw, throwThe, MonadExceptOf.throw] at hc
          · simp only [hraw, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hc
            simp only [Bool.or_eq_true, not_or] at hraw
            have hw1 : L.varWidth f slotReg = none := by
              cases hw : L.varWidth f slotReg with
              | none => rfl
              | some _ => exact absurd (by simp [hw]) hraw.1
            have hw2 : L.varWidth f x = none := by
              cases hw : L.varWidth f x with
              | none => rfl
              | some _ => exact absurd (by simp [hw]) hraw.2
            exact ⟨c, rfl, by simpa using harr, by omega, by omega, hw1, hw2, hc.symm⟩

theorem arrConsume_reuse {P : Program} {l : Layout} {L : Raw.ArrLayout} {f dst slotReg ci : Nat}
    {uniq : Bool} {args : List Fir.Arg} {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f (reuseMarker P.base.size dst slotReg ci uniq args) uniqSets true = .ok out) :
    ∃ c, l.ctors[ci]? = some c ∧ c.key ≠ .arr ∧ args.length = c.arity ∧
      c.tag ≤ Rt.maxTag ∧ c.arity ≤ Rt.maxFields ∧
      ¬ args.contains (.var dst) = true ∧ dst ≠ slotReg ∧
      L.varWidth f dst = none ∧ L.varWidth f slotReg = none ∧
      out = .bind dst (.fir (.call (if uniq then ArrayNative.arrReuseUWrapper l ci else ArrayNative.arrReuseWrapper l ci)
        (.var slotReg :: args))) := by
  have hnotRes : reserved P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = false := by
    simp [reuseMarker, reserved]
  have hru : isReuseOp P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = true :=
    isReuseOp_reuseMarker ..
  have hdecR : decodeReset P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = none := by
    simp [reuseMarker, decodeReset]
  have hdecU : decodeReuse P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) =
      some (dst, slotReg, ci, uniq, args) := by
    cases uniq <;> simp [reuseMarker, decodeReuse]
  simp only [ArrayNative.consume, hnotRes, hru, hdecR, hdecU, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at hc
  cases hci : l.ctors[ci]? with
  | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
  | some c =>
    simp only [hci] at hc
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hlen : (args.length != c.arity) = true
      · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases htag : c.tag > Rt.maxTag
        · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [htag, ↓reduceIte] at hc
          by_cases har : c.arity > Rt.maxFields
          · simp [har, throw, throwThe, MonadExceptOf.throw] at hc
          · simp only [har, ↓reduceIte] at hc
            by_cases hovw : (args.contains (.var dst) || (dst == slotReg)) = true
            · have hovw' : Fir.Arg.var dst ∈ args ∨ dst = slotReg := by
                simpa [List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq] using hovw
              simp [hovw', throw, throwThe, MonadExceptOf.throw] at hc
            · have hovw' : ¬ (Fir.Arg.var dst ∈ args ∨ dst = slotReg) := by
                simpa [List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq] using hovw
              simp only [hovw, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hraw : ((L.varWidth f dst).isSome || (L.varWidth f slotReg).isSome) = true
              · have hraw' : (L.varWidth f dst).isSome = true ∨ (L.varWidth f slotReg).isSome = true := by
                  simpa [Bool.or_eq_true] using hraw
                simp [hraw', throw, throwThe, MonadExceptOf.throw] at hc
              · simp only [hraw, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hc
                rw [not_or] at hovw'
                simp only [Bool.or_eq_true, not_or] at hraw
                have hw1 : L.varWidth f dst = none := by
                  cases hw : L.varWidth f dst with
                  | none => rfl
                  | some _ => exact absurd (by simp [hw]) hraw.1
                have hw2 : L.varWidth f slotReg = none := by
                  cases hw : L.varWidth f slotReg with
                  | none => rfl
                  | some _ => exact absurd (by simp [hw]) hraw.2
                exact ⟨c, rfl, by simpa using harr, by simpa [bne_iff_ne] using hlen, by omega, by omega,
                  by simpa [List.contains_iff_mem] using hovw'.1, hovw'.2, hw1, hw2, hc.symm⟩

theorem arrConsume_ensureUnique {P : Program} {l : Layout} {L : Raw.ArrLayout} {f dst src : Nat}
    {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (hc : ArrayNative.consume P l L f (ensureUniqMarker P.base.size dst src) uniqSets allowReuse
      natCells = .ok out) :
    ArrayUniq.isArrVar L f src = true ∧
    L.arrKind f dst = L.arrKind f src ∧
    out = .bind dst (.fir (.call (ArrayUniq.ensureUniqId l (L.arrKind f src)) [.var src])) := by
  have hnotRes : reserved P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, reserved]
  have hnotRu : isReuseOp P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, isReuseOp]
  have hEu : isEnsureUniqOp P.base.size (ensureUniqMarker P.base.size dst src) = true := by
    simp [ensureUniqMarker, isEnsureUniqOp]
  have hDec : decodeEnsureUniq P.base.size (ensureUniqMarker P.base.size dst src) = some (dst, src) := by
    simp [ensureUniqMarker, decodeEnsureUniq]
  simp only [ArrayNative.consume, hnotRes, hnotRu, hEu, hDec, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases hcond : (ArrayUniq.isArrVar L f src && (L.arrKind f dst == L.arrKind f src)) = true
  · simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨hcond.1, hcond.2, hc.symm⟩
  · simp [hcond, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

theorem arrConsume_user_call {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x g : Nat}
    {args : List Fir.Arg} (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hg : g < P.base.size) :
    ArrayNative.consume P l L f (.bind x (.fir (.call g args))) uniqSets allowReuse =
      .ok (.bind x (.fir (.call g args))) := by
  have h1 : g ≠ P.base.size := by omega
  have h2 : g ≠ P.base.size + 1 := by omega
  have h3 : g ≠ P.base.size + 2 := by omega
  have h4 : g ≠ P.base.size + 3 := by omega
  have h5 : g ≠ P.base.size + 4 := by omega
  have hres : reserved P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [reserved, h1, h2]
  have hru : isReuseOp P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [isReuseOp, h3, h4]
  have heu : isEnsureUniqOp P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [isEnsureUniqOp, h5]
  simp [ArrayNative.consume, hres, hru, heu, pure, Except.pure]

theorem arrConsume_arg (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat) (a : Fir.Arg)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true) :
    ArrayNative.consume P l L f (.bind x (.fir (.arg a))) uniqSets allowReuse = .ok (.bind x (.fir (.arg a))) := by
  simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

theorem arrConsume_proj (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x y i : Nat) (k : Key.CtorKey)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true) :
    ArrayNative.consume P l L f (.bind x (.proj y k i)) uniqSets allowReuse = .ok (.bind x (.proj y k i)) := by
  simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

theorem arrConsume_prim_nonArr (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat)
    {op : Lam.Prim} (h : ∀ a, op ≠ .arr a) (args : List Fir.Arg)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true) :
    ArrayNative.consume P l L f (.bind x (.fir (.prim op args))) uniqSets allowReuse =
      .ok (.bind x (.fir (.prim op args))) := by
  cases op with
  | arr a => exact absurd rfl (h a)
  | _ => simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

theorem arrConsume_prim_arr {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x : Nat}
    {op : Src.ArrOp} {args : List Fir.Arg} {out : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (hc : ArrayNative.consume P l L f (.bind x (.fir (.prim (.arr op) args))) uniqSets allowReuse = .ok out) :
    let k := ArrayNative.arrOpKind L f x op args
    ∃ callee,
      (if op == .set && uniqSets.isUniqSet f x then some (ArrayUniq.setUniqId l k)
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then ArrayNative.pushUniqId l k
       else ArrayNative.arrStaticOpId l k op) = some callee ∧
      routeArrOp k op = true ∧ args.length = op.arity ∧
      out = .bind x (.fir (.call callee args)) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, Bool.false_eq_true, ↓reduceIte] at hc
  cases hcid : (if op == .set && uniqSets.isUniqSet f x then
      some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args))
    else if op == .push && ArrayNative.staticPush L uniqSets f x args then
      ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args)
    else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args) op) with
  | none =>
    simp only [hcid, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hc
    cases hc
  | some callee =>
    simp only [hcid] at hc
    by_cases har : (args.length == op.arity) = true
    · simp only [har, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
      have hsup : routeArrOp (ArrayNative.arrOpKind L f x op args) op = true := by
        by_cases hop : op = .toLimbs
        · subst hop
          revert hcid
          cases ArrayNative.arrOpKind L f x .toLimbs args with
          | boxed => simp [ArrayNative.arrStaticOpId, arrOpIndex]
          | packed pw => cases pw <;> simp [ArrayNative.arrStaticOpId, routeArrOp]
        · refine routeArrOp_of_supported ?_ _
          cases op <;> (try exact absurd rfl hop) <;>
            simp [ArrayNative.arrStaticOpId, supportedArrOp, arrOpIndex, packedOpIndex] at hcid ⊢
          all_goals (split at hcid <;> simp at hcid)
      exact ⟨callee, hcid, hsup, beq_iff_eq.mp har, hc.symm⟩
    · simp [har, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

theorem arrConsume_alloc {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x : Nat}
    {c : Fir.CtorInfo} {args : List Fir.Arg} {kind : Own.Kind} {out : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (hc : ArrayNative.consume P l L f (.bind x (.alloc c args kind)) uniqSets allowReuse = .ok out) :
    kind = .shared ∧ c.fieldKinds.length = c.nobj ∧ c.fieldKinds.all (· == .shared) = true ∧
      args.length = c.arity ∧ Fir.CtorInfo.ofKey P.base.ctors c.key = some c ∧
      c.key ≠ .arr ∧ c.tag ≤ Rt.maxTag ∧
      P.base.known.natZero ≠ some c.key ∧ P.base.known.natSucc ≠ some c.key ∧
      ((c.fieldless = true ∧ out = .bind x (.alloc c args kind)) ∨
        (c.fieldless = false ∧ ¬ args.contains (.var x) = true ∧ c.arity ≤ Rt.maxFields ∧
          ∃ idx, ctorIndex l c.key = some idx ∧
            out = .bind x (.fir (.call (l.allocWrapper idx) args)))) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases h1 : (kind == .shared && c.fieldKinds.length == c.nobj &&
      c.fieldKinds.all (· == .shared) && args.length == c.arity &&
      Fir.CtorInfo.ofKey P.base.ctors c.key == some c) = true
  · simp only [h1, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨hkind, hflen⟩, hall⟩, har⟩, hof⟩ := h1
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      have hneArr : c.key ≠ .arr := by simpa using harr
      by_cases htag : c.tag > Rt.maxTag
      · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [htag, ↓reduceIte] at hc
        by_cases hnat : (P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key) = true
        · simp [hnat, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [hnat, Bool.false_eq_true, ↓reduceIte] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnat
          refine ⟨hkind, hflen, hall, har, hof, hneArr, by omega, hnat.1, hnat.2, ?_⟩
          by_cases hfl : c.fieldless = true
          · simp only [hfl, ↓reduceIte, Except.ok.injEq] at hc
            exact Or.inl ⟨hfl, hc.symm⟩
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hc
            have hflF : c.fieldless = false := by cases hf : c.fieldless <;> simp_all
            by_cases hself : args.contains (.var x) = true
            · have hmem : Fir.Arg.var x ∈ args := by simpa using hself
              simp [hmem, throw, throwThe, MonadExceptOf.throw] at hc
            · have hselfF : args.contains (.var x) = false := Bool.eq_false_iff.mpr hself
              simp only [hselfF, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hmax : c.arity > Rt.maxFields
              · simp [hmax, throw, throwThe, MonadExceptOf.throw] at hc
              · simp only [hmax, ↓reduceIte] at hc
                cases hci : ctorIndex l c.key with
                | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
                | some idx =>
                  simp only [hci, Except.ok.injEq] at hc
                  exact Or.inr ⟨hflF, hself, by omega, idx, rfl, hc.symm⟩
  · simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

/-- Extract `ListCtorsMatch` and `CtorOk` for both pinned `List` constructors from
`ArrayNative.listLayoutMatches` and `ll.ok`. -/

private theorem impl_codeHasSelfTail_edge0_arr {limit slotBase : Nat} {ctors : List Lam.CtorInfo}
    {fd : Cfg.Fun} {self : Fir.FunId} :
    ∀ {J : Cfg.Lower.JScope} {bid next first : Nat} {ps : List (Fir.Var × Own.PSig)}
      {acc : List Cfg.Instr} {body : Own.Plain.Code},
      Cfg.Proof.Impl fd.block? self J bid ps acc next (skeleton limit first body ctors slotBase) →
      PtrEq.codeHasSelfTail self (Own.Plain.eraseCode body) = true →
      ∃ b ∈ fd.blocks, ∃ e ∈ b.term.edges, e.target = 0
  | _, _, _, _, _, _, .ret _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | _, _, _, _, _, _, .jmp _ _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | _, _, _, _, _, _, .trap, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | _, _, _, _, _, _, .tcall f as, himpl, h => by
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, beq_iff_eq] at h
    subst h
    simp only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?] at himpl
    exact ⟨_, List.mem_of_getElem? himpl, { target := 0, args := as, back := true },
      by simp [Cfg.Term.edges], rfl⟩
  | _, _, _, _, _, _, .bind _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .act _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .reset _ _ _ _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .reuse _ _ _ _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .dropSlot _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .ensureUnique _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .jp _ _ _ _ b k, himpl, h => by
    simp only [skeleton, Cfg.Proof.Impl] at himpl
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, Bool.or_eq_true] at h
    rcases h with hb | hk
    · exact impl_codeHasSelfTail_edge0_arr (body := b) himpl.2 hb
    · exact impl_codeHasSelfTail_edge0_arr (body := k) himpl.1 hk
  | _, _, _, _, _, _, .case _ alts d, himpl, h => by
    simp only [skeleton, Cfg.Proof.Impl] at himpl
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, Bool.or_eq_true] at h
    rcases h with halts | hd
    · exact implArms_altsHasSelfTail_edge0_arr himpl.2.1 halts
    · cases d with
      | none => simp [Own.Plain.eraseOpt, PtrEq.optHasSelfTail] at hd
      | some c => exact impl_codeHasSelfTail_edge0_arr (body := c) himpl.2.2 hd
where
  implArms_altsHasSelfTail_edge0_arr {J : Cfg.Lower.JScope} :
      ∀ {alts : List Own.Plain.Alt} {next first : Nat},
        Cfg.Proof.ImplArms fd.block? self J next (skeletonAlts limit first alts ctors slotBase) →
        PtrEq.altsHasSelfTail self (Own.Plain.eraseAlts alts) = true →
        ∃ b ∈ fd.blocks, ∃ e ∈ b.term.edges, e.target = 0
    | [], _, _, _, h => by simp [Own.Plain.eraseAlts, PtrEq.altsHasSelfTail] at h
    | .mk _ b :: rest, _, _, himpl, h => by
      simp only [skeletonAlts, Cfg.Proof.ImplArms] at himpl
      simp only [Own.Plain.eraseAlts, PtrEq.altsHasSelfTail, Bool.or_eq_true] at h
      rcases h with hb | hr
      · exact impl_codeHasSelfTail_edge0_arr (body := b) himpl.1 hb
      · exact implArms_altsHasSelfTail_edge0_arr himpl.2 hr

/-- Any function whose FIR body has `codeHasSelfTail = true` lowers to an unmerged Cfg function
(`mergedOf consumedFd = false`) whose raw LIR function satisfies `PtrEq.isLoopEntry = true`. -/
theorem arr_codeHasSelfTail_isLoopEntry {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} {fdF : Fir.Fun} {consumedFd : Cfg.Fun}
    (hf : f < P.base.size)
    (hfdF : F.fun? f = some fdF)
    (hcons : (consumed P pairs).fun? f = some consumedFd)
    (hself : PtrEq.codeHasSelfTail f fdF.body = true) :
    Rt.Proof.mergedOf consumedFd = false ∧
    PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true := by
  have hgen := (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have hfF : f < F.size := by rw [← generate_size hgen]; exact hf
  obtain ⟨body, _, bodyLookup, erased, _, _⟩ := checked_body_shape checked hfdF
  obtain ⟨origFd, _, origLookup, _, _, _, _, _⟩ :=
    checked_entry_block checked hfF hfdF bodyLookup
  obtain ⟨origFd', actualFd, origLookup', receipt, hcons'⟩ := arrConsumeAll_entry consuming hf
  have hsame : origFd' = origFd := Option.some.inj (origLookup'.symm.trans origLookup)
  subst origFd'
  have hsameA : actualFd = consumedFd := Option.some.inj (hcons'.symm.trans hcons)
  subst actualFd
  obtain ⟨fdEntry, _, lkpEntry, _, srcEntry, bodyEntry, srcLkpE, bodyLkpE, hlowering, _, _⟩ :=
    checked_entry (checkScopedProgram_parts checked).1 hfF
  have hfdEq : fdEntry = origFd := Option.some.inj (lkpEntry.symm.trans origLookup)
  have hsrcEq : srcEntry = fdF := Option.some.inj (srcLkpE.symm.trans hfdF)
  have hbodyEq : bodyEntry = body := Option.some.inj (bodyLkpE.symm.trans bodyLookup)
  rw [hfdEq, hsrcEq, hbodyEq] at hlowering
  have himpl : Cfg.Proof.Impl origFd.block? f [] 0
      ((Own.immFun fdF).params.zip (Own.immFun fdF).sig.params) [] 1
      (skeleton F.size (fdF.vars + Own.Plain.slotBound body) body F.ctors fdF.vars) := by
    rw [hlowering]
    exact Cfg.Proof.function_impl f { Own.immFun fdF with
      body := skeleton F.size (fdF.vars + Own.Plain.slotBound body) body F.ctors fdF.vars
      vars := fdF.vars + Own.Plain.slotBound body + actionCount body }
  obtain ⟨b, hbMem, e0, he0Mem, he0Tgt⟩ :=
    impl_codeHasSelfTail_edge0_arr himpl (erased.symm ▸ hself)
  obtain ⟨i, hiLt, rfl⟩ := List.mem_iff_getElem.mp hbMem
  obtain ⟨cBody, _, hconsBlk⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 (List.getElem?_eq_getElem hiLt)
  have hmerged : Rt.Proof.mergedOf consumedFd = false := by
    unfold Rt.Proof.mergedOf
    have hany : (consumedFd.blocks.any fun blk => blk.term.edges.any fun x => x.target == 0) = true :=
      List.any_eq_true.mpr ⟨{ origFd.blocks[i] with body := cBody }, List.mem_of_getElem? hconsBlk,
        List.any_eq_true.mpr ⟨e0, he0Mem, by simp [he0Tgt]⟩⟩
    simp [hany]
  refine ⟨hmerged, ?_⟩
  obtain ⟨fd', target, hfd', hfunction, -⟩ :=
    (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
  have hfdSame : fd' = consumedFd := Option.some.inj (hfd'.symm.trans hcons)
  subst fd'
  obtain ⟨params, raw, hraw, -, -⟩ := functionRaw_spec hfunction
  have hb0 : ∃ b0, consumedFd.blocks[0]? = some b0 := by
    unfold Rt.LowerRaw.functionRaw' at hraw
    cases hb : consumedFd.blocks.head? with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hraw
    | some b0 =>
      refine ⟨b0, ?_⟩
      cases hbl : consumedFd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
  obtain ⟨b0, hb0⟩ := hb0
  have hrawSrc : arrRawSource config F P pairs f =
      { name := s!"f{f}", params, results := 1, blocks := raw.toArray,
        conv := Rt.Proof.convOf (rootsOf config P) f } := by
    simp [arrRawSource, hcons, hraw]
  rw [hrawSrc]
  obtain ⟨starts, hL, hung⟩ :=
    functionRaw'_lowered_unguarded hraw s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
  obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
  rcases hent with ⟨hmT, _, _⟩ | ⟨_, hblk0, _, _, _, hlenP⟩ | ⟨pa', pb', hbr, h3 | h4⟩ | hlg
  · rw [hmerged] at hmT; cases hmT
  · have ho0Eq : o0 = 1 := by
      unfold Rt.LowerRaw.functionRaw' at hraw
      cases hb' : consumedFd.blocks.head? with
      | none => simp [hb', throw, throwThe, MonadExceptOf.throw] at hraw
      | some b0' =>
        simp only [hb', bind, Except.bind] at hraw
        cases hm' : Rt.Lower.misordered consumedFd with
        | some _ => simp [hm', throw, throwThe, MonadExceptOf.throw] at hraw
        | none =>
          simp only [hm'] at hraw
          have hmg' : (!consumedFd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = false := hmerged
          simp only [hmg', Bool.false_eq_true, ↓reduceIte] at hraw
          cases hc' : Rt.LowerRaw.chunksRaw f (arrRawTablesOf F P pairs)
              (Rt.Lower.useCounts consumedFd) false consumedFd.blocks.zipIdx
              (max consumedFd.vars (Rt.Lower.maxVar consumedFd + 1) + b0'.params.length) with
          | error _ => simp [hc'] at hraw
          | ok p =>
            obtain ⟨cs, _⟩ := p
            simp only [hc'] at hraw
            cases hno0' : (cs.headD []).all (fun b => b.term.noLoc0) with
            | false =>
              rw [hno0'] at hraw
              simp [throw, throwThe, MonadExceptOf.throw] at hraw
            | true =>
              rw [hno0'] at hraw
              simp only [↓reduceIte, pure, Except.pure] at hraw
              cases hr' : Rt.Lower.resolveChunks f (Rt.Lower.chunkStarts 1 cs).1 cs.zipIdx with
              | error _ => simp [hr'] at hraw
              | ok bodyL =>
                simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hraw
                obtain ⟨rfl, rfl⟩ := hraw
                obtain ⟨hlenCs, _⟩ := chunksRaw_spec (k := 0) hc'
                have h0Cs : 0 < cs.length := by rw [hlenCs]; exact (List.getElem?_eq_some_iff.mp hb0).1
                have hgd : (Rt.Lower.chunkStarts 1 cs).1.getD 0 1 = 1 := by
                  simp [Src.NatMap.getD, Rt.Proof.chunkStarts_get, h0Cs, Rt.Proof.chunkOff]
                simp only [List.getElem?_toArray, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, Option.some.injEq, hgd] at hblk0
                have ht := congrArg Lir.Block.term hblk0
                simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
                exact ht.1.symm
    subst ho0Eq
    rcases hL.head hb0 ho0 with ⟨tb, htb1, htbP⟩ | ⟨_, _, hlg, _⟩
    · have htbLen : tb.params.length = params.length := by
        rw [htbP]; simp [Rt.Proof.headParams, hmerged, hlenP]
      exact PtrEq.isLoopEntry_of hblk0 htb1 htbLen
    · exact False.elim (hung.2 consumedFd b0 hb0 hlg)
  · exact False.elim (hung.1 pa' pb' (by rw [ho0, h3.2.1]; decide) hbr)
  · exact False.elim (hung.1 pa' pb' (by rw [ho0]; intro h; cases h; have := h4.2.2.1; omega) hbr)
  · exact False.elim (hung.2 consumedFd b0 hb0 hlg)

theorem arr_ptrEq_isLoopEntry {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} {e : PtrEq.PtrEqEntry} (hf : f < P.base.size)
    (he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e)
    (hst : e.hasSelfTail = true) :
    PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true := by
  obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', _, _, _, _, _, _, fdF, _, _, _, _, _, _, hfdFLkp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhasSelf⟩ :=
    PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hfdF' : F.fun? f = some fdF := hcfEq ▸ hfdFLkp
  obtain ⟨consumedFd, _, hcons, _, _⟩ := (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
  have hcodeSelf : PtrEq.codeHasSelfTail f fdF.body = true := by
    rw [← hcfEq, ← hhasSelf]; exact hst
  exact (arr_codeHasSelfTail_isLoopEntry checked consuming lowered hf hfdF' hcons hcodeSelf).2

theorem loweredRaw_instrumentFuncAtBase {R : Rt.LowerRaw.RawTables} {f : Fir.FunId} {fd : Cfg.Fun}
    {orig : Lir.Func} {starts : Src.NatMap Nat} {l : Layout} {e : PtrEq.PtrEqEntry}
    {baseReg : Lir.VReg} {pa pb : Lir.VReg}
    (hL : LoweredRaw R f fd orig starts)
    (hung : LoweredRaw.Unguarded orig starts)
    (hne : orig.blocks.isEmpty = false)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : PtrEq.isLoopGuard e orig = false) :
    LoweredRaw R f fd (PtrEq.instrumentFuncAtBase l e baseReg orig) (starts.map (· + 2)) := by
  obtain ⟨h0, _, hk⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hnoLoop
  refine ⟨hL.edges, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, hge2, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, _⟩ :=
      hL.chunk hb
    · refine ⟨off + 2, C, fr, stF,
        ⟨off + 2, by rw [PtrEq.natMap_get?_map, hoff]; rfl, fun _ _ => by omega, .inl rfl⟩,
        PtrEq.holds_instrumentFuncAtBase hne hdrop hnoLoop hH, hfr, hrun, hext, hno,
        fun _ h1 => by omega⟩
    · exact False.elim (hung.2 fd b hb hlg)
  · intro i j oi oj hi hj hij
    rw [PtrEq.natMap_get?_map] at hi hj
    cases h1 : starts.get? i with
    | none => simp [h1] at hi
    | some vi =>
      cases h2 : starts.get? j with
      | none => simp [h2] at hj
      | some vj =>
        simp only [h1, Option.map_some, Option.some.injEq] at hi
        simp only [h2, Option.map_some, Option.some.injEq] at hj
        have hle := hL.mono h1 h2 hij
        omega
  · intro i b oi hb hoi
    rw [PtrEq.natMap_get?_map] at hoi
    cases hs : starts.get? i with
    | none => simp [hs] at hoi
    | some vi =>
      simp only [hs, Option.map_some, Option.some.injEq] at hoi
      subst hoi
      rcases hL.head hb hs with ⟨tb, htb, htp⟩ | ⟨rfl, _, hlg, _⟩
      · refine .inl ⟨PtrEq.shiftBlock tb, ?_, htp⟩
        rw [hk vi, htb]; rfl
      · exact False.elim (hung.2 fd b hb hlg)
  · intro b0 hb0
    obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
    refine ⟨o0 + 2, by rw [PtrEq.natMap_get?_map, ho0]; rfl, .inr (.inr (.inl ⟨pa, pb, h0, ?_⟩))⟩
    rcases hent with ⟨hm, rfl, hp⟩ | ⟨hm, hjb, hpos, hnd, hsup, hlen⟩ | ⟨pa', pb', hbr', h3⟩ | hlg
    · exact .inl ⟨hm, rfl, by simpa [PtrEq.instrumentFuncAtBase_params] using hp⟩
    · refine .inr ⟨hm, ?_, by omega, by simpa [PtrEq.instrumentFuncAtBase_params] using hnd,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hsup,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hlen⟩
      rw [hk 0, hjb]
      simp [PtrEq.shiftBlock, Inline.relabelTerm, Inline.relabelEdge, PtrEq.instrumentFuncAtBase_params]
    · exfalso
      have hne0 : starts.get? 0 ≠ some 0 := by
        rw [ho0]; intro h; cases h
        rcases h3 with ⟨_, h2, _⟩ | ⟨_, _, h2, _, _, _⟩ <;> omega
      exact hung.1 pa' pb' hne0 hbr'
    · exact False.elim (hung.2 fd b0 hb0 hlg)

theorem loweredRaw_instrumentFuncAtBase_loop {R : Rt.LowerRaw.RawTables} {f : Fir.FunId}
    {fd : Cfg.Fun} {orig : Lir.Func} {starts : Src.NatMap Nat} {l : Layout} {e : PtrEq.PtrEqEntry}
    {baseReg pa pb : Lir.VReg}
    (hL : LoweredRaw R f fd orig starts)
    (hung : LoweredRaw.Unguarded orig starts)
    (hmerged : Rt.Proof.mergedOf fd = false)
    (hloop : PtrEq.isLoopGuard e orig = true)
    (hlenP : orig.params.length = e.prefixLen + 2)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hbase : ∀ p ∈ orig.params, p < baseReg) :
    LoweredRaw R f fd (PtrEq.instrumentFuncAtBase l e baseReg orig)
      (starts.map PtrEq.shiftLoopTarget) := by
  obtain ⟨h0, h1, _, hk⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
  obtain ⟨horig0, _, _, _⟩ := PtrEq.isLoopEntry_spec (Bool.and_eq_true _ _ |>.mp hloop).2
  have hlgAt : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 →
      starts.get? 0 = some 1 ∧
      LoopGuardAtRaw fd (PtrEq.instrumentFuncAtBase l e baseReg orig) b0
        (starts.map PtrEq.shiftLoopTarget) := by
    intro b0 hb0
    obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
    rcases hent with ⟨hmT, _, _⟩ | ⟨_, hjb, _, hnd, hsup, hlen⟩ | ⟨pa', pb', hbr', h3⟩ | hlg
    · rw [hmerged] at hmT; cases hmT
    · rw [horig0, Option.some.injEq] at hjb
      have ht := congrArg Lir.Block.term hjb
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      have ho0Eq : o0 = 1 := ht.1.symm
      subst ho0Eq
      have hstarts0 : (starts.map PtrEq.shiftLoopTarget).get? 0 = some 1 := by
        rw [PtrEq.natMap_get?_map, ho0]; rfl
      have hsupBase : Rt.Proof.supOf fd ≤ baseReg := by
        have hpos : 0 < orig.params.length := by omega
        have hp0Mem : orig.params[0] ∈ orig.params := List.getElem_mem hpos
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hsup _ hp0Mem) (hbase _ hp0Mem))
      let gparams := (List.range orig.params.length).map (baseReg + ·)
      refine ⟨ho0, hmerged, hstarts0, by simpa [PtrEq.instrumentFuncAtBase_params] using h0,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hnd,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hsup,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hlen,
        e.prefixLen, gparams, baseReg + e.prefixLen, baseReg + e.prefixLen + 1,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1⟩
      · exact List.Pairwise.map _ (fun a b h heq => h (by simp at heq; omega)) List.nodup_range
      · intro p hp
        simp only [gparams, List.mem_map, List.mem_range] at hp
        obtain ⟨k, _, rfl⟩ := hp; omega
      · intro q hq p hp
        simp only [PtrEq.instrumentFuncAtBase_params] at hp
        simp only [gparams, List.mem_map, List.mem_range] at hq
        obtain ⟨k, _, rfl⟩ := hq
        exact Nat.lt_of_lt_of_le (hbase p hp) (Nat.le_add_right _ _)
      · simp [gparams, hlen]
      · simp [gparams, hlenP]
      · simp [gparams, show e.prefixLen < orig.params.length by omega]
      · simp [gparams, show e.prefixLen + 1 < orig.params.length by omega, Nat.add_assoc]
    · exfalso
      have hne0 : starts.get? 0 ≠ some 0 := by
        rw [ho0]; intro h; cases h
        rcases h3 with ⟨_, h2, _⟩ | ⟨_, _, h2, _, _, _⟩ <;> omega
      exact hung.1 pa' pb' hne0 hbr'
    · exact False.elim (hung.2 fd b0 hb0 hlg)
  have hshiftMono : ∀ {a b : Nat}, a ≤ b → PtrEq.shiftLoopTarget a ≤ PtrEq.shiftLoopTarget b := by
    intro a b hab
    unfold PtrEq.shiftLoopTarget
    by_cases ha : a ≤ 1
    · simp only [ha, ↓reduceIte]
      by_cases hb : b ≤ 1
      · simp only [hb, ↓reduceIte]; exact hab
      · simp only [hb, ↓reduceIte]; exact Nat.le_trans hab (Nat.le_add_right b 2)
    · have hb : ¬ b ≤ 1 := fun h => ha (Nat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact Nat.add_le_add_right hab 2
  refine ⟨hL.edges, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, hge2, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, hno0⟩ :=
      hL.chunk hb
    · cases i with
      | zero =>
        obtain ⟨hs0, hlg⟩ := hlgAt hb
        rw [hs0] at hoff; cases hoff
        refine ⟨3, C, fr, stF,
          ⟨1, by rw [PtrEq.natMap_get?_map, hs0]; rfl, fun _ h => absurd h (Nat.lt_irrefl 0),
            .inr ⟨rfl, rfl, rfl, hlg⟩⟩,
          PtrEq.holds_instrumentFuncAtBase_loop hloop hdrop hH (Nat.le_refl 1) (fun _ => hno0 hmerged rfl),
          hfr, hrun, hext, hno, fun _ h1 => by omega⟩
      | succ i' =>
        have hge2' : 2 ≤ off := hge2 hmerged (Nat.zero_lt_succ i')
        have hsh : PtrEq.shiftLoopTarget off = off + 2 := by
          simp only [PtrEq.shiftLoopTarget, show ¬ (off ≤ 1) by omega, ↓reduceIte]
        refine ⟨off + 2, C, fr, stF,
          ⟨off + 2, by rw [PtrEq.natMap_get?_map, hoff, Option.map_some, hsh],
            fun _ _ => by omega, .inl rfl⟩,
          PtrEq.holds_instrumentFuncAtBase_loop hloop hdrop hH (by omega) (fun h1 => by omega),
          hfr, hrun, hext, hno, fun _ h1 => by omega⟩
    · exact False.elim (hung.2 fd b hb hlg)
  · intro i j oi oj hi hj hij
    rw [PtrEq.natMap_get?_map] at hi hj
    cases h1' : starts.get? i with
    | none => simp [h1'] at hi
    | some vi =>
      cases h2' : starts.get? j with
      | none => simp [h2'] at hj
      | some vj =>
        simp only [h1', Option.map_some, Option.some.injEq] at hi
        simp only [h2', Option.map_some, Option.some.injEq] at hj
        subst hi hj
        exact hshiftMono (hL.mono h1' h2' hij)
  · intro i b oi hb hoi
    rw [PtrEq.natMap_get?_map] at hoi
    cases hs : starts.get? i with
    | none => simp [hs] at hoi
    | some vi =>
      simp only [hs, Option.map_some, Option.some.injEq] at hoi
      subst hoi
      rcases hL.head hb hs with ⟨tb, htb, htp⟩ | ⟨rfl, _, hlg, _⟩
      · cases i with
        | zero =>
          obtain ⟨hs0, hlg⟩ := hlgAt hb
          rw [hs0] at hs; cases hs
          refine .inr ⟨rfl, rfl, hlg, PtrEq.shiftLoopBlock tb, ?_, htp⟩
          rw [hk 1 (Nat.le_refl 1), htb]; rfl
        | succ i' =>
          obtain ⟨off, _, _, _, ⟨eoff, hoff, hge2, rfl | ⟨hc0, _, _, _⟩⟩, _⟩ := hL.chunk hb
          · rw [hs] at hoff; cases hoff
            have hge2' : 2 ≤ vi := hge2 hmerged (Nat.zero_lt_succ i')
            have hsh : PtrEq.shiftLoopTarget vi = vi + 2 := by
              simp only [PtrEq.shiftLoopTarget, show ¬ (vi ≤ 1) by omega, ↓reduceIte]
            refine .inl ⟨PtrEq.shiftLoopBlock tb, ?_, htp⟩
            rw [hsh, hk vi (by omega), htb]; rfl
          · cases hc0
      · exact False.elim (hung.2 fd b hb hlg)
  · intro b0 hb0
    obtain ⟨hs0, hlg⟩ := hlgAt hb0
    exact ⟨1, by rw [PtrEq.natMap_get?_map, hs0]; rfl, .inr (.inr (.inr hlg))⟩


private theorem toArray_isEmpty_false {α : Type} {xs : List α} (h : xs ≠ []) :
    xs.toArray.isEmpty = false := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem arrSource_ptrEq_layout {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) {f : Nat} (range : f < P.base.size)
    (ll : ListLayout := {}) :
    ∃ original fd starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) (arrLayoutOf F) f original uniqSets = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[f]? =
        some (arrPtrEqSource config F P borrows pairs f) ∧
      LoweredRaw (arrRawTablesOf F P pairs) f fd (arrPtrEqSource config F P borrows pairs f) starts ∧
      (PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = none →
        LoweredRaw.Unguarded (arrPtrEqSource config F P borrows pairs f) starts) ∧
      (arrRawSource config F P pairs f).blocks.isEmpty = false ∧
      (∀ p ∈ (arrRawSource config F P pairs f).params, p < arrPtrEqBase config F P pairs f) ∧
      (∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
        e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true) := by
  obtain ⟨original, fd, params, raw, target, starts, horiginal, hc, hfd, hraw, _, _, htarget, layout, hung⟩ :=
    arrFunction_receipt consuming lowered range
  have hrawNe : (arrRawSource config F P pairs f).blocks.isEmpty = false := by
    simp only [arrRawSource, hfd, hraw]
    exact toArray_isEmpty_false (functionRaw'_ne_nil hraw)
  have hparamsEq : (arrPrunedSource config F P pairs f).splitCriticalEdges.params =
      (arrRawSource config F P pairs f).params := by
    have hsp := (Lir.split_sim (arrPrunedSource config F P pairs f)).params
    rw [hsp]; simp [arrPrunedSource, arrRawSource, hfd, hraw]
  have hbaseGt : ∀ p ∈ (arrRawSource config F P pairs f).params, p < arrPtrEqBase config F P pairs f := by
    intro p hp
    rw [← hparamsEq] at hp
    exact PtrEq.freshBase_gt_param _ hp
  have hrawLayout : LoweredRaw (arrRawTablesOf F P pairs) f fd (arrRawSource config F P pairs f) starts := by
    simpa [arrRawSource, hfd, hraw] using layout
  have hrawUng : LoweredRaw.Unguarded (arrRawSource config F P pairs f) starts := by
    simpa [arrRawSource, hfd, hraw] using hung
  have hselfLoop : ∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true :=
    fun _ he hst => arr_ptrEq_isLoopEntry checked consuming lowered range he hst
  have hfGet : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[f]? =
      some (arrPtrEqSource config F P borrows pairs f) := by
    rw [arrSourceStage_get, ite_eq_left range]
  cases he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f with
  | none =>
    have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
      simp [arrPtrEqSource, PtrEq.instrumentAtBase, he]
    exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
      (fun _ => hsrc ▸ hrawUng), hrawNe, hbaseGt, (fun _ h => by cases h)⟩
  | some e =>
    have hsrcEq : arrPtrEqSource config F P borrows pairs f =
        PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs f)
          (arrRawSource config F P pairs f) := by
      simp [arrPtrEqSource, PtrEq.instrumentAtBase, he]
    have hselfSome : ∀ e', some e = some e' → e'.hasSelfTail = true →
        PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true :=
      fun e' he' hst => hselfLoop e' (he.trans he') hst
    cases hdrop : (arrRawSource config F P pairs f).params.drop e.prefixLen with
    | nil =>
      have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
        rw [hsrcEq]; simp [PtrEq.instrumentFuncAtBase, hrawNe, hdrop]
      exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
        (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
    | cons pa r1 =>
      cases r1 with
      | nil =>
        have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
          rw [hsrcEq]; simp [PtrEq.instrumentFuncAtBase, hrawNe, hdrop]
        exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
          (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
      | cons pb r2 =>
        cases r2 with
        | nil =>
          cases hloop : PtrEq.isLoopGuard e (arrRawSource config F P pairs f) with
          | false =>
            exact ⟨original, fd, starts.map (· + 2), horiginal, hc, hfd, hfGet,
              hsrcEq ▸ loweredRaw_instrumentFuncAtBase hrawLayout hrawUng hrawNe hdrop hloop,
              (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
          | true =>
            have hst : e.hasSelfTail = true := (Bool.and_eq_true _ _ |>.mp hloop).1
            obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
            obtain ⟨hfid', _, _, _, _, _, _, fdF, _, _, _, _, _, _, hfdFLkp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhasSelf⟩ :=
              PtrEq.buildEntry?_spec hbuild
            have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
            have hmerged : Rt.Proof.mergedOf fd = false :=
              (arr_codeHasSelfTail_isLoopEntry checked consuming lowered range (hcfEq ▸ hfdFLkp) hfd
                (by rw [← hcfEq, ← hhasSelf]; exact hst)).1
            have hlenP : (arrRawSource config F P pairs f).params.length = e.prefixLen + 2 := by
              have hlenDrop := congrArg List.length hdrop
              simp only [List.length_drop, List.length_cons, List.length_nil] at hlenDrop
              omega
            exact ⟨original, fd, starts.map PtrEq.shiftLoopTarget, horiginal, hc, hfd, hfGet,
              hsrcEq ▸ loweredRaw_instrumentFuncAtBase_loop hrawLayout hrawUng hmerged hloop hlenP hdrop hbaseGt,
              (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
        | cons pc r3 =>
          have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
            rw [hsrcEq]; simp [PtrEq.instrumentFuncAtBase, hrawNe, hdrop]
          exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
            (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩

def arrSourcePruneLabels (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    match (consumed P pairs).fun? f with
    | none => Eq
    | some fd => match Rt.LowerRaw.functionRaw' (arrRawTablesOf F P pairs) f fd with
      | .error _ => Eq
      | .ok (_, raw) => Rt.Proof.Kept raw (Rt.Lower.reachable raw)
  else Eq

def arrSourceSplitLabels (config : Rt.Config) (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then Lir.splitRel (arrPrunedSource config F P pairs f) else Eq

theorem arrSource_raw_pruned {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrRawSource config F P pairs) main ll)
      (arrSourceStage P (arrPrunedSource config F P pairs) main ll)
      (arrSourcePruneLabels F P pairs) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := functionRaw_spec hfunction
      refine ⟨arrPrunedSource config F P pairs f, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_left hf]
      · have blocks : (arrRawSource config F P pairs f).blocks = raw.toArray := by
          simp [arrRawSource, hfd, hraw]
        have equal : arrPrunedSource config F P pairs f =
            { arrRawSource config F P pairs f with
              blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
          simp [arrRawSource, arrPrunedSource, hfd, hraw]
        rw [equal, show arrSourcePruneLabels F P pairs f =
          Rt.Proof.Kept raw (Rt.Lower.reachable raw) by simp [arrSourcePruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (functionRaw'_ne_nil hraw)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_right hf]; exact lookup
      · simpa [arrSourcePruneLabels, hf] using Lir.funcSim_refl source

theorem arrSource_pruned_split {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPrunedSource config F P pairs) main ll)
      (rawPublicArrProgram (layoutOf P) funcs main ll)
      (arrSourceSplitLabels config F P pairs) where
  main := rfl
  funcs := by
    have length : funcs.length = P.base.size := by simpa using (functionsRaw_spec lowered).1
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, _, equal⟩ := functionRaw_spec hfunction
      refine ⟨target, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, length, ite_eq_left hf]; exact index
      · have result : target = (arrPrunedSource config F P pairs f).splitCriticalEdges := by
          simpa [arrPrunedSource, hfd, hraw] using equal
        rw [result]
        simpa [arrSourceSplitLabels, hf] using Lir.split_sim (arrPrunedSource config F P pairs f)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, length, ite_eq_right hf]; exact lookup
      · simpa [arrSourceSplitLabels, hf] using Lir.funcSim_refl source

def arrSourcePtrEqPruneLabels (config : Rt.Config) (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    PtrEq.instrumentAtRel (arrPtrEqPlan F borrows) f (arrRawSource config F P pairs f)
      (arrSourcePruneLabels F P pairs f)
  else Eq

def arrSourcePtrEqSplitLabels (config : Rt.Config) (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    PtrEq.instrumentAtRel (arrPtrEqPlan F borrows) f (arrPrunedSource config F P pairs f)
      (arrSourceSplitLabels config F P pairs f)
  else Eq

private theorem arrSource_ptrEq_pruned_plan {config : Rt.Config} {F : Fir.Program} {P : Program}
    (plan : List PtrEq.PtrEqEntry) {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry plan f = some e → e.hasSelfTail = true →
      PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim
      (arrSourceStage P (fun f => PtrEq.instrumentAtBase (layoutOf P) plan
        (arrPtrEqBase config F P pairs f) f (arrRawSource config F P pairs f)) main ll)
      (arrSourceStage P (fun f => PtrEq.instrumentAtBase (layoutOf P) plan
        (arrPtrEqBase config F P pairs f) f (arrPrunedSource config F P pairs f)) main ll)
      (fun f => if f < P.base.size then
        PtrEq.instrumentAtRel plan f (arrRawSource config F P pairs f)
          (arrSourcePruneLabels F P pairs f)
        else Eq) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := functionRaw_spec hfunction
      have hneRaw : (arrRawSource config F P pairs f).blocks.isEmpty = false := by
        simp only [arrRawSource, hfd, hraw]
        exact toArray_isEmpty_false (functionRaw'_ne_nil hraw)
      have blocks : (arrRawSource config F P pairs f).blocks = raw.toArray := by
        simp [arrRawSource, hfd, hraw]
      have equal : arrPrunedSource config F P pairs f =
          { arrRawSource config F P pairs f with
            blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
        simp [arrRawSource, arrPrunedSource, hfd, hraw]
      have hlab : arrSourcePruneLabels F P pairs f = Rt.Proof.Kept raw (Rt.Lower.reachable raw) := by
        simp [arrSourcePruneLabels, hf, hfd, hraw]
      have hsimRaw : Lir.FuncSim (arrRawSource config F P pairs f)
          (arrPrunedSource config F P pairs f) (arrSourcePruneLabels F P pairs f) := by
        rw [equal, hlab]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (functionRaw'_ne_nil hraw)
      have hnePruned : (arrPrunedSource config F P pairs f).blocks.isEmpty = false := by
        cases h0 : (arrRawSource config F P pairs f).blocks[0]? with
        | none =>
          have hsz0 : (arrRawSource config F P pairs f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hneRaw
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimRaw.block hsimRaw.entry h0
          have hlt0 : 0 < (arrPrunedSource config F P pairs f).blocks.size :=
            (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      refine ⟨PtrEq.instrumentAtBase (layoutOf P) plan (arrPtrEqBase config F P pairs f) f
        (arrPrunedSource config F P pairs f), ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_left hf]
      · rw [ite_eq_left hf]
        refine PtrEq.instrumentAtBase_funcSim (layoutOf P) plan
          (arrPtrEqBase config F P pairs f) f hsimRaw hneRaw hnePruned ?_
        intro e he hst
        have hle1 := hloop f e hf he hst
        obtain ⟨hle2, hK11, h01⟩ :=
          PtrEq.prune_isLoopEntry_and_kept blocks closed (Rt.Proof.reachable_zero raw) hle1
        exact ⟨hle1, equal ▸ hle2, hlab ▸ hK11, fun a b => hlab ▸ h01 a b⟩
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_right hf]; exact lookup
      · rw [ite_eq_right hf]
        exact Lir.funcSim_refl source

theorem arrSource_ptrEq_pruned {config : Rt.Config} {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      (arrSourceStage P (arrPtrEqPrunedSource config F P borrows pairs) main ll)
      (arrSourcePtrEqPruneLabels config F P borrows pairs) :=
  arrSource_ptrEq_pruned_plan (arrPtrEqPlan F borrows) lowered hloop main ll

theorem arrSource_ptrEq_split {config : Rt.Config} {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPtrEqPrunedSource config F P borrows pairs) main ll)
      (rawPublicArrProgram (layoutOf P)
        (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) main ll)
      (arrSourcePtrEqSplitLabels config F P borrows pairs) where
  main := rfl
  funcs := by
    have length : funcs.length = P.base.size := by simpa using (functionsRaw_spec lowered).1
    have instLen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length = P.base.size := by
      rw [PtrEq.instrumentFuncs_length, length]
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, equal⟩ := functionRaw_spec hfunction
      have result : target = (arrPrunedSource config F P pairs f).splitCriticalEdges := by
        simpa [arrPrunedSource, hfd, hraw] using equal
      have hlabS : arrSourceSplitLabels config F P pairs f =
          Lir.splitRel (arrPrunedSource config F P pairs f) := by
        simp [arrSourceSplitLabels, hf]
      have hsimSplit : Lir.FuncSim (arrPrunedSource config F P pairs f) target
          (arrSourceSplitLabels config F P pairs f) := by
        rw [result, hlabS]
        exact Lir.split_sim (arrPrunedSource config F P pairs f)
      have blocks : (arrRawSource config F P pairs f).blocks = raw.toArray := by
        simp [arrRawSource, hfd, hraw]
      have eqP : arrPrunedSource config F P pairs f =
          { arrRawSource config F P pairs f with
            blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
        simp [arrRawSource, arrPrunedSource, hfd, hraw]
      have hsimRaw : Lir.FuncSim (arrRawSource config F P pairs f)
          (arrPrunedSource config F P pairs f) (arrSourcePruneLabels F P pairs f) := by
        rw [eqP, show arrSourcePruneLabels F P pairs f =
          Rt.Proof.Kept raw (Rt.Lower.reachable raw) by simp [arrSourcePruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (functionRaw'_ne_nil hraw)
      have hneRaw : (arrRawSource config F P pairs f).blocks.isEmpty = false := by
        simp only [arrRawSource, hfd, hraw]
        exact toArray_isEmpty_false (functionRaw'_ne_nil hraw)
      have hnePruned : (arrPrunedSource config F P pairs f).blocks.isEmpty = false := by
        cases h0 : (arrRawSource config F P pairs f).blocks[0]? with
        | none =>
          have hsz0 : (arrRawSource config F P pairs f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hneRaw
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimRaw.block hsimRaw.entry h0
          have hlt0 : 0 < (arrPrunedSource config F P pairs f).blocks.size :=
            (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      have hneTarget : target.blocks.isEmpty = false := by
        cases h0 : (arrPrunedSource config F P pairs f).blocks[0]? with
        | none =>
          have hsz0 : (arrPrunedSource config F P pairs f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hnePruned
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimSplit.block hsimSplit.entry h0
          have hlt0 : 0 < target.blocks.size := (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      refine ⟨PtrEq.instrumentAt (layoutOf P) (arrPtrEqPlan F borrows) f target, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, instLen, ite_eq_left hf, PtrEq.instrumentFuncs_getElem?, index]
        rfl
      · have hinstEq : PtrEq.instrumentAt (layoutOf P) (arrPtrEqPlan F borrows) f target =
            PtrEq.instrumentAtBase (layoutOf P) (arrPtrEqPlan F borrows)
              (arrPtrEqBase config F P pairs f) f target := by
          simp only [PtrEq.instrumentAt, PtrEq.instrumentFunc, PtrEq.instrumentAtBase, arrPtrEqBase, ← result]
        rw [hinstEq]
        simp only [arrSourcePtrEqSplitLabels, hf, ↓reduceIte, arrPtrEqPrunedSource]
        refine PtrEq.instrumentAtBase_funcSim (layoutOf P) (arrPtrEqPlan F borrows)
          (arrPtrEqBase config F P pairs f) f hsimSplit hnePruned hneTarget ?_
        intro e he hst
        have hleRaw := hloop f e hf he hst
        have hlePruned : PtrEq.isLoopEntry (arrPrunedSource config F P pairs f) = true :=
          eqP ▸ (PtrEq.prune_isLoopEntry_and_kept blocks closed (Rt.Proof.reachable_zero raw) hleRaw).1
        obtain ⟨hleSplit, hS11, hS01⟩ := PtrEq.split_isLoopEntry_and_rel hlePruned
        exact ⟨hlePruned, result ▸ hleSplit, hlabS ▸ hS11, fun a b => hlabS ▸ hS01 a b⟩
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, instLen, ite_eq_right hf]; exact lookup
      · rw [arrSourcePtrEqSplitLabels, ite_eq_right hf]
        exact Lir.funcSim_refl source

/-- Same-clock non-stuck preservation from `arrSourceStage` (with `PtrEq` entry guards) to
`rawPublicArrProgram` (with instrumented `funcs`), composing pruning and critical-edge splitting. -/
theorem arr_raw_eval_transfer {config : Rt.Config} {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {ll : ListLayout}
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word)
    (clock : Nat)
    (regular : Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
      clock words memory context ≠ .stuck) :
    Lir.eval (rawPublicArrProgram (layoutOf P)
        (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) root ll)
        clock words memory context =
      Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
        clock words memory context := by
  have h1 := program_eval_transfer (arrSource_ptrEq_pruned (borrows := borrows) hfn hloop root ll)
    clock words memory context regular
  have h2 := program_eval_transfer (arrSource_ptrEq_split (borrows := borrows) hfn hloop root ll)
    clock words memory context (by rw [h1]; exact regular)
  exact h2.trans h1

/-- Program equality between `{ lowered.runtime.program with main := target }` and
`(ArrayInline.finishProgram (layoutOf P) (rawPublicArrProgram (layoutOf P) (PtrEq.instrumentFuncs ...) target ll)).splitCriticalEdges`. -/
theorem arr_inlined_program_eq {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (target : Nat) :
    { lowered.runtime.program with main := target } =
      (ArrayInline.finishProgram (layoutOf P)
        (rawPublicArrProgram (layoutOf P)
          (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) target ll)).splitCriticalEdges := by
  obtain ⟨original, native, rfl, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main', pairs', funcs', _, _, _, _, _, _, _, _, _, _, hca', hfn', hlen, hprog, _⟩ :=
    arrayInline_lowerNative_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have hinstLen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length = P.base.size := by
    rw [PtrEq.instrumentFuncs_length, hlen]
  generalize PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs = instFuncs at hprog hinstLen ⊢
  have hsz : (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size =
      (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size := rfl
  have hgeDrop : (layoutOf P).sourceCount ≤
      (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size := by
    simp only [layoutOf, ArrayNative.rawProgram, List.size_toArray, List.length_append, hinstLen]
    omega
  have hdropSplit : (Public.dropWrapper (layoutOf P).decProc).splitCriticalEdges =
      Public.dropWrapper (layoutOf P).decProc := by
    rfl
  have hdecLt : (layoutOf P).decProc <
      (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size := by
    simp only [layoutOf, Layout.decProc, Layout.incProc, ArrayNative.rawProgram, ArrayNative.wrappers,
      ArrayNative.procedures, List.size_toArray, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_zipIdx, hinstLen]
    omega
  change ({ funcs := original.program.funcs.push (Public.dropWrapper (layoutOf P).decProc), main := target } : Lir.Program) = _
  rw [hprog]
  simp only [Lir.Program.splitCriticalEdges_eq]
  congr 1
  apply Array.ext
  · simp [rawPublicArrProgram, hsz]
  · intro i hi1 hi2
    have hiSz : i < (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size + 1 := by
      simpa using hi1
    by_cases hlt : i < (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size
    · have hlt' : i < ((ArrayInline.finishProgram (layoutOf P)
          (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll)).funcs.map Lir.Func.splitCriticalEdges).size := by
        simpa using hlt
      rw [Array.getElem_push_lt hlt', Array.getElem_map, Array.getElem_map]
      simp only [ArrayInline.finishProgram, FastDecArr.install, ArrayInline.inlineProgram_eq_mapIdx,
        Array.getElem_mapIdx, rawPublicArrProgram, Array.getElem_push_lt (hsz ▸ hlt)]
      rfl
    · have heq : i = (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size := by omega
      subst heq
      have hgeT : ¬ (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size <
          (layoutOf P).sourceCount := Nat.not_lt.mpr hgeDrop
      have hneDec : (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size ≠
          (layoutOf P).decProc := by omega
      simp [ArrayInline.finishProgram, FastDecArr.install, ArrayInline.inlineProgram_eq_mapIdx,
        rawPublicArrProgram, Array.getElem_push, hsz, hgeT, hneDec] <;> exact hdropSplit.symm


end IxCC.Cfg.Rc.Proof.Array

namespace IxCC.Cfg.Rc.ArrayInline

abbrev arr_inlined_program_eq := @IxCC.Cfg.Rc.Proof.Array.arr_inlined_program_eq

end IxCC.Cfg.Rc.ArrayInline
