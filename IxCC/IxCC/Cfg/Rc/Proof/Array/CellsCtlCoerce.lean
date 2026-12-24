import IxCC.Cfg.Rc.Proof.Array.CellsCoerceTagged
import IxCC.Cfg.Rc.Proof.Array.CellsCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsSlowTrans

/-! # Operands coerced at a control transfer (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.coerceArgs` and `Rt.NatCells.coerceArgsSat` place a list of operands at tagged
(`none`) or raw (`some w`) positions: the arguments of a jump, an edge, a call or a tail call, and
a returned value. A tagged position receives the value's cell word (`CellWord`); a raw position its
raw word, saturating at `2^64 - 1` when flagged (`sat = true` at `want = some .w64`).

* `ArgsFit` / `ArgsFitSat`: what the program's layout promises of each coerced value, so that no
  coercion stops with `natOverflow`: a raw `.w64` register reaching a tagged position holds a
  natural below `2^63`; a non-saturating raw position receives a natural below its width's bound;
  a saturating raw 64-bit position accepts any natural in the heap.
* `coerceCtlSat_some` (`coerceCtl_some` as corollary): under `ArgsFitSat`, `coerceArgsSat` never
  gives up, so the `fail natOverflow` of `withCoercedArgsSat` is never emitted.
* `coerceCtlSat_star` (`coerceCtl_star` as corollary): the run of the coercion code, from a
  `SlowHeap` state. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## Definitions -/

/-- A value's word at a tagged position (`none`: its cell word) or at a raw position of width
`sw` (its raw word). -/
def CellSlot (addresses : AddressMap) : Option Src.Width → Own.RVal → Word → Prop
  | none, v, w => CellWord addresses v w
  | some sw, v, w => RawValW sw v w

/-- Values' words at width-indexed positions (a missing width is tagged). -/
inductive CellSlots (addresses : AddressMap) :
    List (Option Src.Width) → List Own.RVal → List Word → Prop
  | nil (ws : List (Option Src.Width)) : CellSlots addresses ws [] []
  | cons {ws : List (Option Src.Width)} {v : Own.RVal} {vs : List Own.RVal} {w : Word}
      {wds : List Word} :
      CellSlot addresses (ws.headD none) v w → CellSlots addresses ws.tail vs wds →
      CellSlots addresses ws (v :: vs) (w :: wds)

theorem CellSlots.length_eq {addresses : AddressMap}
    {ws : List (Option Src.Width)} {vs : List Own.RVal} {wds : List Word}
    (h : CellSlots addresses ws vs wds) : vs.length = wds.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **What the layout promises of an operand `a` of value `v` coerced to `want`**: at a tagged
position, a raw `.w64` register holds a natural below `2^63`; at a raw position of width `sw`, the
value is a natural below `sw.size`. -/
def ArgFit (R : Rt.NatCells.CellTables) (f : Fir.FunId) :
    Option Src.Width → Fir.Arg → Own.RVal → Prop
  | none, a, v => ∀ y, a = .var y → R.varWidth f y = some .w64 →
      ∀ n, v = .lit (.nat n) → n < 2 ^ 63
  | some sw, _, v => ∃ n, v = .lit (.nat n) ∧ n < sw.size

/-- `ArgFit` at every position (a missing width is tagged). -/
inductive ArgsFit (R : Rt.NatCells.CellTables) (f : Fir.FunId) :
    List (Option Src.Width) → List Fir.Arg → List Own.RVal → Prop
  | nil (ws : List (Option Src.Width)) : ArgsFit R f ws [] []
  | cons {ws : List (Option Src.Width)} {a : Fir.Arg} {as : List Fir.Arg} {v : Own.RVal}
      {vs : List Own.RVal} :
      ArgFit R f (ws.headD none) a v → ArgsFit R f ws.tail as vs →
      ArgsFit R f ws (a :: as) (v :: vs)

/-- Saturate one value at a saturating raw 64-bit position: a natural `n` in `H` (literal or
counted leaf cell) becomes the literal `min n (2^64 - 1)`; every other position or value is left
unchanged. -/
def satVal {nc : Bool} (H : Own.Heap nc) (want : Option Src.Width) (sat : Bool)
    (v : Own.RVal) : Own.RVal :=
  if sat && want == some .w64 then
    match v.natIn H with
    | some n => .lit (.nat (min n (2 ^ 64 - 1)))
    | none => v
  else v

/-- `satVal` across a list of values, indexed by parameter widths `ws` and saturation flags `sats`
(a missing width is tagged; a missing flag does not saturate). -/
def satVals {nc : Bool} (H : Own.Heap nc) :
    List (Option Src.Width) → List Bool → List Own.RVal → List Own.RVal
  | _, _, [] => []
  | ws, sats, v :: vs =>
    satVal H (ws.headD none) (sats.headD false) v :: satVals H ws.tail sats.tail vs

/-- **What the layout promises of an operand `a` of value `v` coerced to `want` with saturation
flag `sat`**: at a saturating raw 64-bit position (`sat = true` and `want = some .w64`), any
natural in `H` (literal or counted leaf cell) fits and saturates to `2^64 - 1`; at every other
position, `ArgFit`. -/
def ArgFitSat {nc : Bool} (H : Own.Heap nc) (R : Rt.NatCells.CellTables) (f : Fir.FunId)
    (want : Option Src.Width) (sat : Bool) (a : Fir.Arg) (v : Own.RVal) : Prop :=
  if sat && want == some .w64 then ∃ n, v.natIn H = some n
  else ArgFit R f want a v

/-- `ArgFitSat` at every position (a missing width is tagged; a missing flag does not saturate). -/
inductive ArgsFitSat {nc : Bool} (H : Own.Heap nc) (R : Rt.NatCells.CellTables) (f : Fir.FunId) :
    List (Option Src.Width) → List Bool → List Fir.Arg → List Own.RVal → Prop
  | nil (ws : List (Option Src.Width)) (sats : List Bool) : ArgsFitSat H R f ws sats [] []
  | cons {ws : List (Option Src.Width)} {sats : List Bool} {a : Fir.Arg} {as : List Fir.Arg}
      {v : Own.RVal} {vs : List Own.RVal} :
      ArgFitSat H R f (ws.headD none) (sats.headD false) a v →
      ArgsFitSat H R f ws.tail sats.tail as vs →
      ArgsFitSat H R f ws sats (a :: as) (v :: vs)

/-! ## Small facts -/

theorem argFitSat_of_argFit {nc : Bool} {H : Own.Heap nc} {R : Rt.NatCells.CellTables}
    {f : Fir.FunId} {want : Option Src.Width} {a : Fir.Arg} {v : Own.RVal}
    (h : ArgFit R f want a v) (sat : Bool) : ArgFitSat H R f want sat a v := by
  unfold ArgFitSat
  cases hsat : (sat && want == some .w64) with
  | false => exact h
  | true =>
    have hwant : want = some .w64 := by simp at hsat; exact hsat.2
    subst hwant
    obtain ⟨n, rfl, -⟩ := h
    exact ⟨n, rfl⟩

theorem argsFitSat_of_argsFit {nc : Bool} {H : Own.Heap nc} {R : Rt.NatCells.CellTables}
    {f : Fir.FunId} {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
    (h : ArgsFit R f ws as vs) : ∀ sats : List Bool, ArgsFitSat H R f ws sats as vs := by
  induction h with
  | nil ws => intro sats; exact .nil ws sats
  | cons h1 _ ih => intro sats; exact .cons (argFitSat_of_argFit h1 (sats.headD false)) (ih _)

theorem satVal_of_argFit {nc : Bool} {H : Own.Heap nc} {R : Rt.NatCells.CellTables}
    {f : Fir.FunId} {want : Option Src.Width} {a : Fir.Arg} {v : Own.RVal}
    (h : ArgFit R f want a v) (sat : Bool) : satVal H want sat v = v := by
  unfold satVal
  cases hsat : (sat && want == some .w64) with
  | false => rfl
  | true =>
    have hwant : want = some .w64 := by simp at hsat; exact hsat.2
    subst hwant
    obtain ⟨n, rfl, hlt⟩ := h
    have hmin : min n (2 ^ 64 - 1) = n := by
      have : n < 2 ^ 64 := hlt
      omega
    simp [Own.RVal.natIn, hmin]

theorem satVals_of_argsFit {nc : Bool} {H : Own.Heap nc} {R : Rt.NatCells.CellTables}
    {f : Fir.FunId} {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
    (h : ArgsFit R f ws as vs) : ∀ sats : List Bool, satVals H ws sats vs = vs := by
  induction h with
  | nil _ => intro _; rfl
  | cons h1 _ ih =>
    intro sats
    simp only [satVals, satVal_of_argFit h1 (sats.headD false), ih sats.tail]

theorem satVals_nil_sats {nc : Bool} (H : Own.Heap nc) :
    ∀ (ws : List (Option Src.Width)) (vs : List Own.RVal), satVals H ws [] vs = vs
  | _, [] => rfl
  | ws, v :: vs => by
    simp only [satVals, List.headD_nil, List.tail_nil, satVal, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, satVals_nil_sats H ws.tail vs]

theorem mono_coerceAt_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (want : Option Src.Width) (a : Fir.Arg) : Mono (Rt.NatCells.coerceAt f R want a) := by
  cases want with
  | none => exact mono_toTagged_cells f R a
  | some _ => exact mono_toRaw_cells f R a

/-- The cell word of a natural, as code reads it. -/
theorem cellWord_natRep {mem : Memory} {addresses : AddressMap} {n : Nat}
    {w : Word} (h : CellWord addresses (.lit (.nat n)) w) :
    NatRep mem n w := by
  have hvw : natWord n = some w := h
  have hlt := natWord_lt hvw
  rw [natWord_of_lt hlt, Option.some.injEq] at hvw
  exact .inl ⟨hlt, hvw.symm⟩

/-- A slow-edge argument's operand evaluates to a cell word of its value. -/
theorem slowArg_eval {ρl : Lir.Env} {addresses : AddressMap} {la : Lir.Arg}
    {v : Own.RVal} (h : SlowArg ρl addresses la v) :
    ∃ w, la.eval ρl = some w ∧ CellWord addresses v w := by
  cases la with
  | v z =>
    obtain ⟨w, hz, hcw⟩ := h
    exact ⟨w, by simp [Lir.Arg.eval, hz], hcw⟩
  | imm w => exact ⟨w, rfl, h.2⟩

/-! ## Coercion never gives up -/

/-- **One saturating coercion gives an operand** under `ArgFitSat`. -/
theorem coerceAtCtlSat_some {nc : Bool} {H : Own.Heap nc} {f : Fir.FunId}
    {R : Rt.NatCells.CellTables} {want : Option Src.Width} {sat : Bool}
    {a : Fir.Arg} {o : Option Lir.Arg} {st st' : St} {ρ : Own.Env} {v : Own.RVal}
    (hrun : (Rt.NatCells.coerceAtSat f R want sat a).run st = .ok (o, st'))
    (heval : Own.evalArg ρ a = some v) (hfit : ArgFitSat H R f want sat a v) : o.isSome = true := by
  cases hsat : (sat && want == some .w64) with
  | true =>
    simp only [Rt.NatCells.coerceAtSat, hsat, ↓reduceIte] at hrun
    simp only [ArgFitSat, hsat, ↓reduceIte] at hfit
    obtain ⟨n, hn⟩ := hfit
    cases a with
    | var y =>
      simp only [Rt.NatCells.toRawSat] at hrun
      split at hrun
      · obtain ⟨_, _, _, h2⟩ := run_bind hrun
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rfl
      · simp only [LowerRaw.toRaw] at hrun
        split at hrun
        · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hrun
          obtain ⟨rfl, -⟩ := hrun
          rfl
        · obtain ⟨_, _, _, h2⟩ := run_bind hrun
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          rfl
    | lit l =>
      cases l with
      | nat _ =>
        simp only [Rt.NatCells.toRawSat, StateT.run, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, -⟩ := hrun
        rfl
      | str _ =>
        simp only [Own.evalArg, Option.some.injEq] at heval
        subst heval
        simp [Own.RVal.natIn] at hn
    | erased =>
      simp only [Own.evalArg, Option.some.injEq] at heval
      subst heval
      simp [Own.RVal.natIn] at hn
  | false =>
    simp only [Rt.NatCells.coerceAtSat, hsat, Bool.false_eq_true, ↓reduceIte] at hrun
    simp only [ArgFitSat, hsat, Bool.false_eq_true, ↓reduceIte] at hfit
    cases want with
    | none =>
      change (Rt.NatCells.toTagged f R a).run st = .ok (o, st') at hrun
      cases a with
      | var y =>
        change (LowerRaw.toTagged f R.toRawTables (.var y)).run st = .ok (o, st') at hrun
        simp only [LowerRaw.toTagged] at hrun
        split at hrun
        · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hrun
          obtain ⟨rfl, -⟩ := hrun
          rfl
        · obtain ⟨_, _, _, h2⟩ := run_bind hrun
          obtain ⟨_, _, _, h3⟩ := run_bind h2
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h3
          obtain ⟨rfl, -⟩ := h3
          rfl
        · obtain ⟨_, _, _, h2⟩ := run_bind hrun
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          rfl
      | lit l =>
        cases l with
        | nat k =>
          change (Rt.NatCells.natLitCells f k).run st = .ok (o, st') at hrun
          obtain ⟨-, rfl, -⟩ := Cfg.Rc.NatCells.natLitCells_ok hrun
          rfl
        | str s =>
          change (LowerRaw.toTagged f R.toRawTables (.lit (.str s))).run st = .ok (o, st') at hrun
          simp [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
            monadLift, StateT.lift, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
      | erased =>
        change (LowerRaw.toTagged f R.toRawTables .erased).run st = .ok (o, st') at hrun
        simp only [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
          monadLift, StateT.lift, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hrun
        obtain ⟨rfl, -⟩ := hrun
        rfl
    | some sw =>
      obtain ⟨n, rfl, hlt⟩ : ∃ n, v = .lit (.nat n) ∧ n < sw.size := hfit
      change (Rt.NatCells.toRaw f R a).run st = .ok (o, st') at hrun
      cases a with
      | var y =>
        simp only [Rt.NatCells.toRaw] at hrun
        split at hrun
        · obtain ⟨_, _, _, h2⟩ := run_bind hrun
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          rfl
        · simp only [LowerRaw.toRaw] at hrun
          split at hrun
          · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hrun
            obtain ⟨rfl, -⟩ := hrun
            rfl
          · obtain ⟨_, _, _, h2⟩ := run_bind hrun
            simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h2
            obtain ⟨rfl, -⟩ := h2
            rfl
      | lit l =>
        cases l with
        | nat m =>
          simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq,
            Lam.Lit.nat.injEq] at heval
          subst heval
          have h64 : m < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (width_size_le_u64 sw)
          simp only [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, pure, StateT.pure,
            Except.pure, Except.ok.injEq, Prod.mk.injEq, h64, ↓reduceIte] at hrun
          obtain ⟨rfl, -⟩ := hrun
          rfl
        | str _ => simp [Own.evalArg] at heval
      | erased => simp [Own.evalArg] at heval

/-- **One coercion gives an operand** under `ArgFit`. -/
theorem coerceAtCtl_some {f : Fir.FunId} {R : Rt.NatCells.CellTables} {want : Option Src.Width}
    {a : Fir.Arg} {o : Option Lir.Arg} {st st' : St} {ρ : Own.Env} {v : Own.RVal}
    (hrun : (Rt.NatCells.coerceAt f R want a).run st = .ok (o, st'))
    (heval : Own.evalArg ρ a = some v) (hfit : ArgFit R f want a v) : o.isSome = true :=
  coerceAtCtlSat_some (H := ({} : Own.Heap true)) (sat := false) hrun heval hfit

/-- **`coerceArgsSat` gives every operand** under `ArgsFitSat`: the `fail natOverflow` of
`withCoercedArgsSat` is never emitted. -/
theorem coerceCtlSat_some {nc : Bool} {H : Own.Heap nc} {f : Fir.FunId}
    {R : Rt.NatCells.CellTables} {ρ : Own.Env} :
    ∀ {ws : List (Option Src.Width)} {sats : List Bool} {as : List Fir.Arg} {vs : List Own.RVal}
      {o : Option (List Lir.Arg)} {st st' : St},
      (Rt.NatCells.coerceArgsSat f R ws sats as).run st = .ok (o, st') →
      Own.evalArgs ρ as = some vs → ArgsFitSat H R f ws sats as vs → o.isSome = true
  | _, _, [], _, o, st, st', hrun, _, _ => by
    simp only [Rt.NatCells.coerceArgsSat, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    rfl
  | ws, sats, a :: as, vs, o, st, st', hrun, hvs, hfit => by
    simp only [Own.evalArgs] at hvs
    cases hva : Own.evalArg ρ a with
    | none => simp [hva] at hvs
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hva, hvas] at hvs
      | some vs' =>
        simp only [hva, hvas, Option.some.injEq] at hvs
        subst hvs
        cases hfit with
        | cons hf1 hf2 =>
          simp only [Rt.NatCells.coerceArgsSat] at hrun
          obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
          have hs1 := coerceAtCtlSat_some h1 hva hf1
          cases oa with
          | none => simp at hs1
          | some la =>
            obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
            have hs2 := coerceCtlSat_some h3 hvas hf2
            cases ob with
            | none => simp at hs2
            | some las =>
              simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h4
              obtain ⟨rfl, -⟩ := h4
              rfl

/-- **`coerceArgs` gives every operand** under `ArgsFit`: the `fail natOverflow` of
`withCoercedArgs` is never emitted. -/
theorem coerceCtl_some {f : Fir.FunId} {R : Rt.NatCells.CellTables} {ρ : Own.Env} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
      {o : Option (List Lir.Arg)} {st st' : St},
      (Rt.NatCells.coerceArgs f R ws as).run st = .ok (o, st') →
      Own.evalArgs ρ as = some vs → ArgsFit R f ws as vs → o.isSome = true
  | _, [], _, o, st, st', hrun, _, _ => by
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    rfl
  | ws, a :: as, vs, o, st, st', hrun, hvs, hfit => by
    simp only [Own.evalArgs] at hvs
    cases hva : Own.evalArg ρ a with
    | none => simp [hva] at hvs
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hva, hvas] at hvs
      | some vs' =>
        simp only [hva, hvas, Option.some.injEq] at hvs
        subst hvs
        cases hfit with
        | cons hf1 hf2 =>
          simp only [Rt.NatCells.coerceArgs] at hrun
          obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
          have hs1 := coerceAtCtl_some h1 hva hf1
          cases oa with
          | none => simp at hs1
          | some la =>
            obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
            have hs2 := coerceCtl_some h3 hvas hf2
            cases ob with
            | none => simp at hs2
            | some las =>
              simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h4
              obtain ⟨rfl, -⟩ := h4
              rfl

/-! ## The run of the coercion -/

/-- **One operand coerced at a control transfer** (`Rt.NatCells.coerceAtSat`), from a `SlowHeap`
state: the code reaches its end with the operand evaluating to the (possibly saturated) value's
word at the position (`CellSlot`), keeping the registers below the starting `fresh` and the heap
unchanged; or it stops with heap exhaustion. -/
theorem coerceAtCtlSat_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {ok : Own.Body → Prop}
    {want : Option Src.Width} {sat : Bool} {a : Fir.Arg} {la : Lir.Arg} {st st' : St}
    (hrun : (Rt.NatCells.coerceAtSat f R want sat a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {rest : List Lir.Frame} {v : Own.RVal}
    (words : CellWords addresses (OmitW (R.varWidth f) Fp) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl) (hlive : LiveArg Fp a)
    (himm : ∀ y u, R.immVar f y = true → ρ.get? y = some u → ImmVal u)
    (heval : Own.evalArg ρ a = some v)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfit : ArgFitSat H R f want sat a v)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists) :
    (∃ c ρl' mem' bump' slots' lists' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ la.eval ρl' = some w ∧
      CellSlot addresses want (satVal H want sat v) w ∧ ArgReads st'.fresh la ∧
      SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists') ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have refl := SlowStep.refl inv
  cases hsat : (sat && want == some .w64) with
  | true =>
    simp only [Rt.NatCells.coerceAtSat, hsat, ↓reduceIte] at hrun
    simp only [ArgFitSat, hsat, ↓reduceIte] at hfit
    obtain ⟨n, hn⟩ := hfit
    have hsatV : satVal H want sat v = .lit (.nat (min n (2 ^ 64 - 1))) := by
      simp [satVal, hsat, hn]
    have hwant : want = some .w64 := by simp at hsat; exact hsat.2
    rw [hsatV, hwant]
    have hop : RawOperand f R mem ρl a n :=
      { raw := fun y w hy hw => by
          subst hy
          obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
          obtain ⟨m, rfl, hlt', rfl⟩ := hraw.lit
          simp only [Own.RVal.natIn, Option.some.injEq] at hn
          subst hn
          exact ⟨hlt', hreg⟩
        tagged := fun y hy hw => by
          subst hy
          have hnot : ¬ OmitW (R.varWidth f) Fp y := by
            rintro (hf | hr)
            · exact hlive y rfl hf
            · simp [hw] at hr
          obtain ⟨w, hcw, hreg⟩ := words.word heval hnot
          exact ⟨w, hreg, natWord_cells_rep inv.ready.idle hn hcw⟩
        imm := fun y hy _ him => by
          subst hy
          rcases himm y _ him heval with ⟨m, hm, rfl⟩ | ⟨c, rfl⟩
          · simp only [Own.RVal.natIn, Option.some.injEq] at hn
            omega
          · simp [Own.RVal.natIn] at hn
        lit := fun m hm => by
          subst hm
          simp only [Own.evalArg, Option.some.injEq] at heval
          subst heval
          simpa [Own.RVal.natIn] using hn }
    have hreads : ∀ y, a = .var y → y < st.fresh := fun y hy => by
      subst hy
      exact Nat.lt_of_lt_of_le (words.dom heval) hsup
    obtain ⟨c, ρl', hstar, hkeep, hla, hrd⟩ :=
      toRawSat_star_cells (ctx := ctx) (rest := rest) hF hH hrun hC hl ho hreads hop
    have hltM : min n (2 ^ 64 - 1) < (Src.Width.w64).size := by
      show min n (2 ^ 64 - 1) < 2 ^ 64; omega
    exact .inl ⟨c, ρl', mem, bump, slots, lists, _, hstar, hkeep, hla, ⟨hltM, rfl⟩, hrd, refl⟩
  | false =>
    simp only [Rt.NatCells.coerceAtSat, hsat, Bool.false_eq_true, ↓reduceIte] at hrun
    simp only [ArgFitSat, hsat, Bool.false_eq_true, ↓reduceIte] at hfit
    have hsatV : satVal H want sat v = v := by simp [satVal, hsat]
    rw [hsatV]
    cases want with
    | some sw =>
      obtain ⟨n, rfl, hlt⟩ : ∃ n, v = .lit (.nat n) ∧ n < sw.size := hfit
      change (Rt.NatCells.toRaw f R a).run st = .ok (some la, st') at hrun
      have hop : RawOperand f R mem ρl a n :=
        { raw := fun y w hy hw => by
            subst hy
            obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
            obtain ⟨hlt', rfl⟩ := hraw
            exact ⟨hlt', hreg⟩
          tagged := fun y hy hw => by
            subst hy
            have hnot : ¬ OmitW (R.varWidth f) Fp y := by
              rintro (hf | hr)
              · exact hlive y rfl hf
              · simp [hw] at hr
            obtain ⟨w, hcw, hreg⟩ := words.word heval hnot
            exact ⟨w, hreg, cellWord_natRep hcw⟩
          imm := fun y hy _ him => by
            subst hy
            rcases himm y _ him heval with ⟨m, hm, heq⟩ | ⟨c, hc⟩
            · simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at heq
              omega
            · cases hc
          lit := fun m hm => by
            subst hm
            simpa [Own.evalArg] using heval }
      have hreads : ∀ y, a = .var y → y < st.fresh := fun y hy => by
        subst hy
        exact Nat.lt_of_lt_of_le (words.dom heval) hsup
      have h64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (width_size_le_u64 sw)
      obtain ⟨ρl', hstar, hkeep, hla, hrd⟩ :=
        (toRaw_star_cells (ctx := ctx) (rest := rest) hF hH hrun hC hl ho hreads hop).1 h64
      exact .inl ⟨0, ρl', mem, bump, slots, lists, _, hstar, hkeep, hla, ⟨hlt, rfl⟩, hrd, refl⟩
    | none =>
      change (Rt.NatCells.toTagged f R a).run st = .ok (some la, st') at hrun
      cases a with
      | var y =>
        cases hw : R.varWidth f y with
        | none =>
          have hrun' : (LowerRaw.toTagged f R.toRawTables (.var y)).run st =
              .ok (some la, st') := hrun
          simp only [LowerRaw.toTagged] at hrun'
          rw [show R.toRawTables.varWidth f y = R.varWidth f y from rfl, hw] at hrun'
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
            Option.some.injEq] at hrun'
          obtain ⟨rfl, rfl⟩ := hrun'
          have hnot : ¬ OmitW (R.varWidth f) Fp y := by
            rintro (hf | hr)
            · exact hlive y rfl hf
            · simp [hw] at hr
          obtain ⟨w, hcw, hreg⟩ := words.word heval hnot
          refine .inl ⟨0, ρl, mem, bump, slots, lists, w, .refl _, fun _ _ => rfl, hreg, hcw,
            ?_, refl⟩
          intro y' eq; cases eq; exact Nat.lt_of_lt_of_le (words.dom heval) hsup
        | some sw =>
          obtain ⟨word, -, hraw⟩ := raws.word heval hw
          obtain ⟨k, rfl, -, -⟩ := hraw.lit
          obtain ⟨ρl', hstar, hkeep, hsa, hra⟩ := toTaggedCells_star (H := H) (n := k)
            (mem := mem) (rest := rest) hF hH hrun hC hl ho hsup words raws hlive heval rfl
            (fun y' hy' hw' => by cases hy'; exact hfit y rfl hw' k rfl)
          obtain ⟨w, hla, hcw⟩ := slowArg_eval hsa
          exact .inl ⟨0, ρl', mem, bump, slots, lists, w, hstar, hkeep, hla, hcw, hra, refl⟩
      | lit l =>
        cases l with
        | nat k =>
          simp only [Own.evalArg, Option.some.injEq] at heval
          subst heval
          obtain ⟨ρl', hstar, hkeep, hsa, hra⟩ := toTaggedCells_star (H := H) (n := k)
            (mem := mem) (rest := rest) hF hH hrun hC hl ho hsup words raws hlive rfl rfl
            (fun _ h => by cases h)
          obtain ⟨w, hla, hcw⟩ := slowArg_eval hsa
          exact .inl ⟨0, ρl', mem, bump, slots, lists, w, hstar, hkeep, hla, hcw, hra, refl⟩
        | str s =>
          exfalso
          change (LowerRaw.toTagged f R.toRawTables (.lit (.str s))).run st = .ok (some la, st')
            at hrun
          simp [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
            monadLift, StateT.lift, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
      | erased =>
        simp only [Own.evalArg, Option.some.injEq] at heval
        subst heval
        change (LowerRaw.toTagged f R.toRawTables .erased).run st = .ok (some la, st') at hrun
        simp only [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
          monadLift, StateT.lift, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq, Option.some.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact .inl ⟨0, ρl, mem, bump, slots, lists, _, .refl _, fun _ _ => rfl, rfl,
          (show valueWord addresses .erased = some 1 by simp [valueWord]),
          ArgReads.imm _ _, refl⟩

/-- **One operand coerced at a control transfer**, from a `SlowHeap` state: the code reaches its
end with the operand evaluating to the value's word at the position (`CellSlot`), keeping the
registers below the starting `fresh` and the heap unchanged; or it stops with heap exhaustion. -/
theorem coerceAtCtl_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {ok : Own.Body → Prop}
    {want : Option Src.Width} {a : Fir.Arg} {la : Lir.Arg} {st st' : St}
    (hrun : (Rt.NatCells.coerceAt f R want a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {rest : List Lir.Frame} {v : Own.RVal}
    (words : CellWords addresses (OmitW (R.varWidth f) Fp) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl) (hlive : LiveArg Fp a)
    (himm : ∀ y u, R.immVar f y = true → ρ.get? y = some u → ImmVal u)
    (heval : Own.evalArg ρ a = some v) (hfit : ArgFit R f want a v)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists) :
    (∃ c ρl' mem' bump' slots' lists' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ la.eval ρl' = some w ∧
      CellSlot addresses want v w ∧ ArgReads st'.fresh la ∧
      SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists') ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) :=
  coerceAtCtlSat_star (sat := false) hF hH hrun hC hl ho hsup words raws hlive himm heval hfit inv

/-- **Operands coerced at a control transfer** (`Rt.NatCells.coerceArgsSat`), from a `SlowHeap`
state: the code reaches its end with the operands evaluating to the saturated values' words at
their positions (`CellSlots`), keeping the registers below the starting `fresh` and the heap
unchanged; or it stops with heap exhaustion. -/
theorem coerceCtlSat_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {ok : Own.Body → Prop}
    {bound : Nat} {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env}
    {rest : List Lir.Frame}
    (himm : ∀ y u, R.immVar f y = true → ρ.get? y = some u → ImmVal u)
    {H : Own.Heap true} {ext : Nat → Nat} {base limit : Word} {regionBytes : Nat} :
    ∀ {ws : List (Option Src.Width)} {sats : List Bool} {as : List Fir.Arg} {las : List Lir.Arg}
      {vs : List Own.RVal} {st st' : St} {ρl : Lir.Env} {mem : Memory} {bump : Word}
      {slots : List Slot} {lists : Nat → List Word},
      (Rt.NatCells.coerceArgsSat f R ws sats as).run st = .ok (some las, st') →
      Ext C st' → Labels st → Open st → bound ≤ st.fresh →
      CellWords addresses (OmitW (R.varWidth f) Fp) bound ρ ρl →
      RawWordsW (R.varWidth f) ρ ρl → (∀ a ∈ as, LiveArg Fp a) →
      Own.evalArgs ρ as = some vs → ArgsFitSat H R f ws sats as vs →
      SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists →
      (∃ c ρl' mem' bump' slots' lists' wds,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
          c (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ Lir.evalArgs ρl' las = some wds ∧
        CellSlots addresses ws (satVals H ws sats vs) wds ∧ (∀ la ∈ las, ArgReads st'.fresh la) ∧
        SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes
          slots' lists') ∨
      FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
  | ws, sats, [], las, vs, st, st', ρl, mem, bump, slots, lists, hrun, _, _, _, _, _, _, _, hvs,
      _, inv => by
    simp only [Rt.NatCells.coerceArgsSat, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    exact .inl ⟨0, ρl, mem, bump, slots, lists, [], .refl _, fun _ _ => rfl, rfl, .nil ws,
      (fun _ h => by cases h), SlowStep.refl inv⟩
  | ws, sats, a :: as, las, vs, st, st', ρl, mem, bump, slots, lists, hrun, hC, hl, ho, hsup,
      words, raws, hlive, hvs, hfit, inv => by
    simp only [Own.evalArgs] at hvs
    cases hva : Own.evalArg ρ a with
    | none => simp [hva] at hvs
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hva, hvas] at hvs
      | some vs' =>
        simp only [hva, hvas, Option.some.injEq] at hvs
        subst hvs
        cases hfit with
        | cons hf1 hf2 =>
          simp only [Rt.NatCells.coerceArgsSat] at hrun
          obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
          cases oa with
          | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h2
          | some la =>
            obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
            cases ob with
            | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h4
            | some las' =>
              simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq, Option.some.injEq] at h4
              obtain ⟨rfl, rfl⟩ := h4
              obtain ⟨hg1, hl1, ho1⟩ :=
                mono_coerceAtSat_cells f R (ws.headD none) (sats.headD false) a h1 hl ho
              obtain ⟨hg2, -, -⟩ := mono_coerceArgsSat_cells f R ws.tail sats.tail as h3 hl1 ho1
              have hC1 : Ext C s1 := hg2.ext hC
              rcases coerceAtCtlSat_star (rest := rest) hF hH h1 hC1 hl ho hsup words
                  raws (hlive a List.mem_cons_self) himm hva hf1 inv with
                ⟨c1, ρ1, m1, b1, sl1, li1, w1, hstar1, hkeep1, hla1, hslot1, hrd1, hstep1⟩ |
                  hfail1
              · have hag1 : ∀ y, y < bound → ρ1[y]? = ρl[y]? :=
                  fun y hy => hkeep1 y (Nat.lt_of_lt_of_le hy hsup)
                have words1 := words.agree hag1
                have raws1 : RawWordsW (R.varWidth f) ρ ρ1 :=
                  raws.agree fun lookup _ => hag1 _ (words.dom lookup)
                rcases coerceCtlSat_star hF hH himm h3 hC hl1 ho1
                    (Nat.le_trans hsup hg1.fresh) words1 raws1
                    (fun b hb => hlive b (List.mem_cons_of_mem _ hb)) hvas hf2 hstep1.inv with
                  ⟨c2, ρ2, m2, b2, sl2, li2, wds, hstar2, hkeep2, hev2, hslots2, hrd2,
                    hstep2⟩ | ⟨c, s', hs, hf⟩
                · have hla2 : la.eval ρ2 = some w1 := by
                    rw [← hla1]
                    cases la with
                    | imm _ => rfl
                    | v z => exact hkeep2 z (hrd1 z rfl)
                  refine .inl ⟨c1 + c2, ρ2, m2, b2, sl2, li2, w1 :: wds,
                    hstar1.trans hstar2, fun y hy => (hkeep2 y
                      (Nat.lt_of_lt_of_le hy hg1.fresh)).trans (hkeep1 y hy),
                    by simp [Lir.evalArgs_cons, hla2, hev2],
                    .cons hslot1 hslots2, ?_,
                    hstep1.trans_same hstep2 (fun _ rc m b _ h => ⟨rc, m, b, h⟩)⟩
                  intro b hb
                  rcases List.mem_cons.mp hb with rfl | hb
                  · intro z hz
                    exact Nat.lt_of_lt_of_le (hrd1 z hz) hg2.fresh
                  · exact hrd2 b hb
                · exact .inr ⟨c1 + c, s', hstar1.trans hs, hf⟩
              · exact .inr hfail1

/-- **Operands coerced at a control transfer** (`Rt.NatCells.coerceArgs`), from a `SlowHeap`
state: the code reaches its end with the operands evaluating to the values' words at their
positions (`CellSlots`), keeping the registers below the starting `fresh` and the heap unchanged; or
it stops with heap exhaustion. -/
theorem coerceCtl_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {ok : Own.Body → Prop}
    {bound : Nat} {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env}
    {rest : List Lir.Frame}
    (himm : ∀ y u, R.immVar f y = true → ρ.get? y = some u → ImmVal u)
    {H : Own.Heap true} {ext : Nat → Nat} {base limit : Word} {regionBytes : Nat}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {las : List Lir.Arg}
    {vs : List Own.RVal} {st st' : St} {ρl : Lir.Env} {mem : Memory} {bump : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (hrun : (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : bound ≤ st.fresh)
    (words : CellWords addresses (OmitW (R.varWidth f) Fp) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl) (hlive : ∀ a ∈ as, LiveArg Fp a)
    (hvs : Own.evalArgs ρ as = some vs) (hfit : ArgsFit R f ws as vs)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists) :
    (∃ c ρl' mem' bump' slots' lists' wds,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
        c (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ Lir.evalArgs ρl' las = some wds ∧
      CellSlots addresses ws vs wds ∧ (∀ la ∈ las, ArgReads st'.fresh la) ∧
      SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes
        slots' lists') ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hsat := satVals_of_argsFit (H := H) hfit []
  simpa only [hsat] using coerceCtlSat_star hF hH himm
    (by rwa [coerceArgsSat_nil]) hC hl ho hsup words raws hlive hvs
    (argsFitSat_of_argsFit hfit []) inv

end IxCC.Cfg.Rc.Proof.Array.Cells
