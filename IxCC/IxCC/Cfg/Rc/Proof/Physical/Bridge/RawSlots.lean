import IxCC.Rt.Proof.Instr
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedBindings

/-!
# Values at raw and tagged positions

A flow into a parameter, a return or a copy carries a value to a position the lowering's tables
mark raw or tagged (`Rt.Lower.operandsAt`). `SlotVal` is its word there: the raw word of a
literal below `2^64` at a raw position, `valueWord` at a tagged one. The flow check
(`Cfg.Rc.Raw.argsFit`) gives every register argument its position's flag, so a register
argument's word is the one its own relation states.
-/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC IxCC.Rt IxCC.Rt.Rc.Procs
open IxCC.Rt.Lower (Tables)
open IxCC.Rt.Proof (Fused ListRel LiveArg ArgReads)

/-- A value's word at a raw or a tagged position. -/
def SlotVal (addresses : AddressMap) (raw : Bool) (v : Own.RVal) (w : Lir.Word) : Prop :=
  if raw then RawVal v w else valueWord addresses v = some w

theorem SlotVal.tagged {addresses : AddressMap} {v : Own.RVal} {w : Lir.Word} :
    SlotVal addresses false v w ↔ valueWord addresses v = some w := by
  simp [SlotVal]

theorem SlotVal.raw {addresses : AddressMap} {v : Own.RVal} {w : Lir.Word} :
    SlotVal addresses true v w ↔ RawVal v w := by
  simp [SlotVal]

/-- Values' words at positions with the given flags (a missing flag is `false`). -/
inductive SlotsRel (addresses : AddressMap) : List Bool → List Own.RVal → List Lir.Word → Prop
  | nil (rs : List Bool) : SlotsRel addresses rs [] []
  | cons {rs : List Bool} {v : Own.RVal} {vs : List Own.RVal} {w : Lir.Word} {ws : List Lir.Word} :
      SlotVal addresses (rs.headD false) v w → SlotsRel addresses rs.tail vs ws →
      SlotsRel addresses rs (v :: vs) (w :: ws)

theorem SlotsRel.length_eq {addresses : AddressMap} {rs : List Bool} {vs : List Own.RVal}
    {ws : List Lir.Word} (h : SlotsRel addresses rs vs ws) : vs.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- At tagged positions only, the relation is the tagged one. -/
theorem SlotsRel.of_tagged {addresses : AddressMap} :
    ∀ {rs : List Bool} {vs : List Own.RVal} {ws : List Lir.Word}, (∀ r ∈ rs, r = false) →
      ListRel (fun v w => valueWord addresses v = some w) vs ws → SlotsRel addresses rs vs ws
  | _, _, _, _, .nil => .nil _
  | rs, _, _, h, .cons hv tail => by
    have head : rs.headD false = false := by
      cases rs with
      | nil => rfl
      | cons r rs => exact h r (by simp)
    refine .cons (by rw [head]; exact SlotVal.tagged.2 hv) (SlotsRel.of_tagged (fun r hr => ?_) tail)
    cases rs with
    | nil => simp at hr
    | cons r' rs => exact h r (by simp_all)

theorem SlotsRel.to_tagged {addresses : AddressMap} :
    ∀ {rs : List Bool} {vs : List Own.RVal} {ws : List Lir.Word}, (∀ r ∈ rs, r = false) →
      SlotsRel addresses rs vs ws → ListRel (fun v w => valueWord addresses v = some w) vs ws
  | _, _, _, _, .nil _ => .nil
  | rs, _, _, h, .cons hv tail => by
    have head : rs.headD false = false := by
      cases rs with
      | nil => rfl
      | cons r rs => exact h r (by simp)
    rw [head] at hv
    refine .cons (SlotVal.tagged.1 hv) (SlotsRel.to_tagged (fun r hr => ?_) tail)
    cases rs with
    | nil => simp at hr
    | cons r' rs => exact h r (by simp_all)

/-! ## Operands at positions -/

/-- **An operand at a position**: its lowered word is the value's word there. -/
theorem slot_operand_word {addresses : AddressMap} {T : Tables} {fn : Nat} {fd : Cfg.Fun}
    {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (related : FusedWords addresses (Omit T fn fd) bound source target)
    (raws : RawWords (T.rawVar fn) source target)
    {f : Fir.FunId} {r : Bool} {a : Fir.Arg} {operand : Lir.Arg} {value : Own.RVal}
    (lowered : Lower.operandAt f r a = .ok (some operand))
    (fits : Cfg.Rc.Raw.argFits (T.rawVar fn) r a = true) (live : LiveArg (Fused T fd) a)
    (evaluated : Own.evalArg source a = some value) :
    ∃ word, operand.eval target = some word ∧ SlotVal addresses r value word ∧ ArgReads bound operand := by
  cases r with
  | false =>
    have tagged : Lower.operand f a = .ok (some operand) := by
      rw [← Rt.Proof.operandAt_false]; exact lowered
    have live' : LiveArg (Omit T fn fd) a := by
      intro y equal omitted
      subst a
      rcases omitted with fused | raw
      · exact live y rfl fused
      · simp [Cfg.Rc.Raw.argFits, raw] at fits
    obtain ⟨word, hw, hv, hr⟩ := fused_operand_word related tagged live' evaluated
    exact ⟨word, hw, SlotVal.tagged.2 hv, hr⟩
  | true =>
    cases a with
    | var y =>
      simp only [Lower.operandAt, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at lowered
      subst operand
      simp only [Own.evalArg] at evaluated
      have raw : T.rawVar fn y = true := by simpa [Cfg.Rc.Raw.argFits] using fits
      obtain ⟨word, hw, hv⟩ := raws.word evaluated raw
      refine ⟨word, hw, SlotVal.raw.2 hv, ?_⟩
      intro y' equal
      cases equal
      exact related.dom evaluated
    | lit literal =>
      have rawLowered : Lower.rawOperand f (.lit literal) = .ok (some operand) := lowered
      cases literal with
      | nat n =>
        simp only [Own.evalArg, Option.some.injEq] at evaluated
        subst value
        by_cases small : n < 2 ^ 64
        · simp only [Lower.rawOperand, small, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
            Option.some.injEq] at rawLowered
          subst operand
          exact ⟨UInt64.ofNat n, rfl, SlotVal.raw.2 ⟨small, rfl⟩, ArgReads.imm _ _⟩
        · simp [Lower.rawOperand, small, pure, Except.pure] at rawLowered
      | str s => simp [Lower.rawOperand, throw, throwThe, MonadExceptOf.throw] at rawLowered
    | erased =>
      have rawLowered : Lower.rawOperand f .erased = .ok (some operand) := lowered
      simp [Lower.rawOperand, pure, Except.pure] at rawLowered

/-- **Operands at positions.** -/
theorem slot_operands_words {addresses : AddressMap} {T : Tables} {fn : Nat} {fd : Cfg.Fun}
    {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (related : FusedWords addresses (Omit T fn fd) bound source target)
    (raws : RawWords (T.rawVar fn) source target) {f : Fir.FunId} :
    ∀ {rs : List Bool} {args : List Fir.Arg} {operands : List Lir.Arg},
      Lower.operandsAt f rs args = .ok (some operands) →
      Cfg.Rc.Raw.argsFit (T.rawVar fn) rs args = true → (∀ a ∈ args, LiveArg (Fused T fd) a) →
      ∀ {values : List Own.RVal}, Own.evalArgs source args = some values →
      ∃ words, Lir.evalArgs target operands = some words ∧ SlotsRel addresses rs values words ∧
        ∀ operand ∈ operands, ArgReads bound operand
  | rs, [], operands, lowered, _, _, values, evaluated => by
    simp only [Lower.operandsAt, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at lowered
    subst operands
    simp only [Own.evalArgs, Option.some.injEq] at evaluated
    subst values
    exact ⟨[], rfl, .nil _, by simp⟩
  | rs, a :: args, operands, lowered, fits, live, values, evaluated => by
    simp only [Cfg.Rc.Raw.argsFit, Bool.and_eq_true] at fits
    rw [Lower.operandsAt.eq_2] at lowered
    generalize hhead : Lower.operandAt f (rs.headD false) a = first at lowered
    generalize hrest : Lower.operandsAt f rs.tail args = rest at lowered
    simp only [bind, Except.bind] at lowered
    cases first with
    | error e => cases lowered
    | ok oa =>
      cases rest with
      | error e => cases lowered
      | ok oas =>
        simp only [pure, Except.pure, Except.ok.injEq] at lowered
        cases oa with
        | none => simp at lowered
        | some operand =>
          cases oas with
          | none => simp at lowered
          | some tail =>
            simp only [Option.some.injEq] at lowered
            subst operands
            simp only [Own.evalArgs] at evaluated
            cases hva : Own.evalArg source a with
            | none => simp [hva] at evaluated
            | some value =>
              cases hvas : Own.evalArgs source args with
              | none => simp [hva, hvas] at evaluated
              | some vs =>
                simp only [hva, hvas, Option.some.injEq] at evaluated
                subst values
                obtain ⟨word, hw, hv, hr⟩ := slot_operand_word related raws hhead fits.1
                  (live a (by simp)) hva
                obtain ⟨words, hws, hvs, hrs⟩ := slot_operands_words related raws hrest fits.2
                  (fun a' member => live a' (by simp [member])) hvas
                refine ⟨word :: words, by simp [hw, hws], .cons hv hvs, ?_⟩
                intro operand' member
                rcases List.mem_cons.mp member with rfl | member
                · exact hr
                · exact hrs operand' member

/-! ## Binding parameters at positions -/

/-- A raw register bound to its word: the tagged relation, which omits it, is unchanged. -/
theorem FusedWords.bind_raw {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {source : Own.Env} {target : Lir.Env} (related : FusedWords addresses D bound source target)
    {x : Nat} (real : x < bound) (omitted : D x) (value : Own.RVal) (word : Lir.Word) :
    FusedWords addresses D bound (source.insert x value) (target.insert x word) := by
  refine (related.bind_omitted real omitted value).agree ?_
  intro y v lookup live
  have ne : y ≠ x := fun e => live (e ▸ omitted)
  exact Lir.env_insert_ne _ _ (Ne.symm ne)

/-- **Parameters bound at their positions.** The flags are the parameters' own raw flags, so
each raw parameter is omitted from the tagged relation and held by the raw one. -/
theorem slots_bindParams {addresses : AddressMap} {T : Tables} {fn : Nat} {fd : Cfg.Fun}
    {bound : Nat} :
    ∀ {params : List Nat} {values : List Own.RVal} {words : List Lir.Word}
      {source : Own.Env} {target : Lir.Env},
      FusedWords addresses (Omit T fn fd) bound source target →
      RawWords (T.rawVar fn) source target →
      SlotsRel addresses (params.map (T.rawVar fn)) values words →
      params.length = values.length → (∀ x ∈ params, x < bound) →
      ∃ after, Lir.bindParams target params words = some after ∧
        FusedWords addresses (Omit T fn fd) bound (Own.bindAll source params values) after ∧
        RawWords (T.rawVar fn) (Own.bindAll source params values) after
  | [], [], [], _, _, related, raws, _, _, _ => ⟨_, rfl, related, raws⟩
  | x :: params, value :: values, word :: words, source, target, related, raws, .cons hv tail,
      length, real => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at length
    have hx : x < bound := real x (by simp)
    simp only [List.map_cons, List.headD_cons] at hv
    have step : FusedWords addresses (Omit T fn fd) bound (source.insert x value) (target.insert x word) ∧
        RawWords (T.rawVar fn) (source.insert x value) (target.insert x word) := by
      have same : ∀ y, y < bound → y ≠ x → (target.insert x word)[y]? = target[y]? :=
        fun y _ ne => Lir.env_insert_ne _ _ (Ne.symm ne)
      cases flag : T.rawVar fn x with
      | false =>
        rw [flag] at hv
        exact ⟨related.bind hx (SlotVal.tagged.1 hv),
          raws.insert_tagged related.dom flag value same⟩
      | true =>
        rw [flag] at hv
        exact ⟨related.bind_raw hx (.inr flag) value word,
          raws.insert_raw related.dom (SlotVal.raw.1 hv) (Lir.env_insert_self ..) same⟩
    obtain ⟨after, binding, words', raws'⟩ := slots_bindParams step.1 step.2
      (by simpa using tail) length (fun y member => real y (by simp [member]))
    exact ⟨after, binding, words', raws'⟩
  | [], _ :: _, _, _, _, _, _, _, length, _ => by simp at length
  | _ :: _, [], _, _, _, _, _, _, length, _ => by simp at length
  | _ :: _, _ :: _, [], _, _, _, _, hrel, _, _ => by cases hrel

end IxCC.Cfg.Rc.Proof.Physical.Bridge

namespace IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC IxCC.Rt.Rc.Procs
open IxCC.Rt.Lower (Tables)

/-- `slots_bindParams` at an already selected binding. -/
theorem slots_boundParams {addresses : AddressMap} {T : Tables} {fn : Nat} {fd : Cfg.Fun}
    {bound : Nat} {params : List Nat} {values : List Own.RVal} {words : List Lir.Word}
    {source : Own.Env} {target after : Lir.Env}
    (related : FusedWords addresses (Omit T fn fd) bound source target)
    (raws : RawWords (T.rawVar fn) source target)
    (represented : SlotsRel addresses (params.map (T.rawVar fn)) values words)
    (length : params.length = values.length) (real : ∀ x ∈ params, x < bound)
    (binding : Lir.bindParams target params words = some after) :
    FusedWords addresses (Omit T fn fd) bound (Own.bindAll source params values) after ∧
      RawWords (T.rawVar fn) (Own.bindAll source params values) after := by
  obtain ⟨actual, actualBinding, w, r⟩ := slots_bindParams related raws represented length real
  have equal : actual = after := Option.some.inj (actualBinding.symm.trans binding)
  subst equal
  exact ⟨w, r⟩

end IxCC.Cfg.Rc.Proof.Physical.Bridge

namespace IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Lower (Tables)
open IxCC.Rt.Proof (Fused LiveArg)

/-- An argument at a tagged position that the fusion analysis keeps is kept by the tagged
relation over the omitted registers. -/
theorem live_omit {T : Tables} {fn : Nat} {fd : Cfg.Fun} {a : Fir.Arg}
    (live : LiveArg (Fused T fd) a) (fits : Cfg.Rc.Raw.argFits (T.rawVar fn) false a = true) :
    LiveArg (Omit T fn fd) a := by
  intro y equal omitted
  subst a
  rcases omitted with fused | raw
  · exact live y rfl fused
  · simp [Cfg.Rc.Raw.argFits, raw] at fits

/-- Registers no instruction or terminator of the function reads raw. -/
theorem live_omit_of_noRaw {T : Tables} {fn : Nat} {fd : Cfg.Fun} {a : Fir.Arg}
    (live : LiveArg (Fused T fd) a) (noRaw : ∀ y, T.rawVar fn y = false) :
    LiveArg (Omit T fn fd) a := by
  intro y equal omitted
  rcases omitted with fused | raw
  · exact live y equal fused
  · rw [noRaw] at raw; cases raw

end IxCC.Cfg.Rc.Proof.Physical.Bridge

/-! ## Width-parametric operand coercion and raw delivery (`LowerRaw`) -/

namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW

open IxCC IxCC.Rt IxCC.Rt.Rc.Procs IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

/-! ### Value-side fitting predicates (`WantFit` / `WantsFit`) -/

/-- Value-side fitting condition for coercing `v` into a slot of layout `want`: no constraint
for a tagged slot (`none`); a `Nat` literal for a raw slot (`some sw`), below `sw.size` when the
slot is narrower than 64 bits. A 64-bit slot holds any natural, so its bound `n < 2^64` is not
promised here: the lowering establishes it when it writes the slot (an overflow-checked
operation, an untagged immediate, a raw word) or fails with `natOverflow`. -/
def WantFit (w : Option Src.Width) (v : Own.RVal) : Prop :=
  match w with
  | none => True
  | some sw => ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size)

/-- A `WantFit` bound at width `sw` from any proof that `n` is below `2^64`. -/
theorem WantFit.lt_size {sw : Src.Width} {n : Nat} (hfit : sw ≠ .w64 → n < sw.size)
    (h64 : n < 2 ^ 64) : n < sw.size := by
  by_cases hsw : sw = .w64
  · subst hsw; simpa [Src.Width.size, Src.Width.bits] using h64
  · exact hfit hsw

/-- A `WantFit` bound at width `sw` from the number's 64-bit word. -/
theorem WantFit.lt_size_of_toNat {sw : Src.Width} {n : Nat} {r : Word}
    (hfit : sw ≠ .w64 → n < sw.size) (h : r.toNat = n) : n < sw.size :=
  WantFit.lt_size hfit (h ▸ r.toNat_lt)

theorem WantFit.of_lt {sw : Src.Width} {n : Nat} (h : n < sw.size) :
    WantFit (some sw) (.lit (.nat n)) :=
  ⟨n, rfl, fun _ => h⟩

theorem WantFit.of_valOk {cert : Fir.Shape.ShapeCert} {enc : Fir.Shape.ArrEnc} {H : Own.Heap}
    {fuel : Nat} {sw : Src.Width} {v : Own.RVal} {fv : Fir.Val}
    (htf : Own.toFir H fuel v = some fv)
    (hok : Fir.Shape.ValOk cert enc (.natLt sw.size) fv) :
    WantFit (some sw) v := by
  obtain ⟨word, hw⟩ := RawValW.of_valOk htf hok
  obtain ⟨n, rfl, lt, _⟩ := hw.lit
  exact WantFit.of_lt lt

/-- List lifting of `WantFit` (missing widths default to tagged `none`). -/
inductive WantsFit : List (Option Src.Width) → List Own.RVal → Prop
  | nil (ws : List (Option Src.Width)) : WantsFit ws []
  | cons {ws : List (Option Src.Width)} {v : Own.RVal} {vs : List Own.RVal} :
      WantFit (ws.headD none) v → WantsFit ws.tail vs → WantsFit ws (v :: vs)

theorem WantsFit.of_tagged :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal},
      (∀ w ∈ ws, w = none) → WantsFit ws vs
  | ws, [], _ => .nil ws
  | ws, v :: vs, hall => by
    have hhead : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws => exact hall w (by simp)
    refine .cons (by rw [hhead]; trivial) (WantsFit.of_tagged fun w hw => ?_)
    cases ws with
    | nil => simp at hw
    | cons w' ws => exact hall w (by simp_all)

/-! ### Monotonicity of `LowerRaw` coercion and delivery helpers -/

theorem mono_toRaw (f : Fir.FunId) (R : LowerRaw.RawTables) (a : Fir.Arg) :
    Mono (LowerRaw.toRaw f R a) := by
  cases a with
  | var y =>
    simp only [LowerRaw.toRaw]
    split
    · exact Mono.pure' _
    · unfold bin temp assign
      exact Mono.bind' (Mono.bind' Mono.freshReg' fun _ =>
        Mono.bind' (Mono.emit' _) fun _ => Mono.pure' _) fun _ => Mono.pure' _
  | lit l =>
    cases l with
    | nat n => simp only [LowerRaw.toRaw]; exact Mono.pure' _
    | str s => simp only [LowerRaw.toRaw]; exact Mono.throw' _
  | erased => simp only [LowerRaw.toRaw]; exact Mono.pure' _

theorem mono_toTagged (f : Fir.FunId) (R : LowerRaw.RawTables) (a : Fir.Arg) :
    Mono (LowerRaw.toTagged f R a) := by
  cases a with
  | var y =>
    simp only [LowerRaw.toTagged]
    split
    · exact Mono.pure' _
    · exact Mono.bind' Mono.freshReg' fun t =>
        Mono.bind' (Mono.checked64' t (.v y)) fun _ => Mono.pure' _
    · unfold temp assign
      exact Mono.bind' (Mono.bind' Mono.freshReg' fun _ =>
        Mono.bind' (Mono.emit' _) fun _ => Mono.pure' _) fun _ => Mono.pure' _
  | lit l => simp only [LowerRaw.toTagged]; exact Mono.lift' _
  | erased => simp only [LowerRaw.toTagged]; exact Mono.lift' _

theorem mono_coerceAt (f : Fir.FunId) (R : LowerRaw.RawTables) (want : Option Src.Width)
    (a : Fir.Arg) : Mono (LowerRaw.coerceAt f R want a) := by
  cases want with
  | none => exact mono_toTagged f R a
  | some _ => exact mono_toRaw f R a

theorem mono_coerceArgs (f : Fir.FunId) (R : LowerRaw.RawTables) :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg), Mono (LowerRaw.coerceArgs f R ws as)
  | _, [] => Mono.pure' _
  | ws, a :: as => by
    simp only [LowerRaw.coerceArgs]
    refine Mono.bind' (mono_coerceAt f R (ws.headD none) a) fun o => ?_
    cases o with
    | none => exact Mono.pure' _
    | some la =>
      refine Mono.bind' (mono_coerceArgs f R ws.tail as) fun o' => ?_
      cases o' with
      | none => exact Mono.pure' _
      | some las => exact Mono.pure' _

theorem mono_deliverRaw (x : Lir.VReg) (want : Option Src.Width) (srcW : Src.Width)
    (r : Lir.Arg) : Mono (LowerRaw.deliverRaw x want srcW r) := by
  cases want with
  | some _ => unfold LowerRaw.deliverRaw assign; exact Mono.emit' _
  | none =>
    simp only [LowerRaw.deliverRaw]
    split
    · exact Mono.checked64' x r
    · unfold assign; exact Mono.emit' _

theorem withCoercedArgs_run {f : Fir.FunId} {R : LowerRaw.RawTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St} {b : Bool}
    (h : (LowerRaw.withCoercedArgs f R ws as k).run st = .ok (b, st')) :
    (∃ las st₁, (LowerRaw.coerceArgs f R ws as).run st = .ok (some las, st₁) ∧
      b = true ∧ (k las).run st₁ = .ok ((), st')) ∨
    (∃ st₁, (LowerRaw.coerceArgs f R ws as).run st = .ok (none, st₁) ∧
      b = false ∧ st' = closeSt st₁ (.fail .natOverflow)) := by
  unfold LowerRaw.withCoercedArgs at h
  obtain ⟨o, st₁, hco, hrest⟩ := run_bind h
  cases o with
  | none =>
    obtain ⟨⟨⟩, st₂, hcl, hpure⟩ := run_bind hrest
    rw [close_run] at hcl
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcl
    subst hcl
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
    exact .inr ⟨st₁, hco, hpure.1.symm, hpure.2.symm⟩
  | some las =>
    obtain ⟨⟨⟩, st₂, hk, hpure⟩ := run_bind hrest
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    exact .inl ⟨las, st₁, hco, rfl, hk⟩

/-! ### Retagging and `checked64` with explicit 0 clock steps -/

theorem retag_eval {ρl : Lir.Env} {mem : X86.Memory} {ctx : Word} {r : Lir.Arg} {u : Word}
    (hr : r.eval ρl = some u) :
    (Lower.retag r).eval ρl mem ctx = some (u + u + 1) := by
  cases r with
  | imm w =>
    simp only [Lir.Arg.eval_imm, Option.some.injEq] at hr
    subst hr
    simp only [Lower.retag, Lir.Rhs.eval, Lir.Arg.eval_imm, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    have hw := word_lt w
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]
    simp only [UInt64.toNat_one, show (2 : Word).toNat = 2 from rfl]
    omega
  | v q =>
    simp only [Lir.Arg.eval_v] at hr
    simp [Lower.retag, Lir.Rhs.eval, Lir.Addr.eval, hr]

theorem checked64_state (x : Nat) (r : Lir.Arg) (st : St) :
    (Lower.checked64 x r).run st = .ok ((), CheckSt st .natOverflow [] [.assign x (retag r)]
      (.br .ugt r (.imm 0x7fffffffffffffff) (loc st.next) (loc (st.next + 1))) st.fresh) :=
  rfl

/-- Executing `Lower.checked64 x r` on any `r : Lir.Arg` evaluating to `u` with `u.toNat = n`:
takes **0 clock steps** to retag `u` into `x` when `n < 2^63`, or fails with `.resource .natOverflow`
when `2^63 ≤ n`. -/
theorem checked64_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {r : Lir.Arg}
    (hrun : (Lower.checked64 x r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {u : Word} {n : Nat}
    (hr : r.eval ρl = some u) (hu : u.toNat = n) :
    (∃ ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      natWord n = some w ∧ ρl'[x]? = some w ∧
      ∀ y, y ≠ x → ρl'[y]? = ρl[y]?) ∨
    (2 ^ 63 ≤ n ∧ Sem.Fails (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)) := by
  rw [checked64_state] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, hbad, ⟨cbk, post, hcb, hcp, hcbody⟩⟩ :=
    check_code hH hC hl ho
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hcur : st.cur < st.next := hl.cur
  cases hz : Lir.Cond.holds .ugt .w64 u 0x7fffffffffffffff with
  | false =>
    have hle : ¬ u > 0x7fffffffffffffff := by
      intro hgt; simp [Lir.Cond.holds, hgt] at hz
    have hw := (wide_word hu).1 hle
    have hx2 : Lir.execList ρl mem ctx [Lir.Stmt.assign x (retag r)] =
        some (ρl.insert x (u + u + 1), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, retag_eval hr]
    have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := u) (vb := 0x7fffffffffffffff)
      hF hlb hpos hterm.symm hr rfl (by simp [hz]) rfl hcb (by simp [hcp, Lir.bindParams])
    have hfwd : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h2
    have hstar2 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρl rest) :=
      Lir.star_of_step h2
    have h3 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := post)
      hF hcb (by simpa using hcbody) (by simp [Lir.Stmt.isCall]) hx2
    have hstar3 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 1))
          [Lir.Stmt.assign x (retag r)].reverse.length (ρl.insert x (u + u + 1)) rest) := by
      simpa using h3
    refine .inl ⟨ρl.insert x (u + u + 1), u + u + 1, hstar2.trans hstar3, hw,
      Lir.env_insert_self .., fun y hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  | true =>
    have hgt : u > 0x7fffffffffffffff := by
      simpa [Lir.Cond.holds] using hz
    have hge : 2 ^ 63 ≤ n := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hu] at hgt
      rw [show (UInt64.toNat 0x7fffffffffffffff) = 2 ^ 63 - 1 from rfl] at hgt
      omega
    have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := u) (vb := 0x7fffffffffffffff)
      hF hlb hpos hterm.symm hr rfl (by simp [hz]) rfl hbad rfl
    have h3 := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl) hF hbad rfl rfl
    exact .inr ⟨hge, Lir.fails_of_star (Lir.star_of_step h2) h3⟩

/-! ### `toRaw_run` -/

theorem toRaw_none {f : Fir.FunId} {R : LowerRaw.RawTables} {a : Fir.Arg} {st st' : St}
    (hrun : (LowerRaw.toRaw f R a).run st = .ok (none, st')) : st' = st := by
  cases a with
  | var y =>
    simp only [LowerRaw.toRaw] at hrun
    split at hrun
    · simp [StateT.run, pure, StateT.pure, Except.pure] at hrun
    · obtain ⟨_, _, _, hp⟩ := run_bind hrun
      simp [StateT.run, pure, StateT.pure, Except.pure] at hp
  | lit l =>
    cases l with
    | nat n =>
      simp only [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      exact hrun.2.symm
    | str s =>
      simp [LowerRaw.toRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run,
        bind, Except.bind] at hrun
  | erased =>
    simp only [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    exact hrun.2.symm

/-- **Straight-line execution of `LowerRaw.toRaw f R a`**: when `toRaw` succeeds with `some la`,
it emits 0 or 1 straight-line shift statement that evaluates `la` to `UInt64.ofNat n` (with
`n < 2^64`) on any `a` evaluating to `.lit (.nat n)` under `FusedWords` + `RawWordsW`. -/
theorem toRaw_run {f : Fir.FunId} {R : LowerRaw.RawTables} {a : Fir.Arg} {la : Lir.Arg}
    {st st' : St} (hrun : (LowerRaw.toRaw f R a).run st = .ok (some la, st')) :
    ∃ ss, st' = { st with acc := ss.reverse ++ st.acc, fresh := st'.fresh } ∧
      st.fresh ≤ st'.fresh ∧ (∀ s ∈ ss, s.isCall = false) ∧
      ∀ {addresses : AddressMap} {Fp : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
        {mem : X86.Memory} {ctx : Word} {n : Nat},
        sup ≤ st.fresh →
        FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl →
        RawWordsW (R.varWidth f) ρ ρl →
        LiveArg Fp a →
        Own.evalArg ρ a = some (.lit (.nat n)) →
        ∃ ρl' w, Lir.execList ρl mem ctx ss = some (ρl', mem) ∧
          (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
          la.eval ρl' = some w ∧ n < 2 ^ 64 ∧ w = UInt64.ofNat n ∧ ArgReads st'.fresh la := by
  cases a with
  | var y =>
    simp only [LowerRaw.toRaw] at hrun
    cases hw : R.varWidth f y with
    | some sw =>
      simp only [hw, Option.isSome_some, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨[], by cases st; rfl, Nat.le_refl _, by simp, ?_⟩
      intro addresses Fp sup ρ ρl mem ctx n hsup words raws _ heval
      obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
      obtain ⟨lt, rfl⟩ := hraw
      refine ⟨ρl, UInt64.ofNat n, rfl, fun _ _ => rfl, hreg,
        Nat.lt_of_lt_of_le lt (width_size_le_u64 sw), rfl, ?_⟩
      intro y' eq; cases eq; exact Nat.lt_of_lt_of_le (words.dom heval) hsup
    | none =>
      simp only [hw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrun
      have hstep : (do pure (some (← bin .shr (.v y) (.imm 1))) : M (Option Lir.Arg)).run st =
          .ok (some (.v st.fresh),
            { st with
              fresh := st.fresh + 1
              acc := Lir.Stmt.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1)) :: st.acc }) := rfl
      rw [hstep] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨[.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))], by simp, Nat.le_succ _,
        by simp [Lir.Stmt.isCall], ?_⟩
      intro addresses Fp sup ρ ρl mem ctx n hsup words _ hlive heval
      have hnotOm : ¬ OmitW (R.varWidth f) Fp y := by
        rintro (hf | hr)
        · exact hlive y rfl hf
        · simp [hw] at hr
      obtain ⟨tw, htw, hreg⟩ := words.word heval hnotOm
      have hnat : natWord n = some tw := htw
      have hlt63 : n < 2 ^ 63 := natWord_lt hnat
      have huntag : (tw >>> 1).toNat = n := untag_toNat hnat
      have hweq : tw >>> 1 = UInt64.ofNat n := by
        apply UInt64.toNat_inj.mp
        rw [huntag, toNat_ofNat_lt (by omega)]
      refine ⟨ρl.insert st.fresh (tw >>> 1), tw >>> 1, by simp [lir_eval, hreg],
        fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz),
        by simp, by omega, hweq, ?_⟩
      intro z eq; cases eq; exact Nat.lt_succ_self _
  | lit l =>
    cases l with
    | nat m =>
      simp only [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      by_cases hlt : m < 2 ^ 64
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨[], by cases st; rfl, Nat.le_refl _, by simp, ?_⟩
        intro addresses Fp sup ρ ρl mem ctx n _ _ _ _ heval
        simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at heval
        subst heval
        exact ⟨ρl, UInt64.ofNat m, rfl, fun _ _ => rfl, rfl, hlt, rfl, ArgReads.imm _ _⟩
      · simp [hlt] at hrun
    | str s =>
      simp [LowerRaw.toRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run,
        bind, Except.bind] at hrun
  | erased =>
    simp [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure] at hrun

/-- Lift `toRaw_run` to a 0-clock-step `Lir.semStep` trace. -/
theorem toRaw_star {f : Fir.FunId} {R : LowerRaw.RawTables} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (LowerRaw.toRaw f R a).run st = .ok (some la, st'))
    (hC : Ext C st') (ho : Open st) (hsup : sup ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {n : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : LiveArg Fp a)
    (heval : Own.evalArg ρ a = some (.lit (.nat n))) :
    ∃ ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      la.eval ρl' = some w ∧ n < 2 ^ 64 ∧ w = UInt64.ofNat n ∧ ArgReads st'.fresh la := by
  obtain ⟨ss, hst', _, hnc, hsem⟩ := toRaw_run hrun
  obtain ⟨ρl', w, hexec, hkeep, hla, hlt, hw, hreads⟩ := hsem hsup words raws hlive heval
  have hC' : Ext C { st with acc := ss.reverse ++ st.acc, fresh := st'.fresh } := hst' ▸ hC
  have hstar := straight_star (rest := rest) hF hH hC' ho hnc hexec
  have hcur : st'.cur = st.cur := by rw [hst']
  have hacc : st'.acc = ss.reverse ++ st.acc := by rw [hst']
  rw [hcur, hacc]
  exact ⟨ρl', w, hstar, hkeep, hla, hlt, hw, hreads⟩

/-! ### `toTagged_run` -/

theorem toTagged_none {f : Fir.FunId} {R : LowerRaw.RawTables} {a : Fir.Arg} {st st' : St}
    (hrun : (LowerRaw.toTagged f R a).run st = .ok (none, st')) : st' = st := by
  cases a with
  | var y =>
    simp only [LowerRaw.toTagged] at hrun
    split at hrun
    · simp [StateT.run, pure, StateT.pure, Except.pure] at hrun
    · obtain ⟨t, s₁, _, hrest⟩ := run_bind hrun
      obtain ⟨_, s₂, _, hp⟩ := run_bind hrest
      simp [StateT.run, pure, StateT.pure, Except.pure] at hp
    · obtain ⟨_, _, _, hp⟩ := run_bind hrun
      simp [StateT.run, pure, StateT.pure, Except.pure] at hp
  | lit l =>
    simp only [LowerRaw.toTagged, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
      bind, Except.bind] at hrun
    cases hop : Lower.operand f (.lit l) with
    | error e => simp [hop] at hrun
    | ok o =>
      simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact hrun.2.symm
  | erased =>
    simp [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM, monadLift,
      StateT.lift, bind, Except.bind, pure, Except.pure] at hrun

/-- **Execution of `LowerRaw.toTagged f R a`**: takes 0 clock steps to produce a tagged word
matching `valueWord addresses v` (using `retag` for narrow raw widths `w ≠ .w64`, and `checked64`
for `w = .w64`, failing with `.resource .natOverflow` when `n ≥ 2^63`). -/
theorem toTagged_run {f : Fir.FunId} {R : LowerRaw.RawTables} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (LowerRaw.toTagged f R a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {v : Own.RVal}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : LiveArg Fp a)
    (heval : Own.evalArg ρ a = some v) :
    (∃ ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      la.eval ρl' = some w ∧ valueWord addresses v = some w ∧ ArgReads st'.fresh la) ∨
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases a with
  | var y =>
    simp only [LowerRaw.toTagged] at hrun
    cases hw : R.varWidth f y with
    | none =>
      simp only [hw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hnotOm : ¬ OmitW (R.varWidth f) Fp y := by
        rintro (hf | hr)
        · exact hlive y rfl hf
        · simp [hw] at hr
      obtain ⟨w, hvw, hreg⟩ := words.word heval hnotOm
      refine .inl ⟨ρl, w, .refl _, fun _ _ => rfl, hreg, hvw, ?_⟩
      intro y' eq; cases eq; exact Nat.lt_of_lt_of_le (words.dom heval) hsup
    | some sw =>
      cases sw with
      | w64 =>
        simp only [hw] at hrun
        obtain ⟨t, st₁, hfr, hrest⟩ := run_bind hrun
        have hfr' : freshReg.run st = .ok (st.fresh, { st with fresh := st.fresh + 1 }) := rfl
        rw [hfr'] at hfr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        obtain ⟨⟨⟩, st₂, hchk, hpure⟩ := run_bind hrest
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at hpure
        obtain ⟨rfl, rfl⟩ := hpure
        obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
        obtain ⟨n, rfl, lt, rfl⟩ := hraw.lit
        have htoNat : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt lt
        have hl₁ : Labels { st with fresh := st.fresh + 1 } := labels_acc [] _ hl
        have ho₁ : Open { st with fresh := st.fresh + 1 } := open_acc [] _ ho
        rcases checked64_star hF hH hchk hC hl₁ ho₁ (r := .v y) (ρl := ρl) (mem := mem)
            (rest := rest) hreg htoNat with ⟨ρl', w, hstar, hnat, hρt, hkeep⟩ | ⟨_, hfail⟩
        · have hgrow := (Mono.checked64' st.fresh (.v y) hchk hl₁ ho₁).1.fresh
          refine .inl ⟨ρl', w, hstar, fun z hz => hkeep z (Nat.ne_of_lt hz), hρt, hnat, ?_⟩
          intro z eq; cases eq
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgrow
        · exact .inr hfail
      | w8 | w16 | w32 =>
        rename_i _
        all_goals
          simp only [hw] at hrun
          have hstep : (do pure (some (← temp (retag (.v y)))) : M (Option Lir.Arg)).run st =
              .ok (some (.v st.fresh),
                { st with
                  fresh := st.fresh + 1
                  acc := Lir.Stmt.assign st.fresh (retag (.v y)) :: st.acc }) := rfl
          rw [hstep] at hrun
          simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
          have hretag := hraw.retag_add_lt64 (addresses := addresses) (by decide)
          have hexec : Lir.execList ρl mem ctx [.assign st.fresh (retag (.v y))] =
              some (ρl.insert st.fresh (word + word + 1), mem) := by
            simp [Lir.execList, Lir.Stmt.exec, retag_eval (r := .v y) hreg]
          have hstar := straight_star (rest := rest) (ss := [.assign st.fresh (retag (.v y))])
            (f' := st.fresh + 1) hF hH hC ho (by simp [Lir.Stmt.isCall]) hexec
          refine .inl ⟨ρl.insert st.fresh (word + word + 1), word + word + 1, hstar,
            fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz),
            Lir.env_insert_self .., hretag.1, ?_⟩
          intro z eq; cases eq; exact Nat.lt_succ_self _
  | lit l =>
    simp only [LowerRaw.toTagged, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
      bind, Except.bind] at hrun
    cases hop : Lower.operand f (.lit l) with
    | error e => simp [hop] at hrun
    | ok o =>
      simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hlive' : LiveArg (OmitW (R.varWidth f) Fp) (.lit l) := fun _ h => by cases h
      obtain ⟨w, hlw, hvw, hreads⟩ := fused_operand_word words hop hlive' heval
      refine .inl ⟨ρl, w, .refl _, fun _ _ => rfl, hlw, hvw, ?_⟩
      intro y eq; exact Nat.lt_of_lt_of_le (hreads y eq) hsup
  | erased =>
    simp only [LowerRaw.toTagged, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
      bind, Except.bind] at hrun
    cases hop : Lower.operand f .erased with
    | error e => simp [hop] at hrun
    | ok o =>
      simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hlive' : LiveArg (OmitW (R.varWidth f) Fp) .erased := fun _ h => by cases h
      obtain ⟨w, hlw, hvw, hreads⟩ := fused_operand_word words hop hlive' heval
      refine .inl ⟨ρl, w, .refl _, fun _ _ => rfl, hlw, hvw, ?_⟩
      intro y eq; exact Nat.lt_of_lt_of_le (hreads y eq) hsup

/-! ### `coerceAt_run`, `coerceArgs_run`, and `withCoercedArgs_fails` -/

theorem coerceAt_none {f : Fir.FunId} {R : LowerRaw.RawTables} {want : Option Src.Width}
    {a : Fir.Arg} {st st' : St} (hrun : (LowerRaw.coerceAt f R want a).run st = .ok (none, st')) :
    st' = st := by
  cases want with
  | none => exact toTagged_none hrun
  | some _ => exact toRaw_none hrun

/-- **Execution of `LowerRaw.coerceAt f R want a`**: takes 0 clock steps to yield an operand `la`
whose value satisfies `SlotValW addresses want v w` (or fails with `.resource .natOverflow`). -/
theorem coerceAt_run {f : Fir.FunId} {R : LowerRaw.RawTables} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {want : Option Src.Width} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (LowerRaw.coerceAt f R want a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {v : Own.RVal}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : LiveArg Fp a)
    (heval : Own.evalArg ρ a = some v)
    (hfit : WantFit want v) :
    (∃ ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      la.eval ρl' = some w ∧ SlotValW addresses want v w ∧ ArgReads st'.fresh la) ∨
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases want with
  | none =>
    exact toTagged_run hF hH hrun hC hl ho hsup words raws hlive heval
  | some sw =>
    obtain ⟨n, rfl, hlt⟩ := hfit
    obtain ⟨ρl', w, hstar, hkeep, hla, hlt64, rfl, hreads⟩ :=
      toRaw_star hF hH hrun hC ho hsup words raws hlive heval
    exact .inl ⟨ρl', UInt64.ofNat n, hstar, hkeep, hla, ⟨WantFit.lt_size hlt hlt64, rfl⟩, hreads⟩

/-- **Execution of `LowerRaw.coerceArgs f R ws as` when it succeeds**: takes 0 clock steps to
produce operands `las` evaluating to `words'` matching `SlotsRelW addresses ws vs words'`,
preserving all registers below `st.fresh`, or fails with `.resource .natOverflow`. -/
theorem coerceArgs_run {f : Fir.FunId} {R : LowerRaw.RawTables} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {las : List Lir.Arg} {st st' : St},
      (LowerRaw.coerceArgs f R ws as).run st = .ok (some las, st') →
      Ext C st' → Labels st → Open st → sup ≤ st.fresh →
      ∀ {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
        {mem : X86.Memory} {rest : List Lir.Frame} {vs : List Own.RVal},
        FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl →
        RawWordsW (R.varWidth f) ρ ρl →
        (∀ a ∈ as, LiveArg Fp a) →
        Own.evalArgs ρ as = some vs →
        WantsFit ws vs →
        (∃ ρl' ws',
          Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
            (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
          (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
          Lir.evalArgs ρl' las = some ws' ∧
          SlotsRelW addresses ws vs ws' ∧
          ∀ la ∈ las, ArgReads st'.fresh la) ∨
        Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
  | ws, [], las, st, st', hrun, _, _, _, _, addresses, Fp, ρ, ρl, mem, rest, vs, _, _, _, heval, _ => by
    simp only [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArgs, Option.some.injEq] at heval
    subst heval
    exact .inl ⟨ρl, [], .refl _, fun _ _ => rfl, rfl, .nil ws, by simp⟩
  | ws, a :: as, las, st, st', hrun, hC, hl, ho, hsup, addresses, Fp, ρ, ρl, mem, rest, vs,
      words, raws, hlive, heval, hfit => by
    simp only [LowerRaw.coerceArgs] at hrun
    obtain ⟨oa, st₁, h1, hrest⟩ := run_bind hrun
    cases oa with
    | none =>
      simp [StateT.run, pure, StateT.pure, Except.pure] at hrest
    | some la =>
      obtain ⟨oas, st₂, h2, hpure⟩ := run_bind hrest
      cases oas with
      | none =>
        simp [StateT.run, pure, StateT.pure, Except.pure] at hpure
      | some tail =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at hpure
        obtain ⟨rfl, rfl⟩ := hpure
        simp only [Own.evalArgs] at heval
        cases hva : Own.evalArg ρ a with
        | none => simp [hva] at heval
        | some v =>
          cases hvas : Own.evalArgs ρ as with
          | none => simp [hva, hvas] at heval
          | some vs' =>
            simp only [hva, hvas, Option.some.injEq] at heval
            subst heval
            cases hfit with
            | cons hfit1 hfit2 =>
              obtain ⟨hg1, hl1, ho1⟩ := mono_coerceAt f R (ws.headD none) a h1 hl ho
              obtain ⟨hg2, _, _⟩ := mono_coerceArgs f R ws.tail as h2 hl1 ho1
              have hC1 : Ext C st₁ := hg2.ext hC
              rcases coerceAt_run hF hH h1 hC1 hl ho hsup words raws (hlive a (by simp))
                  hva hfit1 with ⟨ρl₁, w, hstar1, hkeep1, hla, hslot, hreads1⟩ | hfail1
              · have words₁ : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl₁ :=
                  words.agree fun lookup _ => hkeep1 _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
                have raws₁ : RawWordsW (R.varWidth f) ρ ρl₁ :=
                  raws.agree fun lookup _ => hkeep1 _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
                rcases coerceArgs_run hF hH h2 hC hl1 ho1 (Nat.le_trans hsup hg1.fresh)
                    words₁ raws₁ (fun a' ha' => hlive a' (by simp [ha'])) hvas hfit2 with
                  ⟨ρl₂, ws', hstar2, hkeep2, htail, hslots, hreads2⟩ | hfail2
                · have hla₂ : la.eval ρl₂ = some w := by
                    rw [← hla]
                    cases la with
                    | imm _ => rfl
                    | v y => exact hkeep2 y (hreads1 y rfl)
                  refine .inl ⟨ρl₂, w :: ws', hstar1.trans hstar2,
                    fun y hy => (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh)).trans (hkeep1 y hy),
                    by simp [Lir.evalArgs_cons, hla₂, htail], .cons hslot hslots, ?_⟩
                  intro la' hla'
                  rcases List.mem_cons.mp hla' with rfl | hla'
                  · intro y eq; exact Nat.lt_of_lt_of_le (hreads1 y eq) hg2.fresh
                  · exact hreads2 la' hla'
                · obtain ⟨c, final, r, hrun2, hstuck⟩ := hfail2
                  exact .inr ⟨0 + c, final, r, hstar1.trans hrun2, hstuck⟩
              · exact .inr hfail1

/-- When `LowerRaw.coerceArgs` returns `none`, execution either reaches `(off + st'.cur, st'.acc.length)`
in 0 clock steps or already fails earlier with `.resource .natOverflow`. -/
theorem coerceArgs_run_none {f : Fir.FunId} {R : LowerRaw.RawTables} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {st st' : St},
      (LowerRaw.coerceArgs f R ws as).run st = .ok (none, st') →
      Ext C st' → Labels st → Open st → sup ≤ st.fresh →
      ∀ {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
        {mem : X86.Memory} {rest : List Lir.Frame} {vs : List Own.RVal},
        FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl →
        RawWordsW (R.varWidth f) ρ ρl →
        (∀ a ∈ as, LiveArg Fp a) →
        Own.evalArgs ρ as = some vs →
        WantsFit ws vs →
        (∃ ρl',
          Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
            (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
          ∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∨
        Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
  | _, [], st, st', hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure] at hrun
  | ws, a :: as, st, st', hrun, hC, hl, ho, hsup, addresses, Fp, ρ, ρl, mem, rest, vs,
      words, raws, hlive, heval, hfit => by
    simp only [LowerRaw.coerceArgs] at hrun
    obtain ⟨oa, st₁, h1, hrest⟩ := run_bind hrun
    cases oa with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        true_and] at hrest
      subst hrest
      have hst1 := coerceAt_none h1
      subst hst1
      exact .inl ⟨ρl, .refl _, fun _ _ => rfl⟩
    | some la =>
      obtain ⟨oas, st₂, h2, hpure⟩ := run_bind hrest
      cases oas with
      | some _ =>
        simp [StateT.run, pure, StateT.pure, Except.pure] at hpure
      | none =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          true_and] at hpure
        subst hpure
        simp only [Own.evalArgs] at heval
        cases hva : Own.evalArg ρ a with
        | none => simp [hva] at heval
        | some v =>
          cases hvas : Own.evalArgs ρ as with
          | none => simp [hva, hvas] at heval
          | some vs' =>
            simp only [hva, hvas, Option.some.injEq] at heval
            subst heval
            cases hfit with
            | cons hfit1 hfit2 =>
              obtain ⟨hg1, hl1, ho1⟩ := mono_coerceAt f R (ws.headD none) a h1 hl ho
              obtain ⟨hg2, _, _⟩ := mono_coerceArgs f R ws.tail as h2 hl1 ho1
              have hC1 : Ext C st₁ := hg2.ext hC
              rcases coerceAt_run hF hH h1 hC1 hl ho hsup words raws (hlive a (by simp))
                  hva hfit1 with ⟨ρl₁, _, hstar1, hkeep1, _, _, _⟩ | hfail1
              · have words₁ : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl₁ :=
                  words.agree fun lookup _ => hkeep1 _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
                have raws₁ : RawWordsW (R.varWidth f) ρ ρl₁ :=
                  raws.agree fun lookup _ => hkeep1 _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
                rcases coerceArgs_run_none hF hH h2 hC hl1 ho1 (Nat.le_trans hsup hg1.fresh)
                    words₁ raws₁ (fun a' ha' => hlive a' (by simp [ha'])) hvas hfit2 with
                  ⟨ρl₂, hstar2, hkeep2⟩ | hfail2
                · exact .inl ⟨ρl₂, hstar1.trans hstar2,
                    fun y hy => (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh)).trans (hkeep1 y hy)⟩
                · obtain ⟨c, final, r, hrun2, hstuck⟩ := hfail2
                  exact .inr ⟨0 + c, final, r, hstar1.trans hrun2, hstuck⟩
              · exact .inr hfail1

/-- When `LowerRaw.withCoercedArgs` returns `false`, LIR fails with `.resource .natOverflow`. -/
theorem withCoercedArgs_fails {f : Fir.FunId} {R : LowerRaw.RawTables} {lp : Lir.Program}
    {ctx : Word} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St} (hrun : (LowerRaw.withCoercedArgs f R ws as k).run st = .ok (false, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {vs : List Own.RVal}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : ∀ a ∈ as, LiveArg Fp a)
    (heval : Own.evalArgs ρ as = some vs)
    (hfit : WantsFit ws vs) :
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rcases withCoercedArgs_run hrun with ⟨_, _, _, hfalse, _⟩ | ⟨st₁, hco, _, rfl⟩
  · cases hfalse
  · obtain ⟨_, _, ho1⟩ := mono_coerceArgs f R ws as hco hl ho
    have hC1 : Ext C st₁ := (grows_close ho1 (.fail .natOverflow)).ext hC
    rcases coerceArgs_run_none hF hH hco hC1 hl ho hsup words raws hlive heval hfit with
      ⟨ρl₁, hstar, _⟩ | hfail
    · have hclosed : ClosedAt F off st₁ (.fail .natOverflow) :=
        closedAt_of hH (Grows.refl _) hC rfl
      have hfail1 := fails_closed hF hclosed mem ctx ρl₁ rest
      obtain ⟨c, final, r, hrun2, hstuck⟩ := hfail1
      exact ⟨0 + c, final, r, hstar.trans hrun2, hstuck⟩
    · exact hfail

/-! ### `deliverRaw_run` -/

/-- **Execution of `LowerRaw.deliverRaw x want srcW r`**: delivers a raw word `r` of width `srcW`
(value `n < srcW.size`) into register `x` matching `SlotValW addresses want (.lit (.nat n))` in
**0 clock steps**, or fails with `.resource .natOverflow` ONLY when `want = none`, `srcW = .w64`,
and `2^63 ≤ n`. -/
theorem deliverRaw_run {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {want : Option Src.Width} {srcW : Src.Width} {r : Lir.Arg}
    (hrun : (LowerRaw.deliverRaw x want srcW r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {addresses : AddressMap} {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {u : Word} {n : Nat}
    (hr : r.eval ρl = some u) (hu : u.toNat = n) (hn : n < srcW.size)
    (hfit : ∀ w', want = some w' → n < w'.size) :
    (∃ ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some w ∧ SlotValW addresses want (.lit (.nat n)) w ∧
      ∀ y, y ≠ x → ρl'[y]? = ρl[y]?) ∨
    (want = none ∧ srcW = .w64 ∧ 2 ^ 63 ≤ n ∧
      Sem.Fails (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)) := by
  cases want with
  | some w' =>
    simp only [LowerRaw.deliverRaw, assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    subst hrun
    have hexec : Lir.execList ρl mem ctx [.assign x (.arg r)] = some (ρl.insert x u, mem) := by
      simp [lir_eval, hr]
    have hstar := straight_star (rest := rest) (ss := [.assign x (.arg r)]) (f' := st.fresh)
      hF hH hC ho (by simp [Lir.Stmt.isCall]) hexec
    exact .inl ⟨ρl.insert x u, u, hstar, Lir.env_insert_self ..,
      RawValW.of_toNat hu (hfit w' rfl), fun y hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  | none =>
    cases srcW with
    | w64 =>
      simp only [LowerRaw.deliverRaw, beq_self_eq_true, ↓reduceIte] at hrun
      rcases checked64_star hF hH hrun hC hl ho hr hu with
        ⟨ρl', w, hstar, hnat, hρx, hkeep⟩ | ⟨hge, hfail⟩
      · exact .inl ⟨ρl', w, hstar, hρx, hnat, hkeep⟩
      · exact .inr ⟨rfl, rfl, hge, hfail⟩
    | w8 | w16 | w32 =>
      all_goals
        change (assign x (retag r)).run st = .ok ((), st') at hrun
        simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
        subst hrun
        have hexec : Lir.execList ρl mem ctx [.assign x (retag r)] =
            some (ρl.insert x (u + u + 1), mem) := by
          simp [Lir.execList, Lir.Stmt.exec, retag_eval hr]
        have hstar := straight_star (rest := rest) (ss := [.assign x (retag r)]) (f' := st.fresh)
          hF hH hC ho (by simp [Lir.Stmt.isCall]) hexec
        have hraw : RawValW _ (.lit (.nat n)) u := RawValW.of_toNat hu hn
        have hretag := (hraw.retag_add_lt64 (addresses := addresses) (by decide)).1
        exact .inl ⟨ρl.insert x (u + u + 1), u + u + 1, hstar, Lir.env_insert_self ..,
          hretag, fun y hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩

end IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
