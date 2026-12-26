import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarSwitch
import IxCC.Cfg.Rc.Proof.Physical.Bridge.DynamicTag
import IxCC.Rt.Proof.SwitchSim
import IxCC.Rt.Proof.StepTerm
import IxCC.Own.Plain.Proof.RhsShape
import IxCC.Sem.Bind
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Rt.Rc.Proof.NoNatCell

/-! # `LowerRaw` Control-Flow & Arbitrary-Nat Coercion Helpers (`RawControl.lean`)

Extends `CursorRaw` (from `RawLower.lean`) with:
* Width-erased `coerceArgs` lemmas (`coerceArgs_map_w64`, `coerceArgs_some_wantsFit64`,
  `coerceArgs_none_fails`) enabling `CursorRaw.step_word_any` (handles `WordOp.ofNat` on any
  `Nat`, including `≥ w.size` and `≥ 2^64`) and `CursorRaw.step_call_nat64` (handles `ArrOp`
  index/count/offset literals `≥ 2^64`).
* Terminal & control-flow simulation lemmas:
  - `CursorRaw.ret`
  - `CursorRaw.trap`
  - `CursorRaw.enter`
  - `CursorRaw.jump_step`
  - `CursorRaw.tail_step` (all 4 `(R.retWidth f, R.retWidth g)` cases!)
  - `switchRaw_nil_eq` / `fusedSwitchRaw_nil_eq` + `CursorRaw.switch_step` (both unfused
    `switchRaw` and fused `fusedEndRaw` over empty-arg switch edges!). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

/-! ## Section 1: Width-Erased `coerceArgs`, `CursorRaw.step_word_any`, and `CursorRaw.step_call_nat64` -/

private theorem run_bind_eq {α β : Type} {m : M α} {k : α → M β} {st st₁ : St} {a : α}
    (h : m.run st = .ok (a, st₁)) : (m >>= k).run st = (k a).run st₁ := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h ⊢
  rw [h]

private def toW64Opt : Option Src.Width → Option Src.Width
  | none => none
  | some _ => some .w64

theorem coerceAt_toW64Opt (f : Fir.FunId) (R : LowerRaw.RawTables) (w : Option Src.Width) (a : Fir.Arg) :
    LowerRaw.coerceAt f R (toW64Opt w) a = LowerRaw.coerceAt f R w a := by
  cases w <;> rfl

theorem coerceArgs_map_w64 (f : Fir.FunId) (R : LowerRaw.RawTables) :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg),
      LowerRaw.coerceArgs f R (ws.map toW64Opt) as = LowerRaw.coerceArgs f R ws as
  | _, [] => rfl
  | ws, a :: as => by
    simp only [LowerRaw.coerceArgs]
    have hh : (ws.map toW64Opt).headD none = toW64Opt (ws.headD none) := by
      cases ws <;> rfl
    have ht : (ws.map toW64Opt).tail = ws.tail.map toW64Opt := by
      cases ws <;> rfl
    rw [hh, ht, coerceAt_toW64Opt, coerceArgs_map_w64 f R ws.tail as]

/-- Predicate: every `some _` slot in `ws` has a natural literal value in `vs` (without requiring
any bit-width upper bound yet). -/
def WantsNat : List (Option Src.Width) → List Own.RVal → Prop
  | _, [] => True
  | ws, v :: vs =>
    (match ws.headD none with | none => True | some _ => ∃ n, v = .lit (.nat n)) ∧
    WantsNat ws.tail vs

theorem wantsNat_of_natArgs {ws : List (Option Src.Width)} :
    ∀ {vs : List Own.RVal} {ns : List Nat},
      Own.natArgs vs = some ns → WantsNat ws vs
  | [], _, _ => trivial
  | v :: vs, ns, hnat => by
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        simp only [Own.natArgs] at hnat
        cases hnt : Own.natArgs vs with
        | none => simp [hnt] at hnat
        | some ns' =>
          refine ⟨?_, wantsNat_of_natArgs hnt⟩
          cases ws.headD none <;> simp
      | str _ => simp [Own.natArgs] at hnat
    | ctor0 _ | loc _ | erased => simp [Own.natArgs] at hnat

/-- A `toRaw` coercion that returns `some la` on an evaluated `.lit (.nat n)` proves `n < 2^64`! -/
private theorem toRaw_some_lt64 {f : Fir.FunId} {R : LowerRaw.RawTables}
    {addresses : AddressMap} {Fp : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    {a : Fir.Arg} {n : Nat} {la : Lir.Arg} {st st' : St}
    (hrun : (LowerRaw.toRaw f R a).run st = .ok (some la, st'))
    (hlive : LiveArg Fp a) (ha : Own.evalArg ρ a = some (.lit (.nat n))) :
    n < 2 ^ 64 := by
  cases a with
  | var y =>
    cases hvy : R.varWidth f y with
    | some sw =>
      obtain ⟨_, _, hraw⟩ := raws.word ha hvy
      exact Nat.lt_of_lt_of_le hraw.1 (width_size_le_u64 sw)
    | none =>
      have hnot : ¬ OmitW (R.varWidth f) Fp y := by
        rintro (hf | hr)
        · exact hlive y rfl hf
        · simp [hvy] at hr
      obtain ⟨w, hvw, _⟩ := words.word ha hnot
      simp only [valueWord, Rt.natWord] at hvw
      split at hvw
      · rename_i hlt; unfold Rt.natLimit at hlt; omega
      · cases hvw
  | lit l =>
    cases l with
    | nat m =>
      simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at ha
      subst ha
      simp only [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      split at hrun
      · assumption
      · cases hrun.1
    | str _ => simp [Own.evalArg] at ha
  | erased => simp [Own.evalArg] at ha

/-- If `coerceArgs` succeeds (`some las`), then every `some _` slot in `ws` with a natural value
automatically fits in `some .w64` (`WantsFit (ws.map toW64Opt) vs`). -/
theorem coerceArgs_some_wantsFit64 {f : Fir.FunId} {R : LowerRaw.RawTables}
    {addresses : AddressMap} {Fp : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
      {las : List Lir.Arg} {st st' : St},
      (LowerRaw.coerceArgs f R ws as).run st = .ok (some las, st') →
      (∀ a ∈ as, LiveArg Fp a) →
      Own.evalArgs ρ as = some vs →
      WantsNat ws vs →
      WantsFit (ws.map toW64Opt) vs
  | ws, [], vs, _, _, _, _, _, hev, _ => by
    simp only [Own.evalArgs, Option.some.injEq] at hev
    subst hev
    exact .nil _
  | ws, a :: as, vs, las, st, st', hrun, hlive, hev, hwn => by
    simp only [Own.evalArgs] at hev
    cases ha : Own.evalArg ρ a with
    | none => simp [ha] at hev
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [ha, hvas] at hev
      | some vs' =>
        simp only [ha, hvas, Option.some.injEq] at hev
        subst hev
        simp only [LowerRaw.coerceArgs] at hrun
        obtain ⟨oa, st₁, h1, h2⟩ := run_bind hrun
        cases oa with
        | none =>
          simp [StateT.run, pure, StateT.pure, Except.pure] at h2
        | some la =>
          obtain ⟨oas, st₂, h3, h4⟩ := run_bind h2
          cases oas with
          | none =>
            simp [StateT.run, pure, StateT.pure, Except.pure] at h4
          | some las' =>
            have hh : (ws.map toW64Opt).headD none = toW64Opt (ws.headD none) := by
              cases ws <;> rfl
            have ht : (ws.map toW64Opt).tail = ws.tail.map toW64Opt := by
              cases ws <;> rfl
            refine .cons ?_ ?_
            · rw [hh]
              cases hw0 : ws.headD none with
              | none => trivial
              | some sw =>
                dsimp only [WantsNat] at hwn
                rw [hw0] at h1 hwn
                obtain ⟨n, rfl⟩ := hwn.1
                exact ⟨n, rfl, fun _ => toRaw_some_lt64 words raws h1 (hlive a (by simp)) ha⟩
            · rw [ht]
              exact coerceArgs_some_wantsFit64 words raws h3
                (fun b hb => hlive b (by simp [hb])) hvas hwn.2

/-- If `coerceArgs` returns `none` and `close (.fail .natOverflow)` follows, then under `WantsNat`
(no `< 2^64` bound required!), LIR reaches `Sem.Fails`! -/
theorem coerceArgs_none_fails {f : Fir.FunId} {R : LowerRaw.RawTables}
    {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {addresses : AddressMap} {Fp : Nat → Prop} {sup : Nat} {ρ : Own.Env}
    {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
      {st st₁ : St} {ρl : Lir.Env},
      (LowerRaw.coerceArgs f R ws as).run st = .ok (none, st₁) →
      Ext C (closeSt st₁ (.fail .natOverflow)) →
      Labels st → Open st → sup ≤ st.fresh →
      FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl →
      RawWordsW (R.varWidth f) ρ ρl →
      (∀ a ∈ as, LiveArg Fp a) →
      Own.evalArgs ρ as = some vs →
      WantsNat ws vs →
      Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
  | ws, [], _, _, _, _, hrun, _, _, _, _, _, _, _, _, _ => by
    simp [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure] at hrun
  | ws, a :: as, vs, st, st₁, ρl, hrun, hCE, hl, ho, hsup, words, raws, hlive, hev, hwn => by
    simp only [Own.evalArgs] at hev
    cases ha : Own.evalArg ρ a with
    | none => simp [ha] at hev
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [ha, hvas] at hev
      | some vs' =>
        simp only [ha, hvas, Option.some.injEq] at hev
        subst hev
        simp only [LowerRaw.coerceArgs] at hrun
        obtain ⟨oa, stA, h1, h2⟩ := run_bind hrun
        obtain ⟨hg1, hl1, ho1⟩ := mono_coerceAt f R (ws.headD none) a h1 hl ho
        cases oa with
        | none =>
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h2
          obtain ⟨-, rfl⟩ := h2
          have hstEq : stA = st := by
            cases hw0 : ws.headD none with
            | some sw => rw [hw0] at h1; exact toRaw_none h1
            | none =>
              rw [hw0] at h1
              simp only [LowerRaw.coerceAt, LowerRaw.toTagged] at h1
              cases a with
              | var y =>
                cases hvy : R.varWidth f y with
                | none =>
                  simp [hvy, StateT.run, pure, StateT.pure, Except.pure] at h1
                | some sw =>
                  cases sw with
                  | w64 =>
                    simp only [hvy] at h1
                    obtain ⟨_, _, _, h1'⟩ := run_bind h1
                    obtain ⟨_, _, _, h1''⟩ := run_bind h1'
                    simp [StateT.run, pure, StateT.pure, Except.pure] at h1''
                  | w8 | w16 | w32 =>
                    all_goals
                      simp [hvy, temp, assign, emit, freshReg, StateT.run, bind, StateT.bind,
                        pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
                        StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure] at h1
              | lit l =>
                simp only [StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, bind,
                  Except.bind] at h1
                cases hop : Lower.operand f (.lit l) with
                | error _ => simp [hop] at h1
                | ok o =>
                  simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  exact h1.2.symm
              | erased =>
                simp [Lower.operand, StateT.run, MonadLift.monadLift, liftM, monadLift,
                  StateT.lift, bind, Except.bind, pure, Except.pure] at h1
          subst hstEq
          exact fails_closed hF (closedAt_of hH (Grows.refl _) hCE rfl) mem ctx ρl rest
        | some la =>
          obtain ⟨oas, stB, h3, h4⟩ := run_bind h2
          cases oas with
          | some _ => simp [StateT.run, pure, StateT.pure, Except.pure] at h4
          | none =>
            simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h4
            obtain ⟨-, rfl⟩ := h4
            obtain ⟨hg2, _, ho2⟩ := mono_coerceArgs f R ws.tail as h3 hl1 ho1
            have hCA : Ext C stA := (hg2.trans (grows_close ho2 _)).ext hCE
            have hfit1 : WantFit (toW64Opt (ws.headD none)) v := by
              cases hw0 : ws.headD none with
              | none => trivial
              | some sw =>
                dsimp only [WantsNat] at hwn
                rw [hw0] at h1 hwn
                obtain ⟨n, rfl⟩ := hwn.1
                exact ⟨n, rfl, fun _ => toRaw_some_lt64 words raws h1 (hlive a (by simp)) ha⟩
            have h1' : (LowerRaw.coerceAt f R (toW64Opt (ws.headD none)) a).run st =
                .ok (some la, stA) := by
              rw [coerceAt_toW64Opt]; exact h1
            have hco1 : (LowerRaw.coerceArgs f R [toW64Opt (ws.headD none)] [a]).run st =
                .ok (some [la], stA) := by
              simp only [LowerRaw.coerceArgs, List.headD_cons]
              rw [run_bind_eq h1']
              rfl
            rcases coerceArgs_run (mem := mem) (ctx := ctx) (rest := rest)
                hF hH hco1 hCA hl ho hsup words raws
                (fun b hb => by simp only [List.mem_singleton] at hb; rw [hb]; exact hlive a (by simp))
                (by simp [Own.evalArgs, ha]) (.cons hfit1 (.nil [])) with
              ⟨ρlA, _, hstarA, hkeepA, _, _, _⟩ | hfailA
            · have wordsA : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρlA :=
                words.agree fun lookup _ => hkeepA _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
              have rawsA : RawWordsW (R.varWidth f) ρ ρlA :=
                raws.agree fun lookup _ => hkeepA _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
              have hfailRest := coerceArgs_none_fails (mem := mem) (ctx := ctx) (rest := rest)
                hF hH h3 hCE hl1 ho1 (Nat.le_trans hsup hg1.fresh) wordsA rawsA
                (fun b hb => hlive b (by simp [hb])) hvas hwn.2
              obtain ⟨c, finalS, r, hrunF, hstF⟩ := hfailRest
              exact ⟨0 + c, finalS, r, hstarA.trans hrunF, hstF⟩
            · exact hfailA

private theorem slotsRelW_replicate_w64 {addresses : AddressMap} :
    ∀ {k : Nat} {vs : List Own.RVal} {ns : List Nat} {ws : List Word},
      vs.length = k →
      Own.natArgs vs = some ns →
      SlotsRelW addresses (List.replicate k (some Src.Width.w64)) vs ws →
      ListRel (fun n word => word.toNat = n) ns ws
  | 0, [], ns, ws, _, hnat, hslots => by
    cases hslots
    simp only [Own.natArgs, Option.some.injEq] at hnat
    subst hnat
    exact .nil
  | 0, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, [], _, _, hlen, _, _ => by simp at hlen
  | k + 1, v :: vs, ns, ws, hlen, hnat, hslots => by
    simp only [List.replicate_succ] at hslots
    cases hslots with
    | cons h1 hrest =>
      simp only [List.headD_cons, List.tail_cons] at h1 hrest
      obtain ⟨p, rfl, hlt, hto⟩ := RawValW.lit h1
      simp only [Own.natArgs] at hnat
      cases hnt : Own.natArgs vs with
      | none => simp [hnt] at hnat
      | some ns' =>
        simp only [hnt, Option.map_some, Option.some.injEq] at hnat
        subst hnat
        have hlt64 : p < 2 ^ 64 := hlt
        exact .cons (by rw [hto, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64])
          (slotsRelW_replicate_w64 (by simpa using hlen) hnt hrest)

/-- **`CursorRaw.step_word_any`**: simulates `.bind x (.fir (.prim (.word w op) as))` with NO
`hfitArgs` hypothesis! Handles `WordOp.ofNat` on any `Nat` (including `≥ w.size` and `≥ 2^64`). -/
theorem CursorRaw.step_word_any {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x : Nat} {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim (.word w op) as)) :: tail)
    (real : x < bound)
    {H H' : Own.Heap nc} {v : Own.RVal}
    (effect : Own.evalRhs .rc (ownTables R.base) source.env H (.fir (.prim (.word w op) as)) = .ok (v, H'))
    (hfitRes : WantFit (R.varWidth source.fn x) v)
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    H' = H ∧
    ((∃ charge after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) charge
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      CursorRaw R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
        (source.env.insert x v) after.env ∧
      RawWordsW (R.varWidth source.fn) (source.env.insert x v) after.env) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers)) := by
  obtain ⟨sameH, vs, hvs, hres⟩ :
      H' = H ∧ ∃ vs, Own.evalArgs source.env as = some vs ∧
        Own.primResult (ownTables R.base) (.word w op) vs = .ok v := by
    cases ha : Own.evalArgs source.env as with
    | none => simp [Own.evalRhs, ha] at effect
    | some vs =>
      simp only [Own.evalRhs, ha, Sem.Result.map, Sem.Result.bind_eq_ok_iff,
        Sem.Result.ok.injEq, Prod.mk.injEq] at effect
      obtain ⟨_, hr, rfl, rfl⟩ := effect
      exact ⟨rfl, vs, rfl, hr⟩
  refine ⟨sameH, ?_⟩
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, op', _, _, equal, _, hcmp, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
    obtain ⟨_, rfl, _⟩ := equal
    simp [compareOf] at hcmp
  simp only [Own.primResult] at hres
  cases hn : Own.natArgs vs with
  | none => simp [hn] at hres
  | some ns =>
    simp only [hn] at hres
    cases hsem : Lam.Prim.sem (.word w op) ns with
    | none => simp [hsem] at hres
    | some r =>
      cases r with
      | bool b => exact absurd hsem (Lam.wordSem_ne_bool w op ns b)
      | nat resNat =>
        simp only [hsem, Sem.Result.ok.injEq] at hres
        subst hres
        have hlenVs : vs.length = as.length := Own.evalArgs_length source.env hvs
        have hwn : WantsNat (List.replicate as.length (some w)) vs := wantsNat_of_natArgs hn
        have hmapRep : (List.replicate as.length (some w)).map toW64Opt =
            List.replicate as.length (some Src.Width.w64) := by
          simp [List.map_replicate, toW64Opt]
        obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
        · obtain ⟨grows, labeled', opened'⟩ := mono_instrRaw lowered labeled opened
          have nextExt : Ext chunk next := (restRaw_grows rest labeled' opened').ext extension
          rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
          · have hfits64 : WantsFit (List.replicate as.length (some Src.Width.w64)) vs := by
              rw [← hmapRep]; exact coerceArgs_some_wantsFit64 words raws hco hlive hvs hwn
            have hco64 : (LowerRaw.coerceArgs source.fn R
                (List.replicate as.length (some Src.Width.w64)) as).run state = .ok (some las, st₁) := by
              rw [← hmapRep, coerceArgs_map_w64]; exact hco
            obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R
              (List.replicate as.length (some Src.Width.w64)) as hco64 labeled opened
            have hkm : Mono (if (R.varWidth source.fn x).isSome then LowerRaw.wordRawW source.fn x w op las
                else do let r ← freshReg; LowerRaw.wordRawW source.fn r w op las
                        LowerRaw.deliverRaw x none (op.resultWidth w) (.v r)) := by
              split
              · exact mono_wordRawW source.fn x w op las
              · exact Mono.bind' Mono.freshReg' fun r =>
                  Mono.bind' (mono_wordRawW source.fn r w op las) fun _ =>
                    mono_deliverRaw x none (op.resultWidth w) (.v r)
            have hC1 : Ext chunk st₁ := (hkm hk hl1 ho1).1.ext nextExt
            rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
                targetLookup held hco64 hC1 labeled opened hsup words raws hlive hvs hfits64 with
              ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, hreads⟩ | hfailCo
            · have hrelNs := slotsRelW_replicate_w64 hlenVs hn hslots
              have hresLt : resNat < (op.resultWidth w).size :=
                wordSem_lt_resultWidth (by simpa [Lam.Prim.sem_word] using hsem)
              have hsup1 : bound ≤ st₁.fresh := Nat.le_trans hsup hg1.fresh
              cases hwx : R.varWidth source.fn x with
              | some sw =>
                simp only [hwx, Option.isSome_some, ↓reduceIte] at hk
                rw [hwx] at hfitRes
                obtain ⟨n', hne, hltSw⟩ := hfitRes
                cases hne
                obtain ⟨charge, ρl', resW, hstarW, hresToNat, hρx, hkeepW⟩ :=
                  wordRawW_core (sup := st₁.fresh) targetLookup held hk nextExt hl1 ho1
                    (Nat.le_refl _) (Nat.lt_of_lt_of_le real hsup1)
                    ρl₁ mem callers ns ws' resNat hlas hrelNs hreads hsem
                have hrawRes : RawValW sw (.lit (.nat resNat)) resW :=
                  RawValW.of_toNat hresToNat (WantFit.lt_size_of_toNat hltSw hresToNat)
                have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, target.env[y]? = some w0 →
                    ρl'[y]? = some w0 := by
                  intro y hy hne w0 hw0
                  rw [hkeepW y (Nat.lt_of_lt_of_le hy hsup1) hne,
                    hkeepCo y (Nat.lt_of_lt_of_le hy hsup)]
                  exact hw0
                obtain ⟨hW', hR'⟩ := update_envs_raw words raws real hwx hrawRes hρx hkeepAll
                let afterFrame : Lir.Frame :=
                  { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }
                refine .inl ⟨0 + charge, afterFrame, rfl, ?_, ?_, hW', hR'⟩
                · rw [fn, label, pos]; exact hstarCo.trans hstarW
                · exact ⟨fd, block, function, starts, off, chunk, next, final,
                    lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                    labeled', opened', Nat.le_trans fresh grows.fresh,
                    ⟨pre ++ [.bind x (.fir (.prim (.word w op) as))], by simpa using body⟩,
                    rfl, rfl, rfl⟩
              | none =>
                simp only [hwx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hk
                obtain ⟨r, stA, hrA, hrestA⟩ := run_bind hk
                have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
                rw [hfrA] at hrA; simp only [Except.ok.injEq, Prod.mk.injEq] at hrA
                obtain ⟨rfl, rfl⟩ := hrA
                obtain ⟨_, stB, hwordB, hdeliv⟩ := run_bind hrestA
                have hlA : Labels { st₁ with fresh := st₁.fresh + 1 } := labels_acc [] _ hl1
                have hoA : Open { st₁ with fresh := st₁.fresh + 1 } := open_acc [] _ ho1
                obtain ⟨hgB, hlB, hoB⟩ := mono_wordRawW source.fn st₁.fresh w op las hwordB hlA hoA
                obtain ⟨hgD, _, _⟩ := mono_deliverRaw x none (op.resultWidth w) (.v st₁.fresh) hdeliv hlB hoB
                have hCB : Ext chunk stB := hgD.ext nextExt
                obtain ⟨charge, ρlB, resW, hstarW, hresToNat, hρr, hkeepW⟩ :=
                  wordRawW_core (ctx := context) (sup := st₁.fresh + 1) targetLookup held hwordB hCB hlA hoA
                    (Nat.le_refl _) (Nat.lt_succ_self _)
                    ρl₁ mem callers ns ws' resNat hlas hrelNs
                    (fun la hla y hy => Nat.lt_succ_of_lt (hreads la hla y hy)) hsem
                rcases deliverRaw_run (addresses := addresses) (ρl := ρlB) (mem := mem) (ctx := context)
                    (rest := callers) targetLookup held hdeliv nextExt hlB hoB
                    hρr hresToNat hresLt (fun _ h => by cases h) with
                  ⟨ρl', wOut, hstarD, hρx, hslotOut, hkeepD⟩ | ⟨_, _, _, hfailD⟩
                · have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, target.env[y]? = some w0 →
                      ρl'[y]? = some w0 := by
                    intro y hy hne w0 hw0
                    have hy1 : y < st₁.fresh := Nat.lt_of_lt_of_le hy hsup1
                    rw [hkeepD y hne, hkeepW y (Nat.lt_succ_of_lt hy1) (by omega),
                      hkeepCo y (Nat.lt_of_lt_of_le hy hsup)]
                    exact hw0
                  obtain ⟨hW', hR'⟩ := update_envs_tagged words raws real hwx hslotOut hρx hkeepAll
                  let afterFrame : Lir.Frame :=
                    { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }
                  refine .inl ⟨0 + charge + 0, afterFrame, rfl, ?_, ?_, hW', hR'⟩
                  · rw [fn, label, pos]; exact (hstarCo.trans hstarW).trans hstarD
                  · exact ⟨fd, block, function, starts, off, chunk, next, final,
                      lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                      labeled', opened', Nat.le_trans fresh grows.fresh,
                      ⟨pre ++ [.bind x (.fir (.prim (.word w op) as))], by simpa using body⟩,
                      rfl, rfl, rfl⟩
                · exact .inr (by
                    rw [fn, label, pos]
                    obtain ⟨c, finalS, r, hrunF, hstF⟩ := hfailD
                    exact ⟨0 + charge + c, finalS, r, (hstarCo.trans hstarW).trans hrunF, hstF⟩)
            · exact .inr (by rw [fn, label, pos]; exact hfailCo)
          · cases hf
        · right
          rw [fn, label, pos]
          rcases withCoercedArgs_run lowered with ⟨_, _, _, ht, _⟩ | ⟨st₁, hco, _, hclose⟩
          · cases ht
          · subst hclose
            exact coerceArgs_none_fails targetLookup held hco extension labeled opened hsup
              words raws hlive hvs hwn

/-- Combine `WantsFit (ws.map toW64Opt) vs` with narrow-width bounds (`sw ≠ .w64 → n < sw.size`)
into full `WantsFit ws vs`. -/
private theorem wantsFit_of_w64_and_narrow :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal},
      WantsFit (ws.map toW64Opt) vs →
      (∀ i sw v, ws.getD i none = some sw → vs[i]? = some v → sw ≠ .w64 →
        ∃ n, v = .lit (.nat n) ∧ n < sw.size) →
      WantsFit ws vs
  | ws, [], _, _ => .nil ws
  | ws, v :: vs, hf, hn => by
    cases hf with
    | cons h1 hrest =>
      have hh : (ws.map toW64Opt).headD none = toW64Opt (ws.headD none) := by cases ws <;> rfl
      have ht : (ws.map toW64Opt).tail = ws.tail.map toW64Opt := by cases ws <;> rfl
      rw [hh] at h1; rw [ht] at hrest
      refine .cons ?_ (wantsFit_of_w64_and_narrow hrest fun i sw u hsw hu hne => ?_)
      · cases hw0 : ws.headD none with
        | none => trivial
        | some sw =>
          rw [hw0] at h1
          by_cases h64 : sw = .w64
          · subst h64; exact h1
          · have h0 : ws.getD 0 none = some sw := by cases ws <;> simp at hw0 <;> exact hw0
            exact let ⟨n, h, hlt⟩ := hn 0 sw v h0 rfl h64; ⟨n, h, fun _ => hlt⟩
      · have hi : ws.getD (i + 1) none = some sw := by
          cases ws with
          | nil => simp at hsw
          | cons _ tl => simpa using hsw
        exact hn (i + 1) sw u hi hu hne

private theorem wantsNat_of_narrow :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal},
      (∀ i sw v, ws.getD i none = some sw → vs[i]? = some v → ∃ n, v = .lit (.nat n)) →
      WantsNat ws vs
  | _, [], _ => trivial
  | ws, v :: vs, hn => by
    refine ⟨?_, wantsNat_of_narrow fun i sw u hsw hu => ?_⟩
    · cases hw0 : ws.headD none with
      | none => trivial
      | some sw =>
        have h0 : ws.getD 0 none = some sw := by cases ws <;> simp at hw0 <;> exact hw0
        exact hn 0 sw v h0 rfl
    · have hi : ws.getD (i + 1) none = some sw := by
        cases ws with
        | nil => simp at hsw
        | cons _ tl => simpa using hsw
      exact hn (i + 1) sw u hi hu

/-- **`CursorRaw.step_call_nat64`**: generalizes `CursorRaw.step_call` so `some .w64` argument
positions only need `v = .lit (.nat n)` (with NO `< 2^64` bound — literals `≥ 2^64` fail cleanly
with `Sem.Fails`!). Narrow `sw ≠ .w64` positions still supply `n < sw.size`. -/
theorem CursorRaw.step_call_nat64 {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x g : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g as)) :: tail)
    (real : x < bound)
    {vs : List Own.RVal}
    (hvs : Own.evalArgs source.env as = some vs)
    (hfitArgs : ∀ i sw v, (R.paramWidths g 0).getD i none = some sw → vs[i]? = some v →
      ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size))
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    (∃ (lbl pos dst : Nat) (las : List Lir.Arg) (ws' : List Word) (ρl₁ : Lir.Env)
        (function : Lir.Func) (blk : Lir.Block) (hpos : pos < blk.body.size),
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem context target.fn lbl pos ρl₁ callers) ∧
      lp.funcs[target.fn]? = some function ∧
      function.blocks[lbl]? = some blk ∧
      blk.body[pos] = .call [dst] g las ∧
      Lir.evalArgs ρl₁ las = some ws' ∧
      SlotsRelW addresses (R.paramWidths g 0) vs ws' ∧
      (∀ y < bound, ρl₁[y]? = target.env[y]?) ∧
      (∀ {addresses' : AddressMap} {mem' : X86.Memory} {callers' : List Lir.Frame}
          {res : Own.RVal} {retW : Word},
        SlotValW addresses' (R.retWidth g) res retW →
        WantFit (R.varWidth source.fn x) res →
        FusedWords addresses' (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound source.env ρl₁ →
        RawWordsW (R.varWidth source.fn) source.env ρl₁ →
        (∃ after, after.dsts = [] ∧
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retW) callers') 0
            (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
          CursorRaw R P lp { source with rest := tail, env := source.env.insert x res } after ∧
          FusedWords addresses' (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
            (source.env.insert x res) after.env ∧
          RawWordsW (R.varWidth source.fn) (source.env.insert x res) after.env) ∨
        Sem.Fails (Lir.semStep lp)
          (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retW) callers'))) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  have hcur : CursorRaw R P lp source target :=
    ⟨fd, block, function, starts, off, chunk, state, final, lookup, blockLookup, targetLookup,
      layout, start, held, lowering, extension, labeled, opened, fresh, ⟨pre, body⟩, fn, label, pos⟩
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  have hwn : WantsNat (R.paramWidths g 0) vs :=
    wantsNat_of_narrow fun i sw v hsw hv => let ⟨n, hn, _⟩ := hfitArgs i sw v hsw hv; ⟨n, hn⟩
  obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
  · rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, _⟩ | ⟨_, _, hf, _⟩
    · have hfits64 := coerceArgs_some_wantsFit64 words raws hco hlive hvs hwn
      have hfits : WantsFit (R.paramWidths g 0) vs :=
        wantsFit_of_w64_and_narrow hfits64 fun i sw v hsw hv hne =>
          let ⟨n, hn, hlt⟩ := hfitArgs i sw v hsw hv; ⟨n, hn, hlt hne⟩
      exact CursorRaw.step_call lookup hcur words raws supply head real hvs hfits mem context callers
    · cases hf
  · right
    rw [fn, label, pos]
    rcases withCoercedArgs_run lowered with ⟨_, _, _, ht, _⟩ | ⟨st₁, hco, _, hclose⟩
    · cases ht
    · subst hclose
      exact coerceArgs_none_fails targetLookup held hco extension labeled opened hsup
        words raws hlive hvs hwn

/-! ## Section 2: `CursorRaw.ret`, `CursorRaw.trap`, `CursorRaw.enter`, `CursorRaw.jump_step` -/

private theorem restRaw_nil_nonSwitch {f : Fir.FunId} {R : LowerRaw.RawTables}
    {uses : NatMap Nat} {src : Nat} {b : Cfg.Block} {st stF : St}
    (h : (restActRaw f R uses src b []).run st = .ok ((), stF))
    (hnotSwitch : ∀ x alts d, b.term ≠ .switch x alts d) :
    (LowerRaw.termRaw f R src b.term).run st = .ok ((), stF) := by
  have hnf : fusable R.base uses b = none := by
    cases hf : fusable R.base uses b with
    | none => rfl
    | some p =>
      obtain ⟨init, c, a, a'⟩ := p
      obtain ⟨_, _, alts, d, _, _, hterm, _, _⟩ := fusable_some hf
      exact absurd hterm (hnotSwitch _ alts d)
  unfold restActRaw at h
  simp only [hnf, LowerRaw.instrsRaw, StateT.run, bind, StateT.bind, pure, StateT.pure,
    Except.bind, Except.pure, ↓reduceIte] at h
  exact h

/-- **`CursorRaw.ret`**: simulates `.ret a` under `LowerRaw`, coercing `a` into `R.retWidth f`
in 0 clock steps to a `RetAt` frame with `SlotValW`, or failing with `Sem.Fails`. -/
theorem CursorRaw.ret {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CursorRaw R P lp source target)
    (empty : source.rest = []) {a : Fir.Arg} (hterm : block.term = .ret a)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {v : Own.RVal} (hval : Own.evalArg source.env a = some v)
    (hfit : WantFit (R.retWidth source.fn) v)
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    (∃ after word,
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } 0
        { mem, ctx := context, stack := after :: callers } ∧
      SlotValW addresses (R.retWidth source.fn) v word ∧
      RetAt lp after word) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restRaw_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [LowerRaw.termRaw] at htermRun
  obtain ⟨b, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  obtain ⟨-, hfin⟩ := hpure
  subst stMid
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ x' ∈ [a], LiveArg (Fused R.base fd) x' := by
    intro x' hx'; simp only [List.mem_singleton] at hx'; rw [hx']
    exact fused_term_live blockLookup (args := [a]) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a (by simp)
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, hcl⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R [R.retWidth source.fn] [a] hco labeled opened
    have hlenLas : ∃ la, las = [la] := by
      -- `coerceArgs` preserves list length
      simp only [LowerRaw.coerceArgs, List.headD_cons] at hco
      obtain ⟨oa, stA, _, h2⟩ := run_bind hco
      cases oa with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h2
      | some la =>
        obtain ⟨oas, _, h3, h4⟩ := run_bind h2
        simp only [StateT.run, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, _⟩ := h3
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq, Option.some.injEq] at h4
        exact ⟨la, h4.1.symm⟩
    obtain ⟨la, rfl⟩ := hlenLas
    simp only [close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    have hC1 : Ext chunk st₁ := (grows_close ho1 _).ext extension
    rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
        targetLookup held hco hC1 labeled opened hsup words raws hlive
        (by simp [Own.evalArgs, hval]) (.cons hfit (.nil [])) with
      ⟨ρl₁, ws', hstarCo, _, hlas, hslots, _⟩ | hfailCo
    · cases hslots with
      | cons hslot1 hnil =>
        cases hnil
        rename_i word
        have hla : la.eval ρl₁ = some word := by
          simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas
          cases he : la.eval ρl₁ with
          | none => simp [he] at hlas
          | some w0 => simp only [he, Option.bind_some, Lir.option_pure, Option.some.injEq,
              List.cons.injEq, and_true] at hlas; subst hlas; rfl
        have hclosed : ClosedAt function off st₁ (.ret [la]) :=
          closedAt_of held (Grows.refl _) extension (by simp [resolveTerm, pure, Except.pure])
        obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
        let afterFrame : Lir.Frame :=
          { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length, env := ρl₁ }
        refine .inl ⟨afterFrame, word, hstarCo, hslot1,
          ⟨rfl, function, lb, la, targetLookup, hlb, hsize.symm, htermL, hla⟩⟩
    · exact .inr hfailCo
  · exact .inr (withCoercedArgs_fails targetLookup held hwca extension labeled opened hsup
      words raws hlive (by simp [Own.evalArgs, hval]) (.cons hfit (.nil [])))

/-- **`CursorRaw.trap`**: simulates `.trap` under `LowerRaw`. -/
theorem CursorRaw.trap {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CursorRaw R P lp source target)
    (empty : source.rest = []) (hterm : block.term = .trap)
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    Lir.step lp { mem, ctx := context, stack := target :: callers } = .trap := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, _, _, held, lowering, extension, _, _, _, _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restRaw_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [LowerRaw.termRaw, close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at htermRun
  subst htermRun
  obtain ⟨lb, hlb, hsize, htermL⟩ := closedAt_of held (Grows.refl _) extension (t := .trap) rfl
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  exact Lir.trap_at targetLookup hlb hsize.symm htermL

private theorem bindParams_get_notin_raw :
    ∀ {ρ ρ' : Lir.Env} {ps : List Lir.VReg} {ws : List Word} {y : Lir.VReg},
      y ∉ ps → Lir.bindParams ρ ps ws = some ρ' → ρ'[y]? = ρ[y]?
  | _, _, [], [], _, _, h => by simp only [Lir.bindParams, Option.some.injEq] at h; subst h; rfl
  | _, _, _ :: _, [], _, _, h => by simp [Lir.bindParams] at h
  | _, _, [], _ :: _, _, _, h => by simp [Lir.bindParams] at h
  | _, _, p :: ps, _ :: _, y, hnm, h => by
    simp only [Lir.bindParams] at h
    have hne : y ≠ p := fun heq => hnm (by simp [heq])
    have hnm' : y ∉ ps := fun hm => hnm (by simp [hm])
    rw [bindParams_get_notin_raw hnm' h, Lir.env_insert_ne _ _ (Ne.symm hne)]

private theorem bindParams_get_of_nodup_raw :
    ∀ {ρ ρ' : Lir.Env} {ps : List Lir.VReg} {ws : List Word},
      ps.Nodup → Lir.bindParams ρ ps ws = some ρ' →
      ∀ {i : Nat} {p : Lir.VReg} {w : Word},
        ps[i]? = some p → ws[i]? = some w → ρ'[p]? = some w
  | _, _, [], [], _, _, _, _, _, hp, _ => by simp at hp
  | _, _, _ :: _, [], _, hb, _, _, _, _, _ => by simp [Lir.bindParams] at hb
  | _, _, [], _ :: _, _, hb, _, _, _, _, _ => by simp [Lir.bindParams] at hb
  | _, _, p0 :: ps, w0 :: ws, hnd, hb, i, p, w, hp, hw => by
    simp only [Lir.bindParams] at hb
    obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hw
      subst hp hw
      rw [bindParams_get_notin_raw hnm hb, Lir.env_insert_self]
    | succ i => exact bindParams_get_of_nodup_raw hnd' hb hp hw

/-- **`CursorRaw.enter`**: enters a function lowered by `LowerRaw` (including the optional `ptrEq`
entry guard or loop-header guard when `w_a ≠ w_b` and the optional forward entry jump when block 0
has predecessors). -/
theorem CursorRaw.enter {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {f : Nat} {fd : Cfg.Fun} {block : Cfg.Block} {function : Lir.Func}
    {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredRaw R f fd function starts) (blockLookup : fd.blocks[0]? = some block)
    (sourceEnv : Own.Env) (words : List Word) (arity : words.length = block.params.length)
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame)
    (hguard : ∀ pa pb env,
      starts.get? 0 ≠ some 0 →
      function.blocks[0]? = some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ } →
      Lir.bindParams {} function.params words = some env →
      ∃ wa wb, env[pa]? = some wa ∧ env[pb]? = some wb ∧ wa ≠ wb)
    (hloopGuard : LoopGuardAtRaw fd function block starts →
      ∀ prefixLen, words.length = prefixLen + 2 →
        ∃ wa wb, words[prefixLen]? = some wa ∧ words[prefixLen + 1]? = some wb ∧ wa ≠ wb) :
    ∃ callee prior targetEnv offset,
      Lir.enter lp f words = some callee ∧
      Lir.bindParams prior (block.params.map Prod.fst) words = some targetEnv ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := callee :: callers } 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      CursorRaw R P lp { fn := f, blk := 0, rest := block.body, env := sourceEnv }
        { fn := f, label := offset, pos := 0, env := targetEnv } := by
  by_cases hlg : LoopGuardAtRaw fd function block starts
  · have ⟨merged, hstart0, hblk0, hfpNd, _, hfpLen, pfx, gp, ga, gb, hgpNd, _, _,
        hgpLen, hgpPfx, hga, hgb, hblk1⟩ := hlg
    obtain ⟨initialEnv, binding0⟩ := bindParams_some ({} : Lir.Env)
      (ps := function.params) (ws := words) (by rw [hfpLen, arity])
    have entered : Lir.enter lp f words =
        some { fn := f, label := 0, pos := 0, env := initialEnv } := by
      simp [Lir.enter, targetLookup, binding0]
    obtain ⟨guardEnv, binding1⟩ := bindParams_some initialEnv
      (ps := gp) (ws := words) (by rw [hgpLen, arity])
    have step1 := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
      (L := 0) (pos := 0) (ρ := initialEnv) (e := { target := 1, args := function.params.map .v })
      (vals := words) (ρ' := guardEnv) targetLookup hblk0 rfl rfl
      (evalArgs_bindParams hfpNd binding0) hblk1 binding1
    have fwd1 : decide (1 ≤ 0) = false := rfl
    rw [fwd1] at step1
    have hstep1 : Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := f, label := 0, pos := 0, env := initialEnv } :: callers }
        0 (Lir.atState mem context f 1 0 guardEnv callers) :=
      Lir.star_of_step (by simpa [Lir.atState] using step1)
    obtain ⟨wa, wb, hwa, hwb, hne⟩ := hloopGuard hlg pfx (by omega)
    have hgaEnv : guardEnv[ga]? = some wa :=
      bindParams_get_of_nodup_raw hgpNd binding1 hga hwa
    have hgbEnv : guardEnv[gb]? = some wb :=
      bindParams_get_of_nodup_raw hgpNd binding1 hgb hwb
    have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
      simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
    rcases layout.head blockLookup hstart0 with ⟨tb1, htb1, htp1⟩ | ⟨_, _, _, tb3, htb3, htp3⟩
    · exact absurd hlg (not_loopGuardAtRaw_of_head1 blockLookup htb1 htp1)
    · have parameters : tb3.params = block.params.map Prod.fst := by
        rw [htp3]; simp [headParams, merged]
      obtain ⟨targetEnv, targetBinding⟩ := bindParams_some guardEnv
        (ps := block.params.map Prod.fst) (ws := words) (by simpa using arity.symm)
      have step2 := Lir.br_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
        (fn := f) (L := 1) (pos := 0) (ρ := guardEnv) (c := .eq) (w := .w64)
        (a := .v ga) (b := .v gb) (t := ⟨2, []⟩) (f := ⟨3, gp.map .v⟩) (e := ⟨3, gp.map .v⟩)
        (va := wa) (vb := wb) (vals := words) (ρ' := targetEnv)
        targetLookup hblk1 rfl rfl (by simp [Lir.Arg.eval, hgaEnv]) (by simp [Lir.Arg.eval, hgbEnv])
        (by simp [hcond]) (evalArgs_bindParams hgpNd binding1) htb3
        (by rw [parameters]; exact targetBinding)
      have fwd2 : decide (3 ≤ 1) = false := rfl
      rw [fwd2] at step2
      have hstep2 : Sem.Star (Lir.semStep lp)
          (Lir.atState mem context f 1 0 guardEnv callers) 0
          (Lir.atState mem context f 3 0 targetEnv callers) := by
        simpa using Lir.star_of_step step2
      exact ⟨_, guardEnv, targetEnv, 3, entered, targetBinding, hstep1.trans hstep2,
        CursorRaw.head_loop sourceLookup targetLookup layout blockLookup hlg sourceEnv targetEnv⟩
  · obtain ⟨offset, start, entry⟩ := layout.entry blockLookup
    rcases entry with ⟨merged, rfl, params⟩ |
      ⟨merged, firstBlock, positive, distinct, _, paramsLength⟩ |
      ⟨pa, pb, brBlock, ⟨merged, rfl, params⟩ | ⟨merged, blk2, gt2, distinct, _, paramsLength⟩⟩ |
      hloop
    · obtain ⟨targetEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [params]; simpa using arity.symm)
      have entered : Lir.enter lp f words = some { fn := f, label := 0, pos := 0, env := targetEnv } := by
        simp [Lir.enter, targetLookup, binding]
      refine ⟨_, {}, targetEnv, 0, entered, ?_, .refl _, ?_⟩
      · rw [params] at binding; exact binding
      · exact CursorRaw.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
          sourceEnv targetEnv
    · obtain ⟨initialEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [paramsLength, arity])
      have entered : Lir.enter lp f words = some { fn := f, label := 0, pos := 0, env := initialEnv } := by
        simp [Lir.enter, targetLookup, binding]
      rcases layout.head blockLookup start with ⟨targetBlock, targetBlockLookup, targetParams⟩ | hloop
      · have parameters : targetBlock.params = block.params.map Prod.fst := by
          rw [targetParams]; simp [headParams, merged]
        obtain ⟨targetEnv, targetBinding⟩ := bindParams_some initialEnv
          (ps := block.params.map Prod.fst) (ws := words) (by simpa using arity.symm)
        have step := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := initialEnv) (e := { target := offset, args := function.params.map .v })
          (vals := words) (ρ' := targetEnv) targetLookup firstBlock rfl rfl
          (evalArgs_bindParams distinct binding) targetBlockLookup (by rw [parameters]; exact targetBinding)
        have forward : decide (offset ≤ 0) = false := by simp; omega
        rw [forward] at step
        exact ⟨_, initialEnv, targetEnv, offset, entered, targetBinding, Lir.star_of_step step,
          CursorRaw.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
            sourceEnv targetEnv⟩
      · exact absurd hloop.2.2.1 hlg
    · obtain ⟨targetEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [params]; simpa using arity.symm)
      have entered : Lir.enter lp f words = some { fn := f, label := 0, pos := 0, env := targetEnv } := by
        simp [Lir.enter, targetLookup, binding]
      obtain ⟨wa, wb, hpa, hpb, hneq⟩ := hguard pa pb targetEnv (by rw [start]; simp) brBlock binding
      rcases layout.head blockLookup start with ⟨targetBlock, targetBlockLookup, targetParams⟩ | hloop
      · have hb2p : targetBlock.params = [] := by rw [targetParams]; simp [headParams, merged]
        have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
          simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hneq
        have step := Lir.br_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (fn := f) (L := 0) (pos := 0) (ρ := targetEnv) (c := .eq) (w := .w64)
          (a := .v pa) (b := .v pb) (t := ⟨1, []⟩) (f := ⟨2, []⟩) (e := ⟨2, []⟩)
          (va := wa) (vb := wb) (vals := []) (ρ' := targetEnv)
          targetLookup brBlock rfl rfl (by simp [Lir.Arg.eval, hpa]) (by simp [Lir.Arg.eval, hpb])
          (by simp [hcond]) (by simp [Lir.evalArgs]) targetBlockLookup
          (by simp [hb2p, Lir.bindParams])
        have forward : decide (2 ≤ 0) = false := rfl
        rw [forward] at step
        refine ⟨_, {}, targetEnv, 2, entered, ?_, Lir.star_of_step (by simpa [Lir.atState] using step), ?_⟩
        · rw [params] at binding; exact binding
        · exact CursorRaw.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
            sourceEnv targetEnv
      · exact absurd hloop.2.2.1 hlg
    · obtain ⟨initialEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [paramsLength, arity])
      have entered : Lir.enter lp f words = some { fn := f, label := 0, pos := 0, env := initialEnv } := by
        simp [Lir.enter, targetLookup, binding]
      obtain ⟨wa, wb, hpa, hpb, hneq⟩ :=
        hguard pa pb initialEnv (by rw [start]; intro h; cases h; omega) brBlock binding
      have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
        simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hneq
      have step1 := Lir.br_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
        (fn := f) (L := 0) (pos := 0) (ρ := initialEnv) (c := .eq) (w := .w64)
        (a := .v pa) (b := .v pb) (t := ⟨1, []⟩) (f := ⟨2, []⟩) (e := ⟨2, []⟩)
        (va := wa) (vb := wb) (vals := []) (ρ' := initialEnv)
        targetLookup brBlock rfl rfl (by simp [Lir.Arg.eval, hpa]) (by simp [Lir.Arg.eval, hpb])
        (by simp [hcond]) (by simp [Lir.evalArgs]) blk2 (by simp [Lir.bindParams])
      have fwd1 : decide (2 ≤ 0) = false := rfl
      rw [fwd1] at step1
      rcases layout.head blockLookup start with ⟨targetBlock, targetBlockLookup, targetParams⟩ | hloop
      · have parameters : targetBlock.params = block.params.map Prod.fst := by
          rw [targetParams]; simp [headParams, merged]
        obtain ⟨targetEnv, targetBinding⟩ := bindParams_some initialEnv
          (ps := block.params.map Prod.fst) (ws := words) (by simpa using arity.symm)
        have step2 := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (fn := f) (L := 2) (pos := 0) (ρ := initialEnv)
          (e := { target := offset, args := function.params.map .v })
          (vals := words) (ρ' := targetEnv) targetLookup blk2 rfl rfl
          (evalArgs_bindParams distinct binding) targetBlockLookup (by rw [parameters]; exact targetBinding)
        have fwd2 : decide (offset ≤ 2) = false := by simp; omega
        rw [fwd2] at step2
        have h1 : Sem.Star (Lir.semStep lp)
            { mem, ctx := context, stack := { fn := f, label := 0, pos := 0, env := initialEnv } :: callers } 0
            (Lir.atState mem context f 2 0 initialEnv callers) :=
          Lir.star_of_step (by simpa [Lir.atState] using step1)
        have h2 : Sem.Star (Lir.semStep lp)
            (Lir.atState mem context f 2 0 initialEnv callers) 0
            (Lir.atState mem context f offset 0 targetEnv callers) :=
          Lir.star_of_step step2
        exact ⟨_, initialEnv, targetEnv, offset, entered, targetBinding, h1.trans h2,
          CursorRaw.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
            sourceEnv targetEnv⟩
      · exact absurd hloop.2.2.1 hlg
    · exact absurd hloop hlg

/-- **`CursorRaw.jump_step`**: simulates `.jump e` under `LowerRaw`, coercing `e.args` into
`R.paramWidths source.fn e.target`, binding `targetBlock.params`, and preserving `FusedWords` +
`RawWordsW` with `e.back.toNat ≤ cost`! -/
theorem CursorRaw.jump_step {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CursorRaw R P lp source target)
    (empty : source.rest = []) {e : Cfg.Edge} (hterm : block.term = .jump e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env e.args = some vs)
    (hpw : R.paramWidths source.fn e.target = (targetBlock.params.map Prod.fst).map (R.varWidth source.fn))
    (hfit : WantsFit (R.paramWidths source.fn e.target) vs)
    (hlen : targetBlock.params.length = vs.length)
    (hps : ∀ p ∈ targetBlock.params, p.1 < bound)
    (hloopGuard : ∀ function starts,
      lp.funcs[source.fn]? = some function →
      LoweredRaw R source.fn fd function starts →
      e.target = 0 → LoopGuardAtRaw fd function targetBlock starts →
      ∀ (pfx : Nat) (wds : List Word),
        SlotsRelW addresses ((targetBlock.params.map Prod.fst).map (R.varWidth source.fn)) vs wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb)
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    (∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CursorRaw R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body,
          env := Own.bindAll source.env (targetBlock.params.map Prod.fst) vs }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
        (Own.bindAll source.env (targetBlock.params.map Prod.fst) vs) targetEnv ∧
      RawWordsW (R.varWidth source.fn)
        (Own.bindAll source.env (targetBlock.params.map Prod.fst) vs) targetEnv) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restRaw_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [LowerRaw.termRaw] at htermRun
  have hback : e.back = decide (e.target ≤ source.blk) :=
    layout.edges blockLookup (by rw [hterm]; simp [Cfg.Term.edges])
  have hbeq : (e.back == decide (e.target ≤ source.blk)) = true := by simp [hback]
  simp only [hbeq, ↓reduceIte] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  obtain ⟨-, rfl⟩ := hpure
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ e.args, LiveArg (Fused R.base fd) a := fun a ha =>
    fused_term_live blockLookup (args := e.args) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  obtain ⟨_, _, _, _, ⟨ot, hot, _, _⟩, _, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
  rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, rfl⟩
  · rw [close_run] at hk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R (R.paramWidths source.fn e.target) e.args hco labeled opened
    have hC1 : Ext chunk st₁ := (grows_close ho1 _).ext extension
    rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
        targetLookup held hco hC1 labeled opened hsup words raws hlive hvs hfit with
      ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, _⟩ | hfailCo
    · have words1 : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
          source.env ρl₁ :=
        words.agree fun hlkp _ => hkeepCo _ (Nat.lt_of_lt_of_le (words.dom hlkp) hsup)
      have raws1 : RawWordsW (R.varWidth source.fn) source.env ρl₁ :=
        raws.agree fun hlkp _ => hkeepCo _ (Nat.lt_of_lt_of_le (words.dom hlkp) hsup)
      rw [hpw] at hslots
      have hclosed : ClosedAt function off st₁ (.jump ⟨ot, las⟩) :=
        closedAt_of held (Grows.refl _) extension
          (by simp [resolveTerm, resolveEdge, resolveTgt, hot, bind, Except.bind, pure, Except.pure])
      obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
      rcases layout.head targetBlockLookup hot with ⟨tb, htb, htp⟩ | ⟨h0, hot1, hlg, tb3, htb3, htp3⟩
      · have hnoLoop : e.target = 0 → ¬ LoopGuardAtRaw fd function targetBlock starts := by
          intro h0 hlg
          have h01 : ot = 1 := by
            have h1 := hlg.2.1
            rw [h0] at hot
            rw [hot] at h1
            exact Option.some.inj h1
          subst h01
          exact not_loopGuardAtRaw_of_head1 (h0 ▸ targetBlockLookup) htb (h0 ▸ htp) hlg
        have hparamsEq : tb.params = targetBlock.params.map Prod.fst := by
          rw [htp]
          unfold headParams
          by_cases h0 : e.target = 0
          · have hnm : mergedOf fd = false := by
              unfold mergedOf
              have hany : (fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = true := by
                refine List.any_eq_true.mpr ⟨block, List.mem_of_getElem? blockLookup, ?_⟩
                refine List.any_eq_true.mpr ⟨e, by rw [hterm]; simp [Cfg.Term.edges], by simp [h0]⟩
              simp [hany]
            simp [hnm]
          · simp [h0]
        obtain ⟨ρt, hbind, wordsT, rawsT⟩ :=
          slotsW_bindParams words1 raws1 hslots (by simpa using hlen)
            (fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact hps p hp)
        have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          targetLookup hlb hsize.symm htermL hlas htb (hparamsEq ▸ hbind)
        refine .inl ⟨0 + (decide (ot ≤ off + st₁.cur)).toNat, ρt, ot, ?_,
          hstarCo.trans (Lir.star_of_step hjmp),
          CursorRaw.head lookup targetLookup layout targetBlockLookup hot hnoLoop _ ρt, wordsT, rawsT⟩
        cases hb : e.back with
        | false => simp
        | true =>
          rw [hb] at hback
          have hle : e.target ≤ source.blk := of_decide_eq_true hback.symm
          obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
          have hotLe : ot ≤ eoff := layout.mono hot hsrcStart hle
          simp only [Bool.toNat_true, Nat.zero_add]
          rw [decide_eq_true (by omega)]; simp
      · have ⟨hmerged, _, _, _, _, _, pfx, gp, ga, gb, hgpNd, hgpSup, _, hgpLen, hgpPfx,
            hga, hgb, hblk1⟩ := hlg
        subst hot1
        have hlenW : ws'.length = pfx + 2 := by
          have := hslots.length_eq
          omega
        obtain ⟨wa, wb, hwa, hwb, hne⟩ :=
          hloopGuard function starts targetLookup layout h0 hlg pfx ws' hslots hlenW
        obtain ⟨ρg, hbindG⟩ := bindParams_some ρl₁ (ps := gp) (ws := ws') (by omega)
        have hkeepG : ∀ y < bound, ρg[y]? = ρl₁[y]? := fun y hy =>
          bindParams_get_notin_raw (fun hmem => by
            have := hgpSup y hmem
            omega) hbindG
        have wordsG := words1.agree fun hlkp _ => hkeepG _ (words1.dom hlkp)
        have rawsG := raws1.agree fun hlkp _ => hkeepG _ (words1.dom hlkp)
        obtain ⟨ρt, hbindT, wordsT, rawsT⟩ :=
          slotsW_bindParams wordsG rawsG hslots (by simpa using hlen)
            (fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact hps p hp)
        have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          targetLookup hlb hsize.symm htermL hlas hblk1 hbindG
        have hgaEnv : ρg[ga]? = some wa := bindParams_get_of_nodup_raw hgpNd hbindG hga hwa
        have hgbEnv : ρg[gb]? = some wb := bindParams_get_of_nodup_raw hgpNd hbindG hgb hwb
        have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
          simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
        have hparams3 : tb3.params = targetBlock.params.map Prod.fst := by
          rw [htp3]; simp [headParams, hmerged]
        have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (fn := source.fn) (L := 1) (pos := 0) (ρ := ρg) (c := .eq) (w := .w64)
          (a := .v ga) (b := .v gb) (t := ⟨2, []⟩) (f := ⟨3, gp.map .v⟩) (e := ⟨3, gp.map .v⟩)
          (va := wa) (vb := wb) (vals := ws') (ρ' := ρt)
          targetLookup hblk1 rfl rfl (by simp [Lir.Arg.eval, hgaEnv]) (by simp [Lir.Arg.eval, hgbEnv])
          (by simp [hcond]) (evalArgs_bindParams hgpNd hbindG) htb3 (hparams3 ▸ hbindT)
        have hfwd : decide (3 ≤ 1) = false := rfl
        rw [hfwd] at hbr
        have hstar13 : Sem.Star (Lir.semStep lp) (Lir.atState mem context source.fn 1 0 ρg callers) 0
            (Lir.atState mem context source.fn 3 0 ρt callers) := by
          simpa using Lir.star_of_step hbr
        have htot := hstarCo.trans ((Lir.star_of_step hjmp).trans hstar13)
        refine .inl ⟨0 + ((decide (1 ≤ off + st₁.cur)).toNat + 0), ρt, 3, ?_, htot, ?_,
          wordsT, rawsT⟩
        · cases hb : e.back with
          | false => simp
          | true =>
            rw [hb] at hback
            have hle : e.target ≤ source.blk := of_decide_eq_true hback.symm
            obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
            have hotLe : 1 ≤ eoff := layout.mono hot hsrcStart hle
            simp only [Bool.toNat_true, Nat.zero_add, Nat.add_zero]
            rw [decide_eq_true (by omega)]; simp
        · rw [h0]
          exact CursorRaw.head_loop lookup targetLookup layout (h0 ▸ targetBlockLookup) hlg _ ρt
    · exact .inr hfailCo
  · exact .inr (withCoercedArgs_fails targetLookup held hwca extension labeled opened hsup
      words raws hlive hvs hfit)

/-- **Coercing and jumping into the loop-header guard (Block `1`)** on a self-tail backedge
(`e.target = 0`) of a loop-guarded `PtrEq` function on the plain-RC `LowerRaw` route. -/
theorem CursorRaw.jump_to_loop_guard {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    {fnLir : Lir.Func} {b1 : Lir.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (targetBlockLookup : fd.blocks[0]? = some targetBlock)
    (fnLookup : lp.funcs[source.fn]? = some fnLir)
    (hblk0 : fnLir.blocks[0]? = some { term := .jump ⟨1, fnLir.params.map .v⟩ })
    (hblk1 : fnLir.blocks[1]? = some b1)
    (cursor : CursorRaw R P lp source target)
    (empty : source.rest = []) {e : Cfg.Edge} (hterm : block.term = .jump e)
    (he0 : e.target = 0) (hb1len : b1.params.length = targetBlock.params.length)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env e.args = some vs)
    (hfit : WantsFit (R.paramWidths source.fn 0) vs)
    (hlen : targetBlock.params.length = vs.length)
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    (∃ cost wds ρ1 ρg,
      1 ≤ cost ∧
      SlotsRelW addresses (R.paramWidths source.fn 0) vs wds ∧
      Lir.bindParams ρ1 b1.params wds = some ρg ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context,
          stack := { fn := source.fn, label := 1, pos := 0, env := ρg } :: callers }) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [fnLookup] at targetLookup; cases targetLookup
  rw [empty] at lowering
  have htermRun := restRaw_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [LowerRaw.termRaw] at htermRun
  have hedge : e ∈ block.term.edges := by rw [hterm]; simp [Cfg.Term.edges]
  have hback : e.back = decide (e.target ≤ source.blk) := layout.edges blockLookup hedge
  have hbeq : (e.back == decide (e.target ≤ source.blk)) = true := by simp [hback]
  simp only [hbeq, ↓reduceIte] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  obtain ⟨-, rfl⟩ := hpure
  have hmf : mergedOf fd = false := by
    unfold mergedOf
    have hany : (fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = true :=
      List.any_eq_true.mpr ⟨block, List.mem_of_getElem? blockLookup,
        List.any_eq_true.mpr ⟨e, hedge, by simp [he0]⟩⟩
    simp [hany]
  have hstart0 : starts.get? 0 = some 1 := by
    obtain ⟨o0, ho0, h1 | h2 | ⟨_, _, hbr, _⟩ | h5⟩ := layout.entry targetBlockLookup
    · rw [hmf] at h1; cases h1.1
    · have hj0 := h2.2.1
      rw [hblk0, Option.some.injEq] at hj0
      have ht := congrArg Lir.Block.term hj0
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      rw [ht.1]; exact ho0
    · rw [hblk0] at hbr; cases hbr
    · exact h5.2.1
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ e.args, LiveArg (Fused R.base fd) a := fun a ha =>
    fused_term_live blockLookup (args := e.args) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  rw [he0] at hwca
  rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, rfl⟩
  · rw [close_run] at hk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    obtain ⟨_, _, ho1⟩ := mono_coerceArgs source.fn R (R.paramWidths source.fn 0) e.args hco labeled opened
    have hC1 : Ext chunk st₁ := (grows_close ho1 _).ext extension
    rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
        fnLookup held hco hC1 labeled opened hsup words raws hlive hvs hfit with
      ⟨ρl₁, ws', hstarCo, _, hlas, hslots, _⟩ | hfailCo
    · obtain ⟨ρg, hbindG⟩ := bindParams_some ρl₁ (ps := b1.params) (ws := ws')
        (by rw [hb1len, hlen, hslots.length_eq])
      have hclosed : ClosedAt fnLir off st₁ (.jump ⟨1, las⟩) :=
        closedAt_of held (Grows.refl _) extension
          (by simp [resolveTerm, resolveEdge, resolveTgt, hstart0, bind, Except.bind, pure,
            Except.pure])
      obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
        fnLookup hlb hsize.symm htermL hlas hblk1 hbindG
      obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
      have h1le : 1 ≤ eoff := layout.mono hstart0 hsrcStart (Nat.zero_le _)
      have hback1 : decide (1 ≤ off + st₁.cur) = true := decide_eq_true (by omega)
      rw [hback1] at hjmp
      refine .inl ⟨0 + 1, ws', ρl₁, ρg, by omega, hslots, hbindG, ?_⟩
      simpa [Lir.atState] using hstarCo.trans (Lir.star_of_step hjmp)
    · exact .inr hfailCo
  · exact .inr (withCoercedArgs_fails fnLookup held hwca extension labeled opened hsup
      words raws hlive hvs hfit)

/-! ## Section 3: `CursorRaw.tail_step` (All 4 `(R.retWidth f, R.retWidth g)` Cases!) -/

private theorem retAt_return_step {lp : Lir.Program} {afterCallee caller : Lir.Frame}
    {mem : X86.Memory} {ctx retW : Word} {rest : List Lir.Frame} {dst : Nat}
    (hret : RetAt lp afterCallee retW) (hdsts : caller.dsts = [dst]) :
    Lir.step lp { mem, ctx, stack := afterCallee :: caller :: rest } =
      .next { mem, ctx, stack := { caller with env := caller.env.insert dst retW, dsts := [] } :: rest } false := by
  obtain ⟨_, F, lb, la, hF, hlb, hpos, hterm, hla⟩ := hret
  exact Lir.step_ret_caller (vals := [retW]) hF hlb hpos hterm
    (by simp [Lir.evalArgs_cons, Lir.evalArgs_nil, hla])
    (by simp [hdsts, Lir.bindParams])

/-- **`CursorRaw.tail_step`**: simulates `.tcall g as` under `LowerRaw`, handling BOTH direct tail
calls (`retWidth f` and `retWidth g` have the same raw-ness) and coercion-wrapped tail calls
(`.call [t] g las; shr/deliverRaw; .ret`)! -/
theorem CursorRaw.tail_step {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CursorRaw R P lp source target)
    (empty : source.rest = []) {g : Nat} {as : List Fir.Arg} (hterm : block.term = .tcall g as)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env as = some vs)
    (hfitArgs : WantsFit (R.paramWidths g 0) vs)
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    (∃ ws',
      SlotsRelW addresses (R.paramWidths g 0) vs ws' ∧
      ∀ {callee : Lir.Frame}, Lir.enter lp g ws' = some callee →
        -- Direct tail call (same raw-ness)
        ((R.retWidth source.fn).isSome = (R.retWidth g).isSome ∧
         Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } 1
           { mem, ctx := context, stack := callee :: callers }) ∨
        -- Wrapped tail call (mismatched raw-ness: `.call [t] g las` + coerce + `.ret`)
        (∃ callerFrame : Lir.Frame,
          Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } 1
            { mem, ctx := context, stack := callee :: callerFrame :: callers } ∧
          ∀ {addresses' : AddressMap} {mem' : X86.Memory} {res : Own.RVal} {retW : Word}
              {afterCallee : Lir.Frame},
            RetAt lp afterCallee retW →
            SlotValW addresses' (R.retWidth g) res retW →
            WantFit (R.retWidth source.fn) res →
            (∃ finalFrame finalW,
              Sem.Star (Lir.semStep lp)
                { mem := mem', ctx := context, stack := afterCallee :: callerFrame :: callers } 0
                { mem := mem', ctx := context, stack := finalFrame :: callers } ∧
              RetAt lp finalFrame finalW ∧
              SlotValW addresses' (R.retWidth source.fn) res finalW) ∨
            Sem.Fails (Lir.semStep lp)
              { mem := mem', ctx := context, stack := afterCallee :: callerFrame :: callers })) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, _, _, held, lowering, extension, labeled, opened, fresh,
    _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restRaw_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [LowerRaw.termRaw] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  obtain ⟨-, hfin⟩ := hpure
  subst stMid
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a := fun a ha =>
    fused_term_live blockLookup (args := as) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, hcl⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R (R.paramWidths g 0) as hco labeled opened
    have hgTail : Grows st₁ final := by
      split at hk
      · rw [close_run] at hk; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk; exact grows_close ho1 _
      · rw [close_run] at hk; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk; exact grows_close ho1 _
      · obtain ⟨t, sA, hA, hB⟩ := run_bind hk
        obtain ⟨hgA, hlA, hoA⟩ := Mono.freshReg' hA hl1 ho1
        obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
        obtain ⟨hgB, hlB, hoB⟩ := Mono.emit' _ hB1 hlA hoA
        obtain ⟨u, sC, hC1, hC2⟩ := run_bind hB2
        have hbin : Mono (bin .shr (.v t) (.imm 1)) := by unfold bin temp assign; mono
        obtain ⟨hgC, _, hoC⟩ := hbin hC1 hlB hoB
        rw [close_run] at hC2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hC2
        subst hC2
        exact ((hgA.trans hgB).trans hgC).trans (grows_close hoC _)
      · obtain ⟨t, sA, hA, hB⟩ := run_bind hk
        obtain ⟨hgA, hlA, hoA⟩ := Mono.freshReg' hA hl1 ho1
        obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
        obtain ⟨hgB, hlB, hoB⟩ := Mono.emit' _ hB1 hlA hoA
        obtain ⟨r, sC, hC1, hC2⟩ := run_bind hB2
        obtain ⟨hgC, hlC, hoC⟩ := Mono.freshReg' hC1 hlB hoB
        obtain ⟨_, sD, hD1, hD2⟩ := run_bind hC2
        obtain ⟨hgD, _, hoD⟩ := mono_deliverRaw r none _ (.v t) hD1 hlC hoC
        rw [close_run] at hD2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hD2
        subst hD2
        exact (((hgA.trans hgB).trans hgC).trans hgD).trans (grows_close hoD _)
    have hC1 : Ext chunk st₁ := hgTail.ext extension
    rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
        targetLookup held hco hC1 labeled opened hsup words raws hlive hvs hfitArgs with
      ⟨ρl₁, ws', hstarCo, _, hlas, hslots, _⟩ | hfailCo
    · refine .inl ⟨ws', hslots, fun {callee} henter => ?_⟩
      cases hrf : R.retWidth source.fn with
      | none =>
        cases hrg : R.retWidth g with
        | none =>
          simp only [hrf, hrg, close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨lb, hlb, hsize, htermL⟩ :=
            closedAt_of held (Grows.refl _) extension (t := .tail g las) rfl
          have hstep := Lir.step_tail (p := lp) (mem := mem) (ctx := context) (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length, env := ρl₁ })
            targetLookup hlb hsize.symm htermL hlas henter
          exact .inl ⟨rfl, by simpa using hstarCo.trans (Lir.star_of_step hstep)⟩
        | some wg =>
          -- Wrapped (none, some wg): call [t] g las; deliverRaw r none wg (.v t); ret (.v r)
          simp only [hrf, hrg] at hk
          obtain ⟨t, sA, hA, hB⟩ := run_bind hk
          have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
          rw [hfrA] at hA; simp only [Except.ok.injEq, Prod.mk.injEq] at hA
          obtain ⟨rfl, rfl⟩ := hA
          obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
          simp only [emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hB1
          subst hB1
          obtain ⟨r, sC, hC1, hC2⟩ := run_bind hB2
          let sCall : Lir.Stmt := .call [st₁.fresh] g las
          let stCall0 : St := { st₁ with acc := [sCall].reverse ++ st₁.acc, fresh := st₁.fresh + 1 }
          let stCall : St := { st₁ with acc := [sCall].reverse ++ st₁.acc, fresh := st₁.fresh + 2 }
          have hfrC : freshReg.run stCall0 = .ok (st₁.fresh + 1, stCall) := rfl
          change freshReg.run stCall0 = .ok (r, sC) at hC1
          rw [hfrC] at hC1; simp only [Except.ok.injEq, Prod.mk.injEq] at hC1
          obtain ⟨rfl, rfl⟩ := hC1
          obtain ⟨_, sD, hD1, hD2⟩ := run_bind hC2
          rw [close_run] at hD2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hD2
          subst hD2
          have hlC : Labels stCall := labels_acc [sCall] _ hl1
          have hoC : Open stCall := open_acc [sCall] _ ho1
          obtain ⟨hgD, hlD, hoD⟩ := mono_deliverRaw (st₁.fresh + 1) none wg (.v st₁.fresh) hD1 hlC hoC
          have hCCall : Ext chunk stCall := (hgD.trans (grows_close hoD _)).ext extension
          have hCD : Ext chunk sD := (grows_close hoD _).ext extension
          obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
            holds_open held [Lir.Stmt.call [st₁.fresh] g las] (st₁.fresh + 2) hCCall ho1
          have hpos : st₁.acc.length < output.body.size := by
            rw [← Array.length_toList, hstmts]; simp
          have hstmt : output.body[st₁.acc.length] = .call [st₁.fresh] g las := by
            rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hcallStep := Lir.step_call (p := lp) (mem := mem) (ctx := context) (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length, env := ρl₁ })
            targetLookup hblk hpos hstmt hlas henter
          let callerFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁, dsts := [st₁.fresh] }
          refine .inr ⟨callerFrame, by simpa [callerFrame] using hstarCo.trans (Lir.star_of_step hcallStep), ?_⟩
          intro addresses' mem' res retW afterCallee hretC hslotG _
          obtain ⟨n, rfl, hlt, hto⟩ := RawValW.lit hslotG
          have hretStep := retAt_return_step hretC (mem := mem') (ctx := context)
            (caller := callerFrame) (rest := callers) (dst := st₁.fresh) rfl
          let postFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁.insert st₁.fresh retW, dsts := [] }
          have hstPost : Lir.atState mem' context source.fn (off + stCall.cur) stCall.acc.length
              (ρl₁.insert st₁.fresh retW) callers =
              { mem := mem', ctx := context, stack := postFrame :: callers } := by
            simp [Lir.atState, stCall, postFrame]
          have htoNat : retW.toNat = n := by
            rw [hto, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (width_size_le_u64 wg))]
          rcases deliverRaw_run (addresses := addresses') (ρl := ρl₁.insert st₁.fresh retW)
              (mem := mem') (ctx := context) (rest := callers)
              targetLookup held hD1 hCD hlC hoC (by simp) htoNat hlt (fun _ h => by cases h) with
            ⟨ρlD, wOut, hstarD, hρr, hslotOut, _⟩ | ⟨_, _, _, hfailD⟩
          · have hclosed : ClosedAt function off sD (.ret [.v (st₁.fresh + 1)]) :=
              closedAt_of held (Grows.refl _) extension (by simp [resolveTerm, pure, Except.pure])
            obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
            let finalFrame : Lir.Frame :=
              { fn := source.fn, label := off + sD.cur, pos := sD.acc.length, env := ρlD }
            refine .inl ⟨finalFrame, wOut, ?_,
              ⟨rfl, function, lb, .v (st₁.fresh + 1), targetLookup, hlb, hsize.symm, htermL, hρr⟩,
              hslotOut⟩
            have h1 := Lir.star_of_step hretStep
            rw [← hstPost] at h1
            exact h1.trans hstarD
          · right
            have h1 := Lir.star_of_step hretStep
            rw [← hstPost] at h1
            obtain ⟨c, fS, r, hrF, hsF⟩ := hfailD
            exact ⟨0 + c, fS, r, h1.trans hrF, hsF⟩
      | some wf =>
        cases hrg : R.retWidth g with
        | some wg =>
          simp only [hrf, hrg, close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨lb, hlb, hsize, htermL⟩ :=
            closedAt_of held (Grows.refl _) extension (t := .tail g las) rfl
          have hstep := Lir.step_tail (p := lp) (mem := mem) (ctx := context) (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length, env := ρl₁ })
            targetLookup hlb hsize.symm htermL hlas henter
          exact .inl ⟨rfl, by simpa using hstarCo.trans (Lir.star_of_step hstep)⟩
        | none =>
          -- Wrapped (some wf, none): call [t] g las; u ← bin .shr (.v t) (.imm 1); ret u
          simp only [hrf, hrg] at hk
          obtain ⟨t, sA, hA, hB⟩ := run_bind hk
          have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
          rw [hfrA] at hA; simp only [Except.ok.injEq, Prod.mk.injEq] at hA
          obtain ⟨rfl, rfl⟩ := hA
          obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
          simp only [emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hB1
          subst hB1
          obtain ⟨u, sC, hC1, hC2⟩ := run_bind hB2
          let sCall : Lir.Stmt := .call [st₁.fresh] g las
          let sShr : Lir.Stmt := .assign (st₁.fresh + 1) (.bin .shr .w64 (.v st₁.fresh) (.imm 1))
          let stCall : St := { st₁ with acc := [sCall].reverse ++ st₁.acc, fresh := st₁.fresh + 1 }
          let stShr : St := { stCall with acc := [sShr].reverse ++ stCall.acc, fresh := st₁.fresh + 2 }
          have hbinRun : (bin .shr (.v st₁.fresh) (.imm 1)).run stCall =
              .ok (.v (st₁.fresh + 1), stShr) := rfl
          change (bin .shr (.v st₁.fresh) (.imm 1)).run stCall = .ok (u, sC) at hC1
          rw [hbinRun] at hC1; simp only [Except.ok.injEq, Prod.mk.injEq] at hC1
          obtain ⟨rfl, rfl⟩ := hC1
          rw [close_run] at hC2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hC2
          subst hC2
          have hoCall : Open stCall := open_acc [sCall] _ ho1
          have hoShr : Open stShr := open_acc [sShr] _ hoCall
          have hCShr : Ext chunk stShr := (grows_close hoShr _).ext extension
          have hCCall : Ext chunk stCall :=
            ((grows_acc [sShr] (st₁.fresh + 2) (Nat.le_succ _)).trans (grows_close hoShr _)).ext extension
          obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
            holds_open held [Lir.Stmt.call [st₁.fresh] g las] (st₁.fresh + 1) hCCall ho1
          have hpos : st₁.acc.length < output.body.size := by
            rw [← Array.length_toList, hstmts]; simp
          have hstmt : output.body[st₁.acc.length] = .call [st₁.fresh] g las := by
            rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hcallStep := Lir.step_call (p := lp) (mem := mem) (ctx := context) (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length, env := ρl₁ })
            targetLookup hblk hpos hstmt hlas henter
          let callerFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁, dsts := [st₁.fresh] }
          refine .inr ⟨callerFrame, by simpa [callerFrame] using hstarCo.trans (Lir.star_of_step hcallStep), ?_⟩
          intro addresses' mem' res retW afterCallee hretC hslotG hfitF
          obtain ⟨n, rfl, hltWf⟩ := hfitF
          have hretStep := retAt_return_step hretC (mem := mem') (ctx := context)
            (caller := callerFrame) (rest := callers) (dst := st₁.fresh) rfl
          let postFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁.insert st₁.fresh retW, dsts := [] }
          have hstPost : Lir.atState mem' context source.fn (off + stCall.cur) stCall.acc.length
              (ρl₁.insert st₁.fresh retW) callers =
              { mem := mem', ctx := context, stack := postFrame :: callers } := by
            simp [Lir.atState, stCall, postFrame]
          have hxShr : Lir.execList (ρl₁.insert st₁.fresh retW) mem' context [sShr] =
              some (((ρl₁.insert st₁.fresh retW).insert (st₁.fresh + 1) (retW >>> 1)), mem') := by
            simp [sShr, lir_eval]
          have hstarShr := straight_star (rest := callers) targetLookup held hCShr hoCall
            (by simp [sShr, Lir.Stmt.isCall]) hxShr
          have hclosed : ClosedAt function off stShr (.ret [.v (st₁.fresh + 1)]) :=
            closedAt_of held (Grows.refl _) extension (by simp [resolveTerm, pure, Except.pure])
          obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
          let ρlFin := (ρl₁.insert st₁.fresh retW).insert (st₁.fresh + 1) (retW >>> 1)
          let finalFrame : Lir.Frame :=
            { fn := source.fn, label := off + stShr.cur, pos := stShr.acc.length, env := ρlFin }
          have hshrToNat : (retW >>> 1).toNat = n := by
            simp only [SlotValW, valueWord, Rt.natWord] at hslotG
            split at hslotG
            · rename_i hlt63
              unfold Rt.natLimit at hlt63
              simp only [Option.some.injEq] at hslotG
              subst hslotG
              rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', show UInt64.toNat 1 = 1 by decide,
                Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, show 2 ^ (1 % 64) = 2 by decide]
              omega
            · cases hslotG
          refine .inl ⟨finalFrame, retW >>> 1, ?_,
            ⟨rfl, function, lb, .v (st₁.fresh + 1), targetLookup, hlb, hsize.symm, htermL,
              by simp [finalFrame, ρlFin]⟩,
            RawValW.of_toNat hshrToNat (WantFit.lt_size_of_toNat hltWf hshrToNat)⟩
          have h1 := Lir.star_of_step hretStep
          rw [← hstPost] at h1
          exact h1.trans hstarShr
    · exact .inr hfailCo
  · exact .inr (withCoercedArgs_fails targetLookup held hwca extension labeled opened hsup
      words raws hlive hvs hfitArgs)

/-! ## Section 4: Empty-Arg `switchRaw` / `fusedSwitchRaw` Equivalence & `CursorRaw.switch_step` -/

theorem edgeRaw_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {e : Cfg.Edge}
    (hnil : e.args = []) (hback : e.back = decide (e.target ≤ src)) (st : St) :
    (LowerRaw.edgeRaw f R src e).run st = .ok (⟨.blk e.target, []⟩, st) ∧
    (Lower.edge f R.base src e).run st = .ok (⟨.blk e.target, []⟩, st) := by
  have hbeq : (e.back == decide (e.target ≤ src)) = true := by simp [hback]
  constructor
  · simp [LowerRaw.edgeRaw, LowerRaw.edgeDirect, LowerRaw.edgeNeedsCoerce, Lower.operandsAt,
      hnil, hbeq, StateT.run, pure, StateT.pure, Except.pure, bind, StateT.bind, Except.bind,
      MonadLift.monadLift, liftM, monadLift, StateT.lift]
  · simp [Lower.edge, Lower.operandsAt, hnil, hbeq, StateT.run, pure, StateT.pure, Except.pure,
      bind, StateT.bind, Except.bind, MonadLift.monadLift, liftM, monadLift, StateT.lift]

theorem chainRaw_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} (x : Lir.Arg) :
    ∀ (tests : List (Lir.Arg × Cfg.Edge)) (els : Cfg.Edge) (st : St),
      (∀ p ∈ tests, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)) →
      els.args = [] → els.back = decide (els.target ≤ src) →
      (LowerRaw.chainRaw f R src x tests els).run st =
        (Lower.chain x (tests.map fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)))
          ⟨.blk els.target, []⟩).run st
  | [], els, st, _, hels, hback => by
    simp only [LowerRaw.chainRaw, List.map_nil, Lower.chain]
    rw [run_bind_eq (edgeRaw_nil_eq hels hback st).1]
  | [(w, e)], els, st, ht, hels, hback => by
    obtain ⟨he, heb⟩ := ht (w, e) (by simp)
    simp only [LowerRaw.chainRaw, List.map_cons, List.map_nil, Lower.chain]
    rw [run_bind_eq (edgeRaw_nil_eq he heb st).1, run_bind_eq (edgeRaw_nil_eq hels hback st).1]
  | (w, e) :: p :: rest, els, st, ht, hels, hback => by
    obtain ⟨he, heb⟩ := ht (w, e) (by simp)
    simp only [LowerRaw.chainRaw, List.map_cons, Lower.chain]
    rw [run_bind_eq (edgeRaw_nil_eq he heb st).1]
    simp only [newLabel, close, openAt, StateT.run, bind, StateT.bind, pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
      Except.bind, Except.pure]
    exact chainRaw_nil_eq x (p :: rest) els _
      (fun q hq => ht q (List.mem_cons_of_mem _ hq)) hels hback

private theorem unsnoc_map {α β : Type} (g : α → β) :
    ∀ (xs : List α), unsnoc (xs.map g) = (unsnoc xs).map fun (init, last) => (init.map g, g last)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, unsnoc]
    rw [show unsnoc (g b :: rest.map g) = unsnoc ((b :: rest).map g) from rfl, unsnoc_map g (b :: rest)]
    cases unsnoc (b :: rest) <;> rfl

theorem chainOrRaw_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} (x : Lir.Arg)
    (tests : List (Lir.Arg × Cfg.Edge)) (d : Option Cfg.Edge) (st : St)
    (ht : ∀ p ∈ tests, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) :
    (LowerRaw.chainOrRaw f R src x tests d).run st =
      (Lower.chainOr x (tests.map fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)))
        (d.map fun e => (⟨.blk e.target, []⟩ : PEdge))).run st := by
  cases d with
  | some els =>
    obtain ⟨hels, hback⟩ := hd els rfl
    exact chainRaw_nil_eq x tests els st ht hels hback
  | none =>
    simp only [LowerRaw.chainOrRaw, Option.map_none, Lower.chainOr, unsnoc_map]
    cases hu : unsnoc tests with
    | none => rfl
    | some p =>
      obtain ⟨init, w, last⟩ := p
      have hsub : ∀ q ∈ init, q ∈ tests := by
        intro q hq
        have hEq := unsnoc_eq hu
        rw [hEq]; exact List.mem_append_left _ hq
      have hlast : (w, last) ∈ tests := by
        have hEq := unsnoc_eq hu
        rw [hEq]; simp
      obtain ⟨hln, hlb⟩ := ht (w, last) hlast
      exact chainRaw_nil_eq x init last st (fun q hq => ht q (hsub q hq)) hln hlb

private theorem mapM_switchAlt_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ (alts : List (Key.CtorKey × Cfg.Edge)) (st : St)
      (_ : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src)),
      (alts.mapM (Lower.switchAlt f R.base src)).run st =
        match (alts.mapM (LowerRaw.switchKindRaw f R src)).run st with
        | .error err => .error err
        | .ok (es, st') => .ok (es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge)), st')
  | [], st, _ => rfl
  | (k, e) :: alts, st, halts => by
    obtain ⟨hnil, hback⟩ := halts (k, e) (by simp)
    simp only [List.mapM_cons]
    cases hk : keyKind R.base k with
    | none =>
      simp [Lower.switchAlt, LowerRaw.switchKindRaw, hk, StateT.run, bind, StateT.bind,
        Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]
    | some kind =>
      have hedge := (edgeRaw_nil_eq (f := f) (R := R) (src := src) hnil hback st).2
      have h1 : (Lower.switchAlt f R.base src (k, e)).run st = .ok ((kind, ⟨.blk e.target, []⟩), st) := by
        simp only [Lower.switchAlt, hk]
        rw [run_bind_eq hedge]; rfl
      have h2 : (LowerRaw.switchKindRaw f R src (k, e)).run st = .ok ((kind, e), st) := by
        simp [LowerRaw.switchKindRaw, hk, StateT.run, pure, StateT.pure, Except.pure]
      rw [run_bind_eq h1, run_bind_eq h2]
      have ih := mapM_switchAlt_nil_eq (f := f) (R := R) (src := src) alts st
        (fun q hq => halts q (List.mem_cons_of_mem _ hq))
      cases hrest : (alts.mapM (LowerRaw.switchKindRaw f R src)).run st with
      | error err =>
        rw [hrest] at ih
        simp only [StateT.run, bind, StateT.bind, Except.bind] at ih hrest ⊢
        rw [ih, hrest]
      | ok p =>
        rw [hrest] at ih
        rw [run_bind_eq ih, run_bind_eq hrest]
        rfl

private theorem mapM_edgeRaw_nat_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ (es : List (KeyKind × Cfg.Edge)) (st : St)
      (_ : ∀ p ∈ es, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)),
      (es.mapM fun p => (do pure (p.1, ← LowerRaw.edgeRaw f R src p.2) : M (KeyKind × PEdge))).run st =
        .ok (es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge)), st)
  | [], st, _ => rfl
  | (k, e) :: es, st, hes => by
    obtain ⟨hnil, hback⟩ := hes (k, e) (by simp)
    simp only [List.mapM_cons]
    have h1 : (do pure (k, ← LowerRaw.edgeRaw f R src e) : M (KeyKind × PEdge)).run st =
        .ok ((k, ⟨.blk e.target, []⟩), st) := by
      rw [run_bind_eq (edgeRaw_nil_eq (f := f) (R := R) (src := src) hnil hback st).1]; rfl
    rw [run_bind_eq h1, run_bind_eq (mapM_edgeRaw_nat_nil_eq es st (fun q hq => hes q (List.mem_cons_of_mem _ hq)))]
    rfl

private theorem switchKindRaw_mem {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {es : List (KeyKind × Cfg.Edge)} {st st' : St},
      (alts.mapM (LowerRaw.switchKindRaw f R src)).run st = .ok (es, st') →
      st' = st ∧ ∀ p ∈ es, ∃ k, (k, p.2) ∈ alts
  | [], es, st, st', h => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | (k, e) :: alts, es, st, st', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨p, st₁, h1, h2⟩ := run_bind h
    unfold LowerRaw.switchKindRaw at h1
    cases hk : keyKind R.base k with
    | none => simp [hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.run] at h1
    | some kind =>
      simp only [hk, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rest, st₂, h3, h4⟩ := run_bind h2
      obtain ⟨rfl, hmem⟩ := switchKindRaw_mem h3
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine ⟨rfl, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨k, by simp⟩
      · obtain ⟨k', hk'⟩ := hmem q hq
        exact ⟨k', List.mem_cons_of_mem _ hk'⟩

/-- **`switchRaw_nil_eq`**: when every switch edge has `args = []`, valid `back` flag, and the
scrutinee `x` is tagged (`R.varWidth f x = none`), `LowerRaw.switchRaw` produces the EXACT same
monadic result as `Lower.switch`! -/
theorem switchRaw_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src x : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st : St}
    (hxTagged : R.varWidth f x = none)
    (halts : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) :
    (LowerRaw.switchRaw f R src x alts d).run st =
      (Lower.switch f R.base src x alts d).run st := by
  unfold LowerRaw.switchRaw Lower.switch
  cases hsk : (alts.mapM (LowerRaw.switchKindRaw f R src)).run st with
  | error err =>
    have hL := mapM_switchAlt_nil_eq (f := f) (R := R) (src := src) alts st halts
    rw [hsk] at hL
    simp only [StateT.run, bind, StateT.bind, Except.bind] at hsk hL ⊢
    rw [hsk, hL]
  | ok p =>
    obtain ⟨es, st₁⟩ := p
    obtain ⟨hst1, hmemEs⟩ := switchKindRaw_mem hsk
    subst st₁
    have hesOk : ∀ q ∈ es, q.2.args = [] ∧ q.2.back = decide (q.2.target ≤ src) := by
      intro q hq
      obtain ⟨k, hk⟩ := hmemEs q hq
      exact halts (k, q.2) hk
    have hL : (alts.mapM (Lower.switchAlt f R.base src)).run st =
        .ok (es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge)), st) := by
      rw [mapM_switchAlt_nil_eq alts st halts, hsk]
    have hdR : (d.mapM (LowerRaw.edgeRaw f R src)).run st =
        .ok (d.map fun e => (⟨.blk e.target, []⟩ : PEdge), st) := by
      cases d with
      | none => rfl
      | some e =>
        obtain ⟨hnil, hback⟩ := hd e rfl
        have h1 := (edgeRaw_nil_eq (f := f) (R := R) (src := src) hnil hback st).1
        simp only [StateT.run] at h1
        simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure, h1]
    have hdL : (d.mapM (Lower.edge f R.base src)).run st =
        .ok (d.map fun e => (⟨.blk e.target, []⟩ : PEdge), st) := by
      cases d with
      | none => rfl
      | some e =>
        obtain ⟨hnil, hback⟩ := hd e rfl
        have h1 := (edgeRaw_nil_eq (f := f) (R := R) (src := src) hnil hback st).2
        simp only [StateT.run] at h1
        simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure, h1]
    rw [run_bind_eq hsk, run_bind_eq hL, run_bind_eq hdL]
    have hfilt : ((es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))).filter (·.1.isNat)).length =
        (es.filter (·.1.isNat)).length := by
      rw [List.filter_map, List.length_map]; rfl
    have hisEmpty : ((es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))).filter (·.1.isNat)).isEmpty =
        (es.filter (·.1.isNat)).isEmpty := by
      rw [List.filter_map, List.isEmpty_map]; rfl
    dsimp only
    rw [hisEmpty]
    cases hnat : (es.filter (·.1.isNat)).isEmpty with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, hfilt, List.length_map]
      split
      · rw [run_bind_eq (mapM_edgeRaw_nat_nil_eq es st hesOk), run_bind_eq hdR]
        simp [hxTagged]
      · rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcellsEq : ∀ (l : List (KeyKind × Cfg.Edge)),
          cellTests (l.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))) =
          (l.filterMap fun (k, e) => match k with | .cell t => some (Lir.Arg.imm (UInt64.ofNat t), e) | _ => none).map
            fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)) := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          obtain ⟨k, e⟩ := hd
          cases k <;> simp only [cellTests, cellTest, List.map_cons, List.filterMap_cons] at ih ⊢
          all_goals try exact ih
          rw [ih]
      have himmsEq : ∀ (l : List (KeyKind × Cfg.Edge)),
          immTests (l.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))) =
          (l.filterMap fun (k, e) => match k with | .imm w => some (Lir.Arg.imm w, e) | _ => none).map
            fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)) := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          obtain ⟨k, e⟩ := hd
          cases k <;> simp only [immTests, immTest, List.map_cons, List.filterMap_cons] at ih ⊢
          all_goals try exact ih
          rw [ih]
      let cells := es.filterMap fun (k, e) => match k with | .cell t => some (Lir.Arg.imm (UInt64.ofNat t), e) | _ => none
      let imms := es.filterMap fun (k, e) => match k with | .imm w => some (Lir.Arg.imm w, e) | _ => none
      have hcellsOk : ∀ p ∈ cells, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src) := by
        intro p hp
        obtain ⟨q, hq, hfm⟩ := List.mem_filterMap.mp hp
        cases hq1 : q.1 with
        | cell t => simp only [hq1, Option.some.injEq] at hfm; subst hfm; exact hesOk q hq
        | zero | succ | imm _ => simp [hq1] at hfm
      have himmsOk : ∀ p ∈ imms, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src) := by
        intro p hp
        obtain ⟨q, hq, hfm⟩ := List.mem_filterMap.mp hp
        cases hq1 : q.1 with
        | imm w => simp only [hq1, Option.some.injEq] at hfm; subst hfm; exact hesOk q hq
        | zero | succ | cell _ => simp [hq1] at hfm
      have hmixEq : ∀ (cs' ims' : List (Lir.Arg × Cfg.Edge)) (d' : Option Cfg.Edge),
          (∀ p ∈ cs', p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)) →
          (∀ p ∈ ims', p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)) →
          (∀ e, d' = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) →
          (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            LowerRaw.chainOrRaw f R src (← loadTag x) cs' d'
            openAt i
            LowerRaw.chainOrRaw f R src (.v x) ims' d' : M Unit).run st =
          (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            Lower.chainOr (← loadTag x)
              (cs'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge))
            openAt i
            Lower.chainOr (.v x)
              (ims'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) : M Unit).run st := by
        intro cs' ims' d' hcs' hims' hd'
        have keyR : (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            LowerRaw.chainOrRaw f R src (← loadTag x) cs' d'
            openAt i
            LowerRaw.chainOrRaw f R src (.v x) ims' d' : M Unit).run st =
            (do
              LowerRaw.chainOrRaw f R src (.v st.fresh) cs' d'
              openAt (st.next + 1)
              LowerRaw.chainOrRaw f R src (.v x) ims' d' : M Unit).run (mixSt st x) := rfl
        have keyL : (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            Lower.chainOr (← loadTag x)
              (cs'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge))
            openAt i
            Lower.chainOr (.v x)
              (ims'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) : M Unit).run st =
            (do
              Lower.chainOr (.v st.fresh)
                (cs'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
                (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge))
              openAt (st.next + 1)
              Lower.chainOr (.v x)
                (ims'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
                (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) : M Unit).run (mixSt st x) := rfl
        rw [keyR, keyL]
        have heq1 := chainOrRaw_nil_eq (f := f) (R := R) (src := src) (.v st.fresh)
          cs' d' (mixSt st x) hcs' hd'
        simp only [StateT.run, bind, StateT.bind, Except.bind] at heq1 ⊢
        rw [heq1]
        cases Lower.chainOr (.v st.fresh) _ _ (mixSt st x) with
        | error _ => rfl
        | ok q =>
          simp only [openAt, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            MonadState.modifyGet]
          exact chainOrRaw_nil_eq (f := f) (R := R) (src := src) (.v x) ims' d' _ hims' hd'
      unfold Lower.tagSwitch
      rw [hcellsEq es, himmsEq es]
      change (match cells, imms, d with
        | [], imms, dd => LowerRaw.chainOrRaw f R src (.v x) imms dd
        | cells, [], none => do LowerRaw.chainOrRaw f R src (← loadTag x) cells none
        | cells, imms, dd => do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          LowerRaw.chainOrRaw f R src (← loadTag x) cells dd
          openAt i
          LowerRaw.chainOrRaw f R src (.v x) imms dd).run st =
        (match cells.map fun (p : Lir.Arg × Cfg.Edge) => (p.1, (⟨.blk p.2.target, []⟩ : PEdge)),
               imms.map fun (p : Lir.Arg × Cfg.Edge) => (p.1, (⟨.blk p.2.target, []⟩ : PEdge)),
               d.map fun (e : Cfg.Edge) => (⟨.blk e.target, []⟩ : PEdge) with
        | [], imms, dd => Lower.chainOr (.v x) imms dd
        | cells, [], none => do Lower.chainOr (← loadTag x) cells none
        | cells, imms, dd => do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          Lower.chainOr (← loadTag x) cells dd
          openAt i
          Lower.chainOr (.v x) imms dd).run st
      cases hcs : cells with
      | nil =>
        simp only [List.map_nil]
        exact chainOrRaw_nil_eq (.v x) imms d st himmsOk hd
      | cons c cs =>
        cases his : imms with
        | nil =>
          cases d with
          | none =>
            simp only [List.map_cons, List.map_nil, Option.map_none]
            have hload : (loadTag x).run st = .ok (.v st.fresh, loadSt st x) := rfl
            rw [run_bind_eq hload, run_bind_eq hload]
            exact chainOrRaw_nil_eq (.v st.fresh) (c :: cs) none (loadSt st x)
              (hcs ▸ hcellsOk) (fun _ h => by cases h)
          | some e =>
            exact hmixEq (c :: cs) [] (some e) (hcs ▸ hcellsOk) (by simp) hd
        | cons im ims =>
          exact hmixEq (c :: cs) (im :: ims) d (hcs ▸ hcellsOk) (his ▸ himmsOk) hd

/-- **`fusedSwitchRaw_nil_eq`**: when every switch edge has `args = []` and valid `back` flag,
`LowerRaw.fusedSwitchRaw` produces the EXACT same monadic result as `Lower.fusedSwitch`! -/
theorem fusedSwitchRaw_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat}
    {c : Lir.Cond} {la lb : Lir.Arg}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st : St}
    (halts : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) :
    (LowerRaw.fusedSwitchRaw f R src c la lb alts d).run st =
      (Lower.fusedSwitch f R.base src c la lb alts d).run st := by
  have hbe : ∀ k e, boolEdge alts d k = some e → e.args = [] ∧ e.back = decide (e.target ≤ src) := by
    intro k e hb
    unfold boolEdge at hb
    cases hf : alts.find? (fun p => k == some p.1) with
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at hb
      subst hb; exact halts p (List.mem_of_find?_eq_some hf)
    | none => simp only [hf, Option.map_none] at hb; exact hd e hb
  have hopt : ∀ k,
      ((boolEdge alts d k).mapM (LowerRaw.edgeRaw f R src)).run st =
        .ok ((boolEdge alts d k).map fun e => (⟨.blk e.target, []⟩ : PEdge), st) ∧
      ((boolEdge alts d k).mapM (Lower.edge f R.base src)).run st =
        .ok ((boolEdge alts d k).map fun e => (⟨.blk e.target, []⟩ : PEdge), st) := by
    intro k
    cases h : boolEdge alts d k with
    | none => exact ⟨rfl, rfl⟩
    | some e =>
      obtain ⟨hnil, hback⟩ := hbe k e h
      have h1 := edgeRaw_nil_eq (f := f) (R := R) (src := src) hnil hback st
      constructor
      · have h1' := h1.1; simp only [StateT.run] at h1'
        simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure, h1']
      · have h2' := h1.2; simp only [StateT.run] at h2'
        simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure, h2']
  unfold LowerRaw.fusedSwitchRaw Lower.fusedSwitch
  rw [run_bind_eq (hopt R.base.known.boolTrue).1, run_bind_eq (hopt R.base.known.boolFalse).1,
      run_bind_eq (hopt R.base.known.boolTrue).2, run_bind_eq (hopt R.base.known.boolFalse).2]

/-- **`raw_cmp_holds_of_prim`**: raw 64-bit unsigned comparison matches `Lam.Prim.sem op [p, q]`. -/
private theorem raw_cmp_holds_of_prim {op : Lam.Prim} {c : Lir.Cond} {p q : Nat} {wa wb : Word}
    (hc : compareOf op = some c) (hwa : wa.toNat = p) (hwb : wb.toNat = q) :
    Lam.Prim.sem op [p, q] = some (.bool (c.holds .w64 wa wb)) := by
  have htr : ∀ w : Word, X86.Width.truncate .w64 w = w := fun w => by
    apply UInt64.toBitVec_inj.mp
    simp only [X86.Width.truncate, X86.Width.mask, UInt64.toBitVec_and]
    exact BitVec.and_allOnes
  cases op <;> simp only [compareOf] at hc <;> try cases hc
  · simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds, htr]
    congr 2
    by_cases h : p = q
    · subst h
      have hw : wa = wb := UInt64.toNat_inj.mp (hwa.trans hwb.symm)
      simp [hw]
    · have hw : wa ≠ wb := fun e => h (by rw [← hwa, ← hwb, e])
      simp [beq_false_of_ne h, beq_false_of_ne hw]
  · simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds, htr,
      UInt64.le_iff_toNat_le, hwa, hwb]
  · simp only [Lam.Prim.sem, Lir.Cond.holds, htr, UInt64.lt_iff_toNat_lt, hwa, hwb]

/-- Helper: complete a `ReachesEdge` for an empty-arg switch edge (`e.args = []`, `tb.params = []`)
into target block `ot` at position 0, preserving `FusedWords` and `RawWordsW`! -/
private theorem complete_nil_switch_edge
    {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program} {C : List PBlock}
    {fd : Cfg.Fun} {function : Lir.Func} {starts : NatMap Nat}
    {source : Cfg.Frame} {off : Nat} {e : Cfg.Edge} {targetBlock : Cfg.Block}
    {pe : PEdge} {le : Lir.Edge} {mem : X86.Memory} {ctx : Word} {callers : List Lir.Frame}
    {ρl ρl' : Lir.Env} {s : Lir.State} {addresses : AddressMap} {bound : Nat}
    (lookup : P.fun? source.fn = some fd) (targetLookup : lp.funcs[source.fn]? = some function)
    (layout : LoweredRaw R source.fn fd function starts)
    (start : ∃ eoff, starts.get? source.blk = some eoff ∧ eoff ≤ off)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (hargs : e.args = []) (htpNil : targetBlock.params = [])
    (hok : EdgeOk C source.fn R.base e pe) (hback : e.back = decide (e.target ≤ source.blk))
    (hres : resolveEdge source.fn off starts pe = .ok le)
    (hreach : ReachesEdge lp source.fn function mem ctx callers off s le ρl')
    (hkeep : ∀ y < bound, ρl'[y]? = ρl[y]?)
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound source.env ρl)
    (raws : RawWordsW (R.varWidth source.fn) source.env ρl) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) s cost (Lir.atState mem ctx source.fn offset 0 targetEnv callers) ∧
      CursorRaw R P lp { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound source.env targetEnv ∧
      RawWordsW (R.varWidth source.fn) source.env targetEnv := by
  have hnoLoop : ¬ LoopGuardAtRaw fd function targetBlock starts := by
    intro ⟨_, _, _, _, _, _, _, gp, _, _, _, _, _, hgpLen, hgpPfx, _, _, _⟩
    rw [htpNil] at hgpLen
    simp only [List.length_nil] at hgpLen
    omega
  obtain ⟨_, _, _, _, ⟨ot, hot, _, _⟩, _, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
  rcases layout.head targetBlockLookup hot with ⟨tb, htb, htp⟩ | hloop
  · have htbParams : tb.params = [] := by
      rw [htp]; unfold headParams; simp [htpNil]
    have hpe : pe = ⟨.blk e.target, []⟩ := by
      rcases hok with ⟨las, hop, hpe⟩ | ⟨l, hop, _, _⟩
      · rw [hargs] at hop
        simp only [Lower.operandsAt, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hop
        subst hop; exact hpe
      · rw [hargs] at hop
        simp [Lower.operandsAt, pure, Except.pure] at hop
    subst hpe
    simp only [resolveEdge, resolveTgt, hot, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hres
    subst hres
    obtain ⟨c0, L, pos, hlow, hstar, hstep⟩ := hreach
    have h1 := hstep [] tb ρl' rfl htb (by simp [htbParams, Lir.bindParams])
    have words' : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound source.env ρl' :=
      words.agree fun hlkp _ => hkeep _ (words.dom hlkp)
    have raws' : RawWordsW (R.varWidth source.fn) source.env ρl' :=
      raws.agree fun hlkp _ => hkeep _ (words.dom hlkp)
    refine ⟨c0 + (decide (ot ≤ L)).toNat, ρl', ot, ?_, hstar.trans (Lir.star_of_step h1),
      CursorRaw.head lookup targetLookup layout targetBlockLookup hot (fun _ => hnoLoop)
        source.env ρl', words', raws'⟩
    cases hb : e.back with
    | false => simp
    | true =>
      rw [hb] at hback
      have hle : e.target ≤ source.blk := of_decide_eq_true hback.symm
      obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
      have hotLe : ot ≤ eoff := layout.mono hot hsrcStart hle
      simp only [Bool.toNat_true]
      rw [decide_eq_true (by omega)]; simp
  · exact absurd hloop.2.2.1 hnoLoop

private theorem useCounts_ge_two_rc {fd : Cfg.Fun} {i j : Nat} {bi bj : Cfg.Block} {x : Nat}
    (hi : fd.blocks[i]? = some bi) (hj : fd.blocks[j]? = some bj) (hne : i ≠ j)
    (h1 : x ∈ blockUses bi) (h2 : x ∈ blockUses bj) :
    2 ≤ (useCounts fd).getD x 0 := by
  rw [useCounts_getD, List.count_flatMap]
  have hsum := two_le_sum_map (fun b => (blockUses b).count x) hne hi hj
  have hc1 : 1 ≤ (blockUses bi).count x := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (blockUses bj).count x := List.count_pos_iff.mpr h2
  change _ ≤ (fd.blocks.map fun b => (blockUses b).count x).sum
  omega

private def natPickRaw (wx : Word) (z s dd : Option PEdge) : Option PEdge :=
  if wx = 0 then pick3 z dd s else pick3 s dd z

private theorem natSwitchRaw_reaches {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame} {x : Nat}
    {es : List (KeyKind × PEdge)} {dd : Option PEdge} {st st' stF : St}
    (h : (Lower.natSwitchRaw x es dd).run st = .ok ((), st'))
    (hg : Grows st' stF) (hC : Ext C stF) {ρl : Lir.Env} {wx : Word}
    (hx : ρl[x]? = some wx) {pe : PEdge}
    (hpick : natPickRaw wx (zeroEdge es) (succEdge es) dd = some pe) :
    ∃ le, resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl := by
  have hxv : (Lir.Arg.v x).eval ρl = some wx := hx
  have h0 : (Lir.Arg.imm 0).eval ρl = some 0 := rfl
  cases hz : zeroEdge es <;> cases hs : succEdge es <;> cases dd <;>
    simp only [Lower.natSwitchRaw, hz, hs] at h <;> rw [close_run] at h <;>
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h <;> subst h <;>
    simp only [natPickRaw, pick3, hz, hs] at hpick
  all_goals first
    | (obtain ⟨lt, le, hlt, hle, hr⟩ := closed_br hF hH hg hC (mem := mem) (ctx := ctx) (rest := rest) hxv h0
       by_cases hw : wx = 0
       · simp only [hw, ↓reduceIte, Option.some.injEq] at hpick
         subst hpick
         exact ⟨lt, hlt, by simpa [hw, Lir.holds_eq] using hr⟩
       · simp only [hw, ↓reduceIte, Option.some.injEq] at hpick
         subst hpick
         exact ⟨le, hle, by simpa [hw, Lir.holds_eq] using hr⟩)
    | (split at hpick <;> simp only [Option.some.injEq] at hpick <;> subst hpick <;>
        exact closed_jump hF hH hg hC ρl)
    | (split at hpick <;> simp at hpick)

private theorem mapM_switchKindRaw_nat {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat}
    (hdisj : R.base.known.natZero ≠ R.base.known.natSucc) :
    ∀ (alts : List (Key.CtorKey × Cfg.Edge)) (st : St),
      (∀ ke ∈ alts, R.base.known.natZero = some ke.1 ∨ R.base.known.natSucc = some ke.1) →
      (alts.mapM (LowerRaw.switchKindRaw f R src)).run st =
        .ok (alts.map fun (k, e) =>
          (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, e), st)
  | [], _, _ => rfl
  | (k, e) :: rest, st, hall => by
    simp only [List.mapM_cons]
    have hk : keyKind R.base k =
        some (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ) := by
      unfold keyKind
      rcases hall (k, e) (by simp) with hnz | hns
      · simp [hnz]
      · have hne : (R.base.known.natZero == some k) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          exact hdisj (he.trans hns.symm)
        simp [hne, hns]
    have h1 : (LowerRaw.switchKindRaw f R src (k, e)).run st =
        .ok ((if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, e), st) := by
      simp [LowerRaw.switchKindRaw, hk, StateT.run, pure, StateT.pure, Except.pure]
    rw [run_bind_eq h1,
      run_bind_eq (mapM_switchKindRaw_nat hdisj rest st fun q hq => hall q (List.mem_cons_of_mem _ hq))]
    rfl

private theorem natPickRaw_of_selectEdge {K : Lam.Known}
    (hdisj : K.natZero ≠ K.natSucc) {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hall : ∀ ke ∈ alts, K.natZero = some ke.1 ∨ K.natSucc = some ke.1)
    {n : Nat} (hlt64 : n < 2 ^ 64) {key : Key.CtorKey} {e : Cfg.Edge}
    (hkey : (n = 0 ∧ K.natZero = some key) ∨ (n ≠ 0 ∧ K.natSucc = some key))
    (hsel : Cfg.selectEdge key alts d = some e) :
    natPickRaw (UInt64.ofNat n)
      (zeroEdge (alts.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))))
      (succEdge (alts.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))))
      (d.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) = some ⟨.blk e.target, []⟩ := by
  have hzeroAux : ∀ (l : List (Key.CtorKey × Cfg.Edge)),
      (∀ ke ∈ l, K.natZero = some ke.1 ∨ K.natSucc = some ke.1) →
      K.natZero = some key →
      match zeroEdge (l.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))) with
      | some pe => Cfg.selectEdge key l d = some e → pe = ⟨.blk e.target, []⟩
      | none => Cfg.selectEdge key l d = d := by
    intro l
    induction l with
    | nil => intro _ _; simp [zeroEdge, Cfg.selectEdge]
    | cons hd tl ih =>
      intro hl hnz
      obtain ⟨k, e'⟩ := hd
      have htl := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hnz
      rcases hl (k, e') (by simp) with hkz | hks
      · have hkeq : k = key := Option.some.inj (hkz.symm.trans hnz)
        subst hkeq
        have hkzB : (K.natZero == some k) = true := by simp [hkz]
        simp only [List.map_cons, hkzB, ↓reduceIte, zeroEdge, List.find?_cons,
          isZero, Option.map_some, Cfg.selectEdge, Option.some.injEq]
        intro he; subst he; rfl
      · have hneZ : (K.natZero == some k) = false := by
          rw [beq_eq_false_iff_ne]; intro he; exact hdisj (he.trans hks.symm)
        have hneK : k ≠ key := fun he => hdisj (hnz.trans (he ▸ hks.symm))
        simp only [List.map_cons, hneZ, Bool.false_eq_true, ↓reduceIte, zeroEdge, List.find?_cons,
          isZero, Cfg.selectEdge, hneK]
        exact htl
  have hsuccAux : ∀ (l : List (Key.CtorKey × Cfg.Edge)),
      (∀ ke ∈ l, K.natZero = some ke.1 ∨ K.natSucc = some ke.1) →
      K.natSucc = some key →
      match succEdge (l.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))) with
      | some pe => Cfg.selectEdge key l d = some e → pe = ⟨.blk e.target, []⟩
      | none => Cfg.selectEdge key l d = d := by
    intro l
    induction l with
    | nil => intro _ _; simp [succEdge, Cfg.selectEdge]
    | cons hd tl ih =>
      intro hl hns
      obtain ⟨k, e'⟩ := hd
      have htl := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hns
      rcases hl (k, e') (by simp) with hkz | hks
      · have hkzB : (K.natZero == some k) = true := by simp [hkz]
        have hneK : k ≠ key := fun he => hdisj (hkz.trans (he ▸ hns.symm))
        simp only [List.map_cons, hkzB, ↓reduceIte, succEdge, List.find?_cons,
          isSucc, Cfg.selectEdge, hneK]
        exact htl
      · have hkeq : k = key := Option.some.inj (hks.symm.trans hns)
        subst hkeq
        have hneZ : (K.natZero == some k) = false := by
          rw [beq_eq_false_iff_ne]; intro he; exact hdisj (he.trans hks.symm)
        simp only [List.map_cons, hneZ, Bool.false_eq_true, ↓reduceIte, succEdge, List.find?_cons,
          isSucc, Option.map_some, Cfg.selectEdge, Option.some.injEq]
        intro he; subst he; rfl
  rcases hkey with ⟨rfl, hnz⟩ | ⟨hne0, hns⟩
  · have haux := hzeroAux alts hall hnz
    simp only [natPickRaw, show UInt64.ofNat 0 = 0 from rfl, ↓reduceIte, pick3]
    cases hz : zeroEdge _ with
    | some pe => rw [hz] at haux; exact congrArg some (haux hsel)
    | none => rw [hz] at haux; rw [haux] at hsel; simp [hsel]
  · have hneW : UInt64.ofNat n ≠ 0 := by
      intro h0
      have hto := congrArg UInt64.toNat h0
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at hto
      exact hne0 hto
    have haux := hsuccAux alts hall hns
    simp only [natPickRaw, hneW, ↓reduceIte, pick3]
    cases hs : succEdge _ with
    | some pe => rw [hs] at haux; exact congrArg some (haux hsel)
    | none => rw [hs] at haux; rw [haux] at hsel; simp [hsel]

/-- **`CursorRaw.switch_step`**: simulates `.switch x alts d` under `LowerRaw` (unfused tagged
`switchRaw`, unfused raw `Nat` `natSwitchRaw`, and fused `fusedEndRaw` over empty-arg switch edges). -/
theorem CursorRaw.switch_step {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CursorRaw R P lp source target)
    (empty : source.rest = [])
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hterm : block.term = .switch x alts d)
    (hxOk : R.varWidth source.fn x = none ∨
      (R.base.known.natZero ≠ R.base.known.natSucc ∧ alts ≠ [] ∧
        ∀ ke ∈ alts, R.base.known.natZero = some ke.1 ∨ R.base.known.natSucc = some ke.1))
    (haltsNil : ∀ ke ∈ alts, ke.2.args = []) (hdNil : ∀ e, d = some e → e.args = [])
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    (hdone : FusedDone R.base fd block source)
    {H : Own.Heap nc} {v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal} {e : Cfg.Edge}
    (hval : source.env.get? x = some v)
    (hctor : v.asCtor R.base.known H = some (key, fields))
    (hsel : Cfg.selectEdge key alts d = some e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (htpNil : targetBlock.params = [])
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame)
    (hunfused : ∀ {function starts off chunk state final},
      lp.funcs[source.fn]? = some function →
      Holds source.fn function off starts chunk →
      (Lower.switch source.fn R.base source.blk x alts d).run state = .ok ((), final) →
      Labels state → Open state → Ext chunk final → bound ≤ state.fresh →
      ¬ Fused R.base fd x → R.varWidth source.fn x = none →
      ∃ pe le ρl', EdgeOk chunk source.fn R.base e pe ∧ e.back = decide (e.target ≤ source.blk) ∧
        resolveEdge source.fn off starts pe = .ok le ∧
        ReachesEdge lp source.fn function mem context callers (off + state.cur)
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
          le ρl' ∧
        ∀ y < bound, ρl'[y]? = target.env[y]?) :
    (∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CursorRaw R P lp { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound source.env targetEnv ∧
      RawWordsW (R.varWidth source.fn) source.env targetEnv) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  have haltsOk : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ source.blk) :=
    fun ke hke => ⟨haltsNil ke hke,
      layout.edges blockLookup (by rw [hterm]; simp [Cfg.Term.edges]; left; exact ⟨ke.1, hke⟩)⟩
  have hdOk : ∀ e', d = some e' → e'.args = [] ∧ e'.back = decide (e'.target ≤ source.blk) :=
    fun e' he' => ⟨hdNil e' he',
      layout.edges blockLookup (by rw [hterm, he']; simp [Cfg.Term.edges])⟩
  have heNil : e.args = [] := by
    have hmem : ∀ (l : List (Key.CtorKey × Cfg.Edge)), Cfg.selectEdge key l d = some e →
        (∃ k, (k, e) ∈ l) ∨ d = some e := by
      intro l
      induction l with
      | nil => intro h; exact .inr h
      | cons hd tl ih =>
        intro h
        obtain ⟨k, e'⟩ := hd
        simp only [Cfg.selectEdge] at h
        split at h
        · cases h; exact .inl ⟨k, by simp⟩
        · rcases ih h with ⟨k', hk'⟩ | hde
          · exact .inl ⟨k', List.mem_cons_of_mem _ hk'⟩
          · exact .inr hde
    rcases hmem alts hsel with ⟨k, hk⟩ | hde
    · exact haltsNil (k, e) hk
    · exact hdNil e hde
  unfold restActRaw at lowering
  cases hf : fusable R.base (useCounts fd) block with
  | none =>
    simp only [hf, LowerRaw.instrsRaw, StateT.run, bind, StateT.bind, pure, StateT.pure,
      Except.bind, Except.pure, ↓reduceIte] at lowering
    rw [hterm] at lowering
    simp only [LowerRaw.termRaw] at lowering
    change (LowerRaw.switchRaw source.fn R source.blk x alts d).run state = .ok ((), final) at lowering
    cases hwx : R.varWidth source.fn x with
    | none =>
      rw [switchRaw_nil_eq hwx haltsOk hdOk] at lowering
      have hnotFused : ¬ Fused R.base fd x := by
        intro hfx
        obtain ⟨blk', b', pre', c', a', b'', alts', d', hbl', hfus', htm'⟩ := hfx
        have huniq : blk' = source.blk := by
          obtain ⟨y', op', alts'', d'', hbody', _, htm'', hcnt, _⟩ := fusable_some hfus'
          have hyx : y' = x := by rw [htm'] at htm''; cases htm''; rfl
          subst y'
          by_cases hne : blk' = source.blk
          · exact hne
          · exfalso
            have huse1 : x ∈ blockUses b' := by
              simp only [blockUses, List.mem_append, htm']; right; simp [Cfg.Check.termVars]
            have huse2 : x ∈ blockUses block := by
              simp only [blockUses, List.mem_append, hterm]; right; simp [Cfg.Check.termVars]
            have hge2 : 2 ≤ (useCounts fd).getD x 0 :=
              useCounts_ge_two_rc hbl' blockLookup hne huse1 huse2
            omega
        subst huniq; rw [blockLookup] at hbl'; cases hbl'; rw [hf] at hfus'; cases hfus'
      obtain ⟨pe, le, ρl', hok, hback, hres, hreach, hkeep⟩ :=
        hunfused targetLookup held lowering labeled opened extension hsup hnotFused hwx
      have hreach0 : ReachesEdge lp source.fn function mem context callers off
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
          le ρl' := by
        obtain ⟨c0, L, posL, hL, hst, hstep⟩ := hreach
        exact ⟨c0, L, posL, by omega, hst, hstep⟩
      exact .inl (complete_nil_switch_edge lookup targetLookup layout start targetBlockLookup
        heNil htpNil hok hback hres hreach0 hkeep words raws)
    | some wx =>
      rcases hxOk with hnone | ⟨hdisj, hneNil, hnatAlts⟩
      · rw [hwx] at hnone; cases hnone
      · obtain ⟨u, hρx, hrawX⟩ := raws.word hval hwx
        obtain ⟨n, rfl, hltWx, rfl⟩ := hrawX.lit
        have hlt64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hltWx (by cases wx <;> decide)
        have hkeyNat : (n = 0 ∧ R.base.known.natZero = some key) ∨
            (n ≠ 0 ∧ R.base.known.natSucc = some key) := by
          cases n with
          | zero =>
            cases hnz : R.base.known.natZero <;> simp [Own.RVal.asCtor, hnz] at hctor
            exact .inl ⟨rfl, by rw [hctor.1]⟩
          | succ m =>
            cases hns : R.base.known.natSucc <;> simp [Own.RVal.asCtor, hns] at hctor
            exact .inr ⟨Nat.succ_ne_zero m, by rw [hctor.1]⟩
        unfold LowerRaw.switchRaw at lowering
        have hsk := mapM_switchKindRaw_nat (f := source.fn) (R := R) (src := source.blk) hdisj alts state hnatAlts
        rw [run_bind_eq hsk] at lowering
        let es := alts.map fun (k, e') => (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, e')
        have hfiltEq : es.filter (·.1.isNat) = es := by
          apply List.filter_eq_self.mpr
          intro q hq
          obtain ⟨⟨k, e'⟩, _, rfl⟩ := List.mem_map.1 hq
          dsimp only
          split <;> rfl
        have hnotEmpty : (!es.isEmpty) = true := by
          cases alts with
          | nil => exact absurd rfl hneNil
          | cons _ _ => rfl
        have hesOk : ∀ q ∈ es, q.2.args = [] ∧ q.2.back = decide (q.2.target ≤ source.blk) := by
          intro q hq
          obtain ⟨⟨k, e'⟩, hke, rfl⟩ := List.mem_map.1 hq
          exact haltsOk (k, e') hke
        have hdR : (d.mapM (LowerRaw.edgeRaw source.fn R source.blk)).run state =
            .ok (d.map fun e' => (⟨.blk e'.target, []⟩ : PEdge), state) := by
          cases d with
          | none => rfl
          | some e' =>
            obtain ⟨hnil, hback⟩ := hdOk e' rfl
            have h1 := (edgeRaw_nil_eq (f := source.fn) (R := R) (src := source.blk) hnil hback state).1
            simp only [StateT.run] at h1
            simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
              Except.pure, h1]
        dsimp only at lowering
        have hlowNat : (do
            let es' ← es.mapM fun (p : KeyKind × Cfg.Edge) => do
              pure (p.1, ← LowerRaw.edgeRaw source.fn R source.blk p.2)
            let dd ← d.mapM (LowerRaw.edgeRaw source.fn R source.blk)
            if (R.varWidth source.fn x).isSome then Lower.natSwitchRaw x es' dd
            else Lower.natSwitch x es' dd).run state = .ok ((), final) := by
          simpa only [es, hfiltEq, hnotEmpty, beq_self_eq_true, ↓reduceIte] using lowering
        rw [run_bind_eq (mapM_edgeRaw_nat_nil_eq es state hesOk), run_bind_eq hdR] at hlowNat
        simp only [hwx, Option.isSome_some, ↓reduceIte] at hlowNat
        have hesMap : (es.map fun p => (p.1, (⟨.blk p.2.target, []⟩ : PEdge))) =
            alts.map fun (k, e') =>
              (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge)) := by
          simp [es, List.map_map]
        rw [hesMap] at hlowNat
        have hpick := natPickRaw_of_selectEdge hdisj hnatAlts hlt64 hkeyNat hsel
        obtain ⟨le, hres, hreach⟩ := natSwitchRaw_reaches targetLookup held hlowNat (Grows.refl _) extension hρx hpick
        have hbackE : e.back = decide (e.target ≤ source.blk) := by
          have hmem : ∀ (l : List (Key.CtorKey × Cfg.Edge)), Cfg.selectEdge key l d = some e →
              (∃ k, (k, e) ∈ l) ∨ d = some e := by
            intro l
            induction l with
            | nil => intro h; exact .inr h
            | cons hd tl ih =>
              intro h; obtain ⟨k, e'⟩ := hd; simp only [Cfg.selectEdge] at h
              split at h
              · cases h; exact .inl ⟨k, by simp⟩
              · rcases ih h with ⟨k', hk'⟩ | hde
                · exact .inl ⟨k', List.mem_cons_of_mem _ hk'⟩
                · exact .inr hde
          rcases hmem alts hsel with ⟨k, hk⟩ | hde
          · exact (haltsOk (k, e) hk).2
          · exact (hdOk e hde).2
        have hokE : EdgeOk chunk source.fn R.base e ⟨.blk e.target, []⟩ :=
          .inl ⟨[], by simp [Lower.operandsAt, heNil, pure, Except.pure], rfl⟩
        have hreach0 : ReachesEdge lp source.fn function mem context callers off
            (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
            le target.env := by
          obtain ⟨c0, L, posL, hL, hst, hstep⟩ := hreach
          exact ⟨c0, L, posL, by omega, hst, hstep⟩
        exact .inl (complete_nil_switch_edge lookup targetLookup layout start targetBlockLookup
          heNil htpNil hokE hbackE hres hreach0 (fun _ _ => rfl) words raws)
  | some p =>
    obtain ⟨init, cond, a, a'⟩ := p
    simp only [hf, List.dropLast_nil, LowerRaw.instrsRaw, StateT.run, bind, StateT.bind, pure,
      StateT.pure, Except.bind, Except.pure, ↓reduceIte] at lowering
    obtain ⟨y, op, actualAlts, actualDefault, hbody, comparison, actualTerm, _, _⟩ := fusable_some hf
    have htmEq := actualTerm.symm.trans hterm
    simp only [Cfg.Term.switch.injEq] at htmEq
    obtain ⟨rfl, rfl, rfl⟩ := htmEq
    obtain ⟨y', op', va, vb, result, hbody', evaluated, resultEffect, resultLookup⟩ :=
      hdone init cond a a' hf empty
    rw [hbody] at hbody'
    simp only [List.append_cancel_left_eq, List.cons.injEq, Cfg.Instr.bind.injEq,
      Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq, and_true] at hbody'
    obtain ⟨rfl, rfl⟩ := hbody'
    have hresEq : result = v := Option.some.inj (resultLookup.symm.trans hval)
    subst result
    -- A primitive result is bounded even by zero, so its constructor view is heap-independent.
    have immediate : ∀ l, v ≠ .loc l := by
      intro l equal
      subst v
      exact Nat.not_lt_zero l (Own.Plain.prim_bounded _ 0 resultEffect)
    rw [Own.Proof.asCtor_imm R.base.known H H.toDefault immediate] at hctor
    have hlive : ∀ arg ∈ [a, a'], LiveArg (Fused R.base fd) arg :=
      liveArgs_of (instr_live (T := R.base) blockLookup hbody.symm)
    simp only [Own.primResult] at resultEffect
    cases hnat : Own.natArgs [va, vb] with
    | none => simp [hnat] at resultEffect
    | some ns =>
      obtain ⟨p0, q0, rfl, rfl, rfl⟩ := natArgs_two hnat
      simp only [hnat] at resultEffect
      unfold LowerRaw.fusedEndRaw at lowering
      obtain ⟨_, stMid, hwca, hpure⟩ := run_bind lowering
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨-, rfl⟩ := hpure
      let ws : List (Option Src.Width) :=
        if LowerRaw.hasRawVar R source.fn [a, a'] then [some .w64, some .w64] else [none, none]
      have hwn : WantsNat ws [.lit (.nat p0), .lit (.nat q0)] := by
        dsimp only [ws]; split <;> simp [WantsNat]
      rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, rfl⟩
      · have hwsMap : ws.map toW64Opt = ws := by dsimp only [ws]; split <;> rfl
        have hfits : WantsFit ws [.lit (.nat p0), .lit (.nat q0)] := by
          rw [← hwsMap]; exact coerceArgs_some_wantsFit64 words raws hco hlive evaluated hwn
        have hlenLas : ∃ la la', las = [la, la'] := by
          simp only [LowerRaw.coerceArgs] at hco
          obtain ⟨o1, _, _, h1⟩ := run_bind hco
          cases o1 with
          | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h1
          | some la =>
            obtain ⟨o2, _, h2, h3⟩ := run_bind h1
            cases o2 with
            | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h3
            | some rest =>
              obtain ⟨o2', _, _, h2'⟩ := run_bind h2
              cases o2' with
              | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h2'
              | some la' =>
                obtain ⟨o3, _, h2'', h2'''⟩ := run_bind h2'
                simp only [StateT.run, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at h2''
                obtain ⟨rfl, _⟩ := h2''
                simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                  Prod.mk.injEq, Option.some.injEq] at h2''' h3
                obtain ⟨rfl, _⟩ := h2'''
                exact ⟨la, la', h3.1.symm⟩
        obtain ⟨la, la', rfl⟩ := hlenLas
        rw [hterm] at hk
        simp only at hk
        obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R ws [a, a'] hco labeled opened
        have hC1 : Ext chunk st₁ := (mono_fusedSwitchRaw hk hl1 ho1).ext extension
        rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
            targetLookup held hco hC1 labeled opened hsup words raws hlive evaluated hfits with
          ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, _⟩ | hfailCo
        · obtain ⟨wa, wb, rfl, hla, hlb, hselKey⟩ :
              ∃ wa wb, ws' = [wa, wb] ∧ la.eval ρl₁ = some wa ∧ la'.eval ρl₁ = some wb ∧
                (if cond.holds .w64 wa wb then R.base.known.boolTrue else R.base.known.boolFalse) =
                  some key := by
            cases hslots with
            | cons hs1 hrest1 =>
              cases hrest1 with
              | cons hs2 hnil =>
                cases hnil
                rename_i wa wb
                obtain ⟨hla, hlb⟩ := lir_evalArgs_two hlas
                refine ⟨wa, wb, rfl, hla, hlb, ?_⟩
                by_cases hraw : LowerRaw.hasRawVar R source.fn [a, a'] = true
                · simp only [hraw, ↓reduceIte, List.headD_cons, List.tail_cons] at hs1 hs2
                  obtain ⟨hltP, hwa⟩ := hs1
                  obtain ⟨hltQ, hwb⟩ := hs2
                  have hltP64 : p0 < 2 ^ 64 := hltP
                  have hltQ64 : q0 < 2 ^ 64 := hltQ
                  have hwaTo : wa.toNat = p0 := by
                    rw [hwa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hltP64]
                  have hwbTo : wb.toNat = q0 := by
                    rw [hwb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hltQ64]
                  rw [raw_cmp_holds_of_prim comparison hwaTo hwbTo] at resultEffect
                  exact key_of_bool resultEffect hctor
                · simp only [hraw, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons] at hs1 hs2
                  rw [cmp_sem comparison hs1 hs2] at resultEffect
                  exact key_of_bool resultEffect hctor
          rw [fusedSwitchRaw_nil_eq haltsOk hdOk] at hk
          obtain ⟨pe, le, hok, hback, hres, hreach⟩ := fused_sim (mem := mem) (ctx := context)
            (rest := callers) targetLookup held hk hl1 ho1 (Grows.refl _) extension hla hlb hselKey hsel
          have hreachFull : ReachesEdge lp source.fn function mem context callers off
              (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
              le ρl₁ := by
            obtain ⟨c0, L, posL, hL, hst, hstep⟩ := hreach
            exact ⟨0 + c0, L, posL, by omega, hstarCo.trans hst, hstep⟩
          exact .inl (complete_nil_switch_edge lookup targetLookup layout start targetBlockLookup
            heNil htpNil hok hback hres hreachFull
            (fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsup)) words raws)
        · exact .inr hfailCo
      · exact .inr (coerceArgs_none_fails targetLookup held hco extension labeled opened hsup
          words raws hlive evaluated hwn)

end IxCC.Cfg.Rc.Proof.Array
