import IxCC.Cfg.Rc.Proof.Array.CellsCoerceTagged
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGrows

/-! # A tagged `Nat` primitive of `Rt.NatCells.instrRaw` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`x := op as` for a `Nat` primitive whose operands are coerced to tagged words and whose result
lands tagged in `x`:

* (E) `instrRaw_natTagged_sim`: a primitive with a natural result (no comparison) into a tagged
  `x`;
* (C) `instrRaw_cmpTagged_sim`: a comparison that `compareReadsRaw` does not read raw.

From `CellsEnvRel` and the `SlowHeap` state of the heap `H`, the run of the instruction's code
reaches its end with a `SlowStep` from `H` to the model's heap after the binding, the register
relation of the frame with `x` bound, every register below the starting `fresh` other than `x`
kept, and the word of `x`; or it stops with `.heap`. The operands need no static cell here: every
literal operand is below `2^63`.

The cores `coercedPrim_nat_star` and `coercedPrim_dec_star` compose the tagged coercion of the
operands (`coerceTagged_star`) with `primCells_nat_star`/`primCells_dec_star`; the operand flags
of `KnownArgs` come from `argKnown_sound` (`coerceArgs_known`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The run of `withCoercedArgs` -/

/-- A run of `withCoercedArgs` that reports success coerced every operand and ran `k`. -/
theorem withCoercedArgsCells_true {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St}
    (h : (Rt.NatCells.withCoercedArgs f R ws as k).run st = .ok (true, st')) :
    ∃ las st₁, (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, st₁) ∧
      (k las).run st₁ = .ok ((), st') := by
  unfold Rt.NatCells.withCoercedArgs at h
  obtain ⟨o, st₁, hco, hrest⟩ := run_bind h
  cases o with
  | none =>
    obtain ⟨⟨⟩, st₂, _, hpure⟩ := run_bind hrest
    simp [StateT.run, pure, StateT.pure, Except.pure] at hpure
  | some las =>
    obtain ⟨⟨⟩, st₂, hk, hpure⟩ := run_bind hrest
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hpure
    obtain ⟨-, rfl⟩ := hpure
    exact ⟨las, st₁, hco, hk⟩

/-! ## The operand flags -/

theorem zip_append_of_length {α β : Type} :
    ∀ (xs : List α) (ys r : List β), ys.length = xs.length → xs.zip (ys ++ r) = xs.zip ys
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, r, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, List.zip_cons_cons, zip_append_of_length xs ys r h]

/-- What one operand flag promises (`KnownArgs`). -/
def KnownPair (p : Lir.Arg × Bool) (n : Nat) : Prop :=
  (p.2 = true → n < 2 ^ 63) ∧ (∀ w, p.1 = .imm w → n < 2 ^ 63)

theorem knownArgs_of_zip {las : List Lir.Arg} {known : List Bool} {ns : List Nat}
    (hlen : known.length = las.length) (h : ListRel KnownPair (las.zip known) ns) :
    KnownArgs las known ns := by
  unfold KnownArgs
  rw [zip_append_of_length las known _ hlen]
  exact h

/-- A tagged coercion that gives an immediate gives it for a natural below `2^63`. -/
theorem toTagged_imm {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg} {st st' : St}
    {w : Word} (hrun : (Rt.NatCells.toTagged f R a).run st = .ok (some (.imm w), st'))
    {ρ : Own.Env} {H : Own.Heap true} {v : Own.RVal} {n : Nat}
    (heval : Own.evalArg ρ a = some v) (hn : v.natIn H = some n) : n < 2 ^ 63 := by
  cases a with
  | var y =>
    exfalso
    change (LowerRaw.toTagged f R.toRawTables (.var y)).run st = .ok (some (.imm w), st') at hrun
    simp only [LowerRaw.toTagged] at hrun
    rw [show R.toRawTables.varWidth f y = R.varWidth f y from rfl] at hrun
    cases hw : R.varWidth f y with
    | none =>
      rw [hw] at hrun
      simp [StateT.run, pure, StateT.pure, Except.pure] at hrun
    | some sw =>
      rw [hw] at hrun
      cases sw with
      | w64 =>
        obtain ⟨t, s1, -, h2⟩ := run_bind hrun
        obtain ⟨⟨⟩, s2, -, h3⟩ := run_bind h2
        simp [StateT.run, pure, StateT.pure, Except.pure] at h3
      | w8 | w16 | w32 =>
        all_goals
          have hstep : (do pure (some (← temp (retag (.v y)))) : M (Option Lir.Arg)).run st =
              .ok (some (.v st.fresh),
                { st with
                  fresh := st.fresh + 1
                  acc := Lir.Stmt.assign st.fresh (retag (.v y)) :: st.acc }) := rfl
          rw [hstep] at hrun
          simp at hrun
  | lit l =>
    simp only [Own.evalArg, Option.some.injEq] at heval
    subst heval
    cases l with
    | nat k =>
      simp only [Own.RVal.natIn, Option.some.injEq] at hn
      subst hn
      cases hk : natWord k with
      | some w' => exact natWord_lt hk
      | none =>
        exfalso
        simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells, hk] at hrun
        cases hal : R.leafAlloc with
        | none => simp [hal, StateT.run, pure, StateT.pure, Except.pure] at hrun
        | some al =>
          simp only [hal] at hrun
          obtain ⟨c, s1, -, h2⟩ := run_bind hrun
          obtain ⟨⟨⟩, s2, -, h3⟩ := run_bind h2
          simp [StateT.run, pure, StateT.pure, Except.pure] at h3
    | str s => simp [Own.RVal.natIn] at hn
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at heval
    subst heval
    simp [Own.RVal.natIn] at hn

/-- **The operand flags of a tagged coercion are sound**: an operand `R.known` flags, and an
operand coerced to an immediate, denote naturals below `2^63`. -/
theorem coerceArgs_known {f : Fir.FunId} {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {ρ : Own.Env} {ρl : Lir.Env} {H : Own.Heap true}
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {las : List Lir.Arg}
      {vs : List Own.RVal} {ns : List Nat} {st st' : St},
      (∀ w ∈ ws, w = none) →
      (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, st') →
      Own.evalArgs ρ as = some vs → Own.Plain.natArgsIn H vs = some ns →
      las.length = as.length ∧ ListRel KnownPair (las.zip (as.map (R.known f))) ns
  | _, [], las, vs, ns, st, st', _, hrun, hvs, hns => by
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    simp only [Own.Plain.natArgsIn, Option.some.injEq] at hns
    subst hns
    exact ⟨rfl, .nil⟩
  | ws, a :: as, las, vs, ns, st, st', hws, hrun, hvs, hns => by
    simp only [Rt.NatCells.coerceArgs] at hrun
    obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
    cases oa with
    | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h2
    | some la =>
      obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
      cases ob with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h4
      | some las' =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        have hhead : ws.headD none = none := by
          cases ws with
          | nil => rfl
          | cons w ws => exact hws w List.mem_cons_self
        rw [hhead] at h1
        change (Rt.NatCells.toTagged f R a).run st = .ok (some la, s1) at h1
        have hws' : ∀ w ∈ ws.tail, w = none := by
          cases ws with
          | nil => intro w h; cases h
          | cons w ws => exact fun w' h => hws w' (List.mem_cons_of_mem _ h)
        cases hva : Own.evalArg ρ a with
        | none => simp [Own.evalArgs, hva] at hvs
        | some v =>
          cases hvas : Own.evalArgs ρ as with
          | none => simp [Own.evalArgs, hva, hvas] at hvs
          | some vs' =>
            simp only [Own.evalArgs, hva, hvas, Option.some.injEq] at hvs
            subst hvs
            cases hn : v.natIn H with
            | none => simp [Own.Plain.natArgsIn, hn] at hns
            | some n =>
              cases hns' : Own.Plain.natArgsIn H vs' with
              | none => simp [Own.Plain.natArgsIn, hn, hns'] at hns
              | some ns' =>
                simp only [Own.Plain.natArgsIn, hn, hns', Option.some.injEq] at hns
                subst hns
                obtain ⟨hlen, hrel⟩ := coerceArgs_known raws himm himmT hws' h3 hvas hns'
                refine ⟨by simp [hlen], .cons ⟨fun hk => ?_, fun w hw => ?_⟩ hrel⟩
                · have hk' : Rt.NatCells.argKnown (R.varWidth f)
                      (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains a = true := by
                    have him : R.immVar f = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains :=
                      funext himmT
                    rw [← him]
                    exact hk
                  exact (ImmVal.nat (argKnown_sound raws himm hk' hva) hn).1
                · have hw' : la = .imm w := hw
                  subst hw'
                  exact toTagged_imm h1 hva hn

/-! ## The model's binding -/

theorem isWord_of_isNatPrim {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true) :
    op.isWord = false := by
  cases op <;> simp_all [Rt.NatCells.isNatPrim, Lam.Prim.isWord]

theorem mem_natPrims {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true) :
    op ∈ Rt.NatCells.natPrims := by
  cases op <;> simp_all [Rt.NatCells.isNatPrim, Rt.NatCells.natPrims]

theorem notDec_of_compareOf_none {op : Lam.Prim} (hcmp : compareOf op = none) :
    op ∉ decLeafPrims := fun h => by
  simp only [decLeafPrims, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [compareOf] at hcmp

theorem dec_of_compareOf_some {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c) :
    op ∈ decLeafPrims := by
  cases op <;> simp_all [compareOf, decLeafPrims]

theorem scalarImm_of_compareOf_none {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true)
    (hcmp : compareOf op = none) : Own.Plain.scalarImmResult op = false := by
  cases op <;> simp_all [Rt.NatCells.isNatPrim, compareOf, Own.Plain.scalarImmResult]

/-- A primitive that is no comparison has a natural result. -/
theorem sem_nat_of_compareOf_none {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true)
    (hcmp : compareOf op = none) {ns : List Nat} {r : Src.PrimResult}
    (h : op.sem ns = some r) : ∃ n, r = .nat n := by
  by_cases hpred : op = .natPred
  · subst hpred
    obtain ⟨a, rfl⟩ := sem_pred h
    simp only [Lam.Prim.sem, Src.PrimOp.eval2, Option.some.injEq] at h
    exact ⟨_, h.symm⟩
  · obtain ⟨a, b, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred h
    cases op <;> simp_all [Rt.NatCells.isNatPrim, compareOf, Lam.Prim.sem, Lam.Prim.sem.srcOp,
      Src.PrimOp.eval2] <;> exact ⟨_, h.symm⟩

/-- A comparison is a `Nat` primitive. -/
theorem isNatPrim_of_compareOf_some {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c) :
    Rt.NatCells.isNatPrim op = true := by
  cases op <;> simp_all [compareOf, Rt.NatCells.isNatPrim]

/-- A comparison has a decision. -/
theorem sem_bool_of_compareOf_some {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c)
    {ns : List Nat} {r : Src.PrimResult} (h : op.sem ns = some r) : ∃ b, r = .bool b := by
  have hdec := dec_of_compareOf_some hc
  have hw : op.isWord = false := isWord_of_isNatPrim (isNatPrim_of_compareOf_some hc)
  have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
  obtain ⟨na, nb, rfl⟩ := sem_binary hw hpred h
  simp only [decLeafPrims, List.mem_cons, List.mem_nil_iff, or_false] at hdec
  rcases hdec with rfl | rfl | rfl <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h <;> exact ⟨_, h.symm⟩

/-- Operands related to the zipped flags are related to the naturals. -/
theorem listRel_of_zip {α β γ : Type} {Rr : α × β → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {ns : List γ}, ys.length = xs.length →
      ListRel Rr (xs.zip ys) ns → ListRel (fun _ _ => True) xs ns
  | [], [], [], _, .nil => .nil
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, h, .cons _ hr => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    exact .cons trivial (listRel_of_zip h hr)

/-- A `Nat` primitive's binding in the model: its operands' values and naturals, the result of
its semantics, and `evalPrim`'s result. -/
theorem evalRhs_natPrim_args {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true}
    {op : Lam.Prim} {as : List Fir.Arg} {v : Own.RVal} (hop : Rt.NatCells.isNatPrim op = true)
    (h : Own.Plain.evalRhs T ρ H (.prim op as) = .ok (v, H')) :
    ∃ vs ns res, Own.evalArgs ρ as = some vs ∧ Own.Plain.natArgsIn H vs = some ns ∧
      op.sem ns = some res ∧ Own.Plain.evalPrim T H op vs = .ok (v, H') := by
  have hnarr : op.isArr = false := by
    cases op <;> simp_all [Rt.NatCells.isNatPrim, Lam.Prim.isArr]
  rw [Own.Plain.evalRhs_prim_true T ρ H hnarr as] at h
  cases hvs : Own.evalArgs ρ as with
  | none =>
    rw [hvs] at h
    cases h
  | some vs =>
    rw [hvs] at h
    have he : Own.Plain.evalPrim T H op vs = .ok (v, H') := h
    have h2 := he
    unfold Own.Plain.evalPrim at h2
    cases hns : Own.Plain.natArgsIn H vs with
    | none =>
      simp only [hns] at h2
      cases h2
    | some ns =>
      cases hs : op.sem ns with
      | none =>
        simp only [hns, hs] at h2
        cases h2
      | some res => exact ⟨vs, ns, res, rfl, hns, hs, he⟩

theorem evalPrim_nat {T : Own.Tables} {H H' : Own.Heap true} {op : Lam.Prim}
    {vs : List Own.RVal} {v : Own.RVal} {ns : List Nat} {n : Nat}
    (h : Own.Plain.evalPrim T H op vs = .ok (v, H'))
    (hns : Own.Plain.natArgsIn H vs = some ns) (hs : op.sem ns = some (.nat n))
    (hsc : Own.Plain.scalarImmResult op = false) : Own.Plain.placeNat H n = (v, H') := by
  unfold Own.Plain.evalPrim at h
  simp only [hns, hs, hsc, Bool.false_eq_true, ↓reduceIte, Sem.Result.ok.injEq] at h
  exact h

theorem evalPrim_bool {T : Own.Tables} {H H' : Own.Heap true} {op : Lam.Prim}
    {vs : List Own.RVal} {v : Own.RVal} {ns : List Nat} {b : Bool}
    (h : Own.Plain.evalPrim T H op vs = .ok (v, H'))
    (hns : Own.Plain.natArgsIn H vs = some ns) (hs : op.sem ns = some (.bool b)) :
    (∃ info, v = .ctor0 info) ∧ H' = H := by
  unfold Own.Plain.evalPrim at h
  simp only [hns, hs] at h
  split at h
  · unfold Own.ctor0Of at h
    split at h
    · rename_i info _
      split at h
      · simp only [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq,
          Prod.mk.injEq] at h
        exact ⟨⟨info, h.1.symm⟩, h.2.symm⟩
      · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at h
    · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at h
  · cases h

/-! ## The register relation after the binding -/

/-- A value's cell word survives a step that keeps its location's address and grows the static
set. -/
theorem CellWord.transfer {addresses addresses' : AddressMap} {S S' : StaticSet}
    (hS : ∀ a n, S a n → S' a n) {v : Own.RVal} {w : Word}
    (haddr : ∀ l, v = .loc l → addresses' l = addresses l)
    (h : CellWord addresses S v w) : CellWord addresses' S' v w := by
  rcases h with h | ⟨n, hv, hge, hs⟩
  · left
    cases v with
    | loc l =>
      simp only [valueWord] at h ⊢
      rw [haddr l rfl]
      exact h
    | lit l => cases l <;> exact h
    | ctor0 c => exact h
    | erased => exact h
  · exact .inr ⟨n, hv, hge, hS _ _ hs⟩

/-- **Binding a tagged `x`** keeps `CellsEnvRel`, given `x`'s word, the other registers below the
bound, the addresses of the frame's locations, the static set growing, and `ImmEnv` and the word
clause of the new environment. -/
theorem CellsEnvRel.insert {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {addresses addresses' : AddressMap} {S S' : StaticSet} {bound : Nat} {fr : Cfg.Frame}
    {ρl ρl' : Lir.Env} (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {x : Nat} {v : Own.RVal} (hx : x < bound) (hxw : R.varWidth fr.fn x = none)
    {uw : Word} (hxv : ρl'[x]? = some uw) (hcw : CellWord addresses' S' v uw)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' where
  words := {
    dom := fun {y u} hy => by
      rw [Src.NatMap.get?_insert] at hy
      split at hy
      · rename_i e
        subst e
        exact hx
      · exact h.words.dom hy
    word := fun {y u} hy hD => by
      rw [Src.NatMap.get?_insert] at hy
      split at hy
      · rename_i e
        subst e
        cases hy
        exact ⟨uw, hcw, hxv⟩
      · rename_i ne
        obtain ⟨w, hw, hρ⟩ := h.words.word hy hD
        exact ⟨w, hw.transfer hS (fun l hl => haddr y l (hl ▸ hy)),
          (hkeep y (h.words.dom hy) ne).trans hρ⟩ }
  raws := h.raws.insert_tagged h.words.dom hxw v hkeep
  imm := himm
  wl := NatCells.WordLits.frameWL_insert h.wl hwl rest

/-! ## The cores: coercion, then the primitive -/

/-- **Tagged operands, then a primitive with a natural result and an entry.** -/
theorem coercedPrim_nat_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    {x : VReg} {op : Lam.Prim} {as : List Fir.Arg} {las : List Lir.Arg} {st s1 st' : St}
    (hco : (Rt.NatCells.coerceArgs f R (List.replicate as.length none) as).run st =
      .ok (some las, s1))
    (hpc : (Rt.NatCells.primCells f R.base R.slow Rt.NatCells.failHere x op las
      (as.map (R.known f))).run s1 = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hw : op.isWord = false) (hdec : op ∉ decLeafPrims)
    {g inc uq p : Nat} (hg : R.slow.entry op = some g) (hi : R.slow.inc = some inc)
    (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m)) (hentry : EntryOk lp g op ok)
    {addresses : AddressMap} {S : StaticSet} {ρ : Own.Env} {ρl : Lir.Env}
    {H0 : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (words : CellWords addresses S (OmitW (R.varWidth f) (Rt.Proof.Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {vs : List Own.RVal} {ns : List Nat} {n : Nat}
    (hvs : Own.evalArgs ρ as = some vs) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.nat n)) (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v)
    (hlit : ∀ k, .lit (.nat k) ∈ as → k < 2 ^ 63)
    (htag64 : ∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → ρ.get? y = some u →
      ∀ k, u.natIn H0 = some k → k < 2 ^ 63)
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' S'' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem'' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρl[y]?) ∧
      Own.Plain.placeNat H0 n = (r, H'') ∧
      SlowStep ok H0 addresses mem S H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump'' limit regionBytes slots'' lists'' S'' ∧
      valueWord addresses'' r = some uw) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  have hws : ∀ w ∈ List.replicate as.length (none : Option Src.Width), w = none :=
    fun w hw => List.eq_of_mem_replicate hw
  obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells f R _ as hco hl ho
  obtain ⟨hlen, hkz⟩ := coerceArgs_known raws himm himmT hws hco hvs hns
  have hgP := primCells_grows (ctx := ctx) hF hH hgcd hpc hl1 ho1 hw hg hi hu
    (listRel_of_zip (by simp [hlen]) hkz) hsem (fun h => absurd h hdec)
  have hC1 : Ext C s1 := hgP.1.ext hC
  obtain ⟨ρ1, hstar1, hkeep1, hargs, hreads⟩ := coerceTagged_star (mem := mem) (ctx := ctx)
    (rest := rest) hF hH hws hco hC1 hl ho hsup words raws hlive hvs hns hlit htag64
  have hrep := slowArg_natRep inv hargs hns
  have hk : KnownArgs las (as.map (R.known f)) ns :=
    knownArgs_of_zip (by simp [hlen]) hkz
  rcases primCells_nat_star hF hH hgcd hpc hC hl1 ho1 hw hdec hg hi hu hwrap hp hok huq hnat
      hentry hargs hreads hrep hk hdup hns hsem inv rest with
    ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, c, hstar2, hx, hkeep2, hpl, hss, hvw,
      -, -⟩ | ⟨c, hheap⟩
  · exact .inl ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, _, hstar1.trans hstar2, hx,
      fun y hy hyx => (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh) hyx).trans (hkeep1 y hy),
      hpl, hss, hvw⟩
  · refine .inr ⟨c, fun clock => ?_⟩
    simpa using Sem.Reaches.star hstar1 (hheap clock)

/-- **Tagged operands, then a comparison with an entry.** -/
theorem coercedPrim_dec_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    (hT : BoolsOk R.base) {te ee : Word} (hte : R.base.bools = some (te, ee))
    {x : VReg} {op : Lam.Prim} {as : List Fir.Arg} {las : List Lir.Arg} {st s1 st' : St}
    (hco : (Rt.NatCells.coerceArgs f R (List.replicate as.length none) as).run st =
      .ok (some las, s1))
    (hpc : (Rt.NatCells.primCells f R.base R.slow Rt.NatCells.failHere x op las
      (as.map (R.known f))).run s1 = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hdec : op ∈ decLeafPrims)
    {g inc uq p : Nat} (hg : R.slow.entry op = some g) (hi : R.slow.inc = some inc)
    (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {ok : Own.Body → Prop} (hentry : EntryDecOk lp g op (ownTables R.base) ok)
    {addresses : AddressMap} {S : StaticSet} {ρ : Own.Env} {ρl : Lir.Env}
    {H0 H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (words : CellWords addresses S (OmitW (R.varWidth f) (Rt.Proof.Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {vs : List Own.RVal} {ns : List Nat} {b : Bool} {v : Own.RVal}
    (hvs : Own.evalArgs ρ as = some vs) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.bool b))
    (heval : Own.Plain.evalPrim (ownTables R.base) H0 op vs = .ok (v, H'))
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v)
    (hlit : ∀ k, .lit (.nat k) ∈ as → k < 2 ^ 63)
    (htag64 : ∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → ρ.get? y = some u →
      ∀ k, u.natIn H0 = some k → k < 2 ^ 63)
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some (if b then te else ee) ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρl[y]?) ∧
      H' = H0 ∧
      SlowStep ok H0 addresses mem S H0 addresses' mem' ext ctx base bump' limit regionBytes
        slots' lists' S' ∧
      valueWord addresses' v = some (if b then te else ee)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  have hw : op.isWord = false := by
    simp only [decLeafPrims, List.mem_cons, List.mem_nil_iff, or_false] at hdec
    rcases hdec with rfl | rfl | rfl <;> rfl
  have hws : ∀ w ∈ List.replicate as.length (none : Option Src.Width), w = none :=
    fun w hw => List.eq_of_mem_replicate hw
  obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells f R _ as hco hl ho
  obtain ⟨hlen, hkz⟩ := coerceArgs_known raws himm himmT hws hco hvs hns
  have hgP := primCells_grows (ctx := ctx) hF hH hgcd hpc hl1 ho1 hw hg hi hu
    (listRel_of_zip (by simp [hlen]) hkz) hsem (fun _ => ⟨te, ee, hte⟩)
  have hC1 : Ext C s1 := hgP.1.ext hC
  obtain ⟨ρ1, hstar1, hkeep1, hargs, hreads⟩ := coerceTagged_star (mem := mem) (ctx := ctx)
    (rest := rest) hF hH hws hco hC1 hl ho hsup words raws hlive hvs hns hlit htag64
  have hrep := slowArg_natRep inv hargs hns
  have hk : KnownArgs las (as.map (R.known f)) ns :=
    knownArgs_of_zip (by simp [hlen]) hkz
  rcases primCells_dec_star hF hH hT hte hpc hC hl1 ho1 hdec hg hi hu hwrap hp huq hentry
      hargs hreads hrep hk hdup hns hsem heval inv rest with
    ⟨mem', a', b', sl', li', S', ρj, c, hstar2, hx, hkeep2, hH', hss, hvw⟩ | ⟨c, hheap⟩
  · exact .inl ⟨mem', a', b', sl', li', S', ρj, _, hstar1.trans hstar2, hx,
      fun y hy hyx => (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh) hyx).trans (hkeep1 y hy),
      hH', hss, hvw⟩
  · refine .inr ⟨c, fun clock => ?_⟩
    simpa using Sem.Reaches.star hstar1 (hheap clock)

/-! ## The instruction -/

/-- `instrRaw` of a `Nat` primitive that is no comparison into a tagged `x`. -/
theorem instrRaw_natTagged_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} (hop : Rt.NatCells.isNatPrim op = true)
    (hcmp : compareOf op = none) (hxw : R.varWidth f x = none)
    (hfold : Rt.NatCells.litFold op as = none) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as))) =
      Rt.NatCells.withCoercedArgs f R (List.replicate as.length none) as fun las =>
        Rt.NatCells.primCells f R.base R.slow Rt.NatCells.failHere x op las
          (as.map (R.known f)) := by
  have h64 : R.rawNat64 f x op as = false := by
    simp [Rt.NatCells.CellTables.rawNat64, hxw]
  cases op <;> simp [Rt.NatCells.isNatPrim] at hop <;> simp [compareOf] at hcmp <;>
    simp only [Rt.NatCells.instrRaw, compareOf, hxw, h64, hfold, Bool.false_eq_true, ↓reduceIte]

/-- `instrRaw` of a comparison that `compareReadsRaw` does not read raw. -/
theorem instrRaw_cmpTagged_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {a b : Fir.Arg} {c : Lir.Cond} (hc : compareOf op = some c)
    (hraw : R.rawCompare f a b = false) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b]))) =
      Rt.NatCells.withCoercedArgs f R [none, none] [a, b] fun las =>
        Rt.NatCells.primCells f R.base R.slow Rt.NatCells.failHere x op las
          [R.known f a, R.known f b] := by
  cases op <;> simp [compareOf] at hc <;>
    simp only [Rt.NatCells.instrRaw, compareOf, hraw, Bool.false_eq_true, ↓reduceIte]

/-- **(E): a `Nat` primitive with a natural result into a tagged register**, not folded
(`Rt.NatCells.litFold`). -/
theorem instrRaw_natTagged_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hop : Rt.NatCells.isNatPrim op = true) (hcmp : compareOf op = none)
    (hxw : R.varWidth f x = none) (hfold : Rt.NatCells.litFold op as = none) {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp (ownTables R.base) ok)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs fr.env as = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (hlit : ∀ k, .lit (.nat k) ∈ as → k < 2 ^ 63)
    (htag64 : ∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → fr.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' S' ∧
      (∀ rs, CellsEnvRel R W fd addresses' S' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      ∃ w, ρl'[x]? = some w ∧ CellWord addresses' S' v w) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  subst hfn
  rw [instrRaw_natTagged_eq hop hcmp hxw hfold] at hrun
  obtain ⟨las, s1, hco, hpc⟩ := withCoercedArgsCells_true hrun
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  obtain ⟨n, rfl⟩ := sem_nat_of_compareOf_none hop hcmp hsem
  have hdec := notDec_of_compareOf_none hcmp
  have hpl : Own.Plain.placeNat H n = (v, H') :=
    evalPrim_nat hep hns hsem (scalarImm_of_compareOf_none hop hcmp)
  obtain ⟨g, hg, -, hent⟩ := hcover.entry op (mem_natPrims hop)
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v) :=
    immVarsOf_bind (T := ownTables R.base) (H := H) hdefs rel.raws rel.imm hb hi
      (fun _ => ⟨vs, H', hvs, hep⟩)
  have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  rcases coercedPrim_nat_star hF hH hgcd hco hpc hC hl ho hsup (isWord_of_isNatPrim hop) hdec hg
      hinc hu hwrap hp hok huq hnat (hent hdec) rel.words rel.raws rel.imm himmT hlive hvs hns
      hsem (hdup vs hvs) hlit htag64 inv rest with
    ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, c, hstar, hxj, hkeep, hpl', hss, hvw⟩ |
      hheap
  · rw [hpl] at hpl'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
    have haddr : ∀ y l, fr.env.get? y = some (.loc l) → a'' l = addresses l := fun y l hy =>
      let ⟨rc, m, b', hc⟩ := hlocs y l hy
      hss.addrs l rc m b' hc
    exact .inl ⟨mem'', a'', b'', sl'', li'', S'', ρj, c, hstar, hss,
      fun rs => rel.insert hx hxw hxj (.inl hvw)
        (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) haddr hss.statics himm' hwl rs,
      hkeep, uw, hxj, .inl hvw⟩
  · exact .inr hheap

/-- **(C): a comparison read tagged.** -/
theorem instrRaw_cmpTagged_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {a b : Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op [a, b])) ∈ blk.body)
    {cnd : Lir.Cond} (hc : compareOf op = some cnd) (hraw : R.rawCompare f a b = false)
    (hxw : R.varWidth f x = none) {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b])))).run st =
      .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    (hT : BoolsOk R.base) {te ee : Word} (hte : R.base.bools = some (te, ee))
    {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp (ownTables R.base) ok)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a' ∈ [a, b], LiveArg (Rt.Proof.Fused R.base fd) a')
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op [a, b]) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs fr.env [a, b] = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (hlit : ∀ k, .lit (.nat k) ∈ [a, b] → k < 2 ^ 63)
    (htag64 : ∀ y u, .var y ∈ [a, b] → R.varWidth f y = some .w64 → fr.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' S' ∧
      (∀ rs, CellsEnvRel R W fd addresses' S' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      ∃ w, ρl'[x]? = some w ∧ CellWord addresses' S' v w) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  subst hfn
  have hop := isNatPrim_of_compareOf_some hc
  have hdec := dec_of_compareOf_some hc
  rw [instrRaw_cmpTagged_eq hc hraw] at hrun
  obtain ⟨las, s1, hco, hpc⟩ := withCoercedArgsCells_true hrun
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  obtain ⟨bb, rfl⟩ := sem_bool_of_compareOf_some hc hsem
  obtain ⟨⟨info, rfl⟩, hHH⟩ := evalPrim_bool hep hns hsem
  obtain ⟨g, hg, hent, -⟩ := hcover.entry op (mem_natPrims hop)
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd)
      (fr.env.insert x (.ctor0 info)) :=
    immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hb hi
      (fun _ => ⟨vs, _, hvs, hep⟩)
  have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord (.ctor0 info) := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  have hext : (fun k => ext k + Own.Rc.refsIn k [.ctor0 info]) = ext :=
    funext fun k => by simp [Own.Rc.refsIn]
  rcases coercedPrim_dec_star (as := [a, b]) hF hH hgcd hT hte hco hpc hC hl ho hsup hdec hg
      hinc hu hwrap hp
      huq (hent hdec) rel.words rel.raws rel.imm himmT hlive hvs hns hsem hep (hdup vs hvs) hlit
      htag64 inv rest with
    ⟨mem', a', b', sl', li', S', ρj, c, hstar, hxj, hkeep, -, hss, hvw⟩ | hheap
  · have haddr : ∀ y l, fr.env.get? y = some (.loc l) → a' l = addresses l := fun y l hy =>
      let ⟨rc, m, b'', hcell⟩ := hlocs y l hy
      hss.addrs l rc m b'' hcell
    exact .inl ⟨mem', a', b', sl', li', S', ρj, c, hstar, by rw [hHH, hext]; exact hss,
      fun rs => rel.insert hx hxw hxj (.inl hvw)
        (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) haddr hss.statics himm' hwl rs,
      hkeep, _, hxj, .inl hvw⟩
  · exact .inr hheap

end IxCC.Cfg.Rc.Proof.Array.Cells
