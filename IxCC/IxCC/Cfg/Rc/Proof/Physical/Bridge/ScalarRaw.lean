import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarInstr
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Rt.Proof.LowerRep
import IxCC.Own.Proof.Unfold

/-!
# The raw path of a pure binding on the plain-RC route

A 64-bit word operation that reads or writes a raw register runs on raw operands
(`Rt.Lower.rawWord`): its operands at the flags `rawFlag` gives (`slot_operands_words`), the
tagged ones untagged by a shift (`untagAt_run`), the raw core (`LowerRep.wordRaw64_core`, over
the whole of `[0, 2^64)`), and the result raw or retagged through `checked64` (`checked64_run`,
`natOverflow` at or above `2^63`). A copy into a raw register moves a raw word. Both keep every
register below the supply but the destination, so the tagged relation over the omitted registers
(`Omit`) and the raw one (`RawWords`) survive (`raw_pure_sim`).
-/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower
open IxCC.Rt.Rc.Procs
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

/-- A pure binding on the raw path: a 64-bit word operation `rawPrim` takes, or a copy into a raw
register of a raw register or a literal. -/
def RawPure (T : Tables) (f x : Nat) : Own.Rhs → Prop
  | .fir (.prim op as) => rawPrim T f x op as = true
  | .fir (.arg a) => T.rawVar f x = true ∧ Cfg.Rc.Raw.argFits (T.rawVar f) true a = true
  | _ => False

/-- The raw path is a 64-bit word operation's. -/
theorem rawPrim_word {T : Tables} {f : Fir.FunId} {x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    (h : rawPrim T f x op as = true) : ∃ o, op = .word .w64 o := by
  unfold rawPrim at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- An operand's word as the raw core reads it: a raw word as it is, a tagged one untagged. -/
def untagWord (raw : Bool) (w : Word) : Word := if raw then w else w >>> 1

/-- A word operation's operands fit the flags `rawFlag` gives them. -/
theorem argsFit_rawFlag (T : Tables) (f : Fir.FunId) :
    ∀ as : List Fir.Arg, Cfg.Rc.Raw.argsFit (T.rawVar f) (as.map (rawFlag T f)) as = true
  | [] => rfl
  | a :: as => by
    simp only [Cfg.Rc.Raw.argsFit, List.map_cons, List.headD_cons, List.tail_cons, Bool.and_eq_true]
    refine ⟨?_, argsFit_rawFlag T f as⟩
    cases a <;> simp [Cfg.Rc.Raw.argFits, rawFlag]

/-- The numbers of operands at their positions, as the raw core reads them. -/
theorem slots_untag {addresses : AddressMap} :
    ∀ {rs : List Bool} {vs : List Own.RVal} {ws : List Word},
      SlotsRel addresses rs vs ws → rs.length = vs.length →
      ∀ {ns : List Nat}, Own.natArgs vs = some ns →
        ListRel (fun n w => w.toNat = n) ns (List.zipWith untagWord rs ws)
  | _, _, _, .nil _, _, ns, numbers => by
    simp only [Own.natArgs, Option.some.injEq] at numbers
    subst numbers
    simp only [List.zipWith_nil_right]
    exact .nil
  | rs, v :: vs, w :: ws, .cons hv tail, length, ns, numbers => by
    cases rs with
    | nil => simp at length
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at length
      simp only [List.headD_cons, List.tail_cons] at hv tail
      match v, numbers with
      | .lit (.nat n), numbers =>
        simp only [Own.natArgs] at numbers
        cases rest : Own.natArgs vs with
        | none => simp [rest] at numbers
        | some ns' =>
          simp only [rest, Option.map_some, Option.some.injEq] at numbers
          subst numbers
          simp only [List.zipWith_cons_cons]
          refine .cons ?_ (slots_untag tail length rest)
          cases r with
          | true =>
            simp only [untagWord, ↓reduceIte]
            exact RawVal.toNat (SlotVal.raw.1 hv)
          | false =>
            simp only [untagWord, Bool.false_eq_true, ↓reduceIte]
            exact untag_toNat (SlotVal.tagged.1 hv)

/-- Operands that read below the supply keep their words while a temporary is assigned. -/
theorem evalArgs_temp {sup t : Nat} (ht : sup ≤ t) (u : Word) {ρl : Lir.Env} :
    ∀ {las : List Lir.Arg}, (∀ la ∈ las, ArgReads sup la) →
      Lir.evalArgs (ρl.insert t u) las = Lir.evalArgs ρl las
  | [], _ => rfl
  | la :: las, reads => by
    have rest := evalArgs_temp (las := las) (ρl := ρl) ht u
      (fun la' member => reads la' (List.mem_cons_of_mem _ member))
    simp only [Lir.evalArgs_cons, arg_eval_temp (reads la (List.mem_cons_self ..)) ht u, rest]

/-- **Untagging the operands read from tagged registers**: straight-line shifts into fresh
registers, keeping every register below the supply. -/
theorem untagAt_run {T : Tables} {f : Fir.FunId} {mem : X86.Memory} {ctx : Word} :
    ∀ {as : List Fir.Arg} {las : List Lir.Arg} {st st₁ : St} {us : List Lir.Arg},
      (untagAt T f as las).run st = .ok (us, st₁) →
      ∃ ss, st₁ = { st with acc := ss.reverse ++ st.acc, fresh := st₁.fresh } ∧
        st.fresh ≤ st₁.fresh ∧ (∀ s ∈ ss, s.isCall = false) ∧
        ∀ (ρl : Lir.Env) (ws : List Word), Lir.evalArgs ρl las = some ws →
          (∀ la ∈ las, ArgReads st.fresh la) →
          ∃ ρl₁, Lir.execList ρl mem ctx ss = some (ρl₁, mem) ∧
            (∀ y, y < st.fresh → ρl₁[y]? = ρl[y]?) ∧
            Lir.evalArgs ρl₁ us = some (List.zipWith untagWord (as.map (rawFlag T f)) ws) ∧
            ∀ u ∈ us, ArgReads st₁.fresh u
  | [], las, st, st₁, us, h => by
    have h' : (pure [] : M (List Lir.Arg)).run st = .ok (us, st₁) := by
      cases las <;> exact h
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨[], by cases st; rfl, Nat.le_refl _, by simp, ?_⟩
    intro ρl ws _ _
    exact ⟨ρl, rfl, fun _ _ => rfl, by simp, by simp⟩
  | a :: as, [], st, st₁, us, h => by
    simp only [untagAt, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨[], by cases st; rfl, Nat.le_refl _, by simp, ?_⟩
    intro ρl ws evaluated _
    simp only [Lir.evalArgs_nil, Option.some.injEq] at evaluated
    subst evaluated
    exact ⟨ρl, rfl, fun _ _ => rfl, by simp, by simp⟩
  | a :: as, la :: las, st, st₁, us, h => by
    simp only [untagAt] at h
    cases flag : rawFlag T f a with
    | true =>
      simp only [flag, ↓reduceIte] at h
      obtain ⟨u, st₀, hu, h'⟩ := run_bind h
      obtain ⟨us', st₁', hus, hpure⟩ := run_bind h'
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure hu
      obtain ⟨rfl, rfl⟩ := hpure
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨ss, state, grows, noCall, sem⟩ := untagAt_run (mem := mem) (ctx := ctx) hus
      refine ⟨ss, state, grows, noCall, ?_⟩
      intro ρl ws evaluated reads
      simp only [Lir.evalArgs_cons] at evaluated
      cases hw : la.eval ρl with
      | none => simp [hw] at evaluated
      | some w =>
        cases hws : Lir.evalArgs ρl las with
        | none => simp [hw, hws] at evaluated
        | some ws' =>
          simp only [hw, hws, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at evaluated
          subst evaluated
          obtain ⟨ρl₁, exec, keep, evalUs, readsUs⟩ :=
            sem ρl ws' hws (fun la' member => reads la' (by simp [member]))
          refine ⟨ρl₁, exec, keep, ?_, ?_⟩
          · have same : la.eval ρl₁ = some w := by
              rw [← hw]
              cases la with
              | v y => exact keep y (reads (.v y) (by simp) y rfl)
              | imm _ => rfl
            simp [Lir.evalArgs_cons, same, evalUs, untagWord, flag]
          · intro u' member
            rcases List.mem_cons.mp member with rfl | member
            · intro y equal
              exact Nat.lt_of_lt_of_le (reads _ (by simp) y equal) grows
            · exact readsUs u' member
    | false =>
      simp only [flag, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, st₀, hu, h'⟩ := run_bind h
      obtain ⟨us', st₁', hus, hpure⟩ := run_bind h'
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨rfl, rfl⟩ := hpure
      have run : (bin .shr la (.imm 1)).run st = .ok (Lir.Arg.v st.fresh,
          { st with
            fresh := st.fresh + 1
            acc := Lir.Stmt.assign st.fresh (.bin .shr .w64 la (.imm 1)) :: st.acc }) := rfl
      rw [run] at hu
      simp only [Except.ok.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨ss, state, grows, noCall, sem⟩ := untagAt_run (mem := mem) (ctx := ctx) hus
      refine ⟨.assign st.fresh (.bin .shr .w64 la (.imm 1)) :: ss, ?_, ?_, ?_, ?_⟩
      · rw [state]
        simp
      · exact Nat.le_trans (Nat.le_succ _) grows
      · intro s member
        rcases List.mem_cons.mp member with rfl | member
        · rfl
        · exact noCall s member
      · intro ρl ws evaluated reads
        simp only [Lir.evalArgs_cons] at evaluated
        cases hw : la.eval ρl with
        | none => simp [hw] at evaluated
        | some w =>
          cases hws : Lir.evalArgs ρl las with
          | none => simp [hw, hws] at evaluated
          | some ws' =>
            simp only [hw, hws, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at evaluated
            subst evaluated
            let ρl₀ := ρl.insert st.fresh (w >>> 1)
            have exec₀ : (Lir.Stmt.assign st.fresh (.bin .shr .w64 la (.imm 1))).exec ρl mem ctx =
                some (ρl₀, mem) := by
              simp [lir_eval, hw, ρl₀]
            have evaluated₀ : Lir.evalArgs ρl₀ las = some ws' := by
              show Lir.evalArgs (ρl.insert st.fresh (w >>> 1)) las = some ws'
              rw [evalArgs_temp (Nat.le_refl _) _ (fun la' member => reads la' (by simp [member]))]
              exact hws
            obtain ⟨ρl₁, exec, keep, evalUs, readsUs⟩ :=
              sem ρl₀ ws' evaluated₀ (fun la' member y equal =>
                Nat.lt_succ_of_lt (reads la' (by simp [member]) y equal))
            refine ⟨ρl₁, ?_, ?_, ?_, ?_⟩
            · simp only [Lir.execList, exec₀]
              exact exec
            · intro y below
              rw [keep y (Nat.lt_succ_of_lt below)]
              exact Lir.env_insert_ne _ _ (Nat.ne_of_gt below)
            · have same : ρl₁[st.fresh]? = some (w >>> 1) := by
                rw [keep st.fresh (Nat.lt_succ_self _)]
                exact Lir.env_insert_self _ _ _
              simp [Lir.evalArgs_cons, Lir.Arg.eval_v, same, evalUs, untagWord, flag]
            · intro u' member
              rcases List.mem_cons.mp member with rfl | member
              · intro y equal
                cases equal
                exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grows
              · exact readsUs u' member

/-- `checked64` from any open state: the check's code, then `x := 2r + 1`. -/
theorem checked64_run (x r : Nat) (st : St) :
    (checked64 x (.v r)).run st = .ok ((), CheckSt st .natOverflow [] [.assign x (retag (.v r))]
      (.br .ugt (.v r) (.imm 0x7fffffffffffffff) (loc st.next) (loc (st.next + 1))) st.fresh) := rfl

/-- A failure reached after a run is a failure of its start. -/
theorem fails_back {lp : Lir.Program} {s s' : Lir.State} {c : Nat}
    (run : Sem.Star (Lir.semStep lp) s c s') (failed : Sem.Fails (Lir.semStep lp) s') :
    Sem.Fails (Lir.semStep lp) s := by
  obtain ⟨c₂, final, r, run₂, stuck⟩ := failed
  exact ⟨c + c₂, final, r, run.trans run₂, stuck⟩

/-- **A binding at its position**: the destination holds the value's word at its own raw or
tagged position, every other register below the supply as before. -/
theorem omit_insert_frame {addresses : AddressMap} {T : Tables} {f : Fir.FunId} {fd : Cfg.Fun}
    {sup : Nat} {ρ : Own.Env} {ρl ρl' : Lir.Env}
    (words : FusedWords addresses (Omit T f fd) sup ρ ρl) (raws : RawWords (T.rawVar f) ρ ρl)
    {x : Nat} (hx : x < sup) {v : Own.RVal} {w : Word} (hρx : ρl'[x]? = some w)
    (same : ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?)
    (slot : SlotVal addresses (T.rawVar f x) v w) :
    FusedWords addresses (Omit T f fd) sup (ρ.insert x v) ρl' ∧
      RawWords (T.rawVar f) (ρ.insert x v) ρl' := by
  cases flag : T.rawVar f x with
  | true =>
    rw [flag] at slot
    refine ⟨(words.bind_omitted hx (.inr flag) v).agree ?_,
      raws.insert_raw words.dom (SlotVal.raw.1 slot) hρx same⟩
    intro y u lookup live
    have ne : y ≠ x := fun equal => live (equal ▸ .inr flag)
    exact same y ((words.bind_omitted hx (.inr flag) v).dom lookup) ne
  | false =>
    rw [flag] at slot
    refine ⟨(words.bind hx (SlotVal.tagged.1 slot)).agree ?_,
      raws.insert_tagged words.dom flag v same⟩
    intro y u lookup _
    by_cases equal : y = x
    · subst y
      rw [hρx, Lir.env_insert_self]
    · rw [Lir.env_insert_ne _ _ (Ne.symm equal)]
      exact same y ((words.bind hx (SlotVal.tagged.1 slot)).dom lookup) equal

/-- The raw word a 64-bit word operation computes, as a raw slot. -/
theorem rawVal_of_toNat {n : Nat} {w : Word} (hw : w.toNat = n) : RawVal (.lit (.nat n)) w := by
  subst hw
  refine ⟨?_, (UInt64.ofNat_toNat).symm⟩
  have := w.toNat_lt_size
  exact this

/-- **The raw path of a 64-bit word operation simulates it**, over the tagged relation (which
omits raw registers) and the raw one. Its operands are read at the flags `rawFlag` gives; a
tagged destination is retagged through `checked64`, whose overflow branch is the actual
`natOverflow` failure. -/
theorem rawWord_sim {T : Tables} {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {fd : Cfg.Fun} {sup : Nat} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {op : Src.WordOp} {as : List Fir.Arg}
    (hrun : (rawWord f T x op as).run st = .ok (true, st')) (hC : Ext C st') (hl : Labels st)
    (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    (hlive : ∀ a ∈ as, LiveArg (Fused T fd) a)
    {addresses : AddressMap} {H H' : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : X86.Memory}
    {rest : List Lir.Frame} {v : Own.RVal}
    (words : FusedWords addresses (Omit T f fd) sup ρ ρl) (raws : RawWords (T.rawVar f) ρ ρl)
    (effect : Own.evalRhs .rc (ownTables T) ρ H (.fir (.prim (.word .w64 op) as)) = .ok (v, H')) :
    (∃ charge after n, v = .lit (.nat n) ∧
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) charge
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length after rest) ∧
      FusedWords addresses (Omit T f fd) sup (ρ.insert x v) after ∧
      RawWords (T.rawVar f) (ρ.insert x v) after) ∨
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  unfold rawWord at hrun
  obtain ⟨las, hops, _, hk⟩ := (withOperandsAt_run hrun).resolve_right fun failed => by
    obtain ⟨_, impossible, _⟩ := failed
    cases impossible
  obtain ⟨us, st₁, hu, hk'⟩ := run_bind hk
  obtain ⟨ss, state, grows₁, noCall, untagged⟩ := untagAt_run (mem := mem) (ctx := ctx) hu
  obtain ⟨_, hl₁, ho₁⟩ := Mono.untagAt' T f as las hu hl ho
  have hcur : st₁.cur = st.cur := by rw [state]
  have hacc : st₁.acc = ss.reverse ++ st.acc := by rw [state]
  -- the source value
  obtain ⟨rfl, vs, hvs, hres⟩ := evalRhs_prim effect
  obtain ⟨ws, hws, slots, reads⟩ :=
    slot_operands_words words raws hops (argsFit_rawFlag T f as) hlive hvs
  simp only [Own.primResult] at hres
  cases hn : Own.natArgs vs with
  | none => simp [hn] at hres
  | some ns =>
  simp only [hn] at hres
  cases hs : (Lam.Prim.word .w64 op).sem ns with
  | none => simp [hs] at hres
  | some r =>
  cases r with
  | bool b => exact absurd hs (word_not_bool .w64 op ns b)
  | nat n =>
  simp only [hs, Sem.Result.ok.injEq] at hres
  subst hres
  have nums := slots_untag slots (by simp [Own.evalArgs_length ρ hvs]) hn
  obtain ⟨ρl₁, exec, keep₁, evalUs, readsUs⟩ := untagged ρl ws hws
    (fun la member y equal => Nat.lt_of_lt_of_le (reads la member y equal) hsup)
  -- the shifts
  have grow₁ : Grows st₁ st' := by
    split at hk'
    · exact (Mono.wordRaw64' f x op us hk' hl₁ ho₁).1
    · exact (Mono.bind' Mono.freshReg' (fun r => Mono.bind' (Mono.wordRaw64' f r op us)
        (fun _ => Mono.checked64' x (.v r))) hk' hl₁ ho₁).1
  have ext₁ : Ext C { st with acc := ss.reverse ++ st.acc, fresh := st₁.fresh } :=
    state ▸ grow₁.ext hC
  have star₁ := straight_star (rest := rest) hF hH ext₁ ho noCall exec
  cases flag : T.rawVar f x with
  | true =>
    simp only [flag, ↓reduceIte] at hk'
    have core := LowerRep.wordRaw64_core (ctx := ctx) hF hH hk' hC hl₁ ho₁ (Nat.le_refl _)
      (Nat.lt_of_lt_of_le hx (Nat.le_trans hsup grows₁))
    obtain ⟨c, ρl', w, star₂, hw, hρx, keep₂⟩ := core ρl₁ mem rest ns _ n evalUs nums readsUs hs
    rw [hcur, hacc] at star₂
    have same : ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := fun y below ne =>
      (keep₂ y (Nat.lt_of_lt_of_le below (Nat.le_trans hsup grows₁)) ne).trans
        (keep₁ y (Nat.lt_of_lt_of_le below hsup))
    obtain ⟨afterWords, afterRaws⟩ := omit_insert_frame words raws hx hρx same
      (v := .lit (.nat n)) (by rw [flag]; exact SlotVal.raw.2 (rawVal_of_toNat hw))
    exact .inl ⟨0 + c, ρl', n, rfl, star₁.trans star₂, afterWords, afterRaws⟩
  | false =>
    simp only [flag, Bool.false_eq_true, ↓reduceIte] at hk'
    obtain ⟨r, st₂, hr, hk''⟩ := run_bind hk'
    have fresh : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
    rw [fresh] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨⟨⟩, st₃, hw64, hchk⟩ := run_bind hk''
    rw [checked64_run] at hchk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hchk
    subst hchk
    obtain ⟨_, hl₂, ho₂⟩ := Mono.freshReg' (show freshReg.run st₁ = .ok (st₁.fresh,
      { st₁ with fresh := st₁.fresh + 1 }) from rfl) hl₁ ho₁
    obtain ⟨grow₃, hl₃, ho₃⟩ := Mono.wordRaw64' f st₁.fresh op us hw64 hl₂ ho₂
    have ext₃ : Ext C st₃ := (Mono.checked64' x (.v st₁.fresh) (checked64_run x st₁.fresh st₃)
      hl₃ ho₃).1.ext hC
    have core := LowerRep.wordRaw64_core (ctx := ctx) hF hH hw64 ext₃ hl₂ ho₂ (Nat.le_refl _)
      (Nat.lt_succ_self st₁.fresh)
    obtain ⟨c, ρl₂, u, star₂, hu₂, hρr, keep₂⟩ := core ρl₁ mem rest ns _ n evalUs nums
      (fun u member y equal => Nat.lt_succ_of_lt (readsUs u member y equal)) hs
    rw [hcur, hacc] at star₂
    rcases checked_core (sup := st₁.fresh + 1) (ss1 := []) hF hH hC hl₃ ho₃ (by simp)
        (ρl := ρl₂) (mem := mem) (rest := rest) rfl hρr hu₂ (fun _ _ => rfl)
      with ⟨c₃, ρl', w, star₃, hw, hρx, keep₃⟩ | failed
    · have same : ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := by
        intro y below ne
        have small : y < st₁.fresh := Nat.lt_of_lt_of_le below (Nat.le_trans hsup grows₁)
        rw [keep₃ y (Nat.lt_succ_of_lt small) ne, keep₂ y (Nat.lt_succ_of_lt small)
          (Nat.ne_of_lt small)]
        exact keep₁ y (Nat.lt_of_lt_of_le below hsup)
      obtain ⟨afterWords, afterRaws⟩ := omit_insert_frame words raws hx hρx same
        (v := .lit (.nat n)) (by rw [flag]; exact SlotVal.tagged.2 (show valueWord addresses (.lit (.nat n)) = some w from hw))
      exact .inl ⟨_, ρl', n, rfl, (star₁.trans star₂).trans star₃, afterWords, afterRaws⟩
    · exact .inr (fails_back (star₁.trans star₂) failed)

/-- **A copy into a raw register** moves the raw word of a raw register or a literal. -/
theorem rawCopy_sim {T : Tables} {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {fd : Cfg.Fun} {sup : Nat} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {a : Fir.Arg} (rawX : T.rawVar f x = true)
    (fits : Cfg.Rc.Raw.argFits (T.rawVar f) true a = true)
    (hrun : (instr f T (.bind x (.fir (.arg a)))).run st = .ok (true, st')) (hC : Ext C st')
    (ho : Open st) (hx : x < sup) (hlive : LiveArg (Fused T fd) a)
    {addresses : AddressMap} {H H' : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : X86.Memory}
    {rest : List Lir.Frame} {v : Own.RVal}
    (words : FusedWords addresses (Omit T f fd) sup ρ ρl) (raws : RawWords (T.rawVar f) ρ ρl)
    (effect : Own.evalRhs .rc (ownTables T) ρ H (.fir (.arg a)) = .ok (v, H')) :
    ∃ after, Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length after rest) ∧
      FusedWords addresses (Omit T f fd) sup (ρ.insert x v) after ∧
      RawWords (T.rawVar f) (ρ.insert x v) after ∧ ValueCtorOk T v := by
  simp only [instr] at hrun
  obtain ⟨las, hops, _, hk⟩ := (withOperandsAt_run hrun).resolve_right fun failed => by
    obtain ⟨_, impossible, _⟩ := failed
    cases impossible
  obtain ⟨la, rfl, hop⟩ := operandsAt_one hops
  simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
  subst hk
  obtain ⟨_, hv⟩ := evalRhs_arg (T := ownTables T) effect
  simp only [List.headD_cons, rawX] at hop
  obtain ⟨w, hw, slot, _⟩ := slot_operand_word words raws hop fits hlive hv
  have exec : Lir.execList ρl mem ctx [Lir.Stmt.assign x (.arg la)] =
      some (ρl.insert x w, mem) := by
    simp [lir_eval, hw]
  have star := straight_star (rest := rest) (ss := [Lir.Stmt.assign x (.arg la)]) (f' := st.fresh)
    hF hH hC ho (by simp [Lir.Stmt.isCall]) exec
  obtain ⟨afterWords, afterRaws⟩ := omit_insert_frame words raws hx (Lir.env_insert_self ..)
    (fun y _ ne => Lir.env_insert_ne _ _ (Ne.symm ne)) (by rw [rawX]; exact slot)
  obtain ⟨n, rfl, _, _⟩ := (SlotVal.raw.1 slot).lit
  exact ⟨ρl.insert x w, star, afterWords, afterRaws, trivial⟩

/-- **A pure binding on the raw path simulates it**, over the tagged relation (which omits raw
registers) and the raw one. -/
theorem raw_pure_sim {T : Tables} {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {fd : Cfg.Fun} {sup : Nat} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {r : Own.Rhs} (raw : RawPure T f x r)
    (hrun : (instr f T (.bind x r)).run st = .ok (true, st')) (hC : Ext C st') (hl : Labels st)
    (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    (hlive : ∀ y ∈ Cfg.Check.rhsVars r, ¬ Fused T fd y)
    {addresses : AddressMap} {H H' : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : X86.Memory}
    {rest : List Lir.Frame} {v : Own.RVal}
    (words : FusedWords addresses (Omit T f fd) sup ρ ρl) (raws : RawWords (T.rawVar f) ρ ρl)
    (effect : Own.evalRhs .rc (ownTables T) ρ H r = .ok (v, H')) :
    (∃ charge after,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) charge
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length after rest) ∧
      FusedWords addresses (Omit T f fd) sup (ρ.insert x v) after ∧
      RawWords (T.rawVar f) (ρ.insert x v) after ∧ ValueCtorOk T v) ∨
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  match r, raw, hrun, hlive, effect with
  | .fir (.prim op as), raw, hrun, hlive, effect =>
    obtain ⟨o, rfl⟩ := rawPrim_word raw
    simp only [instr] at hrun
    have raw' : rawPrim T f x (.word .w64 o) as = true := raw
    simp only [raw', ↓reduceIte] at hrun
    change (rawWord f T x o as).run st = .ok (true, st') at hrun
    rcases rawWord_sim hF hH hrun hC hl ho hsup hx (liveArgs_of hlive) words raws effect with
      ⟨charge, after, n, rfl, trace, afterWords, afterRaws⟩ | failed
    · exact .inl ⟨charge, after, trace, afterWords, afterRaws, trivial⟩
    · exact .inr failed
  | .fir (.arg a), ⟨rawX, fits⟩, hrun, hlive, effect =>
    obtain ⟨after, trace, afterWords, afterRaws, compatible⟩ := rawCopy_sim hF hH rawX fits hrun hC ho
      hx (liveArgs_of hlive a (by simp)) words raws effect
    exact .inl ⟨0, after, trace, afterWords, afterRaws, compatible⟩

end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar

/-! ## Width-parametric `LowerRaw` core, raw comparisons, and edges (`RawW`) -/

namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW

open IxCC IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc.Procs
open IxCC.Lir (Word)
open IxCC.Src (NatMap Width WordOp)

/-! ### Width-parametric raw word arithmetic -/

theorem width_size_dvd_u64 (w : Width) : w.size ∣ 2 ^ 64 := by
  cases w <;> decide

theorem width_bits_le_64 (w : Width) : w.bits ≤ 64 := by
  cases w <;> decide

theorem width_size_sub_one_lt_u64 (w : Width) : w.size - 1 < 2 ^ 64 := by
  cases w <;> decide

theorem lirWidth_truncate_toNat (w : Width) (u : Word) :
    ((LowerRaw.lirWidth w).truncate u).toNat = u.toNat % w.size := by
  cases w with
  | w8 =>
    simp only [LowerRaw.lirWidth, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
    rw [show (UInt64.toNat 0xff) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  | w16 =>
    simp only [LowerRaw.lirWidth, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
    rw [show (UInt64.toNat 0xffff) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  | w32 =>
    simp only [LowerRaw.lirWidth, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
    rw [show (UInt64.toNat 0xffffffff) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  | w64 =>
    simp only [LowerRaw.lirWidth, truncate_w64]
    exact (Nat.mod_eq_of_lt (word_lt u)).symm

theorem lirWidth_truncate_eq_of_lt {w : Width} {u : Word} (h : u.toNat < w.size) :
    (LowerRaw.lirWidth w).truncate u = u :=
  UInt64.toNat_inj.mp (by rw [lirWidth_truncate_toNat, Nat.mod_eq_of_lt h])

theorem rawAddW_toNat {w : Width} {p q : Nat} {wa wb : Word}
    (ha : wa.toNat = p) (hb : wb.toNat = q) :
    ((LowerRaw.lirWidth w).truncate (wa + wb)).toNat = (WordOp.eval w .add p q).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_add, ha, hb,
    Nat.mod_mod_of_dvd _ (width_size_dvd_u64 w)]
  rfl

theorem rawSubW_toNat {w : Width} {p q : Nat} {wa wb : Word}
    (ha : wa.toNat = p) (hb : wb.toNat = q) (hq : q < w.size) :
    ((LowerRaw.lirWidth w).truncate (wa - wb)).toNat = (WordOp.eval w .sub p q).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_sub, ha, hb,
    Nat.mod_mod_of_dvd _ (width_size_dvd_u64 w)]
  simp only [WordOp.eval, Src.WordResult.val]
  cases w <;> simp only [Width.size, Width.bits] at hq ⊢ <;> omega

theorem rawMulW_toNat {w : Width} {p q : Nat} {wa wb : Word}
    (ha : wa.toNat = p) (hb : wb.toNat = q) :
    ((LowerRaw.lirWidth w).truncate (wa * wb)).toNat = (WordOp.eval w .mul p q).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_mul, ha, hb,
    Nat.mod_mod_of_dvd _ (width_size_dvd_u64 w)]
  rfl

theorem rawLandW_toNat {w : Width} {p q : Nat} {wa wb : Word}
    (ha : wa.toNat = p) (hb : wb.toNat = q) (hp : p < w.size) :
    ((LowerRaw.lirWidth w).truncate (wa &&& wb)).toNat = (WordOp.eval w .land p q).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_and, ha, hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hp)]
  rfl

theorem rawLorW_toNat {w : Width} {p q : Nat} {wa wb : Word}
    (ha : wa.toNat = p) (hb : wb.toNat = q) (hp : p < w.size) (hq : q < w.size) :
    ((LowerRaw.lirWidth w).truncate (wa ||| wb)).toNat = (WordOp.eval w .lor p q).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_or, ha, hb]
  unfold Width.size at hp hq ⊢
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow hp hq)]
  rfl

theorem rawXorW_toNat {w : Width} {p q : Nat} {wa wb : Word}
    (ha : wa.toNat = p) (hb : wb.toNat = q) (hp : p < w.size) (hq : q < w.size) :
    ((LowerRaw.lirWidth w).truncate (wa ^^^ wb)).toNat = (WordOp.eval w .xor p q).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_xor, ha, hb]
  unfold Width.size at hp hq ⊢
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hp hq)]
  rfl

theorem shiftCount_wide {w : Width} (hw : w = .w32 ∨ w = .w64) {q : Nat} {wb : Word}
    (hb : wb.toNat = q) :
    (wb &&& Lir.shiftMask (LowerRaw.lirWidth w)).toNat = q % w.bits := by
  rcases hw with rfl | rfl
  · simp only [LowerRaw.lirWidth, Lir.shiftMask, Width.bits, UInt64.toNat_and, hb]
    rw [show (UInt64.toNat 31) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  · simp only [LowerRaw.lirWidth, Lir.shiftMask, Width.bits, UInt64.toNat_and, hb]
    rw [show (UInt64.toNat 63) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem shiftCount_narrow {w : Width} (hw : w = .w8 ∨ w = .w16) {q : Nat} {wb : Word}
    (hb : wb.toNat = q) :
    ((wb &&& UInt64.ofNat (w.bits - 1)) &&& Lir.shiftMask (LowerRaw.lirWidth w)).toNat =
      q % w.bits := by
  rcases hw with rfl | rfl
  · simp only [LowerRaw.lirWidth, Lir.shiftMask, Width.bits, UInt64.toNat_and, hb]
    rw [show (UInt64.ofNat (8 - 1)).toNat = 2 ^ 3 - 1 from rfl,
      show (UInt64.toNat 31) = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [LowerRaw.lirWidth, Lir.shiftMask, Width.bits, UInt64.toNat_and, hb]
    rw [show (UInt64.ofNat (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
      show (UInt64.toNat 31) = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega

theorem rawShlW_toNat {w : Width} {p q : Nat} {wa wc : Word}
    (ha : wa.toNat = p) (hc : (wc &&& Lir.shiftMask (LowerRaw.lirWidth w)).toNat = q % w.bits) :
    ((LowerRaw.lirWidth w).truncate (wa <<< (wc &&& Lir.shiftMask (LowerRaw.lirWidth w)))).toNat =
      (WordOp.eval w .shiftLeft p q).val := by
  have hlt64 : q % w.bits < 64 := by
    have h1 := Nat.mod_lt q w.bits_pos
    have h2 := width_bits_le_64 w
    omega
  rw [lirWidth_truncate_toNat, UInt64.toNat_shiftLeft, ha, hc,
    Nat.mod_eq_of_lt hlt64, Nat.mod_mod_of_dvd _ (width_size_dvd_u64 w)]
  rfl

theorem rawShrW_toNat {w : Width} {p q : Nat} {wa wc : Word}
    (ha : wa.toNat = p) (hp : p < w.size)
    (hc : (wc &&& Lir.shiftMask (LowerRaw.lirWidth w)).toNat = q % w.bits) :
    ((LowerRaw.lirWidth w).truncate
      ((LowerRaw.lirWidth w).truncate wa >>> (wc &&& Lir.shiftMask (LowerRaw.lirWidth w)))).toNat =
      (WordOp.eval w .shiftRight p q).val := by
  have hlt64 : q % w.bits < 64 := by
    have h1 := Nat.mod_lt q w.bits_pos
    have h2 := width_bits_le_64 w
    omega
  have htrA : (LowerRaw.lirWidth w).truncate wa = wa :=
    lirWidth_truncate_eq_of_lt (by rw [ha]; exact hp)
  rw [htrA, lirWidth_truncate_toNat, UInt64.toNat_shiftRight, ha, hc, Nat.mod_eq_of_lt hlt64]
  simp only [WordOp.eval, Src.WordResult.val, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp)

theorem rawComplementW_toNat {w : Width} {p : Nat} {wa : Word}
    (ha : wa.toNat = p) (hp : p < w.size) :
    ((LowerRaw.lirWidth w).truncate (wa ^^^ UInt64.ofNat (w.size - 1))).toNat =
      (WordOp.eval w .complement p 0).val := by
  have hm : (UInt64.ofNat (w.size - 1)).toNat = w.size - 1 :=
    toNat_ofNat_lt (width_size_sub_one_lt_u64 w)
  have hlt : w.size - 1 < 2 ^ w.bits := by
    have := w.size_pos; unfold Width.size at this ⊢; omega
  rw [lirWidth_truncate_toNat, UInt64.toNat_xor, ha, hm, Nat.xor_comm]
  have hxor : (w.size - 1) ^^^ p < w.size := Nat.xor_lt_two_pow hlt hp
  rw [Nat.mod_eq_of_lt hxor]
  rfl

theorem rawNegW_toNat {w : Width} {p : Nat} {wa : Word}
    (ha : wa.toNat = p) (hp : p < w.size) :
    ((LowerRaw.lirWidth w).truncate ((0 : Word) - wa)).toNat =
      (WordOp.eval w .neg p 0).val := by
  rw [lirWidth_truncate_toNat, UInt64.toNat_sub, ha, UInt64.toNat_zero, Nat.add_zero,
    Nat.mod_mod_of_dvd _ (width_size_dvd_u64 w)]
  simp only [WordOp.eval, Src.WordResult.val]
  cases w <;> simp only [Width.size, Width.bits] at hp ⊢ <;> omega

theorem rawAndMask_toNat {w : Width} {p : Nat} {wa : Word} (ha : wa.toNat = p) :
    (wa &&& UInt64.ofNat (w.size - 1)).toNat = p % w.size := by
  rw [UInt64.toNat_and, ha, toNat_ofNat_lt (width_size_sub_one_lt_u64 w)]
  exact Nat.and_two_pow_sub_one_eq_mod p w.bits

theorem rawConvertW_toNat {w w' : Width} {p : Nat} {wa : Word}
    (ha : wa.toNat = p) (hp : p < w.size) (_hm : min w.size w'.size ≠ 2 ^ 64) :
    (wa &&& UInt64.ofNat (min w.size w'.size - 1)).toNat =
      (WordOp.eval w (.convert w') p 0).val := by
  by_cases hle : w.bits ≤ w'.bits
  · have hmin : min w.size w'.size = w.size :=
      Nat.min_eq_left (Width.size_le_of_bits_le hle)
    rw [hmin, rawAndMask_toNat ha, Nat.mod_eq_of_lt hp]
    simp only [WordOp.eval, hle, ↓reduceIte, Src.WordResult.val]
  · have hmin : min w.size w'.size = w'.size :=
      Nat.min_eq_right (Width.size_le_of_bits_le (by omega))
    rw [hmin, rawAndMask_toNat ha]
    simp only [WordOp.eval, hle, ↓reduceIte, Src.WordResult.val]

/-! ### `divModRawW_core` and `wordRawW_core` -/

/-- State left by `LowerRaw.divModRawW` after the optional divisor mask into `st₁`. -/
def DivModRawWSt (st₁ : St) (w : Width) (x : Nat) (o : Lir.BinOp) (isMod : Bool)
    (a bt : Lir.Arg) : St :=
  let n := st₁.next
  let lw := LowerRaw.lirWidth w
  let curBlk : PBlock :=
    { params := st₁.params, body := st₁.acc.reverse,
      term := .br .eq bt (.imm 0) (loc (n + 1)) (loc n) }
  let nzBlk : PBlock :=
    { body := [.assign st₁.fresh (.bin o lw a bt)],
      term := .jump ⟨.loc (n + 2), [.v st₁.fresh]⟩ }
  let zBlk : PBlock :=
    if isMod then
      if w == .w64 then { term := .jump ⟨.loc (n + 2), [a]⟩, cold := true }
      else {
        body := [.assign (st₁.fresh + 1) (.bin .and .w64 a (.imm (UInt64.ofNat (w.size - 1))))],
        term := .jump ⟨.loc (n + 2), [.v (st₁.fresh + 1)]⟩,
        cold := true
      }
    else { term := .jump ⟨.loc (n + 2), [.imm 0]⟩, cold := true }
  let f' := if isMod && !(w == .w64) then st₁.fresh + 2 else st₁.fresh + 1
  { done := ((st₁.done.insert st₁.cur curBlk).insert n nzBlk).insert (n + 1) zBlk,
    cur := n + 2, params := [x], acc := [], next := n + 3, fresh := f' }

private theorem grows_divModRawWSt {st₁ : St} (hl : Labels st₁) (ho : Open st₁)
    (w : Width) (x : Nat) (o : Lir.BinOp) (isMod : Bool) (a bt : Lir.Arg) :
    Grows st₁ (DivModRawWSt st₁ w x o isMod a bt) ∧
    Labels (DivModRawWSt st₁ w x o isMod a bt) ∧
    Open (DivModRawWSt st₁ w x o isMod a bt) := by
  have hcur := hl.cur
  have hfr : st₁.fresh ≤ (DivModRawWSt st₁ w x o isMod a bt).fresh := by
    cases isMod <;> cases w <;> simp [DivModRawWSt]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Nat.le_add_right st₁.next 3, hfr, ?_, ?_⟩
    · intro j bj hj
      have hjlt := hl.done hj
      have hjne : j ≠ st₁.cur := fun e => by subst e; rw [ho] at hj; cases hj
      simp only [DivModRawWSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjne]
      exact hj
    · intro _
      let curBlk : PBlock :=
        { params := st₁.params, body := st₁.acc.reverse,
          term := .br .eq bt (.imm 0) (loc (st₁.next + 1)) (loc st₁.next) }
      refine .inr ⟨curBlk, ?_, rfl, List.prefix_refl _⟩
      simp only [DivModRawWSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [↓reduceIte, curBlk]
  · refine ⟨Nat.lt_succ_self (st₁.next + 2), ?_⟩
    intro j bj hj
    simp only [DivModRawWSt, NatMap.get?_insert] at hj
    show j < st₁.next + 3
    split at hj
    · omega
    split at hj
    · omega
    split at hj
    · omega
    · have := hl.done hj; omega
  · simp only [Open, DivModRawWSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st₁.done.get? (st₁.next + 2) with
    | none => rfl
    | some bj => have := hl.done hq; omega

/-- State left by `LowerRaw.divModRaw64` after the divisor copy into `st₁`. -/
def DivMod64St (st₁ : St) (x : Nat) (o : Lir.BinOp) (isMod : Bool) (a bv : Lir.Arg) : St :=
  let n := st₁.next
  let g := st₁.fresh
  let curBlk : PBlock :=
    { params := st₁.params, body := st₁.acc.reverse,
      term := .br .eq bv (.imm 0) (loc (n + 1)) (loc n) }
  let nzBlk : PBlock :=
    { body := [.assign g (.bin .or .w64 a bv), .assign (g + 1) (.bin .shr .w64 (.v g) (.imm 32))],
      term := .br .ne (.v (g + 1)) (.imm 0) (loc (n + 3)) (loc (n + 2)) }
  let fastBlk : PBlock :=
    { body := [.assign (g + 2) (.bin o .w32 a bv)], term := .jump ⟨.loc (n + 4), [.v (g + 2)]⟩ }
  let slowBlk : PBlock :=
    { body := [.assign (g + 3) (.bin o .w64 a bv)], term := .jump ⟨.loc (n + 4), [.v (g + 3)]⟩,
      cold := true }
  let zBlk : PBlock :=
    { term := .jump ⟨.loc (n + 4), [if isMod then a else .imm 0]⟩, cold := true }
  { done := ((((st₁.done.insert st₁.cur curBlk).insert n nzBlk).insert (n + 2) fastBlk).insert
      (n + 3) slowBlk).insert (n + 1) zBlk,
    cur := n + 4, params := [x], acc := [], next := n + 5, fresh := g + 4 }

private theorem grows_divMod64St {st₁ : St} (hl : Labels st₁) (ho : Open st₁)
    (x : Nat) (o : Lir.BinOp) (isMod : Bool) (a bv : Lir.Arg) :
    Grows st₁ (DivMod64St st₁ x o isMod a bv) ∧
    Labels (DivMod64St st₁ x o isMod a bv) ∧
    Open (DivMod64St st₁ x o isMod a bv) := by
  have hcur := hl.cur
  refine ⟨⟨by simp [DivMod64St], by simp [DivMod64St], ?_, ?_⟩, ?_, ?_⟩
  · intro j bj hj
    have hjlt := hl.done hj
    have hjne : j ≠ st₁.cur := fun e => by subst e; rw [ho] at hj; cases hj
    simp only [DivMod64St]
    rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
      NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
      NatMap.get?_insert_ne _ _ hjne]
    exact hj
  · intro _
    let curBlk : PBlock :=
      { params := st₁.params, body := st₁.acc.reverse,
        term := .br .eq bv (.imm 0) (loc (st₁.next + 1)) (loc st₁.next) }
    refine .inr ⟨curBlk, ?_, rfl, List.prefix_refl _⟩
    simp only [DivMod64St]
    rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
      NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
      NatMap.get?_insert_self]
  · refine ⟨by simp only [DivMod64St]; omega, ?_⟩
    intro j bj hj
    simp only [DivMod64St, NatMap.get?_insert] at hj
    show j < st₁.next + 5
    split at hj
    · omega
    split at hj
    · omega
    split at hj
    · omega
    split at hj
    · omega
    split at hj
    · omega
    · have := hl.done hj; omega
  · simp only [Open, DivMod64St]
    rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
      NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
      NatMap.get?_insert_ne _ _ (by omega)]
    cases hq : st₁.done.get? (st₁.next + 4) with
    | none => rfl
    | some bj => have := hl.done hq; omega

theorem mono_divModRawW (w : Width) (x : Nat) (o : Lir.BinOp) (isMod : Bool) (a b : Lir.Arg) :
    Mono (LowerRaw.divModRawW w x o isMod a b) := by
  intro st _ st' h hl ho
  by_cases hw64 : w = .w64
  · subst hw64
    let st₁ : St :=
      { st with fresh := st.fresh + 1, acc := Lir.Stmt.assign st.fresh (.arg b) :: st.acc }
    have hg0 : Grows st st₁ := grows_acc [_] (st.fresh + 1) (Nat.le_succ _)
    have hl1 : Labels st₁ := labels_acc [_] (st.fresh + 1) hl
    have ho1 : Open st₁ := open_acc [_] (st.fresh + 1) ho
    simp only [LowerRaw.divModRawW, beq_self_eq_true, ↓reduceIte, LowerRaw.divModRaw64, temp,
      assign, emit, newLabel, close, openAt, put, freshReg, StateT.run, bind, StateT.bind, pure,
      StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq,
      true_and] at h
    subst h
    obtain ⟨hg1, hl2, ho2⟩ := grows_divMod64St hl1 ho1 x o isMod a (.v st.fresh)
    exact ⟨hg0.trans hg1, hl2, ho2⟩
  · have hne : (w == .w64) = false := beq_false_of_ne hw64
    let st₁ : St :=
      { st with
        fresh := st.fresh + 1
        acc := Lir.Stmt.assign st.fresh
          (.bin .and .w64 b (.imm (UInt64.ofNat (w.size - 1)))) :: st.acc }
    have hg0 : Grows st st₁ := grows_acc [_] (st.fresh + 1) (Nat.le_succ _)
    have hl1 : Labels st₁ := labels_acc [_] (st.fresh + 1) hl
    have ho1 : Open st₁ := open_acc [_] (st.fresh + 1) ho
    cases isMod with
    | false =>
      simp only [LowerRaw.divModRawW, hne, Bool.false_eq_true, ↓reduceIte, temp, assign, emit,
        newLabel, close, openAt, put, freshReg, StateT.run, bind, StateT.bind, pure, StateT.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
        Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      obtain ⟨hg1, hl2, ho2⟩ := grows_divModRawWSt hl1 ho1 w x o false a (.v st.fresh)
      exact ⟨hg0.trans hg1, hl2, ho2⟩
    | true =>
      simp only [LowerRaw.divModRawW, hne, Bool.false_eq_true, ↓reduceIte, temp, assign, emit,
        newLabel, close, openAt, put, freshReg, StateT.run, bind, StateT.bind, pure, StateT.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
        Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      have hst' : st' = DivModRawWSt st₁ w x o true a (.v st.fresh) := by
        rw [← h]
        simp only [DivModRawWSt, st₁, hne, Bool.false_eq_true, Bool.not_false, Bool.and_true,
          ↓reduceIte]
      subst hst'
      obtain ⟨hg1, hl2, ho2⟩ := grows_divModRawWSt hl1 ho1 w x o true a (.v st.fresh)
      exact ⟨hg0.trans hg1, hl2, ho2⟩

theorem mono_wordRawW (f : Fir.FunId) (x : Nat) (w : Width) (op : WordOp) (las : List Lir.Arg) :
    Mono (LowerRaw.wordRawW f x w op las) := by
  unfold LowerRaw.wordRawW
  repeat (first
    | with_reducible exact mono_divModRawW _ _ _ _ _ _
    | with_reducible exact Mono.clz64Code' _ _ _
    | with_reducible exact Mono.pure' _
    | with_reducible exact Mono.emit' _
    | with_reducible exact Mono.freshReg'
    | with_reducible exact Mono.throw' _
    | with_reducible apply Mono.bind'
    | with_reducible intro _
    | split
    | dsimp only
    | unfold assign
    | unfold temp
    | unfold bin)

private theorem divModRawW_code {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {st₁ : St} {w : Width} {x : Nat}
    {o : Lir.BinOp} {isMod : Bool} {a bt : Lir.Arg}
    (hC : Ext C (DivModRawWSt st₁ w x o isMod a bt)) (hl : Labels st₁) (ho : Open st₁) :
    let n := st₁.next
    let lw := LowerRaw.lirWidth w
    (∃ lb, F.blocks[off + st₁.cur]? = some lb ∧ lb.body.toList = st₁.acc.reverse ∧
      lb.term = .br .eq .w64 bt (.imm 0) ⟨off + (n + 1), []⟩ ⟨off + n, []⟩) ∧
    (∃ nzb, F.blocks[off + n]? = some nzb ∧ nzb.params = [] ∧
      nzb.body.toList = [.assign st₁.fresh (.bin o lw a bt)] ∧
      nzb.term = .jump ⟨off + (n + 2), [.v st₁.fresh]⟩) ∧
    (∃ zb, F.blocks[off + (n + 1)]? = some zb ∧ zb.params = [] ∧
      (isMod = false → zb.body.toList = [] ∧ zb.term = .jump ⟨off + (n + 2), [.imm 0]⟩) ∧
      (isMod = true → w = .w64 → zb.body.toList = [] ∧ zb.term = .jump ⟨off + (n + 2), [a]⟩) ∧
      (isMod = true → w ≠ .w64 →
        zb.body.toList = [.assign (st₁.fresh + 1)
          (.bin .and .w64 a (.imm (UInt64.ofNat (w.size - 1))))] ∧
        zb.term = .jump ⟨off + (n + 2), [.v (st₁.fresh + 1)]⟩)) ∧
    (∃ jb, F.blocks[off + (n + 2)]? = some jb ∧ jb.params = [x]) := by
  have hcur := hl.cur
  let n := st₁.next
  refine ⟨?_, ?_, ?_, ?_⟩
  · let curBlk : PBlock :=
      { params := st₁.params, body := st₁.acc.reverse,
        term := .br .eq bt (.imm 0) (loc (n + 1)) (loc n) }
    obtain ⟨lb, hres, hlb⟩ := hH (hC.done (j := st₁.cur) (b := curBlk) (by
      simp only [DivModRawWSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [↓reduceIte, curBlk, n]))
    obtain ⟨-, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, curBlk] at hterm
    exact ⟨lb, hlb, hbody, hterm.symm⟩
  · obtain ⟨nzb, hres, hnzb⟩ := hH (hC.done (j := n)
      (b := { body := [.assign st₁.fresh (.bin o (LowerRaw.lirWidth w) a bt)],
              term := .jump ⟨.loc (n + 2), [.v st₁.fresh]⟩ }) (by
        simp only [DivModRawWSt, NatMap.get?_insert]
        rw [ite_eq_right (by omega)]
        simp only [↓reduceIte, n]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨nzb, hnzb, hp, hbody, hterm.symm⟩
  · let zBlk : PBlock :=
      if isMod then
        if w == .w64 then { term := .jump ⟨.loc (n + 2), [a]⟩, cold := true }
        else {
          body := [.assign (st₁.fresh + 1) (.bin .and .w64 a (.imm (UInt64.ofNat (w.size - 1))))],
          term := .jump ⟨.loc (n + 2), [.v (st₁.fresh + 1)]⟩,
          cold := true
        }
      else { term := .jump ⟨.loc (n + 2), [.imm 0]⟩, cold := true }
    obtain ⟨zb, hres, hzb⟩ := hH (hC.done (j := n + 1) (b := zBlk) (by
      simp only [DivModRawWSt, NatMap.get?_insert, ↓reduceIte, n, zBlk]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    have hzp : zb.params = [] := by
      rw [hp]; dsimp only [zBlk]; cases isMod <;> cases w <;> rfl
    refine ⟨zb, hzb, hzp, ?_, ?_, ?_⟩
    · intro hmod
      subst hmod
      simp only [zBlk, Bool.false_eq_true, ↓reduceIte] at hbody hterm
      simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hterm
      exact ⟨hbody, hterm.symm⟩
    · intro hmod hw64
      subst hmod; subst hw64
      simp only [zBlk, ↓reduceIte, beq_self_eq_true] at hbody hterm
      simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hterm
      exact ⟨hbody, hterm.symm⟩
    · intro hmod hne
      subst hmod
      have hbeq : (w == .w64) = false := beq_false_of_ne hne
      simp only [zBlk, ↓reduceIte, hbeq, Bool.false_eq_true] at hbody hterm
      simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hterm
      exact ⟨hbody, hterm.symm⟩
  · have hopen : Open (DivModRawWSt st₁ w x o isMod a bt) :=
      (grows_divModRawWSt hl ho w x o isMod a bt).2.2
    obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
    obtain ⟨jb, hres, hjb⟩ := hH hjb0
    obtain ⟨hjp, -, -⟩ := resolveBlock_ok hres
    exact ⟨jb, hjb, hjp.trans hjp0⟩

private theorem divModRawW_afterMask {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st₁ : St} {w : Width} {x : Nat} {o : Lir.BinOp} {isMod : Bool} {la bt : Lir.Arg}
    (hC : Ext C (DivModRawWSt st₁ w x o isMod la bt)) (hl : Labels st₁) (ho : Open st₁)
    (hsup : sup ≤ st₁.fresh)
    (hoCase : (o = .udiv ∧ isMod = false) ∨ (o = .urem ∧ isMod = true))
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {p q : Nat} {wa wb : Word}
    (ha : la.eval ρl = some wa) (hbt : bt.eval ρl = some wb)
    (hwa : wa.toNat = p) (hwb : wb.toNat = q) (hp : p < w.size) (hq : q < w.size) :
    ∃ ρl' r,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (DivModRawWSt st₁ w x o isMod la bt).cur)
          (DivModRawWSt st₁ w x o isMod la bt).acc.length ρl' rest) ∧
      r.toNat = (if isMod then (WordOp.eval w .mod p q).val else (WordOp.eval w .div p q).val) ∧
      ρl'[x]? = some r ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := by
  obtain ⟨⟨lbk, hlb, hbody, hterm⟩, ⟨nzb, hnzb, hnzp, hnzbody, hnzterm⟩,
    ⟨zb, hzb, hzp, hzDiv, hzMod64, hzModN⟩, ⟨jb, hjb, hjp⟩⟩ := divModRawW_code hH hC hl ho
  have hcur := hl.cur
  have hpos : st₁.acc.length = lbk.body.size := by rw [← Array.length_toList, hbody]; simp
  by_cases hz : wb = 0
  · have hq0 : q = 0 := by rw [← hwb, hz]; rfl
    subst hq0
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st₁.next + 1), []⟩) (vals := []) (va := 0) (vb := 0) hF hlb hpos hterm
      (by simpa [hz] using hbt) rfl (by simp [Lir.Cond.holds]) rfl hzb (by simp [hzp, Lir.bindParams])
    have hfwd1 : decide (off + (st₁.next + 1) ≤ off + st₁.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd1] at hbr
    have hfwd2 : decide (off + (st₁.next + 2) ≤ off + (st₁.next + 1)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    cases isMod with
    | false =>
      obtain ⟨hzbody, hzterm⟩ := hzDiv rfl
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl)
        (ρ' := ρl.insert x 0) (e := ⟨off + (st₁.next + 2), [.imm 0]⟩) (vals := [0]) hF hzb
        (by rw [← Array.length_toList, hzbody]) hzterm rfl hjb (by simp [hjp, Lir.bindParams])
      rw [hfwd2] at hjmp
      exact ⟨ρl.insert x 0, 0, (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp),
        by simp [WordOp.eval, Src.WordResult.val], Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    | true =>
      by_cases hw64 : w = .w64
      · obtain ⟨hzbody, hzterm⟩ := hzMod64 rfl hw64
        have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl)
          (ρ' := ρl.insert x wa) (e := ⟨off + (st₁.next + 2), [la]⟩) (vals := [wa]) hF hzb
          (by rw [← Array.length_toList, hzbody]) hzterm (by simp [Lir.evalArgs, ha]) hjb
          (by simp [hjp, Lir.bindParams])
        rw [hfwd2] at hjmp
        exact ⟨ρl.insert x wa, wa, (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp),
          by simp [hwa, WordOp.eval, Src.WordResult.val], Lir.env_insert_self ..,
          fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
      · obtain ⟨hzbody, hzterm⟩ := hzModN rfl hw64
        let mask : Word := UInt64.ofNat (w.size - 1)
        let zav : Word := wa &&& mask
        let ρ₁ := ρl.insert (st₁.fresh + 1) zav
        have hx1 : Lir.execList ρl mem ctx
            [.assign (st₁.fresh + 1) (.bin .and .w64 la (.imm mask))] = some (ρ₁, mem) := by
          simp [lir_eval, ha, zav, ρ₁]
        have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
          hF hzb (by simpa [mask] using hzbody) (by simp [Lir.Stmt.isCall]) hx1
        have h1' : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + (st₁.next + 1)) 0 ρl rest) 0
            (Lir.atState mem ctx fn (off + (st₁.next + 1)) 1 ρ₁ rest) := by simpa using h1
        have hzpos : 1 = zb.body.size := by rw [← Array.length_toList, hzbody]; rfl
        have hzav : (Lir.Arg.v (st₁.fresh + 1)).eval ρ₁ = some zav := by simp [ρ₁]
        have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁)
          (ρ' := ρ₁.insert x zav) (e := ⟨off + (st₁.next + 2), [.v (st₁.fresh + 1)]⟩)
          (vals := [zav]) hF hzb hzpos hzterm (by simp [Lir.evalArgs, hzav]) hjb
          (by simp [hjp, Lir.bindParams])
        rw [hfwd2] at hjmp
        have hval : zav.toNat = p := by
          dsimp only [zav, mask]; rw [rawAndMask_toNat hwa, Nat.mod_eq_of_lt hp]
        exact ⟨ρ₁.insert x zav, zav,
          (Lir.star_of_step hbr).trans (h1'.trans (Lir.star_of_step hjmp)),
          by simp [hval, WordOp.eval, Src.WordResult.val], Lir.env_insert_self ..,
          fun y hy hyx => by
            simp only [ρ₁]; rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
            exact Lir.env_insert_ne _ _ (by omega)⟩
  · have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st₁.next, []⟩) (vals := []) (va := wb) (vb := 0) hF hlb hpos hterm
      hbt rfl (by simp [Lir.Cond.holds, hz]) rfl hnzb (by simp [hnzp, Lir.bindParams])
    have hfwd1 : decide (off + st₁.next ≤ off + st₁.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd1] at hbr
    have hfwd2 : decide (off + (st₁.next + 2) ≤ off + st₁.next) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have htrA : (LowerRaw.lirWidth w).truncate wa = wa :=
      lirWidth_truncate_eq_of_lt (by rw [hwa]; exact hp)
    have htrB : (LowerRaw.lirWidth w).truncate wb = wb :=
      lirWidth_truncate_eq_of_lt (by rw [hwb]; exact hq)
    have hbeq0 : (wb == 0) = false := beq_false_of_ne hz
    rcases hoCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let qv : Word := wa / wb
      let ρ₁ := ρl.insert st₁.fresh qv
      have hx1 : Lir.execList ρl mem ctx
          [.assign st₁.fresh (.bin .udiv (LowerRaw.lirWidth w) la bt)] = some (ρ₁, mem) := by
        simp only [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, ha, hbt, Option.bind_eq_bind,
          Option.bind_some, Lir.BinOp.eval, htrA, htrB, hbeq0, Bool.false_eq_true, ↓reduceIte,
          qv, ρ₁]
      have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hnzb (by simpa using hnzbody) (by simp [Lir.Stmt.isCall]) hx1
      have h1' : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st₁.next) 0 ρl rest) 0
          (Lir.atState mem ctx fn (off + st₁.next) 1 ρ₁ rest) := by simpa using h1
      have hnzpos : 1 = nzb.body.size := by rw [← Array.length_toList, hnzbody]; rfl
      have hqv : (Lir.Arg.v st₁.fresh).eval ρ₁ = some qv := by simp [ρ₁]
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁)
        (ρ' := ρ₁.insert x qv) (e := ⟨off + (st₁.next + 2), [.v st₁.fresh]⟩) (vals := [qv]) hF hnzb
        hnzpos hnzterm (by simp [Lir.evalArgs, hqv]) hjb (by simp [hjp, Lir.bindParams])
      rw [hfwd2] at hjmp
      exact ⟨ρ₁.insert x qv, qv,
        (Lir.star_of_step hbr).trans (h1'.trans (Lir.star_of_step hjmp)),
        by simp [qv, UInt64.toNat_div, hwa, hwb, WordOp.eval, Src.WordResult.val],
        Lir.env_insert_self ..,
        fun y hy hyx => by
          simp only [ρ₁]; rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
          exact Lir.env_insert_ne _ _ (by omega)⟩
    · let rv : Word := wa % wb
      let ρ₁ := ρl.insert st₁.fresh rv
      have hx1 : Lir.execList ρl mem ctx
          [.assign st₁.fresh (.bin .urem (LowerRaw.lirWidth w) la bt)] = some (ρ₁, mem) := by
        simp only [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, ha, hbt, Option.bind_eq_bind,
          Option.bind_some, Lir.BinOp.eval, htrA, htrB, hbeq0, Bool.false_eq_true, ↓reduceIte,
          rv, ρ₁]
      have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hnzb (by simpa using hnzbody) (by simp [Lir.Stmt.isCall]) hx1
      have h1' : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st₁.next) 0 ρl rest) 0
          (Lir.atState mem ctx fn (off + st₁.next) 1 ρ₁ rest) := by simpa using h1
      have hnzpos : 1 = nzb.body.size := by rw [← Array.length_toList, hnzbody]; rfl
      have hrv : (Lir.Arg.v st₁.fresh).eval ρ₁ = some rv := by simp [ρ₁]
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁)
        (ρ' := ρ₁.insert x rv) (e := ⟨off + (st₁.next + 2), [.v st₁.fresh]⟩) (vals := [rv]) hF hnzb
        hnzpos hnzterm (by simp [Lir.evalArgs, hrv]) hjb (by simp [hjp, Lir.bindParams])
      rw [hfwd2] at hjmp
      exact ⟨ρ₁.insert x rv, rv,
        (Lir.star_of_step hbr).trans (h1'.trans (Lir.star_of_step hjmp)),
        by simp [rv, UInt64.toNat_mod, hwa, hwb, WordOp.eval, Src.WordResult.val],
        Lir.env_insert_self ..,
        fun y hy hyx => by
          simp only [ρ₁]; rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
          exact Lir.env_insert_ne _ _ (by omega)⟩

/-- A zero high half of `a ||| b` puts both below `2^32`. -/
private theorem hi32_small {wa wb : Word} (h : (wa ||| wb) >>> ((32 : Word) &&& 63) = 0) :
    wa.toNat < 2 ^ 32 ∧ wb.toNat < 2 ^ 32 := by
  have h' := congrArg UInt64.toNat h
  rw [show ((32 : Word) &&& 63) = 32 by decide, UInt64.toNat_shiftRight, UInt64.toNat_or] at h'
  simp only [UInt64.toNat_ofNat] at h'
  rw [Nat.shiftRight_eq_div_pow] at h'
  have hlt : wa.toNat ||| wb.toNat < 2 ^ 32 := by
    rcases Nat.div_eq_zero_iff.mp h' with h0 | h0
    · simp at h0
    · simpa using h0
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or hlt, Nat.lt_of_le_of_lt Nat.right_le_or hlt⟩

private theorem divMod64_code {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {st₁ : St} {x : Nat}
    {o : Lir.BinOp} {isMod : Bool} {a bv : Lir.Arg}
    (hC : Ext C (DivMod64St st₁ x o isMod a bv)) (hl : Labels st₁) (ho : Open st₁) :
    let n := st₁.next
    let g := st₁.fresh
    (∃ lb, F.blocks[off + st₁.cur]? = some lb ∧ lb.body.toList = st₁.acc.reverse ∧
      lb.term = .br .eq .w64 bv (.imm 0) ⟨off + (n + 1), []⟩ ⟨off + n, []⟩) ∧
    (∃ b, F.blocks[off + n]? = some b ∧ b.params = [] ∧
      b.body.toList = [.assign g (.bin .or .w64 a bv),
        .assign (g + 1) (.bin .shr .w64 (.v g) (.imm 32))] ∧
      b.term = .br .ne .w64 (.v (g + 1)) (.imm 0) ⟨off + (n + 3), []⟩ ⟨off + (n + 2), []⟩) ∧
    (∃ b, F.blocks[off + (n + 2)]? = some b ∧ b.params = [] ∧
      b.body.toList = [.assign (g + 2) (.bin o .w32 a bv)] ∧
      b.term = .jump ⟨off + (n + 4), [.v (g + 2)]⟩) ∧
    (∃ b, F.blocks[off + (n + 3)]? = some b ∧ b.params = [] ∧
      b.body.toList = [.assign (g + 3) (.bin o .w64 a bv)] ∧
      b.term = .jump ⟨off + (n + 4), [.v (g + 3)]⟩) ∧
    (∃ b, F.blocks[off + (n + 1)]? = some b ∧ b.params = [] ∧ b.body.toList = [] ∧
      b.term = .jump ⟨off + (n + 4), [if isMod then a else .imm 0]⟩) ∧
    (∃ jb, F.blocks[off + (n + 4)]? = some jb ∧ jb.params = [x]) := by
  have hcur := hl.cur
  let n := st₁.next
  let g := st₁.fresh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨lb, hres, hlb⟩ := hH (hC.done (j := st₁.cur)
      (b := { params := st₁.params, body := st₁.acc.reverse,
              term := .br .eq bv (.imm 0) (loc (n + 1)) (loc n) }) (by
        simp only [DivMod64St]
        rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
          NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
          NatMap.get?_insert_self]))
    obtain ⟨-, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨lb, hlb, hbody, hterm.symm⟩
  · obtain ⟨b, hres, hb⟩ := hH (hC.done (j := n)
      (b := { body := [.assign g (.bin .or .w64 a bv),
                .assign (g + 1) (.bin .shr .w64 (.v g) (.imm 32))],
              term := .br .ne (.v (g + 1)) (.imm 0) (loc (n + 3)) (loc (n + 2)) }) (by
        simp only [DivMod64St]
        rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
          NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_self]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨b, hb, hp, hbody, hterm.symm⟩
  · obtain ⟨b, hres, hb⟩ := hH (hC.done (j := n + 2)
      (b := { body := [.assign (g + 2) (.bin o .w32 a bv)],
              term := .jump ⟨.loc (n + 4), [.v (g + 2)]⟩ }) (by
        simp only [DivMod64St]
        rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_ne _ _ (by omega),
          NatMap.get?_insert_self]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨b, hb, hp, hbody, hterm.symm⟩
  · obtain ⟨b, hres, hb⟩ := hH (hC.done (j := n + 3)
      (b := { body := [.assign (g + 3) (.bin o .w64 a bv)],
              term := .jump ⟨.loc (n + 4), [.v (g + 3)]⟩, cold := true }) (by
        simp only [DivMod64St]
        rw [NatMap.get?_insert_ne _ _ (by omega), NatMap.get?_insert_self]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨b, hb, hp, hbody, hterm.symm⟩
  · obtain ⟨b, hres, hb⟩ := hH (hC.done (j := n + 1)
      (b := { term := .jump ⟨.loc (n + 4), [if isMod then a else .imm 0]⟩, cold := true }) (by
        simp only [DivMod64St]
        rw [NatMap.get?_insert_self]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨b, hb, hp, hbody, hterm.symm⟩
  · have hopen : Open (DivMod64St st₁ x o isMod a bv) :=
      (grows_divMod64St hl ho x o isMod a bv).2.2
    obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
    obtain ⟨jb, hres, hjb⟩ := hH hjb0
    obtain ⟨hjp, -, -⟩ := resolveBlock_ok hres
    exact ⟨jb, hjb, hjp.trans hjp0⟩

/-- The fast and the slow division block compute the same word once the operands fit. -/
private theorem divMod64_leaf {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {L : Nat} {B : Lir.Block} {t : Nat} {lw : X86.Width} {o : Lir.BinOp} {la bv : Lir.Arg}
    {J : Nat} {jb : Lir.Block} {x : Nat}
    (hF : lp.funcs[fn]? = some F) (hB : F.blocks[L]? = some B)
    (hbody : B.body.toList = [.assign t (.bin o lw la bv)])
    (hterm : B.term = .jump ⟨J, [.v t]⟩) (hjb : F.blocks[J]? = some jb) (hjp : jb.params = [x])
    (hfwd : decide (J ≤ L) = false)
    {ρ : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {wa wb r : Word}
    (ha : la.eval ρ = some wa) (hb : bv.eval ρ = some wb)
    (hev : o.eval lw wa wb = some r) :
    Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 0 ρ rest) 0
      (Lir.atState mem ctx fn J 0 ((ρ.insert t r).insert x r) rest) := by
  have hx : Lir.execList ρ mem ctx [.assign t (.bin o lw la bv)] = some (ρ.insert t r, mem) := by
    simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, ha, hb, hev]
  have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
    hF hB (by simpa using hbody) (by simp [Lir.Stmt.isCall]) hx
  have h1' : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 0 ρ rest) 0
      (Lir.atState mem ctx fn L 1 (ρ.insert t r) rest) := by simpa using h1
  have hpos : 1 = B.body.size := by rw [← Array.length_toList, hbody]; rfl
  have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ.insert t r)
    (ρ' := (ρ.insert t r).insert x r) (e := ⟨J, [.v t]⟩) (vals := [r]) hF hB hpos hterm
    (by simp [Lir.evalArgs]) hjb (by simp [hjp, Lir.bindParams])
  rw [hfwd] at hjmp
  exact h1'.trans (Lir.star_of_step hjmp)

private theorem divMod64_after {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st₁ : St} {x : Nat} {o : Lir.BinOp} {isMod : Bool} {la bv : Lir.Arg}
    (hC : Ext C (DivMod64St st₁ x o isMod la bv)) (hl : Labels st₁) (ho : Open st₁)
    (hsup : sup ≤ st₁.fresh)
    (hoCase : (o = .udiv ∧ isMod = false) ∨ (o = .urem ∧ isMod = true))
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {p q : Nat} {wa wb : Word}
    (ha : la.eval ρl = some wa) (hb : bv.eval ρl = some wb)
    (hra : ArgReads sup la) (hrb : ArgReads sup bv)
    (hwa : wa.toNat = p) (hwb : wb.toNat = q) :
    ∃ ρl' r,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (DivMod64St st₁ x o isMod la bv).cur)
          (DivMod64St st₁ x o isMod la bv).acc.length ρl' rest) ∧
      r.toNat =
        (if isMod then (WordOp.eval .w64 .mod p q).val else (WordOp.eval .w64 .div p q).val) ∧
      ρl'[x]? = some r ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := by
  obtain ⟨⟨lbk, hlb, hbody, hterm⟩, ⟨nzb, hnzb, hnzp, hnzbody, hnzterm⟩,
    ⟨fb, hfb, hfp, hfbody, hfterm⟩, ⟨sb, hsb, hsp, hsbody, hsterm⟩,
    ⟨zb, hzb, hzp, hzbody, hzterm⟩, ⟨jb, hjb, hjp⟩⟩ := divMod64_code hH hC hl ho
  have hcur := hl.cur
  have hpos : st₁.acc.length = lbk.body.size := by rw [← Array.length_toList, hbody]; simp
  show ∃ ρl' r, Sem.Star (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρl rest) 0
      (Lir.atState mem ctx fn (off + (st₁.next + 4)) 0 ρl' rest) ∧ _
  by_cases hz : wb = 0
  · have hq0 : q = 0 := by rw [← hwb, hz]; rfl
    subst hq0
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st₁.next + 1), []⟩) (vals := []) (va := 0) (vb := 0) hF hlb hpos hterm
      (by simpa [hz] using hb) rfl (by simp [Lir.Cond.holds]) rfl hzb
      (by simp [hzp, Lir.bindParams])
    have hfwd1 : decide (off + (st₁.next + 1) ≤ off + st₁.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd1] at hbr
    have hzpos : 0 = zb.body.size := by rw [← Array.length_toList, hzbody]; rfl
    have hfwd2 : decide (off + (st₁.next + 4) ≤ off + (st₁.next + 1)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    cases isMod with
    | false =>
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl)
        (ρ' := ρl.insert x 0) (e := ⟨off + (st₁.next + 4), [.imm 0]⟩) (vals := [0]) hF hzb hzpos
        (by simpa using hzterm) rfl hjb (by simp [hjp, Lir.bindParams])
      rw [hfwd2] at hjmp
      exact ⟨ρl.insert x 0, 0, (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp),
        by simp [WordOp.eval, Src.WordResult.val], Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    | true =>
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl)
        (ρ' := ρl.insert x wa) (e := ⟨off + (st₁.next + 4), [la]⟩) (vals := [wa]) hF hzb hzpos
        (by simpa using hzterm) (by simp [Lir.evalArgs, ha]) hjb
        (by simp [hjp, Lir.bindParams])
      rw [hfwd2] at hjmp
      exact ⟨ρl.insert x wa, wa, (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp),
        by simp [hwa, WordOp.eval, Src.WordResult.val], Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  · have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st₁.next, []⟩) (vals := []) (va := wb) (vb := 0) hF hlb hpos hterm
      hb rfl (by simp [Lir.Cond.holds, hz]) rfl hnzb (by simp [hnzp, Lir.bindParams])
    have hfwd1 : decide (off + st₁.next ≤ off + st₁.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd1] at hbr
    let hv : Word := (wa ||| wb) >>> ((32 : Word) &&& 63)
    let ρ₁ := (ρl.insert st₁.fresh (wa ||| wb)).insert (st₁.fresh + 1) hv
    have hx1 : Lir.execList ρl mem ctx [.assign st₁.fresh (.bin .or .w64 la bv),
        .assign (st₁.fresh + 1) (.bin .shr .w64 (.v st₁.fresh) (.imm 32))] = some (ρ₁, mem) := by
      simp [lir_eval, ha, hb, ρ₁, hv]
    have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hnzb (by simpa using hnzbody) (by simp [Lir.Stmt.isCall]) hx1
    have h1' : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st₁.next) 0 ρl rest) 0
        (Lir.atState mem ctx fn (off + st₁.next) 2 ρ₁ rest) := by simpa using h1
    have hnzpos : 2 = nzb.body.size := by rw [← Array.length_toList, hnzbody]; rfl
    have hhv : (Lir.Arg.v (st₁.fresh + 1)).eval ρ₁ = some hv := by simp [ρ₁]
    have ha1 : la.eval ρ₁ = some wa := by
      simp only [ρ₁]
      rw [arg_eval_temp hra (by omega), arg_eval_temp hra (by omega)]; exact ha
    have hb1 : bv.eval ρ₁ = some wb := by
      simp only [ρ₁]
      rw [arg_eval_temp hrb (by omega), arg_eval_temp hrb (by omega)]; exact hb
    have hbeq0 : (wb == 0) = false := beq_false_of_ne hz
    have hkeep : ∀ r : Word, ∀ y, y < sup → y ≠ x → y ≠ st₁.fresh + 2 → y ≠ st₁.fresh + 3 →
        (((ρ₁.insert (st₁.fresh + 2) r).insert x r)[y]? = ρl[y]? ∧
          ((ρ₁.insert (st₁.fresh + 3) r).insert x r)[y]? = ρl[y]?) := by
      intro r y hy hyx _ _
      simp only [ρ₁]
      constructor
      · rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
      · rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
    have hval : ∀ r : Word,
        (o.eval .w64 wa wb = some r ∨ o.eval .w32 wa wb = some r ∧ hv = 0) →
        r.toNat =
          (if isMod then (WordOp.eval .w64 .mod p q).val else (WordOp.eval .w64 .div p q).val) := by
      intro r hr
      rcases hr with hr | ⟨hr, hh⟩
      · rcases hoCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [lir_eval, hz, ↓reduceIte, Option.some.injEq] at hr
          subst hr; simp [UInt64.toNat_div, hwa, hwb, WordOp.eval, Src.WordResult.val]
        · simp only [lir_eval, hz, ↓reduceIte, Option.some.injEq] at hr
          subst hr; simp [UInt64.toNat_mod, hwa, hwb, WordOp.eval, Src.WordResult.val]
      · obtain ⟨hsa, hsb⟩ := hi32_small hh
        have htrA : (LowerRaw.lirWidth .w32).truncate wa = wa :=
          lirWidth_truncate_eq_of_lt (by simpa [Width.size, Width.bits] using hsa)
        have htrB : (LowerRaw.lirWidth .w32).truncate wb = wb :=
          lirWidth_truncate_eq_of_lt (by simpa [Width.size, Width.bits] using hsb)
        simp only [LowerRaw.lirWidth] at htrA htrB
        rcases hoCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Lir.BinOp.eval, htrA, htrB, hbeq0, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hr
          subst hr; simp [UInt64.toNat_div, hwa, hwb, WordOp.eval, Src.WordResult.val]
        · simp only [Lir.BinOp.eval, htrA, htrB, hbeq0, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hr
          subst hr; simp [UInt64.toNat_mod, hwa, hwb, WordOp.eval, Src.WordResult.val]
    have hdef : ∃ r, o.eval .w64 wa wb = some r := by
      rcases hoCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lir_eval, hz]
    by_cases hh : hv = 0
    · have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁)
        (ρ' := ρ₁) (e := ⟨off + (st₁.next + 2), []⟩) (vals := []) (va := hv) (vb := 0) hF hnzb hnzpos
        hnzterm hhv rfl (by simp [lir_eval, hh]) rfl hfb (by simp [hfp, Lir.bindParams])
      have hfwd2 : decide (off + (st₁.next + 2) ≤ off + st₁.next) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hfwd2] at hbr2
      obtain ⟨hsa, hsb⟩ := hi32_small hh
      have htrB : X86.Width.truncate .w32 wb = wb := by
        have := lirWidth_truncate_eq_of_lt (w := .w32) (u := wb)
          (by simpa [Width.size, Width.bits] using hsb)
        simpa [LowerRaw.lirWidth] using this
      obtain ⟨r, hr⟩ : ∃ r, o.eval .w32 wa wb = some r := by
        rcases hoCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Lir.BinOp.eval, htrB, hz]
      have hleaf := divMod64_leaf (lp := lp) (ctx := ctx) (mem := mem) (rest := rest) hF hfb
        hfbody hfterm hjb hjp (by simp only [decide_eq_false_iff_not]; omega) ha1 hb1 hr
      exact ⟨_, r, (Lir.star_of_step hbr).trans (h1'.trans ((Lir.star_of_step hbr2).trans hleaf)),
        hval r (.inr ⟨hr, hh⟩), Lir.env_insert_self ..,
        fun y hy hyx => (hkeep r y hy hyx (by omega) (by omega)).1⟩
    · have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁)
        (ρ' := ρ₁) (e := ⟨off + (st₁.next + 3), []⟩) (vals := []) (va := hv) (vb := 0) hF hnzb hnzpos
        hnzterm hhv rfl (by simp [lir_eval, hh]) rfl hsb (by simp [hsp, Lir.bindParams])
      have hfwd2 : decide (off + (st₁.next + 3) ≤ off + st₁.next) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hfwd2] at hbr2
      obtain ⟨r, hr⟩ := hdef
      have hleaf := divMod64_leaf (lp := lp) (ctx := ctx) (mem := mem) (rest := rest) hF hsb
        hsbody hsterm hjb hjp (by simp only [decide_eq_false_iff_not]; omega) ha1 hb1 hr
      exact ⟨_, r, (Lir.star_of_step hbr).trans (h1'.trans ((Lir.star_of_step hbr2).trans hleaf)),
        hval r (.inl hr), Lir.env_insert_self ..,
        fun y hy hyx => (hkeep r y hy hyx (by omega) (by omega)).2⟩

/-- **Width-parametric division/remainder core (`divModRawW_core`)**: works for ALL 4 widths
`w ∈ {.w8, .w16, .w32, .w64}` and both `.udiv` (`isMod = false`) and `.urem` (`isMod = true`) in
0 clock steps with zero `natOverflow`. -/
theorem divModRawW_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {w : Width} {x : Nat} {o : Lir.BinOp} {isMod : Bool} {la lb : Lir.Arg}
    (hrun : (LowerRaw.divModRawW w x o isMod la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hoCase : (o = .udiv ∧ isMod = false) ∨ (o = .urem ∧ isMod = true))
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {p q : Nat} {wa wb : Word}
    (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb)
    (hwa : wa.toNat = p) (hwb : wb.toNat = q) (hp : p < w.size) (hq : q < w.size)
    (hra : ArgReads sup la) :
    ∃ ρl' r,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      r.toNat = (if isMod then (WordOp.eval w .mod p q).val else (WordOp.eval w .div p q).val) ∧
      ρl'[x]? = some r ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := by
  by_cases hw64 : w = .w64
  · subst hw64
    let s0 : Lir.Stmt := .assign st.fresh (.arg lb)
    let st₁ : St := { st with fresh := st.fresh + 1, acc := s0 :: st.acc }
    have hst' : st' = DivMod64St st₁ x o isMod la (.v st.fresh) := by
      simp only [LowerRaw.divModRawW, beq_self_eq_true, ↓reduceIte, LowerRaw.divModRaw64, temp,
        assign, emit, newLabel, close, openAt, put, freshReg, StateT.run, bind, StateT.bind, pure,
        StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        true_and] at hrun
      exact hrun.symm
    subst hst'
    have hl1 : Labels st₁ := labels_acc [s0] (st.fresh + 1) hl
    have ho1 : Open st₁ := open_acc [s0] (st.fresh + 1) ho
    have hg1 : Grows st₁ (DivMod64St st₁ x o isMod la (.v st.fresh)) :=
      (grows_divMod64St hl1 ho1 x o isMod la (.v st.fresh)).1
    have hC1 : Ext C { st with acc := [s0].reverse ++ st.acc, fresh := st.fresh + 1 } :=
      hg1.ext hC
    let ρ₀ := ρl.insert st.fresh wb
    have hx0 : Lir.execList ρl mem ctx [s0] = some (ρ₀, mem) := by
      simp [s0, lir_eval, hb, ρ₀]
    have hstar0 := straight_star (rest := rest) hF hH hC1 ho (by simp [s0, Lir.Stmt.isCall]) hx0
    have ha0 : la.eval ρ₀ = some wa := by
      show la.eval (ρl.insert st.fresh wb) = some wa
      rw [arg_eval_temp hra hsup]; exact ha
    have hbt0 : (Lir.Arg.v st.fresh).eval ρ₀ = some wb := by simp [ρ₀]
    obtain ⟨ρl', r, hstar1, hval, hρx, hkeep⟩ :=
      divMod64_after (sup := st.fresh + 1) hF hH hC hl1 ho1 (Nat.le_refl _) hoCase ha0 hbt0
        (fun y hy => by have := hra y hy; omega) (fun y hy => by cases hy; omega) hwa hwb
    have hstar0' : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρ₀ rest) := by
      simpa [st₁] using hstar0
    refine ⟨ρl', r, hstar0'.trans hstar1, hval, hρx, fun y hy hyx => ?_⟩
    rw [hkeep y (by omega) hyx]
    exact Lir.env_insert_ne _ _ (by omega)
  · have hne : (w == .w64) = false := beq_false_of_ne hw64
    let mask : Word := UInt64.ofNat (w.size - 1)
    let s0 : Lir.Stmt := .assign st.fresh (.bin .and .w64 lb (.imm mask))
    let st₁ : St := { st with fresh := st.fresh + 1, acc := s0 :: st.acc }
    have hst' : st' = DivModRawWSt st₁ w x o isMod la (.v st.fresh) := by
      cases isMod with
      | false =>
        simp only [LowerRaw.divModRawW, hne, Bool.false_eq_true, ↓reduceIte, temp, assign, emit,
          newLabel, close, openAt, put, freshReg, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
          Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
        exact hrun.symm
      | true =>
        simp only [LowerRaw.divModRawW, hne, Bool.false_eq_true, ↓reduceIte, temp, assign, emit,
          newLabel, close, openAt, put, freshReg, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
          Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
        rw [← hrun]
        simp only [DivModRawWSt, st₁, s0, mask, hne, Bool.false_eq_true, Bool.not_false,
          Bool.and_true, ↓reduceIte]
    subst hst'
    have hl1 : Labels st₁ := labels_acc [s0] (st.fresh + 1) hl
    have ho1 : Open st₁ := open_acc [s0] (st.fresh + 1) ho
    have hg1 : Grows st₁ (DivModRawWSt st₁ w x o isMod la (.v st.fresh)) :=
      (grows_divModRawWSt hl1 ho1 w x o isMod la (.v st.fresh)).1
    have hC1 : Ext C { st with acc := [s0].reverse ++ st.acc, fresh := st.fresh + 1 } :=
      hg1.ext hC
    let wb' : Word := wb &&& mask
    let ρ₀ := ρl.insert st.fresh wb'
    have hx0 : Lir.execList ρl mem ctx [s0] = some (ρ₀, mem) := by
      simp [s0, lir_eval, hb, wb', ρ₀]
    have hstar0 := straight_star (rest := rest) hF hH hC1 ho (by simp [s0, Lir.Stmt.isCall]) hx0
    have ha0 : la.eval ρ₀ = some wa := by
      show la.eval (ρl.insert st.fresh wb') = some wa
      rw [arg_eval_temp hra hsup]; exact ha
    have hbt0 : (Lir.Arg.v st.fresh).eval ρ₀ = some wb' := by simp [ρ₀]
    have hwb' : wb'.toNat = q := by
      dsimp only [wb', mask]; rw [rawAndMask_toNat hwb, Nat.mod_eq_of_lt hq]
    obtain ⟨ρl', r, hstar1, hval, hρx, hkeep⟩ :=
      divModRawW_afterMask (sup := sup) hF hH hC hl1 ho1 (by dsimp [st₁]; omega) hoCase
        ha0 hbt0 hwa hwb' hp hq
    have hstar0' : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρ₀ rest) := by
      simpa [st₁] using hstar0
    refine ⟨ρl', r, hstar0'.trans hstar1, hval, hρx, fun y hy hyx => ?_⟩
    rw [hkeep y hy hyx]
    exact Lir.env_insert_ne _ _ (by omega)

private theorem rawW_one {ρl : Lir.Env} {la : Lir.Arg} {ns : List Nat} {ws : List Word}
    (hws : Lir.evalArgs ρl [la] = some ws) (hrel : ListRel (fun n w => w.toNat = n) ns ws) :
    ∃ p wa, ns = [p] ∧ la.eval ρl = some wa ∧ wa.toNat = p := by
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
  cases ha : la.eval ρl with
  | none => simp [ha] at hws
  | some wa =>
    simp [ha] at hws; subst hws
    cases hrel with
    | @cons p _ _ _ hwa hnil => cases hnil; exact ⟨p, wa, rfl, rfl, hwa⟩

private theorem rawW_two {ρl : Lir.Env} {la lb : Lir.Arg} {ns : List Nat} {ws : List Word}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (fun n w => w.toNat = n) ns ws) :
    ∃ p q wa wb, ns = [p, q] ∧ la.eval ρl = some wa ∧ lb.eval ρl = some wb ∧
      wa.toNat = p ∧ wb.toNat = q := by
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
  cases ha : la.eval ρl with
  | none => simp [ha] at hws
  | some wa =>
    cases hb : lb.eval ρl with
    | none => simp [ha, hb] at hws
    | some wb =>
      simp [ha, hb] at hws; subst hws
      cases hrel with
      | @cons p _ _ _ hwa h1 =>
        cases h1 with
        | @cons q _ _ _ hwb hnil => cases hnil; exact ⟨p, q, wa, wb, rfl, rfl, rfl, hwa, hwb⟩

macro "rawW_run" " at " h:ident : tactic =>
  `(tactic| simp only [LowerRaw.wordRawW, LowerRaw.divModRawW, clz64Code, bin, temp, freshReg,
      assign, emit, newLabel, close, openAt, put, StateT.run, bind, StateT.bind, pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
      Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]
      at $h:ident)

/-- **Single width-parametric theorem (`wordRawW_core`)**: `LowerRaw.wordRawW f x w op las`
simulates `Lam.Prim.word w op` (`Src.WordOp.eval w op`) for ALL 4 widths (`w8`/`w16`/`w32`/`w64`)
and ALL 23 `Src.WordOp`s unconditionally on any `[0, 2^64)` operands `las` with zero
`natOverflow`. -/
theorem wordRawW_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F)
    (hH : Holds f F off starts C) {st st' : St} {x : Nat} {w : Width} {op : WordOp}
    {las : List Lir.Arg} (hrun : (LowerRaw.wordRawW f x w op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup) :
    LowerRep.PrimCoreRaw lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x (.word w op) las := by
  cases op <;> (rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, _ | ⟨ld, las⟩⟩⟩⟩) <;>
    try (rawW_run at hrun; cases hrun; done)
  case add =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, -, rfl⟩ := Lam.wordSem_two hsem
    let r : Word := (LowerRaw.lirWidth w).truncate (wa + wb)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .add (LowerRaw.lirWidth w) la lb)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawAddW_toNat hwa hwb, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case sub =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, hq, rfl⟩ := Lam.wordSem_two hsem
    let r : Word := (LowerRaw.lirWidth w).truncate (wa - wb)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .sub (LowerRaw.lirWidth w) la lb)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawSubW_toNat hwa hwb hq, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case mul =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, -, rfl⟩ := Lam.wordSem_two hsem
    let r : Word := (LowerRaw.lirWidth w).truncate (wa * wb)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .mul (LowerRaw.lirWidth w) la lb)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawMulW_toNat hwa hwb, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case div =>
    intro ρl mem rest ns ws n hws hrel hreads hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, hq, rfl⟩ := Lam.wordSem_two hsem
    have hrun' : (LowerRaw.divModRawW w x .udiv false la lb).run st = .ok ((), st') := hrun
    obtain ⟨ρl', r, hstar, hval, hρx, hkeep⟩ :=
      divModRawW_core hF hH hrun' hC hl ho hsup (.inl ⟨rfl, rfl⟩) ha hb hwa hwb hp hq
        (hreads la (by simp))
    exact ⟨0, ρl', r, hstar, by simpa using hval, hρx, hkeep⟩
  case mod =>
    intro ρl mem rest ns ws n hws hrel hreads hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, hq, rfl⟩ := Lam.wordSem_two hsem
    have hrun' : (LowerRaw.divModRawW w x .urem true la lb).run st = .ok ((), st') := hrun
    obtain ⟨ρl', r, hstar, hval, hρx, hkeep⟩ :=
      divModRawW_core hF hH hrun' hC hl ho hsup (.inr ⟨rfl, rfl⟩) ha hb hwa hwb hp hq
        (hreads la (by simp))
    exact ⟨0, ρl', r, hstar, by simpa using hval, hρx, hkeep⟩
  case land =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, -, rfl⟩ := Lam.wordSem_two hsem
    let r : Word := (LowerRaw.lirWidth w).truncate (wa &&& wb)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .and (LowerRaw.lirWidth w) la lb)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawLandW_toNat hwa hwb hp, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case lor =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, hq, rfl⟩ := Lam.wordSem_two hsem
    let r : Word := (LowerRaw.lirWidth w).truncate (wa ||| wb)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .or (LowerRaw.lirWidth w) la lb)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawLorW_toNat hwa hwb hp hq, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case xor =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, hq, rfl⟩ := Lam.wordSem_two hsem
    let r : Word := (LowerRaw.lirWidth w).truncate (wa ^^^ wb)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .xor (LowerRaw.lirWidth w) la lb)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawXorW_toNat hwa hwb hp hq, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case shiftLeft =>
    by_cases hw : w = .w32 ∨ w = .w64
    · have hcond : (w == .w32 || w == .w64) = true := by
        rcases hw with rfl | rfl <;> rfl
      simp only [LowerRaw.wordRawW, hcond, ↓reduceIte, assign_run, Except.ok.injEq,
        Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, -, rfl⟩ := Lam.wordSem_two hsem
      let r : Word := (LowerRaw.lirWidth w).truncate (wa <<< (wb &&& Lir.shiftMask (LowerRaw.lirWidth w)))
      have hx' : Lir.execList ρl mem ctx [.assign x (.bin .shl (LowerRaw.lirWidth w) la lb)] =
          some (ρl.insert x r, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
      exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        rawShlW_toNat hwa (shiftCount_wide hw hwb), Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    · have hwN : w = .w8 ∨ w = .w16 := by cases w <;> simp_all
      have hcond : (w == .w32 || w == .w64) = false := by
        rcases hwN with rfl | rfl <;> rfl
      simp only [LowerRaw.wordRawW, hcond, Bool.false_eq_true, ↓reduceIte, temp, assign, emit,
        freshReg, StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
        Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel hreads hsem
      obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, -, rfl⟩ := Lam.wordSem_two hsem
      let c : Word := wb &&& UInt64.ofNat (w.bits - 1)
      let r : Word := (LowerRaw.lirWidth w).truncate (wa <<< (c &&& Lir.shiftMask (LowerRaw.lirWidth w)))
      have hra := hreads la (by simp)
      have ha1 : la.eval (ρl.insert st.fresh c) = some wa := by
        rw [arg_eval_temp hra hsup]; exact ha
      have hx' : Lir.execList ρl mem ctx
          [.assign st.fresh (.bin .and .w64 lb (.imm (UInt64.ofNat (w.bits - 1)))),
           .assign x (.bin .shl (LowerRaw.lirWidth w) la (.v st.fresh))] =
          some ((ρl.insert st.fresh c).insert x r, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, hb, ha1, c, r]
      exact ⟨0, (ρl.insert st.fresh c).insert x r, r,
        straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        rawShlW_toNat hwa (shiftCount_narrow hwN hwb), Lir.env_insert_self ..,
        fun y hy hyx => by
          rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]; exact Lir.env_insert_ne _ _ (by omega)⟩
  case shiftRight =>
    by_cases hw : w = .w32 ∨ w = .w64
    · have hcond : (w == .w32 || w == .w64) = true := by
        rcases hw with rfl | rfl <;> rfl
      simp only [LowerRaw.wordRawW, hcond, ↓reduceIte, assign_run, Except.ok.injEq,
        Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, -, rfl⟩ := Lam.wordSem_two hsem
      let r : Word := (LowerRaw.lirWidth w).truncate
        ((LowerRaw.lirWidth w).truncate wa >>> (wb &&& Lir.shiftMask (LowerRaw.lirWidth w)))
      have hx' : Lir.execList ρl mem ctx [.assign x (.bin .shr (LowerRaw.lirWidth w) la lb)] =
          some (ρl.insert x r, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, hb, r]
      exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        rawShrW_toNat hwa hp (shiftCount_wide hw hwb), Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    · have hwN : w = .w8 ∨ w = .w16 := by cases w <;> simp_all
      have hcond : (w == .w32 || w == .w64) = false := by
        rcases hwN with rfl | rfl <;> rfl
      simp only [LowerRaw.wordRawW, hcond, Bool.false_eq_true, ↓reduceIte, temp, assign, emit,
        freshReg, StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
        Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel hreads hsem
      obtain ⟨p, q, wa, wb, rfl, ha, hb, hwa, hwb⟩ := rawW_two hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, -, rfl⟩ := Lam.wordSem_two hsem
      let c : Word := wb &&& UInt64.ofNat (w.bits - 1)
      let r : Word := (LowerRaw.lirWidth w).truncate
        ((LowerRaw.lirWidth w).truncate wa >>> (c &&& Lir.shiftMask (LowerRaw.lirWidth w)))
      have hra := hreads la (by simp)
      have ha1 : la.eval (ρl.insert st.fresh c) = some wa := by
        rw [arg_eval_temp hra hsup]; exact ha
      have hx' : Lir.execList ρl mem ctx
          [.assign st.fresh (.bin .and .w64 lb (.imm (UInt64.ofNat (w.bits - 1)))),
           .assign x (.bin .shr (LowerRaw.lirWidth w) la (.v st.fresh))] =
          some ((ρl.insert st.fresh c).insert x r, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, hb, ha1, c, r]
      exact ⟨0, (ρl.insert st.fresh c).insert x r, r,
        straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        rawShrW_toNat hwa hp (shiftCount_narrow hwN hwb), Lir.env_insert_self ..,
        fun y hy hyx => by
          rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]; exact Lir.env_insert_ne _ _ (by omega)⟩
  case complement =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, rfl⟩ := Lam.wordSem_one hsem
    have hp' : p < w.size := hp.resolve_left (by simp)
    let r : Word := (LowerRaw.lirWidth w).truncate (wa ^^^ UInt64.ofNat (w.size - 1))
    have hx' : Lir.execList ρl mem ctx
        [.assign x (.bin .xor (LowerRaw.lirWidth w) la (.imm (UInt64.ofNat (w.size - 1))))] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawComplementW_toNat hwa hp', Lir.env_insert_self ..,
      fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case neg =>
    rawW_run at hrun; subst hrun
    intro ρl mem rest ns ws n hws hrel _ hsem
    obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
    rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, rfl⟩ := Lam.wordSem_one hsem
    have hp' : p < w.size := hp.resolve_left (by simp)
    let r : Word := (LowerRaw.lirWidth w).truncate ((0 : Word) - wa)
    have hx' : Lir.execList ρl mem ctx [.assign x (.bin .sub (LowerRaw.lirWidth w) (.imm 0) la)] =
        some (ρl.insert x r, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, ha, r]
    exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
      rawNegW_toNat hwa hp', Lir.env_insert_self ..,
      fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case ofNat =>
    by_cases hw64 : w = .w64
    · subst hw64
      simp only [LowerRaw.wordRawW, beq_self_eq_true, ↓reduceIte, assign_run, Except.ok.injEq,
        Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, rfl⟩ := Lam.wordSem_one hsem
      have hlt := word_lt wa
      have hx' : Lir.execList ρl mem ctx [.assign x (.arg la)] = some (ρl.insert x wa, mem) := by
        simp [lir_eval, ha]
      exact ⟨0, ρl.insert x wa, wa, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        by simp [WordOp.eval, Src.WordResult.val, Width.size, Width.bits, ← hwa, Nat.mod_eq_of_lt hlt],
        Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    · have hne : (w == .w64) = false := beq_false_of_ne hw64
      simp only [LowerRaw.wordRawW, hne, Bool.false_eq_true, ↓reduceIte, assign_run,
        Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, rfl⟩ := Lam.wordSem_one hsem
      let r : Word := wa &&& UInt64.ofNat (w.size - 1)
      have hx' : Lir.execList ρl mem ctx
          [.assign x (.bin .and .w64 la (.imm (UInt64.ofNat (w.size - 1))))] =
          some (ρl.insert x r, mem) := by
        simp [lir_eval, ha, r]
      exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        rawAndMask_toNat hwa, Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case toNat =>
    by_cases hw64 : w = .w64
    · subst hw64
      simp only [LowerRaw.wordRawW, beq_self_eq_true, ↓reduceIte, assign_run, Except.ok.injEq,
        Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, rfl⟩ := Lam.wordSem_one hsem
      have hx' : Lir.execList ρl mem ctx [.assign x (.arg la)] = some (ρl.insert x wa, mem) := by
        simp [lir_eval, ha]
      exact ⟨0, ρl.insert x wa, wa, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        hwa, Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    · have hne : (w == .w64) = false := beq_false_of_ne hw64
      simp only [LowerRaw.wordRawW, hne, Bool.false_eq_true, ↓reduceIte, assign_run,
        Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, hnp⟩ := Lam.wordSem_one hsem
      have hp' : p < w.size := hp.resolve_left (by simp)
      have hne' : n = p := hnp
      subst hne'
      let r : Word := wa &&& UInt64.ofNat (w.size - 1)
      have hx' : Lir.execList ρl mem ctx
          [.assign x (.bin .and .w64 la (.imm (UInt64.ofNat (w.size - 1))))] =
          some (ρl.insert x r, mem) := by
        simp [lir_eval, ha, r]
      exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        by rw [rawAndMask_toNat hwa, Nat.mod_eq_of_lt hp'],
        Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case convert w' =>
    by_cases hm : min w.size w'.size = 2 ^ 64
    · have hw64 : w = .w64 ∧ w' = .w64 := by
        cases w <;> cases w' <;> simp [Width.size, Width.bits] at hm <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hw64
      simp only [LowerRaw.wordRawW, Width.size, Width.bits, Nat.min_self, beq_self_eq_true,
        ↓reduceIte, assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, -, rfl⟩ := Lam.wordSem_one hsem
      have hx' : Lir.execList ρl mem ctx [.assign x (.arg la)] = some (ρl.insert x wa, mem) := by
        simp [lir_eval, ha]
      exact ⟨0, ρl.insert x wa, wa, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        by simp [hwa], Lir.env_insert_self .., fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
    · have hbeq : (min w.size w'.size == 2 ^ 64) = false := beq_false_of_ne hm
      simp only [LowerRaw.wordRawW, hbeq, Bool.false_eq_true, ↓reduceIte, assign_run,
        Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
      subst hrun
      intro ρl mem rest ns ws n hws hrel _ hsem
      obtain ⟨p, wa, rfl, ha, hwa⟩ := rawW_one hws hrel
      rw [Lam.Prim.sem_word] at hsem; obtain ⟨-, -, hp, rfl⟩ := Lam.wordSem_one hsem
      have hp' : p < w.size := hp.resolve_left (by simp)
      let r : Word := wa &&& UInt64.ofNat (min w.size w'.size - 1)
      have hx' : Lir.execList ρl mem ctx
          [.assign x (.bin .and .w64 la (.imm (UInt64.ofNat (min w.size w'.size - 1))))] =
          some (ρl.insert x r, mem) := by
        simp [lir_eval, ha, r]
      exact ⟨0, ρl.insert x r, r, straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx',
        rawConvertW_toNat hwa hp' hm, Lir.env_insert_self ..,
        fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  case clz64 =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .clz64 [la]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case mulWideLo =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .mulWideLo [la, lb]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case mulWideHi =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .mulWideHi [la, lb]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case divWideQ =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .divWideQ [la, lb, lc]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case divWideR =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .divWideR [la, lb, lc]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case addCarryLo =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .addCarryLo [la, lb, lc]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case addCarryOut =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .addCarryOut [la, lb, lc]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case subBorrowLo =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .subBorrowLo [la, lb, lc]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun
  case subBorrowOut =>
    cases w with
    | w64 =>
      have hrun' : (LowerRep.wordRaw64 f x .subBorrowOut [la, lb, lc]).run st = .ok ((), st') := hrun
      exact LowerRep.wordRaw64_core hF hH hrun' hC hl ho hsup hx
    | w8 | w16 | w32 => rawW_run at hrun; cases hrun

/-! ### Raw unsigned comparison (`raw_compare_sim`) -/

private theorem raw_compare_holds {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c)
    {p q : Nat} {wa wb : Word} (hwa : wa.toNat = p) (hwb : wb.toNat = q) :
    op.sem [p, q] = some (.bool (c.holds .w64 wa wb)) := by
  rcases compareOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds, truncate_w64]
    congr 2
    by_cases h : p = q
    · subst h
      have hw : wa = wb := UInt64.toNat_inj.mp (hwa.trans hwb.symm)
      simp [hw]
    · have hw : wa ≠ wb := fun e => h (by rw [← hwa, ← hwb, e])
      simp [beq_false_of_ne h, beq_false_of_ne hw]
  · simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds, truncate_w64,
      UInt64.le_iff_toNat_le, hwa, hwb]
  · simp only [Lam.Prim.sem, Lir.Cond.holds, truncate_w64, UInt64.lt_iff_toNat_lt, hwa, hwb]

private theorem valueWord_of_boolVal {T : Tables} (hT : BoolsOk T) {addresses : AddressMap}
    {t e : Word} (hbools : T.bools = some (t, e)) {b : Bool} {v : Own.RVal}
    (hv : (match (if b then T.known.boolTrue else T.known.boolFalse) with
      | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables T) c)
      | none => .stuck) = .ok v) :
    valueWord addresses v = some (if b then t else e) := by
  obtain ⟨⟨kt, ct, hkt, hct, hnt, htt, rfl⟩, ⟨kf, cf, hkf, hcf, hnf, htf, rfl⟩⟩ := hT t e hbools
  cases b with
  | true =>
    simp only [↓reduceIte, hkt, Own.ctor0Of, ownTables, hct] at hv
    split at hv
    · rename_i hfl
      simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hv
      subst hv
      have ha : ct.arity = 0 := by
        simpa [Fir.CtorInfo.fieldless] using hfl
      simp [valueWord, ha, htt]
    · simp [Sem.Result.ofOption] at hv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hkf, Own.ctor0Of, ownTables, hcf] at hv
    split at hv
    · rename_i hfl
      simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hv
      subst hv
      have ha : cf.arity = 0 := by
        simpa [Fir.CtorInfo.fieldless] using hfl
      simp [valueWord, ha, htf]
    · simp [Sem.Result.ofOption] at hv

/-- **Raw comparison simulation (`raw_compare_sim`)**: `LowerRaw.instrRaw` on `compareOf op = some c`
with `hasRawVar R f [a, b] = true` coerces both operands via `toRaw` (straight-line) and evaluates
`.select c .w64 la lb (.imm t) (.imm e)` to the exact tagged `Bool` immediate in 0 clock steps,
preserving `FusedWords` and `RawWordsW`. -/
theorem raw_compare_sim {R : LowerRaw.RawTables} (hT : BoolsOk R.base) {f : Fir.FunId}
    {lp : Lir.Program} {ctx : Word} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F)
    (hH : Holds f F off starts C) {st st' : St} {x : Nat} {op : Lam.Prim} {c : Lir.Cond}
    {a b : Fir.Arg} (hc : compareOf op = some c)
    (hraw : LowerRaw.hasRawVar R f [a, b] = true)
    (hxTagged : R.varWidth f x = none)
    (hrun : (LowerRaw.instrRaw f R (.bind x (.fir (.prim op [a, b])))).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    {addresses : AddressMap} {Fp : Nat → Prop} {H H' : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {v : Own.RVal}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : ∀ arg ∈ [a, b], LiveArg Fp arg)
    (effect : Own.evalRhs .rc (ownTables R.base) ρ H (.fir (.prim op [a, b])) = .ok (v, H')) :
    H' = H ∧ ∃ after,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length after rest) ∧
      FusedWords addresses (OmitW (R.varWidth f) Fp) sup (ρ.insert x v) after ∧
      RawWordsW (R.varWidth f) (ρ.insert x v) after := by
  have hstep : (LowerRaw.instrRaw f R (.bind x (.fir (.prim op [a, b])))) =
      LowerRaw.withCoercedArgs f R [some .w64, some .w64] [a, b] fun
        | [la, lb] => do
          let some (t, e) := R.base.bools | throw (.noBool f)
          assign x (.select c .w64 la lb (.imm t) (.imm e))
        | _ => pure () := by
    rcases compareOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [LowerRaw.instrRaw, compareOf, hraw, ↓reduceIte]; try rfl
  rw [hstep] at hrun
  rcases withCoercedArgs_run hrun with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
  · -- unpack `coerceArgs f R [some .w64, some .w64] [a, b]`
    simp only [LowerRaw.coerceArgs, List.headD_cons, List.tail_cons, LowerRaw.coerceAt] at hco
    obtain ⟨oa, stA, h1, hco1⟩ := run_bind hco
    cases oa with
    | none => simp [StateT.run, pure, StateT.pure, Except.pure] at hco1
    | some la =>
      obtain ⟨oas, stB, h2, hpure1⟩ := run_bind hco1
      cases oas with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at hpure1
      | some restLas =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at hpure1
        obtain ⟨rfl, rfl⟩ := hpure1
        obtain ⟨ob, stB', h2', hco2⟩ := run_bind h2
        cases ob with
        | none => simp [StateT.run, pure, StateT.pure, Except.pure] at hco2
        | some lb =>
          obtain ⟨onil, stC, hnil, hpure2⟩ := run_bind hco2
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hnil
          obtain ⟨rfl, rfl⟩ := hnil
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
            Option.some.injEq] at hpure2
          obtain ⟨rfl, rfl⟩ := hpure2
          -- unpack `R.base.bools` and `assign`
          cases hbools : R.base.bools with
          | none =>
            simp [hbools, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run,
              bind, Except.bind] at hk
          | some te =>
            obtain ⟨t, e⟩ := te
            simp only [hbools, assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
            subst hk
            -- unpack source evaluation
            obtain ⟨rfl, vs, hvs, hres⟩ := evalRhs_prim effect
            simp only [Own.evalArgs] at hvs
            cases hva : Own.evalArg ρ a with
            | none => simp [hva] at hvs
            | some va =>
              cases hvb : Own.evalArg ρ b with
              | none => simp [hva, hvb] at hvs
              | some vb =>
                simp only [hva, hvb, Option.some.injEq] at hvs
                subst hvs
                simp only [Own.primResult] at hres
                cases hn : Own.natArgs [va, vb] with
                | none => simp [hn] at hres
                | some ns =>
                  obtain ⟨p, q, rfl, rfl, rfl⟩ := natArgs_two hn
                  -- run `toRaw` for `a` and `b`
                  obtain ⟨hgA, hlA, hoA⟩ := mono_toRaw f R a h1 hl ho
                  obtain ⟨hgB, hlB, hoB⟩ := mono_toRaw f R b h2' hlA hoA
                  have hCA : Ext C stA := (hgB.trans (grows_acc [_] stB'.fresh (Nat.le_refl _))).ext hC
                  have hCB : Ext C stB' := (grows_acc [_] stB'.fresh (Nat.le_refl _)).ext hC
                  obtain ⟨ρl₁, wa, hstar1, hkeep1, hla, hltp, rfl, hreads1⟩ :=
                    toRaw_star hF hH h1 hCA ho hsup words raws (hlive a (by simp)) hva
                  have words₁ : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl₁ :=
                    words.agree fun lookup _ =>
                      hkeep1 _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
                  have raws₁ : RawWordsW (R.varWidth f) ρ ρl₁ :=
                    raws.agree fun lookup _ =>
                      hkeep1 _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
                  obtain ⟨ρl₂, wb, hstar2, hkeep2, hlb, hltq, rfl, _⟩ :=
                    toRaw_star hF hH h2' hCB hoA (Nat.le_trans hsup hgA.fresh) words₁ raws₁
                      (hlive b (by simp)) hvb
                  have hla₂ : la.eval ρl₂ = some (UInt64.ofNat p) := by
                    rw [← hla]
                    cases la with
                    | imm _ => rfl
                    | v y => exact hkeep2 y (hreads1 y rfl)
                  have hwa : (UInt64.ofNat p).toNat = p := toNat_ofNat_lt hltp
                  have hwb : (UInt64.ofNat q).toNat = q := toNat_ofNat_lt hltq
                  have hsem := raw_compare_holds hc hwa hwb
                  simp only [hn, hsem] at hres
                  let condB : Bool := c.holds .w64 (UInt64.ofNat p) (UInt64.ofNat q)
                  let selW : Word := if condB then t else e
                  have hvw : valueWord addresses v = some selW :=
                    valueWord_of_boolVal hT hbools hres
                  have hexec : Lir.execList ρl₂ mem ctx
                      [.assign x (.select c .w64 la lb (.imm t) (.imm e))] =
                      some (ρl₂.insert x selW, mem) := by
                    simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hla₂, hlb, selW, condB]
                  have hstar3 := straight_star (rest := rest)
                    (ss := [.assign x (.select c .w64 la lb (.imm t) (.imm e))])
                    (f' := stB'.fresh) hF hH hC hoB (by simp [Lir.Stmt.isCall]) hexec
                  have hsame : ∀ y, y < sup → y ≠ x → (ρl₂.insert x selW)[y]? = ρl[y]? := by
                    intro y hy hyx
                    rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
                      hkeep2 y (Nat.lt_of_lt_of_le hy (Nat.le_trans hsup hgA.fresh)),
                      hkeep1 y (Nat.lt_of_lt_of_le hy hsup)]
                  have words₂ : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl₂ :=
                    words₁.agree fun lookup _ =>
                      hkeep2 _ (Nat.lt_of_lt_of_le (words.dom lookup) (Nat.le_trans hsup hgA.fresh))
                  refine ⟨rfl, ρl₂.insert x selW, (hstar1.trans hstar2).trans hstar3,
                    words₂.bind hx hvw, raws.insert_tagged words.dom hxTagged v hsame⟩
  · cases hf

/-! ### `edgeRaw_facts`, `edgeRaw_run`, and `edgeRaw_complete` -/

/-- What `LowerRaw.edgeRaw f R src e` puts in the final chunk `C`:
1. Direct jump with no coercion (`operandsAt` succeeded),
2. Cold `fail .natOverflow` block (direct path `operandsAt` returned `none`), or
3. A trampoline block at `tramp` (starting from state `stT` with `stT.cur = tramp`, `stT.params = []`,
   `stT.acc = []`, `stT.fresh = fresh0`) running `withCoercedArgs ... (fun las => close (.jump ⟨.blk e.target, las⟩))`
   to `stE` whose blocks all sit in `C`. -/
inductive EdgeRawOk (C : List PBlock) (f : Fir.FunId) (R : LowerRaw.RawTables)
    (e : Cfg.Edge) (pe : PEdge) (fresh0 : Nat) : Prop
  | direct {las : List Lir.Arg} :
      LowerRaw.edgeNeedsCoerce R f (R.paramWidths f e.target) e.args = false →
      Lower.operandsAt f ((R.paramWidths f e.target).map Option.isSome) e.args = .ok (some las) →
      pe = ⟨.blk e.target, las⟩ →
      EdgeRawOk C f R e pe fresh0
  | cold {l : Nat} :
      pe = loc l →
      C[l]? = some { term := .fail .natOverflow, cold := true } →
      EdgeRawOk C f R e pe fresh0
  | tramp {tramp : Nat} {stT stE : St} {ok : Bool} :
      pe = loc tramp →
      stT.cur = tramp →
      stT.params = [] →
      stT.acc = [] →
      stT.fresh = fresh0 →
      Labels stT →
      Open stT →
      (LowerRaw.withCoercedArgs f R (R.paramWidths f e.target) e.args
        fun las => close (.jump ⟨.blk e.target, las⟩)).run stT = .ok (ok, stE) →
      Ext C stE →
      EdgeRawOk C f R e pe fresh0

theorem edgeDirect_facts {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {e : Cfg.Edge}
    {st st' : St} {pe : PEdge}
    (h : (LowerRaw.edgeDirect f R src e).run st = .ok (pe, st'))
    (hne : LowerRaw.edgeNeedsCoerce R f (R.paramWidths f e.target) e.args = false)
    (hl : Labels st) :
    e.back = decide (e.target ≤ src) ∧ Grows st st' ∧ Labels st' ∧
      st'.cur = st.cur ∧ st'.acc = st.acc ∧ st'.params = st.params ∧ st.fresh ≤ st'.fresh ∧
      (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St}, Grows st' stF → Ext C stF →
        EdgeRawOk C f R e pe st.fresh := by
  unfold LowerRaw.edgeDirect at h
  by_cases hb : (e.back == decide (e.target ≤ src)) = true
  · have hb' : e.back = decide (e.target ≤ src) := by simpa using hb
    simp only [hb, ↓reduceIte] at h
    cases hop : Lower.operandsAt f ((R.paramWidths f e.target).map Option.isSome) e.args with
    | error err =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
        StateT.lift, Except.bind] at h
    | ok o =>
      cases o with
      | some las =>
        simp only [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
          StateT.lift, Except.bind, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hb', Grows.refl _, hl, rfl, rfl, rfl, Nat.le_refl _, id,
          fun _ _ => .direct hne hop rfl⟩
      | none =>
        simp only [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
          StateT.lift, Except.bind, pure, StateT.pure, Except.pure, coldBlock, newLabel, put,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hg := grows_cold hl (.fail .natOverflow)
        refine ⟨hb', hg, labels_cold hl _, rfl, rfl, rfl, Nat.le_refl _, fun ho => ?_,
          fun hg' hC => ?_⟩
        · rcases hg.cur ho with ⟨-, ho', -⟩ | ⟨b, hb', -⟩
          · exact ho'
          · simp only [coldSt, NatMap.get?_insert] at hb'
            rw [ite_eq_right (by have := hl.cur; omega)] at hb'
            rw [ho] at hb'; cases hb'
        · exact .cold rfl (hC.done (hg'.done (by simp [NatMap.get?_insert])))
  · simp only [Bool.not_eq_true] at hb
    simp [hb, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
      StateT.bind, StateT.run] at h

private theorem coerceArgs_keys (f : Fir.FunId) (R : LowerRaw.RawTables) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {s1 s2 : St}
      {o : Option (List Lir.Arg)},
      (LowerRaw.coerceArgs f R ws as).run s1 = .ok (o, s2) → Labels s1 → Open s1 →
      Grows s1 s2 ∧ Labels s2 ∧ Open s2 ∧
      (∀ j b, s2.done.get? j = some b → s1.done.get? j = some b ∨ j = s1.cur ∨ s1.next ≤ j) ∧
      (s2.cur = s1.cur ∨ s1.next ≤ s2.cur)
  | _, [], s1, s2, _, hr, hl1, ho1 => by
    simp only [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨Grows.refl _, hl1, ho1, fun _ _ h => .inl h, .inl rfl⟩
  | ws, a :: as, s1, s2, o, hr, hl1, ho1 => by
    simp only [LowerRaw.coerceArgs] at hr
    obtain ⟨oa, sMid, h1, h2⟩ := run_bind hr
    have h1k : Grows s1 sMid ∧ Labels sMid ∧ Open sMid ∧
        (∀ j b, sMid.done.get? j = some b → s1.done.get? j = some b ∨ j = s1.cur ∨ s1.next ≤ j) ∧
        (sMid.cur = s1.cur ∨ s1.next ≤ sMid.cur) := by
      obtain ⟨hg1, hlM, hoM⟩ := mono_coerceAt f R (ws.headD none) a h1 hl1 ho1
      refine ⟨hg1, hlM, hoM, ?_, ?_⟩
      · cases hwant : ws.headD none with
        | some sw =>
          rw [hwant] at h1
          cases oa with
          | none => have := toRaw_none h1; subst this; exact fun _ _ h => .inl h
          | some la => obtain ⟨ss, hsM, -, -, -⟩ := toRaw_run h1; intro j b hj; rw [hsM] at hj; exact .inl hj
        | none =>
          rw [hwant] at h1
          cases a with
          | var y =>
            simp only [LowerRaw.coerceAt, LowerRaw.toTagged] at h1
            cases hvy : R.varWidth f y with
            | none =>
              simp only [hvy, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h1
              obtain ⟨-, rfl⟩ := h1; exact fun _ _ h => .inl h
            | some sw =>
              cases sw with
              | w64 =>
                simp only [hvy] at h1
                obtain ⟨t, sF, hfr, hrest'⟩ := run_bind h1
                have hfr' : freshReg.run s1 = .ok (s1.fresh, { s1 with fresh := s1.fresh + 1 }) := rfl
                rw [hfr'] at hfr
                simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
                obtain ⟨rfl, rfl⟩ := hfr
                obtain ⟨⟨⟩, sC, hchk, hp⟩ := run_bind hrest'
                rw [checked64_state] at hchk
                simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hchk
                subst hchk
                simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                  Prod.mk.injEq] at hp
                obtain ⟨-, rfl⟩ := hp
                intro j b hj
                simp only [CheckSt, NatMap.get?_insert] at hj
                split at hj
                · exact .inr (.inl ‹_›)
                split at hj
                · exact .inr (.inr (by omega))
                · exact .inl hj
              | w8 | w16 | w32 =>
                all_goals
                  simp only [hvy, temp, assign, emit, freshReg, StateT.run, bind,
                    StateT.bind, pure, StateT.pure, modify, modifyGet,
                    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
                    Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  obtain ⟨-, rfl⟩ := h1; exact fun _ _ h => .inl h
          | lit l =>
            simp only [LowerRaw.coerceAt, LowerRaw.toTagged, StateT.run,
              MonadLift.monadLift, liftM, monadLift, StateT.lift, bind, Except.bind] at h1
            cases hop : Lower.operand f (.lit l) with
            | error e => simp [hop] at h1
            | ok _ =>
              simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
              obtain ⟨-, rfl⟩ := h1; exact fun _ _ h => .inl h
          | erased =>
            simp only [LowerRaw.coerceAt, LowerRaw.toTagged, Lower.operand, StateT.run,
              MonadLift.monadLift, liftM, monadLift, StateT.lift, bind, Except.bind,
              pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
            obtain ⟨-, rfl⟩ := h1; exact fun _ _ h => .inl h
      · cases hwant : ws.headD none with
        | some sw =>
          rw [hwant] at h1
          cases oa with
          | none => have := toRaw_none h1; subst this; exact .inl rfl
          | some la => obtain ⟨ss, hsM, -, -, -⟩ := toRaw_run h1; rw [hsM]; exact .inl rfl
        | none =>
          rw [hwant] at h1
          cases a with
          | var y =>
            simp only [LowerRaw.coerceAt, LowerRaw.toTagged] at h1
            cases hvy : R.varWidth f y with
            | none =>
              simp only [hvy, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h1
              obtain ⟨-, rfl⟩ := h1; exact .inl rfl
            | some sw =>
              cases sw with
              | w64 =>
                simp only [hvy] at h1
                obtain ⟨t, sF, hfr, hrest'⟩ := run_bind h1
                have hfr' : freshReg.run s1 = .ok (s1.fresh, { s1 with fresh := s1.fresh + 1 }) := rfl
                rw [hfr'] at hfr
                simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
                obtain ⟨rfl, rfl⟩ := hfr
                obtain ⟨⟨⟩, sC, hchk, hp⟩ := run_bind hrest'
                rw [checked64_state] at hchk
                simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hchk
                subst hchk
                simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                  Prod.mk.injEq] at hp
                obtain ⟨-, rfl⟩ := hp
                exact .inr (by simp [CheckSt])
              | w8 | w16 | w32 =>
                all_goals
                  simp only [hvy, temp, assign, emit, freshReg, StateT.run, bind,
                    StateT.bind, pure, StateT.pure, modify, modifyGet,
                    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
                    Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  obtain ⟨-, rfl⟩ := h1; exact .inl rfl
          | lit l =>
            simp only [LowerRaw.coerceAt, LowerRaw.toTagged, StateT.run,
              MonadLift.monadLift, liftM, monadLift, StateT.lift, bind, Except.bind] at h1
            cases hop : Lower.operand f (.lit l) with
            | error e => simp [hop] at h1
            | ok _ =>
              simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
              obtain ⟨-, rfl⟩ := h1; exact .inl rfl
          | erased =>
            simp only [LowerRaw.coerceAt, LowerRaw.toTagged, Lower.operand, StateT.run,
              MonadLift.monadLift, liftM, monadLift, StateT.lift, bind, Except.bind,
              pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
            obtain ⟨-, rfl⟩ := h1; exact .inl rfl
    obtain ⟨hg1, hlM, hoM, hk1, hc1⟩ := h1k
    cases oa with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact ⟨hg1, hlM, hoM, hk1, hc1⟩
    | some la =>
      obtain ⟨oas, s3, h3, hp⟩ := run_bind h2
      obtain ⟨hg2, hl2, ho2, hk2, hc2⟩ := coerceArgs_keys f R h3 hlM hoM
      have hs2 : s2 = s3 := by
        cases oas <;>
          (simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hp; exact hp.2.symm)
      subst hs2
      refine ⟨hg1.trans hg2, hl2, ho2, ?_, ?_⟩
      · intro j b hj
        rcases hk2 j b hj with hM | rfl | hge
        · exact hk1 j b hM
        · rcases hc1 with hce | hge
          · exact .inr (.inl hce)
          · exact .inr (.inr hge)
        · exact .inr (.inr (Nat.le_trans hg1.next hge))
      · rcases hc2 with hce | hge
        · rw [hce]; exact hc1
        · exact .inr (Nat.le_trans hg1.next hge)

/-- Key structural facts for `LowerRaw.edgeRaw f R src e` (covering both direct and
coercion-trampoline paths). -/
theorem edgeRaw_facts {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {e : Cfg.Edge}
    {st st' : St} {pe : PEdge}
    (h : (LowerRaw.edgeRaw f R src e).run st = .ok (pe, st')) (hl : Labels st) :
    e.back = decide (e.target ≤ src) ∧ Grows st st' ∧ Labels st' ∧
      st'.cur = st.cur ∧ st'.acc = st.acc ∧ st'.params = st.params ∧ st.fresh ≤ st'.fresh ∧
      (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St}, Grows st' stF → Ext C stF →
        EdgeRawOk C f R e pe st.fresh := by
  unfold LowerRaw.edgeRaw at h
  by_cases hb : (e.back == decide (e.target ≤ src)) = true
  · have hb' : e.back = decide (e.target ≤ src) := by simpa using hb
    simp only [hb, ↓reduceIte] at h
    cases hnc : LowerRaw.edgeNeedsCoerce R f (R.paramWidths f e.target) e.args with
    | false =>
      simp only [hnc, Bool.not_false, ↓reduceIte] at h
      exact edgeDirect_facts h hnc hl
    | true =>
      simp only [hnc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      let stT : St :=
        { done := st.done, cur := st.next, params := [], acc := [],
          next := st.next + 1, fresh := st.fresh }
      have hstT : (do
          let savedCur ← get
          let tramp ← newLabel
          openAt tramp
          let ok ← LowerRaw.withCoercedArgs f R (R.paramWidths f e.target) e.args
            fun las => close (.jump ⟨.blk e.target, las⟩)
          let _ := ok
          modify fun s => { s with cur := savedCur.cur, params := savedCur.params, acc := savedCur.acc }
          pure (loc tramp) : M PEdge).run st =
          (do
            let ok ← LowerRaw.withCoercedArgs f R (R.paramWidths f e.target) e.args
              fun las => close (.jump ⟨.blk e.target, las⟩)
            let _ := ok
            modify fun s => { s with cur := st.cur, params := st.params, acc := st.acc }
            pure (loc st.next) : M PEdge).run stT := rfl
      rw [hstT] at h
      obtain ⟨ok, stE, hwca, hrest⟩ := run_bind h
      simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have hlT : Labels stT := {
        cur := Nat.lt_succ_self st.next
        done := fun hj => Nat.lt_succ_of_lt (hl.done hj)
      }
      have hoT : Open stT := by
        simp only [Open, stT]
        cases hq : st.done.get? st.next with
        | none => rfl
        | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _)
      have hTE : Grows stT stE ∧ Labels stE ∧ ¬ Open stE ∧
          (∀ j b, stE.done.get? j = some b → st.done.get? j = some b ∨ st.next ≤ j) := by
        rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, rfl⟩
        · rw [close_run] at hk
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨hg1, hl1, ho1, hk1, hc1⟩ := coerceArgs_keys f R hco hlT hoT
          refine ⟨hg1.trans (grows_close ho1 _), labels_close hl1 _, not_open_close _ _, ?_⟩
          intro j b hj
          simp only [NatMap.get?_insert] at hj
          split at hj
          · rename_i heq; subst heq
            rcases hc1 with hce | hge
            · exact .inr (by simp [stT] at hce; omega)
            · exact .inr (by simp [stT] at hge; omega)
          · rcases hk1 j b hj with h0 | rfl | hge
            · exact .inl h0
            · exact .inr (by simp [stT])
            · exact .inr (by simp [stT] at hge; omega)
        · obtain ⟨hg1, hl1, ho1, hk1, hc1⟩ := coerceArgs_keys f R hco hlT hoT
          refine ⟨hg1.trans (grows_close ho1 _), labels_close hl1 _, not_open_close _ _, ?_⟩
          intro j b hj
          simp only [closeSt, NatMap.get?_insert] at hj
          split at hj
          · rename_i heq; subst heq
            rcases hc1 with hce | hge
            · exact .inr (by simp [stT] at hce; omega)
            · exact .inr (by simp [stT] at hge; omega)
          · rcases hk1 j b hj with h0 | rfl | hge
            · exact .inl h0
            · exact .inr (by simp [stT])
            · exact .inr (by simp [stT] at hge; omega)
      obtain ⟨hgTE, hlE, hnotOpenE, hkeysE⟩ := hTE
      let stRes : St := { stE with cur := st.cur, params := st.params, acc := st.acc }
      have hcurLt : st.cur < st.next := hl.cur
      have hnotDoneCur : Open st → stE.done.get? st.cur = none := by
        intro ho
        cases hq : stE.done.get? st.cur with
        | none => rfl
        | some b =>
          rcases hkeysE st.cur b hq with h0 | hge
          · rw [ho] at h0; cases h0
          · omega
      have hgRes : Grows st stRes := {
        next := Nat.le_trans (Nat.le_succ _) hgTE.next
        fresh := hgTE.fresh
        done := fun hj => hgTE.done hj
        cur := fun ho => .inl ⟨rfl, hnotDoneCur ho, rfl, List.prefix_refl _⟩
      }
      have hlRes : Labels stRes := {
        cur := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hcurLt) hgTE.next
        done := hlE.done
      }
      have hgERes : Grows stE stRes := {
        next := Nat.le_refl _
        fresh := Nat.le_refl _
        done := id
        cur := fun h => absurd h hnotOpenE
      }
      refine ⟨hb', hgRes, hlRes, rfl, rfl, rfl, hgTE.fresh, hnotDoneCur, fun hgF hC => ?_⟩
      exact .tramp (stT := stT) rfl rfl rfl rfl rfl hlT hoT hwca ((hgERes.trans hgF).ext hC)
  · simp only [Bool.not_eq_true] at hb
    simp [hb, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
      StateT.bind, StateT.run] at h

/-- When `edgeNeedsCoerce R f ws as = false`, `Lower.operandsAt f (ws.map Option.isSome) as`
directly evaluates to words satisfying `SlotsRelW addresses ws vs words`. -/
theorem direct_operands_slotsW {addresses : AddressMap} {R : LowerRaw.RawTables} {f : Fir.FunId}
    {Fp : Nat → Prop} {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) bound source target)
    (raws : RawWordsW (R.varWidth f) source target) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {las : List Lir.Arg},
      LowerRaw.edgeNeedsCoerce R f ws as = false →
      Lower.operandsAt f (ws.map Option.isSome) as = .ok (some las) →
      (∀ a ∈ as, LiveArg Fp a) →
      ∀ {vs : List Own.RVal}, Own.evalArgs source as = some vs →
      WantsFit ws vs →
      ∃ ws', Lir.evalArgs target las = some ws' ∧ SlotsRelW addresses ws vs ws' ∧
        ∀ la ∈ las, ArgReads bound la
  | ws, [], las, _, hop, _, vs, heval, _ => by
    simp only [Lower.operandsAt, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hop
    subst hop
    simp only [Own.evalArgs, Option.some.injEq] at heval
    subst heval
    exact ⟨[], rfl, .nil ws, by simp⟩
  | ws, a :: as, las, hnc, hop, hlive, vs, heval, hfit => by
    simp only [LowerRaw.edgeNeedsCoerce, Bool.or_eq_false_iff] at hnc
    rw [Lower.operandsAt.eq_2] at hop
    have hhead : (ws.map Option.isSome).headD false = (ws.headD none).isSome := by
      cases ws <;> rfl
    have htail : (ws.map Option.isSome).tail = ws.tail.map Option.isSome := by
      cases ws <;> rfl
    rw [hhead, htail] at hop
    generalize h1 : Lower.operandAt f (ws.headD none).isSome a = r1 at hop
    generalize h2 : Lower.operandsAt f (ws.tail.map Option.isSome) as = r2 at hop
    simp only [bind, Except.bind] at hop
    cases r1 with
    | error err => cases hop
    | ok oa =>
      cases r2 with
      | error err => cases hop
      | ok oas =>
        simp only [pure, Except.pure, Except.ok.injEq] at hop
        cases oa with
        | none => simp at hop
        | some la =>
          cases oas with
          | none => simp at hop
          | some tail =>
            simp only [Option.some.injEq] at hop
            subst hop
            simp only [Own.evalArgs] at heval
            cases hva : Own.evalArg source a with
            | none => simp [hva] at heval
            | some v =>
              cases hvas : Own.evalArgs source as with
              | none => simp [hva, hvas] at heval
              | some vs' =>
                simp only [hva, hvas, Option.some.injEq] at heval
                subst heval
                cases hfit with
                | cons hfit1 hfit2 =>
                  obtain ⟨w, hlw, hslot, hread⟩ :
                      ∃ w, la.eval target = some w ∧ SlotValW addresses (ws.headD none) v w ∧
                        ArgReads bound la := by
                    cases hw0 : ws.headD none with
                    | none =>
                      rw [hw0] at h1 hnc
                      have hop' : Lower.operand f a = .ok (some la) := by
                        rw [← operandAt_false]; exact h1
                      have hlive' : LiveArg (OmitW (R.varWidth f) Fp) a := by
                        intro y eq om
                        subst a
                        rcases om with hf | hr
                        · exact hlive (.var y) (by simp) y rfl hf
                        · simp [hr] at hnc
                      exact fused_operand_word words hop' hlive' hva
                    | some sw =>
                      rw [hw0] at h1 hnc hfit1
                      obtain ⟨n, rfl, hlt⟩ := hfit1
                      cases a with
                      | var y =>
                        simp only [Lower.operandAt, pure, Except.pure,
                          Except.ok.injEq, Option.some.injEq] at h1
                        subst h1
                        have hySome : (R.varWidth f y).isSome = true := by
                          cases hvy : R.varWidth f y <;> simp_all
                        cases hvy : R.varWidth f y with
                        | none => simp [hvy] at hySome
                        | some sw' =>
                          obtain ⟨word, hreg, hraw⟩ := raws.word hva hvy
                          obtain ⟨hlt', rfl⟩ := hraw
                          refine ⟨UInt64.ofNat n, hreg,
                            ⟨WantFit.lt_size hlt (Nat.lt_of_lt_of_le hlt' (width_size_le_u64 sw')), rfl⟩, ?_⟩
                          intro z eq; cases eq; exact words.dom hva
                      | lit l =>
                        cases l with
                        | nat m =>
                          simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq,
                            Lam.Lit.nat.injEq] at hva
                          subst hva
                          by_cases hlt64 : m < 2 ^ 64
                          · simp only [Option.isSome_some, Lower.operandAt, Lower.rawOperand,
                              hlt64, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                              Option.some.injEq] at h1
                            subst h1
                            exact ⟨UInt64.ofNat m, rfl, ⟨WantFit.lt_size hlt hlt64, rfl⟩,
                              ArgReads.imm _ _⟩
                          · simp [Lower.operandAt, Lower.rawOperand, hlt64, pure, Except.pure] at h1
                        | str s => simp [Own.evalArg] at hva
                      | erased => simp [Own.evalArg] at hva
                  obtain ⟨ws', hws', hslots, hreads⟩ :=
                    direct_operands_slotsW words raws hnc.2 h2
                      (fun a' ha' => hlive a' (by simp [ha'])) hvas hfit2
                  refine ⟨w :: ws', by simp [Lir.evalArgs_cons, hlw, hws'], .cons hslot hslots, ?_⟩
                  intro la' hla'
                  rcases List.mem_cons.mp hla' with rfl | hla'
                  · exact hread
                  · exact hreads la' hla'

/-- **Execution of `LowerRaw.edgeRaw f R src e` (`edgeRaw_run`)**:
from any state reaching the lowered edge `le` (at block `L` with `L < off + fresh_tramp`, e.g.,
for any block before the trampoline, or any `L` in the direct case), LIR executes in **0 clock
steps** (covering both direct and coercion-trampoline cases!) to a block `L' ≥ low` whose
terminator takes `⟨ot, las⟩` with `Lir.evalArgs ρl' las = some ws'` matching
`SlotsRelW addresses (R.paramWidths f e.target) vs ws'` (preserving all registers `< sup`), or
fails with `.resource .natOverflow`. -/
theorem edgeRaw_run {R : LowerRaw.RawTables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame} {low sup fresh0 : Nat} {s : Lir.State}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {e : Cfg.Edge} {pe : PEdge} {le : Lir.Edge}
    (hok : EdgeRawOk C f R e pe fresh0) (hres : resolveEdge f off starts pe = .ok le)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    (hreach : ∃ L pos, low ≤ L ∧
      Sem.Star (Lir.semStep lp) s 0 (Lir.atState mem ctx fn L pos ρl rest) ∧
      (∀ tramp, pe = loc tramp → L < off + tramp) ∧
      ∀ vals tb ρt, Lir.evalArgs ρl le.args = some vals → F.blocks[le.target]? = some tb →
        Lir.bindParams ρl tb.params vals = some ρt →
        Lir.step lp (Lir.atState mem ctx fn L pos ρl rest) =
          .next (Lir.atState mem ctx fn le.target 0 ρt rest) (decide (le.target ≤ L)))
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hsup : sup ≤ fresh0)
    (hlive : ∀ a ∈ e.args, LiveArg Fp a)
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ e.args = some vs)
    (hfit : WantsFit (R.paramWidths f e.target) vs)
    {ot : Nat} (ht : starts.get? e.target = some ot) :
    Sem.Fails (Lir.semStep lp) s ∨
      ∃ L' pos' ρl' las ws',
        low ≤ L' ∧
        Sem.Star (Lir.semStep lp) s 0 (Lir.atState mem ctx fn L' pos' ρl' rest) ∧
        (∀ y, y < sup → ρl'[y]? = ρl[y]?) ∧
        Lir.evalArgs ρl' las = some ws' ∧
        SlotsRelW addresses (R.paramWidths f e.target) vs ws' ∧
        (∀ tb ρt, F.blocks[ot]? = some tb → Lir.bindParams ρl' tb.params ws' = some ρt →
          Lir.step lp (Lir.atState mem ctx fn L' pos' ρl' rest) =
            .next (Lir.atState mem ctx fn ot 0 ρt rest) (decide (ot ≤ L'))) := by
  obtain ⟨L, pos, hL, hst, hltTramp, hstep⟩ := hreach
  cases hok with
  | direct hnc hop hpe =>
    subst hpe
    simp only [resolveEdge, resolveTgt, ht, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hres
    subst hres
    obtain ⟨ws', hws', hslots, _⟩ := direct_operands_slotsW words raws hnc hop hlive hvs hfit
    exact .inr ⟨L, pos, ρl, _, ws', hL, hst, fun _ _ => rfl, hws', hslots,
      fun tb ρt htb hbp => hstep ws' tb ρt hws' htb hbp⟩
  | cold hpe hcold =>
    subst hpe
    simp only [resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hres
    subst hres
    obtain ⟨lb, hres', hlb⟩ := hH hcold
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres'
    simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at hterm
    have h1 := hstep [] lb ρl rfl hlb (by simp [hp, Lir.bindParams])
    refine .inl ⟨0 + (decide (off + _ ≤ L)).toNat, _, .natOverflow, hst.trans (Lir.star_of_step h1), ?_⟩
    exact Lir.semStep_fail.2
      (Lir.fail_at hF hlb (by rw [← Array.length_toList, hbody]; rfl) hterm.symm)
  | @tramp tramp stT stE ok hpe hcurT hparamsT haccT hfreshT hlT hoT hwca hCE =>
    subst hpe
    simp only [resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hres
    subst hres
    have hLtramp : L < off + tramp := hltTramp tramp rfl
    have hfwdTramp : decide (off + tramp ≤ L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    -- First obtain the resolved trampoline entry block `tb0` at `off + tramp`
    have hsupT : sup ≤ stT.fresh := hfreshT ▸ hsup
    rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hclose⟩ | ⟨st₁, hco, rfl, rfl⟩
    · rw [close_run] at hclose
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hclose
      subst hclose
      obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs f R (R.paramWidths f e.target) e.args hco hlT hoT
      have hCT : Ext C stT := (hg1.trans (grows_close ho1 _)).ext hCE
      have hC1 : Ext C st₁ := (grows_close ho1 _).ext hCE
      obtain ⟨bT, hbT, hbpT, _⟩ := hCT.cur hoT
      rw [hcurT] at hbT
      rw [hparamsT] at hbpT
      obtain ⟨tb0, hres0, htb0⟩ := hH hbT
      obtain ⟨hp0, _, _⟩ := resolveBlock_ok hres0
      have hstep0 := hstep [] tb0 ρl rfl htb0 (by simp [hp0, hbpT, Lir.bindParams])
      rw [hfwdTramp] at hstep0
      have htoTramp : Sem.Star (Lir.semStep lp) s 0
          (Lir.atState mem ctx fn (off + stT.cur) stT.acc.length ρl rest) := by
        rw [hcurT, haccT]
        exact hst.trans (Lir.star_of_step hstep0)
      rcases coerceArgs_run (mem := mem) (ctx := ctx) (rest := rest)
          hF hH hco hC1 hlT hoT hsupT words raws hlive hvs hfit with
        ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, _⟩ | hfailCo
      · have hclosed : ClosedAt F off st₁ (.jump ⟨ot, las⟩) :=
          closedAt_of hH (Grows.refl _) hCE
            (by simp [resolveTerm, resolveEdge, resolveTgt, ht, bind, Except.bind, pure, Except.pure])
        obtain ⟨lb1, hlb1, hsize1, hterm1⟩ := hclosed
        have hlow1 : low ≤ off + st₁.cur := by
          obtain ⟨_, _, _, _, hc1⟩ := coerceArgs_keys f R hco hlT hoT
          have hcurTlt : stT.cur < stT.next := hlT.cur
          rcases hc1 with hce | hge <;> omega
        refine .inr ⟨off + st₁.cur, st₁.acc.length, ρl₁, las, ws', hlow1,
          htoTramp.trans hstarCo, fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsupT),
          hlas, hslots, fun tb ρt htb hbp => ?_⟩
        exact Lir.jump_at hF hlb1 hsize1.symm hterm1 hlas htb hbp
      · obtain ⟨c, final, r, hrunFail, hstuck⟩ := hfailCo
        exact .inl ⟨0 + c, final, r, htoTramp.trans hrunFail, hstuck⟩
    · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs f R (R.paramWidths f e.target) e.args hco hlT hoT
      have hCT : Ext C stT := (hg1.trans (grows_close ho1 _)).ext hCE
      obtain ⟨bT, hbT, hbpT, _⟩ := hCT.cur hoT
      rw [hcurT] at hbT
      rw [hparamsT] at hbpT
      obtain ⟨tb0, hres0, htb0⟩ := hH hbT
      obtain ⟨hp0, _, _⟩ := resolveBlock_ok hres0
      have hstep0 := hstep [] tb0 ρl rfl htb0 (by simp [hp0, hbpT, Lir.bindParams])
      rw [hfwdTramp] at hstep0
      have htoTramp : Sem.Star (Lir.semStep lp) s 0
          (Lir.atState mem ctx fn (off + stT.cur) stT.acc.length ρl rest) := by
        rw [hcurT, haccT]
        exact hst.trans (Lir.star_of_step hstep0)
      have hfail := withCoercedArgs_fails (mem := mem) (ctx := ctx) (rest := rest)
        hF hH hwca hCE hlT hoT hsupT words raws hlive hvs hfit
      obtain ⟨c, final, r, hrunFail, hstuck⟩ := hfail
      exact .inl ⟨0 + c, final, r, htoTramp.trans hrunFail, hstuck⟩

/-- Complete an `edgeRaw_run` into target block `ot` at position `0`, binding `tb.params` into
`FusedWords` and `RawWordsW`. -/
theorem edgeRaw_complete {R : LowerRaw.RawTables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame} {low sup fresh0 : Nat} {s : Lir.State}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {e : Cfg.Edge} {pe : PEdge} {le : Lir.Edge}
    (hok : EdgeRawOk C f R e pe fresh0) (hres : resolveEdge f off starts pe = .ok le)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    (hreach : ∃ L pos, low ≤ L ∧
      Sem.Star (Lir.semStep lp) s 0 (Lir.atState mem ctx fn L pos ρl rest) ∧
      (∀ tramp, pe = loc tramp → L < off + tramp) ∧
      ∀ vals tb ρt, Lir.evalArgs ρl le.args = some vals → F.blocks[le.target]? = some tb →
        Lir.bindParams ρl tb.params vals = some ρt →
        Lir.step lp (Lir.atState mem ctx fn L pos ρl rest) =
          .next (Lir.atState mem ctx fn le.target 0 ρt rest) (decide (le.target ≤ L)))
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hsup : sup ≤ fresh0)
    (hlive : ∀ a ∈ e.args, LiveArg Fp a)
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ e.args = some vs)
    {ps : List Nat} (hpw : R.paramWidths f e.target = ps.map (R.varWidth f))
    (hfit : WantsFit (R.paramWidths f e.target) vs)
    (hlen : ps.length = vs.length) (hps : ∀ y ∈ ps, y < sup)
    {ot : Nat} {tb : Lir.Block}
    (ht : starts.get? e.target = some ot) (htb : F.blocks[ot]? = some tb) (htp : tb.params = ps)
    (hback : e.back = true → ot ≤ low) :
    Sem.Fails (Lir.semStep lp) s ∨
      ∃ c ρt, Sem.Star (Lir.semStep lp) s c (Lir.atState mem ctx fn ot 0 ρt rest) ∧
        e.back.toNat ≤ c ∧
        FusedWords addresses (OmitW (R.varWidth f) Fp) sup (Own.bindAll ρ ps vs) ρt ∧
        RawWordsW (R.varWidth f) (Own.bindAll ρ ps vs) ρt := by
  rcases edgeRaw_run hF hH hok hres hreach words raws hsup hlive hvs hfit ht with
    hfail | ⟨L', pos', ρl', las, ws', hlow', hstar, hkeep, hlas, hslots, hstep⟩
  · exact .inl hfail
  · have words' : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl' :=
      words.agree fun lookup _ => hkeep _ (words.dom lookup)
    have raws' : RawWordsW (R.varWidth f) ρ ρl' :=
      raws.agree fun lookup _ => hkeep _ (words.dom lookup)
    rw [hpw] at hslots
    obtain ⟨ρt, hbind, wordsT, rawsT⟩ := slotsW_bindParams words' raws' hslots hlen hps
    have h1 := hstep tb ρt htb (htp ▸ hbind)
    refine .inr ⟨0 + (decide (ot ≤ L')).toNat, ρt, hstar.trans (Lir.star_of_step h1), ?_,
      wordsT, rawsT⟩
    cases hb : e.back
    · simp
    · have := hback hb
      simp only [Bool.toNat_true, Nat.zero_add]
      rw [decide_eq_true (by omega)]
      simp

end IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
