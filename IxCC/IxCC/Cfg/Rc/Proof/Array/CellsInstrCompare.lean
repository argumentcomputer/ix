import IxCC.Cfg.Rc.Proof.Array.CellsInstrTagged
import IxCC.Cfg.Rc.Proof.Array.CellsCompareRaw

/-! # A comparison read raw by `Rt.NatCells.instrRaw` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`x := op [a, b]` for a comparison `op` that `compareReadsRaw` reads raw (`rawCompare`):

* (A) `wideSide = some left`: one operand is wide and the other raw; `compareWide` decides
  the comparison from the raw side alone, or selects on the raw words;
* (B) `wideSide = none`: both operands are coerced raw (`toRaw`) and `x` is assigned the select.

From `CellsEnvRel` and the `SlowHeap` state of the heap `H`, the operands are `RawOperand`s
(`rawOperand_of_rel`), the run reaches its end with the memory unchanged, the model's heap is `H`
again, and the register relation holds with `x` bound to the model's decision. In (B) a tagged
register certified below `2^64` (`CellTables.below64`) must hold a natural below `2^64`
(`hbelow`). -/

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

/-! ## Operands from the register relation -/

/-- The word of a value holding a natural, on a `SlowHeap` state, represents the natural. -/
theorem cellWord_natRep_natIn {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    {v : Own.RVal} {n : Nat} {w : Word} (hn : v.natIn H = some n)
    (hcw : CellWord addresses S v w) : NatRep mem n w := by
  rcases hcw with hvw | ⟨k, rfl, hge, hs⟩
  · rcases Rt.Rc.Array.natIn_word inv.ready hvw hn with hsmall |
        ⟨l, refs, slot, cap, limbs, -, -, -, -, -, hwq, hleaf⟩
    · exact .inl hsmall
    · have hge := hleaf.ge
      unfold Own.natCellMin at hge
      exact .inr ⟨hge, limbs, hwq ▸ NatLeafCell.view hleaf⟩
  · simp only [Own.RVal.natIn, Option.some.injEq] at hn
    subst hn
    obtain ⟨limbs, hc⟩ := inv.statics w k hs
    unfold Own.natCellMin at hge
    exact .inr ⟨hge, limbs, hc.view⟩

/-- **An operand of the frame as `toRaw` expects it.** A live operand holding a natural `n` in
the model is a `RawOperand` of `n` and is not erased. -/
theorem rawOperand_of_rel {f : Fir.FunId} {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses S (OmitW (R.varWidth f) (Rt.Proof.Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    {a : Fir.Arg} (hlive : LiveArg (Rt.Proof.Fused R.base fd) a) {v : Own.RVal} {n : Nat}
    (hv : Own.evalArg ρ a = some v) (hn : v.natIn H = some n) :
    RawOperand f R mem ρl a n ∧ a ≠ .erased := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro y w rfl hw
    obtain ⟨word, hρ, hrv⟩ := raws.word hv hw
    obtain ⟨k, rfl, hk, rfl⟩ := hrv.lit
    simp only [Own.RVal.natIn, Option.some.injEq] at hn
    subst hn
    exact ⟨hk, hρ⟩
  · rintro y rfl hw
    have hD : ¬ OmitW (R.varWidth f) (Rt.Proof.Fused R.base fd) y := by
      rintro (h | h)
      · exact hlive y rfl h
      · simp [hw] at h
    obtain ⟨w, hcw, hρ⟩ := words.word hv hD
    exact ⟨w, hρ, cellWord_natRep_natIn inv hn hcw⟩
  · rintro y rfl - hi
    rw [himmT] at hi
    exact (ImmVal.nat (himm y v hi hv) hn).1
  · rintro m rfl
    simp only [Own.evalArg, Option.some.injEq] at hv
    subst hv
    simpa [Own.RVal.natIn] using hn
  · rintro rfl
    simp only [Own.evalArg, Option.some.injEq] at hv
    subst hv
    simp [Own.RVal.natIn] at hn

/-- Two operands holding naturals. -/
theorem evalArgs_two {ρ : Own.Env} {H : Own.Heap true} {a b : Fir.Arg} {vs : List Own.RVal}
    {ns : List Nat} (hvs : Own.evalArgs ρ [a, b] = some vs)
    (hns : Own.Plain.natArgsIn H vs = some ns) :
    ∃ va vb na nb, vs = [va, vb] ∧ ns = [na, nb] ∧ Own.evalArg ρ a = some va ∧
      Own.evalArg ρ b = some vb ∧ va.natIn H = some na ∧ vb.natIn H = some nb := by
  simp only [Own.evalArgs] at hvs
  cases ha : Own.evalArg ρ a with
  | none => simp [ha] at hvs
  | some va =>
    cases hb : Own.evalArg ρ b with
    | none => simp [ha, hb] at hvs
    | some vb =>
      simp only [ha, hb, Option.some.injEq] at hvs
      subst hvs
      cases hna : va.natIn H with
      | none => simp [Own.Plain.natArgsIn, hna] at hns
      | some na =>
        cases hnb : vb.natIn H with
        | none => simp [Own.Plain.natArgsIn, hna, hnb] at hns
        | some nb =>
          simp only [Own.Plain.natArgsIn, hna, hnb, Option.some.injEq] at hns
          exact ⟨va, vb, na, nb, rfl, hns.symm, rfl, rfl, hna, hnb⟩

/-- A register operand of the model's environment is below the bound. -/
theorem reads_of_words {addresses : AddressMap} {S : StaticSet} {D : Nat → Prop} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env} (words : CellWords addresses S D bound ρ ρl) {a b : Fir.Arg}
    {va vb : Own.RVal} (ha : Own.evalArg ρ a = some va) (hb : Own.evalArg ρ b = some vb) :
    ∀ y, (a = .var y ∨ b = .var y) → y < bound := by
  rintro y (rfl | rfl)
  · exact words.dom ha
  · exact words.dom hb

/-- `instrRaw` of a comparison read raw with a wide side. -/
theorem instrRaw_cmpWide_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {a b : Fir.Arg} {c : Lir.Cond} {left : Bool} (hc : compareOf op = some c)
    (hraw : R.rawCompare f a b = true) (hside : R.wideSide f a b = some left) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b]))) =
      Rt.NatCells.compareWide f R x c a b left := by
  cases op <;> simp [compareOf] at hc <;>
    simp only [Rt.NatCells.instrRaw, compareOf, hraw, hside, ↓reduceIte] <;> rw [hc]

/-! ## The instruction -/

/-- **(A)/(B): a comparison read raw.** The run of `x := op [a, b]` reaches its end with the
memory unchanged, the model's heap `H` kept, the register relation with `x` bound to the model's
decision, and every register below `st.fresh` other than `x` kept. -/
theorem instrRaw_cmpRaw_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {a b : Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op [a, b])) ∈ blk.body)
    {cnd : Lir.Cond} (hc : compareOf op = some cnd) (hraw : R.rawCompare f a b = true)
    (hxw : R.varWidth f x = none) {st st' : St} {okr : Bool}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b])))).run st =
      .ok (okr, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hT : BoolsOk R.base) {te ee : Word} (hte : R.base.bools = some (te, ee))
    {ok : Own.Body → Prop}
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a' ∈ [a, b], LiveArg (Rt.Proof.Fused R.base fd) a')
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op [a, b]) = .ok (v, H'))
    (hbelow : ∀ y u k, (a = .var y ∨ b = .var y) → R.below64 f y = true →
      fr.env.get? y = some u → u.natIn H = some k → k < 2 ^ 64)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    okr = true ∧ ∃ ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses mem (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump limit regionBytes slots lists S ∧
      (∀ rs, CellsEnvRel R W fd addresses S bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      ∃ w, ρl'[x]? = some w ∧ CellWord addresses S v w := by
  subst hfn
  have hop := isNatPrim_of_compareOf_some hc
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  obtain ⟨va, vb, na, nb, rfl, rfl, hva, hvb, hna, hnb⟩ := evalArgs_two hvs hns
  obtain ⟨ha, hae⟩ := rawOperand_of_rel rel.words rel.raws rel.imm himmT inv
    (hlive a (by simp)) hva hna
  obtain ⟨hbo, hbe⟩ := rawOperand_of_rel rel.words rel.raws rel.imm himmT inv
    (hlive b (by simp)) hvb hnb
  have hreads : ∀ y, (a = .var y ∨ b = .var y) → y < st.fresh := fun y hy =>
    Nat.lt_of_lt_of_le (reads_of_words rel.words hva hvb y hy) hsup
  -- the run: a select on raw words, or the decision of the wide side
  have hcore : okr = true ∧ ∃ ρl' r cl, op.sem [na, nb] = some (.bool r) ∧
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cl
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (if r then te else ee) ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
    cases hside : R.wideSide fr.fn a b with
    | some left =>
      rw [instrRaw_cmpWide_eq hc hraw hside] at hrun
      exact compareWide_star hF hH hc hraw hside hte hrun hC hl ho hreads ha hbo
    | none =>
      obtain ⟨hok, ρl', r, hs, hstar, hxr, hkeep⟩ := compareRaw_star hF hH hc hraw hside hte
        hrun hC hl ho hreads ha hbo hae hbe
        (fun y hy hbl => hbelow y va na (.inl hy) hbl (by subst hy; exact hva) hna)
        (fun y hy hbl => hbelow y vb nb (.inr hy) hbl (by subst hy; exact hvb) hnb)
      exact ⟨hok, ρl', r, 0, hs, hstar, hxr, hkeep⟩
  obtain ⟨hok, ρl', r, cl, hs, hstar, hxr, hkeep⟩ := hcore
  rw [hs] at hsem
  cases hsem
  obtain ⟨hHH, hvw⟩ := evalPrim_decision_word hT hte hns hs hep addresses
  obtain ⟨⟨info, rfl⟩, -⟩ := evalPrim_bool hep hns hs
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd)
      (fr.env.insert x (.ctor0 info)) :=
    immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hb hi
      (fun _ => ⟨_, _, hvs, hep⟩)
  have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord (.ctor0 info) := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  have hext : (fun k => ext k + Own.Rc.refsIn k [.ctor0 info]) = ext :=
    funext fun k => by simp [Own.Rc.refsIn]
  refine ⟨hok, ρl', cl, hstar, by rw [hHH, hext]; exact SlowStep.refl inv,
    fun rs => rel.insert hx hxw hxr (.inl hvw)
      (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
      (fun _ _ h => h) himm' hwl rs,
    hkeep, _, hxr, .inl hvw⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
