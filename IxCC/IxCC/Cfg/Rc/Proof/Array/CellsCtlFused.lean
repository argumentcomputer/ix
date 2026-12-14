import IxCC.Cfg.Rc.Proof.Array.CellsCtlSwitch
import IxCC.Cfg.Rc.Proof.Array.CellsCompareBounded
import IxCC.Cfg.Rc.Proof.Array.CellsEdgeMono

/-! # Fused comparisons of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A `fusable` block (its last instruction a comparison whose `Bool` only the terminator's switch
reads) whose comparison is not tested with a library entry is lowered by
`Rt.NatCells.fusedEndRaw`: the comparison is not computed by an instruction, the block ends with a
branch on it. Three forms:

* read raw with a wide operand (`wideSide = some left`): `fusedWideRaw` (`fusedWideRaw_star`);
* read raw otherwise: both operands through `toRaw`, then `fusedSwitchRaw` on the raw words;
* tagged: both operands through `toTagged`, then `fusedSwitchRaw` on the tagged words. A tagged
  comparison that needs a tag test is not fused when the comparison has a library entry
  (`blockCodeRaw`), so with the entry present (`entryCmp`) the tagged form compares words of
  which at least one is an immediate.

`CellsCursor.fused_step` simulates the terminator from the point past the comparison: the model
has evaluated it (`FusedDoneCells`), the machine compares and branches. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Src (NatMap)

private theorem run_bind_eq {α β : Type} {m : M α} {k : α → M β} {st st₁ : St} {a : α}
    (h : m.run st = .ok (a, st₁)) : (m >>= k).run st = (k a).run st₁ := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h ⊢
  rw [h]

/-! ## The model's side -/

/-- **In a fused block past its comparison, at heap `H`**: the comparison's operands hold
naturals at `H` (`Own.Plain.evalPrim`), and its result is the switch's register. -/
def FusedDoneCells (R : Rt.NatCells.CellTables) (fd : Cfg.Fun) (block : Cfg.Block)
    (H : Own.Heap true) (source : Cfg.Frame) : Prop :=
  ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') → source.rest = [] →
    ∃ x op va vb v H', block.body = init ++ [.bind x (.fir (.prim op [a, a']))] ∧
      Own.evalArgs source.env [a, a'] = some [va, vb] ∧
      Own.Plain.evalPrim (ownTables R.base) H op [va, vb] = .ok (v, H') ∧
      source.env.get? x = some v

/-- Before the end of the block, `FusedDoneCells` says nothing. -/
theorem FusedDoneCells.of_rest {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {H : Own.Heap true} {source : Cfg.Frame} (h : source.rest ≠ []) :
    FusedDoneCells R fd block H source :=
  fun _ _ _ _ _ hr => absurd hr h

/-- **`FusedDoneCells` from the last instruction**: the block's last instruction binds `y` to the
result `v` of the primitive `op` on operands evaluating to `va`, `vb`. -/
theorem FusedDoneCells.of_last {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {H : Own.Heap true} {source : Cfg.Frame} {y : Nat} {op : Lam.Prim} {b b' : Fir.Arg}
    {va vb v : Own.RVal} {H' : Own.Heap true}
    (last : ∃ pre, block.body = pre ++ [.bind y (.fir (.prim op [b, b']))])
    (operands : Own.evalArgs source.env [b, b'] = some [va, vb])
    (result : Own.Plain.evalPrim (ownTables R.base) H op [va, vb] = .ok (v, H'))
    (value : source.env.get? y = some v) :
    FusedDoneCells R fd block H source := by
  intro init c a a' hf _
  obtain ⟨x0, op0, _, _, hbody0, -⟩ := fusable_some hf
  obtain ⟨pre, hpre⟩ := last
  have hl := congrArg List.getLast? (hbody0.symm.trans hpre)
  simp only [List.getLast?_concat, Option.some.injEq, Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq,
    Fir.Rhs.prim.injEq, List.cons.injEq, and_true] at hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
  exact ⟨_, _, va, vb, v, H', hbody0, operands, result, value⟩

/-- **A comparison has a library entry** when every `Nat` primitive has one (`EntriesCover`). -/
theorem EntriesCover.compareEntry {Sl : Rt.NatCells.NatSlow} {lp : Lir.Program}
    {T : Own.Tables} {ok : Own.Body → Prop} (h : EntriesCover Sl lp T ok) (c : Lir.Cond) :
    (Sl.entry (Rt.NatCells.compareOp c)).isSome = true := by
  obtain ⟨g, hg, -⟩ := h.entry (Rt.NatCells.compareOp c)
    (by cases c <;> simp [Rt.NatCells.compareOp, Rt.NatCells.natPrims])
  simp [hg]

/-- The key of a comparison's `Bool` under the cell model. -/
private theorem fused_key {T : Tables} {H : Own.Heap true} {op : Lam.Prim} {va vb v : Own.RVal}
    {H' : Own.Heap true} {na nb : Nat} {r : Bool}
    (hT : Own.Plain.evalPrim (ownTables T) H op [va, vb] = .ok (v, H'))
    (hns : Own.Plain.natArgsIn H [va, vb] = some [na, nb])
    (hsem : op.sem [na, nb] = some (.bool r))
    {key : Key.CtorKey} {fs : List Own.RVal} (hctor : v.asCtor T.known H = some (key, fs)) :
    (if r then T.known.boolTrue else T.known.boolFalse) = some key := by
  simp only [Own.Plain.evalPrim, hns, hsem] at hT
  have hknown : (ownTables T).known = T.known := rfl
  rw [hknown] at hT
  generalize hko : (if r then T.known.boolTrue else T.known.boolFalse) = ko at hT ⊢
  cases ko with
  | none => cases hT
  | some c =>
    simp only [Own.ctor0Of] at hT
    cases hk : Fir.CtorInfo.ofKey (ownTables T).ctors c with
    | none => simp [hk, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hT
    | some info =>
      simp only [hk] at hT
      split at hT
      · simp only [Sem.Result.ofOption, Sem.Result.map] at hT
        obtain ⟨rfl, -⟩ := hT
        have h0 : (Own.RVal.ctor0 info).asCtor T.known H = some (info.key, []) := rfl
        rw [h0] at hctor
        cases hctor
        have hkey := ofKey_key hk
        rw [hkey]
      · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hT

/-! ## The `Bool` edges -/

theorem boolEdge_ok {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {src : Nat}
    (halts : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src))
    (k : Option Key.CtorKey) (e : Cfg.Edge) (hb : boolEdge alts d k = some e) :
    e.args = [] ∧ e.back = decide (e.target ≤ src) := by
  unfold boolEdge at hb
  cases hf : alts.find? (fun p => k == some p.1) with
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at hb
    subst hb; exact halts p (List.mem_of_find?_eq_some hf)
  | none => simp only [hf, Option.map_none] at hb; exact hd e hb

/-- The lowering of a `Bool` edge without arguments is the direct edge, in both lowerings. -/
theorem boolEdge_cells_run {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (halts : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src))
    (k : Option Key.CtorKey) (st : St) :
    ((boolEdge alts d k).mapM (Rt.NatCells.edgeRaw f R src)).run st =
      .ok ((boolEdge alts d k).map fun e => (⟨.blk e.target, []⟩ : PEdge), st) ∧
    ((boolEdge alts d k).mapM (Lower.edge f R.base src)).run st =
      .ok ((boolEdge alts d k).map fun e => (⟨.blk e.target, []⟩ : PEdge), st) := by
  cases h : boolEdge alts d k with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    obtain ⟨hnil, hback⟩ := boolEdge_ok halts hd k e h
    have h1 := edgeCells_nil_eq (f := f) (R := R) (src := src) hnil hback st
    constructor
    · have h1' := h1.1; simp only [StateT.run] at h1'
      simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
        Except.pure, h1']
    · have h2' := h1.2; simp only [StateT.run] at h2'
      simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
        Except.pure, h2']

/-- **A fused switch over argument-free edges is `Lower.fusedSwitch`.** -/
theorem fusedSwitchCells_nil_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {c : Lir.Cond} {la lb : Lir.Arg}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st : St}
    (halts : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) :
    (Rt.NatCells.fusedSwitchRaw f R src c la lb alts d).run st =
      (Lower.fusedSwitch f R.base src c la lb alts d).run st := by
  have hopt := boolEdge_cells_run (f := f) (R := R) halts hd (st := st)
  unfold Rt.NatCells.fusedSwitchRaw Lower.fusedSwitch
  rw [run_bind_eq (hopt R.base.known.boolTrue).1, run_bind_eq (hopt R.base.known.boolFalse).1,
      run_bind_eq (hopt R.base.known.boolTrue).2, run_bind_eq (hopt R.base.known.boolFalse).2]

/-- The `Bool` edge of `some key` is the edge `Cfg.selectEdge` takes. -/
theorem boolEdge_some (key : Key.CtorKey) (d : Option Cfg.Edge) :
    ∀ alts : List (Key.CtorKey × Cfg.Edge), boolEdge alts d (some key) = Cfg.selectEdge key alts d
  | [] => by simp [boolEdge, Cfg.selectEdge]
  | (k, e) :: alts => by
    have ih := boolEdge_some key d alts
    unfold boolEdge at ih ⊢
    simp only [List.find?_cons, Cfg.selectEdge]
    by_cases hk : k = key
    · subst hk; simp
    · have hne : (some key == some k) = false := by simp [Ne.symm hk]
      simp only [hne]
      rw [ih]
      simp [hk]

/-- **The edge a decided fused switch takes** is the selected one: with the lowered `Bool` edges
direct, the decision `r` whose key `key` selects `e` jumps to `e`'s block. -/
theorem decidedTerm_selected {K : Lam.Known} {alts : List (Key.CtorKey × Cfg.Edge)}
    {d : Option Cfg.Edge} {r : Bool} {key : Key.CtorKey} {e : Cfg.Edge}
    (hkey : (if r then K.boolTrue else K.boolFalse) = some key)
    (hsel : Cfg.selectEdge key alts d = some e) :
    Rt.NatCells.decidedTerm r
      ((boolEdge alts d K.boolTrue).map fun e => (⟨.blk e.target, []⟩ : PEdge))
      ((boolEdge alts d K.boolFalse).map fun e => (⟨.blk e.target, []⟩ : PEdge)) =
      .jump ⟨.blk e.target, []⟩ := by
  have hb : boolEdge alts d (some key) = some e := by rw [boolEdge_some]; exact hsel
  cases r with
  | true =>
    simp only [↓reduceIte] at hkey
    rw [hkey, hb]
    cases boolEdge alts d K.boolFalse <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hkey
    rw [hkey, hb]
    cases boolEdge alts d K.boolTrue <;> rfl

/-! ## Operands -/

private theorem cellWord_natRep_ctl {ok : Own.Body → Prop} {H : Own.Heap true}
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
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

/-- A live operand of the frame holding a natural `n` is a `RawOperand` of `n`. -/
private theorem rawOperand_ctl {f : Fir.FunId} {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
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
    exact ⟨w, hρ, cellWord_natRep_ctl inv hn hcw⟩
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

private theorem evalArgs_two_ctl {ρ : Own.Env} {H : Own.Heap true} {a b : Fir.Arg}
    {va vb : Own.RVal} {ns : List Nat} (hvs : Own.evalArgs ρ [a, b] = some [va, vb])
    (hns : Own.Plain.natArgsIn H [va, vb] = some ns) :
    ∃ na nb, ns = [na, nb] ∧ Own.evalArg ρ a = some va ∧ Own.evalArg ρ b = some vb ∧
      va.natIn H = some na ∧ vb.natIn H = some nb := by
  simp only [Own.evalArgs] at hvs
  cases ha : Own.evalArg ρ a with
  | none => simp [ha] at hvs
  | some va' =>
    cases hb : Own.evalArg ρ b with
    | none => simp [ha, hb] at hvs
    | some vb' =>
      simp only [ha, hb, Option.some.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨rfl, rfl⟩ := hvs
      cases hna : va'.natIn H with
      | none => simp [Own.Plain.natArgsIn, hna] at hns
      | some na =>
        cases hnb : vb'.natIn H with
        | none => simp [Own.Plain.natArgsIn, hna, hnb] at hns
        | some nb =>
          simp only [Own.Plain.natArgsIn, hna, hnb, Option.some.injEq] at hns
          exact ⟨na, nb, hns.symm, rfl, rfl, rfl, rfl⟩

/-- A comparison not read raw reads no raw register. -/
private theorem rawCompare_false_var {R : Rt.NatCells.CellTables} {f : Fir.FunId}
    {a b : Fir.Arg} (h : R.rawCompare f a b = false) :
    ∀ y, (a = .var y ∨ b = .var y) → R.varWidth f y = none := by
  rintro y (rfl | rfl) <;>
  · simp only [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw,
      Bool.or_eq_false_iff] at h
    cases hw : R.varWidth f y with
    | none => rfl
    | some w => simp [hw] at h

/-- An operand the analysis knows to be an immediate, read tagged, denotes a natural below
`2^63`. -/
private theorem known_small {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl : Lir.Env} {a : Fir.Arg} {n : Nat} (hk : R.known f a = true)
    (hop : RawOperand f R mem ρl a n) (htag : ∀ y, a = .var y → R.varWidth f y = none) :
    n < 2 ^ 63 := by
  cases a with
  | var y =>
    have hw := htag y rfl
    simp only [Rt.NatCells.CellTables.known, Rt.NatCells.argKnown, hw] at hk
    exact hop.imm y rfl hw hk
  | lit l =>
    cases l with
    | nat k =>
      simp only [Rt.NatCells.CellTables.known, Rt.NatCells.argKnown, decide_eq_true_eq] at hk
      rw [← hop.lit k rfl]; exact hk
    | str s => simp [Rt.NatCells.CellTables.known, Rt.NatCells.argKnown] at hk
  | erased => simp [Rt.NatCells.CellTables.known, Rt.NatCells.argKnown] at hk

/-- No tag test on two registers leaves none on any two operands. -/
private theorem untested_two_nil {op : Lam.Prim} {ka kb : Bool} (la lb : Lir.Arg)
    (h : Rt.NatCells.untested op [.v 0, .v 0] [ka, kb] = []) :
    Rt.NatCells.untested op [la, lb] [ka, kb] = [] := by
  by_cases hop : op = .natBeq
  · subst hop
    cases ka <;> cases kb <;> cases la <;> cases lb <;> simp_all [Rt.NatCells.untested]
  · have hb : (op == .natBeq) = false := by simpa using hop
    cases ka <;> cases kb <;> cases la <;> cases lb <;> simp_all [Rt.NatCells.untested]

/-- With no tag test on two registers, both are known, or the comparison is `natBeq` and one is. -/
private theorem untested_two_known {op : Lam.Prim} {ka kb : Bool}
    (h : Rt.NatCells.untested op [.v 0, .v 0] [ka, kb] = []) :
    (ka = true ∧ kb = true) ∨ (op = .natBeq ∧ (ka = true ∨ kb = true)) := by
  by_cases hop : op = .natBeq
  · subst hop
    cases ka <;> cases kb <;> simp_all [Rt.NatCells.untested]
  · have hb : (op == .natBeq) = false := by simpa using hop
    cases ka <;> cases kb <;> simp_all [Rt.NatCells.untested]

/-- **A comparison on tagged words**: with both naturals immediates, or `natBeq` with one an
immediate, the machine compare of the words decides as the model does. -/
private theorem taggedCompare_sem {op : Lam.Prim} {c : Lir.Cond}
    (hc : Rt.Lower.compareOf op = some c) {mem : Memory} {na nb : Nat} {wa wb : Word}
    (ha : NatRep mem na wa) (hb : NatRep mem nb wb)
    (hsmall : (na < 2 ^ 63 ∧ nb < 2 ^ 63) ∨ (op = .natBeq ∧ (na < 2 ^ 63 ∨ nb < 2 ^ 63))) :
    op.sem [na, nb] = some (.bool (c.holds .w64 wa wb)) := by
  have imm : ∀ {n w}, NatRep mem n w → n < 2 ^ 63 → natWord n = some w := by
    intro n w h hn
    rcases h with ⟨_, rfl⟩ | ⟨hge, _⟩
    · exact natWord_of_lt hn
    · omega
  have odd : ∀ {n w}, NatRep mem n w → n < 2 ^ 63 → w.toNat % 2 = 1 := by
    intro n w h hn
    rcases h with ⟨_, rfl⟩ | ⟨hge, _⟩
    · rw [UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    · omega
  have even : ∀ {n w}, NatRep mem n w → 2 ^ 63 ≤ n → w.toNat % 2 = 0 := by
    intro n w h hn
    rcases h with ⟨hlt, _⟩ | ⟨_, limbs, hv⟩
    · omega
    · have he := hv.even
      have := and_one_toNat w
      rw [he] at this
      simpa using this.symm
  rcases hsmall with ⟨hna, hnb⟩ | ⟨rfl, hone⟩
  · exact cmp_sem hc (imm ha hna) (imm hb hnb)
  · have hceq : c = .eq := by simpa [Rt.Lower.compareOf] using hc.symm
    subst hceq
    by_cases hna : na < 2 ^ 63 <;> by_cases hnb : nb < 2 ^ 63
    · exact cmp_sem hc (imm ha hna) (imm hb hnb)
    · have hne : wa ≠ wb := fun e => by
        have h1 := odd ha hna; have h2 := even hb (Nat.le_of_not_lt hnb); rw [e] at h1; omega
      have hnn : na ≠ nb := by omega
      simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.holds_eq, hne, hnn]
    · have hne : wa ≠ wb := fun e => by
        have h1 := odd hb hnb; have h2 := even ha (Nat.le_of_not_lt hna); rw [e] at h2; omega
      have hnn : na ≠ nb := by omega
      simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.holds_eq, hne, hnn]
    · omega

/-- `toTagged` of an operand that is no raw register, no literal from `2^63` on, not erased and
no string gives a word. -/
private theorem toTaggedCells_some {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg}
    {st st' : St} {o : Option Lir.Arg} (h : (Rt.NatCells.toTagged f R a).run st = .ok (o, st'))
    (hw : ∀ y, a = .var y → R.varWidth f y = none)
    (hlit : ∀ k, a = .lit (.nat k) → k < 2 ^ 63) (hne : a ≠ .erased)
    (hstr : ∀ s, a ≠ .lit (.str s)) : ∃ la, o = some la := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toTagged, LowerRaw.toTagged, hw y rfl, StateT.run, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.1.symm⟩
  | lit l =>
    cases l with
    | nat k =>
      simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells, natWord_of_lt (hlit k rfl),
        StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm⟩
    | str s => exact absurd rfl (hstr s)
  | erased => exact absurd rfl hne

/-- Two operands coerced to tagged words, each giving one: the coercion gives both. -/
private theorem coerceTagged_two_some {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {a b : Fir.Arg} {st st' : St} {o : Option (List Lir.Arg)}
    (h : (Rt.NatCells.coerceArgs f R [none, none] [a, b]).run st = .ok (o, st'))
    (ha : ∀ {s s' oa}, (Rt.NatCells.toTagged f R a).run s = .ok (oa, s') → ∃ la, oa = some la)
    (hb : ∀ {s s' ob}, (Rt.NatCells.toTagged f R b).run s = .ok (ob, s') → ∃ lb, ob = some lb) :
    ∃ las, o = some las := by
  simp only [Rt.NatCells.coerceArgs, Rt.NatCells.coerceAt, List.headD, List.tail] at h
  obtain ⟨oa, s1, h1, h2⟩ := run_bind h
  obtain ⟨la, rfl⟩ := ha h1
  obtain ⟨o', s', h3, h4⟩ := run_bind h2
  obtain ⟨ob, s'', h5, h6⟩ := run_bind h3
  obtain ⟨lb, rfl⟩ := hb h5
  obtain ⟨o'', s''', h7, h8⟩ := run_bind h6
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h7 h8 h4
  obtain ⟨rfl, rfl⟩ := h7
  obtain ⟨rfl, rfl⟩ := h8
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨_, rfl⟩

private theorem complete_nil_fused_cells
    {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program} {C : List PBlock}
    {fd : Cfg.Fun} {function : Lir.Func} {starts : NatMap Nat}
    {source : Cfg.Frame} {off : Nat} {e : Cfg.Edge} {targetBlock : Cfg.Block}
    {pe : PEdge} {le : Lir.Edge} {mem : X86.Memory} {ctx : Word} {callers : List Lir.Frame}
    {ρl ρl' : Lir.Env} {s : Lir.State} {W : WordDefs.WordDefs} {addresses : AddressMap}
    {S : StaticSet} {bound : Nat}
    (lookup : P.fun? source.fn = some fd) (targetLookup : lp.funcs[source.fn]? = some function)
    (layout : LoweredCells R source.fn fd function starts)
    (start : starts.get? source.blk = some off)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (hargs : e.args = []) (htpNil : targetBlock.params = [])
    (hok : EdgeOk C source.fn R.base e pe) (hback : e.back = decide (e.target ≤ source.blk))
    (hres : resolveEdge source.fn off starts pe = .ok le)
    (hreach : ReachesEdge lp source.fn function mem ctx callers off s le ρl')
    (hkeep : ∀ y < bound, ρl'[y]? = ρl[y]?)
    (env : CellsEnvRel R W fd addresses S bound source ρl) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) s cost (Lir.atState mem ctx source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses S bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv := by
  obtain ⟨ot, _, _, _, hot, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
  obtain ⟨tb, htb, htp⟩ := layout.head targetBlockLookup hot
  have htbParams : tb.params = [] := by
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
  have env' : CellsEnvRel R W fd addresses S bound
      { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env } ρl' :=
    ⟨env.words.agree hkeep, env.raws.agree fun hl _ => hkeep _ (env.words.dom hl), env.imm,
      env.wl⟩
  refine ⟨c0 + (decide (ot ≤ L)).toNat, ρl', ot, ?_, hstar.trans (Lir.star_of_step h1),
    CellsCursor.head lookup targetLookup layout targetBlockLookup hot source.env ρl', env'⟩
  cases hb : e.back with
  | false => simp
  | true =>
    rw [hb] at hback
    have hle : e.target ≤ source.blk := of_decide_eq_true hback.symm
    have hotLe : ot ≤ off := layout.mono hot start hle
    simp only [Bool.toNat_true]
    rw [decide_eq_true (by omega)]; simp

private theorem coerceArgs_two_shape {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {a b : Fir.Arg} {st st' : St} {las : List Lir.Arg}
    (h : (Rt.NatCells.coerceArgs f R ws [a, b]).run st = .ok (some las, st')) :
    ∃ la lb, las = [la, lb] := by
  simp only [Rt.NatCells.coerceArgs] at h
  obtain ⟨oa, s1, -, h2⟩ := run_bind h
  cases oa with
  | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h2
  | some la =>
    obtain ⟨o', s', h3, h4⟩ := run_bind h2
    obtain ⟨ob, s'', -, h6⟩ := run_bind h3
    cases ob with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h6
      obtain ⟨rfl, rfl⟩ := h6
      simp [StateT.run, pure, StateT.pure, Except.pure] at h4
    | some lb =>
      obtain ⟨o'', s''', h7, h8⟩ := run_bind h6
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h7 h8 h4
      obtain ⟨rfl, rfl⟩ := h7
      obtain ⟨rfl, rfl⟩ := h8
      obtain ⟨h4a, rfl⟩ := h4
      exact ⟨la, lb, by simp_all⟩

/-- Two operands read raw, neither wide, each certified below `2^64` where the analysis says so:
both coercions give words, of naturals below `2^64`. -/
private theorem coerceRaw_two {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl : Lir.Env} {a b : Fir.Arg} {na nb : Nat} {st s2 : St} {o : Option (List Lir.Arg)}
    (h : (Rt.NatCells.coerceArgs f R [some .w64, some .w64] [a, b]).run st = .ok (o, s2))
    (ha : RawOperand f R mem ρl a na) (hb : RawOperand f R mem ρl b nb)
    (hae : a ≠ .erased) (hbe : b ≠ .erased) (hside : R.wideSide f a b = none)
    (hba : ∀ y, a = .var y → R.below64 f y = true → na < 2 ^ 64)
    (hbb : ∀ y, b = .var y → R.below64 f y = true → nb < 2 ^ 64) :
    na < 2 ^ 64 ∧ nb < 2 ^ 64 ∧ ∃ la lb s1, (Rt.NatCells.toRaw f R a).run st = .ok (some la, s1) ∧
      (Rt.NatCells.toRaw f R b).run s1 = .ok (some lb, s2) ∧ o = some [la, lb] := by
  obtain ⟨hwa, hwb⟩ := wideSide_none hside
  obtain ⟨oa, s1, h1, hrest⟩ := coerceArgs_w64_two h
  obtain ⟨hna, la, rfl⟩ := toRaw_bounded h1 ha hae hwa hba
  rcases hrest with ⟨h, -⟩ | ⟨la', ob, hla, h2, rfl⟩
  · cases h
  cases hla
  obtain ⟨hnb, lb, rfl⟩ := toRaw_bounded h2 hb hbe hwb hbb
  exact ⟨hna, hnb, la, lb, s1, h1, h2, rfl⟩

private theorem selectEdge_mem_ctl {key : Key.CtorKey} {d : Option Cfg.Edge} {e : Cfg.Edge} :
    ∀ {l : List (Key.CtorKey × Cfg.Edge)}, Cfg.selectEdge key l d = some e →
      (∃ k, (k, e) ∈ l) ∨ d = some e
  | [], h => .inr h
  | (k, e') :: tl, h => by
    simp only [Cfg.selectEdge] at h
    split at h
    · cases h; exact .inl ⟨k, by simp⟩
    · rcases selectEdge_mem_ctl h with ⟨k', hk'⟩ | hde
      · exact .inl ⟨k', List.mem_cons_of_mem _ hk'⟩
      · exact .inr hde

private theorem compareOp_of {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c) :
    Rt.NatCells.compareOp c = op := by
  rcases compareOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-! ## The fused step -/

/-- **The switch step of a fused comparison** (`Rt.NatCells.fusedEndRaw`): the block is
`fusable` with comparison `c` of `a`, `a'`, not tested with a library entry (`fused`; the other
case is `CellsCursor.switch_step`), and the comparison has a library entry (`entryCmp`), so it is
not tested at all. Past the comparison (`FusedDoneCells` at the heap `H` of the slow-edge state
`inv`), the machine compares the operands and takes the edge of the model's decision. A tagged
register certified below `2^64` holds a natural below `2^64` (`hbelow`), and a comparison read
tagged has no literal from `2^63` on (`taggedLits`). The step never stops. -/
theorem CellsCursor.fused_step {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target) (empty : source.rest = [])
    {init : List Cfg.Instr} {c : Lir.Cond} {a a' : Fir.Arg}
    (hf : fusable R.base (useCounts fd) block = some (init, c, a, a'))
    (fused : (Rt.NatCells.fusedTested source.fn R c a a' &&
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = false)
    (entryCmp : (R.slow.entry (Rt.NatCells.compareOp c)).isSome = true)
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hterm : block.term = .switch x alts d)
    (haltsNil : ∀ ke ∈ alts, ke.2.args = []) (hdNil : ∀ e, d = some e → e.args = [])
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (supply : bound ≤ supOf fd)
    {ok : Own.Body → Prop} {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists S)
    (done : FusedDoneCells R fd block H source)
    (hbelow : ∀ y u n, (a = .var y ∨ a' = .var y) → R.below64 source.fn y = true →
      source.env.get? y = some u → u.natIn H = some n → n < 2 ^ 64)
    (taggedLits : R.rawCompare source.fn a a' = false →
      ∀ k, Fir.Arg.lit (.nat k) ∈ [a, a'] → k < 2 ^ 63)
    {v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal} {e : Cfg.Edge}
    (hval : source.env.get? x = some v)
    (hctor : v.asCtor R.base.known H = some (key, fields))
    (hsel : Cfg.selectEdge key alts d = some e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (htpNil : targetBlock.params = [])
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses S bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened,
    fresh, _, fn, label, pos⟩ := cursor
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
  have heOk : e.args = [] ∧ e.back = decide (e.target ≤ source.blk) := by
    rcases selectEdge_mem_ctl hsel with ⟨k, hk⟩ | hde
    · exact haltsOk (k, e) hk
    · exact hdOk e hde
  have finish : ∀ pe le ρl', EdgeOk chunk source.fn R.base e pe →
      resolveEdge source.fn off starts pe = .ok le →
      ReachesEdge lp source.fn function mem context callers off
        (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
        le ρl' →
      (∀ y < bound, ρl'[y]? = target.env[y]?) →
      ∃ cost targetEnv offset,
        e.back.toNat ≤ cost ∧
        Sem.Star (Lir.semStep lp)
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
            callers) cost
          (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
        CellsCursor R P lp
          { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
          { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
        CellsEnvRel R W fd addresses S bound
          { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
          targetEnv :=
    fun pe le ρl' hok hres hreach hkeep => complete_nil_fused_cells lookup targetLookup layout
      start targetBlockLookup heOk.1 htpNil hok heOk.2 hres hreach hkeep env
  have hokE : EdgeOk chunk source.fn R.base e ⟨.blk e.target, []⟩ :=
    .inl ⟨[], by simp [Lower.operandsAt, heOk.1, pure, Except.pure], rfl⟩
  have hnt : Rt.NatCells.fusedTested source.fn R c a a' = false := by
    rw [entryCmp, Bool.and_true] at fused; exact fused
  unfold restActCells at lowering
  simp only [hf, fused, Bool.false_eq_true, ↓reduceIte, List.dropLast_nil,
    Rt.NatCells.instrsRaw, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
    Except.pure] at lowering
  -- The model's side: the comparison `op` of `a`, `a'` evaluated to the scrutinee `v`.
  obtain ⟨x0, op, alts0, d0, hbody, hcmp, hterm0, _, _⟩ := fusable_some hf
  obtain ⟨x1, op1, va, vb, v1, H', hbody1, hevs, hprim, hx1⟩ := done init c a a' hf empty
  rw [hbody] at hbody1
  simp only [List.append_cancel_left_eq, List.cons.injEq, Cfg.Instr.bind.injEq,
    Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq, and_true] at hbody1
  obtain ⟨rfl, rfl⟩ := hbody1
  rw [hterm] at hterm0
  simp only [Cfg.Term.switch.injEq] at hterm0
  obtain ⟨rfl, -, -⟩ := hterm0
  have hv1 : v1 = v := Option.some.inj (hx1.symm.trans hval)
  subst hv1
  have hlive : ∀ arg ∈ [a, a'], LiveArg (Fused R.base fd) arg :=
    liveArgs_of (instr_live (T := R.base) blockLookup hbody.symm)
  cases hns : Own.Plain.natArgsIn H [va, vb] with
  | none => simp [Own.Plain.evalPrim, hns] at hprim
  | some ns =>
  obtain ⟨na, nb, rfl, hva, hvb, hna, hnb⟩ := evalArgs_two_ctl hevs hns
  obtain ⟨ha, hae⟩ := rawOperand_ctl env.words env.raws env.imm himmT inv
    (hlive a (by simp)) hva hna
  obtain ⟨hb, hbe⟩ := rawOperand_ctl env.words env.raws env.imm himmT inv
    (hlive a' (by simp)) hvb hnb
  have hreads : ∀ y, (a = .var y ∨ a' = .var y) → y < state.fresh := by
    rintro y (rfl | rfl)
    · exact Nat.lt_of_lt_of_le (env.words.dom hva) hsup
    · exact Nat.lt_of_lt_of_le (env.words.dom hvb) hsup
  have hkeyOf : ∀ r, op.sem [na, nb] = some (.bool r) →
      (if r then R.base.known.boolTrue else R.base.known.boolFalse) = some key :=
    fun r hsem => fused_key hprim hns hsem hctor
  unfold Rt.NatCells.fusedEndRaw at lowering
  cases hraw : R.rawCompare source.fn a a' with
  | true =>
    cases hside : R.wideSide source.fn a a' with
    | some left =>
      simp only [hraw, hside, hterm, ↓reduceIte] at lowering
      obtain ⟨ρl', r, hsem, hkeep, te, fe, ⟨s1, s2, s3, h1, h2⟩, hreach⟩ :=
        fusedWideRaw_star (ctx := context) (rest := callers) targetLookup held
          (edgeMono_cells _ _ _) hcmp hraw hside lowering extension labeled hreads ha hb
      rw [(boolEdge_cells_run (f := source.fn) (R := R) haltsOk hdOk
        R.base.known.boolTrue s1).1] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [(boolEdge_cells_run (f := source.fn) (R := R) haltsOk hdOk
        R.base.known.boolFalse s1).1] at h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      obtain ⟨le, hres, hreachE⟩ := hreach _ (decidedTerm_selected (hkeyOf r hsem) hsel)
      exact finish _ le ρl' hokE hres
        (ReachesEdge.pre (Sem.Star.refl _) (Nat.le_add_right _ _) hreachE)
        (fun y hy => hkeep y (Nat.lt_of_lt_of_le hy hsup))
    | none =>
      simp only [hraw, hside, hterm, ↓reduceIte] at lowering
      obtain ⟨_, stMid, hwca, hpure⟩ := run_bind lowering
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hpure
      obtain ⟨-, rfl⟩ := hpure
      have hba : ∀ y, a = .var y → R.below64 source.fn y = true → na < 2 ^ 64 :=
        fun y hy hb => hbelow y va na (.inl hy) hb (by subst hy; exact hva) hna
      have hbb : ∀ y, a' = .var y → R.below64 source.fn y = true → nb < 2 ^ 64 :=
        fun y hy hb => hbelow y vb nb (.inr hy) hb (by subst hy; exact hvb) hnb
      rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
      · obtain ⟨hna64, hnb64, la, lb, s1, h1, h2, hlas⟩ :=
          coerceRaw_two hco ha hb hae hbe hside hba hbb
        cases hlas
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨hg1, hl1, ho1⟩ := mono_toRaw_cells source.fn R a h1 labeled opened
        obtain ⟨hg2, hl2, ho2⟩ := mono_toRaw_cells source.fn R a' h2 hl1 ho1
        have hC2 : Ext chunk st₁ := (mono_fusedSwitchCells hk hl2 ho2).ext extension
        have hC1 : Ext chunk s1 := hg2.ext hC2
        obtain ⟨ρ1, hstar1, hkeep1, hla1, hrd1⟩ :=
          (toRaw_star_cells (ctx := context) (rest := callers) targetLookup held h1 hC1 labeled
            opened (fun y hy => hreads y (.inl hy)) ha).1 hna64
        have hb1 : RawOperand source.fn R mem ρ1 a' nb :=
          hb.agree fun y hy => hkeep1 y (hreads y (.inr hy))
        obtain ⟨ρ2, hstar2, hkeep2, hlb2, -⟩ :=
          (toRaw_star_cells (ctx := context) (rest := callers) targetLookup held h2 hC2 hl1 ho1
            (fun y hy => Nat.lt_of_lt_of_le (hreads y (.inr hy)) hg1.fresh) hb1).1 hnb64
        have hla2 : la.eval ρ2 = some (UInt64.ofNat na) := by
          rw [arg_eval_agree hkeep2 hrd1, hla1]
        have hsem := compareOf_sem_ofNat hcmp hna64 hnb64
        rw [fusedSwitchCells_nil_eq haltsOk hdOk] at hk
        obtain ⟨pe, le, hok, -, hres, hreach⟩ := fused_sim (mem := mem) (ctx := context)
          (rest := callers) targetLookup held hk hl2 ho2 (Grows.refl _) extension hla2 hlb2
          (hkeyOf _ hsem) hsel
        exact finish pe le ρ2 hok hres
          (ReachesEdge.pre (hstar1.trans hstar2) (Nat.le_add_right _ _) hreach)
          (fun y hy => by
            have hy0 := Nat.lt_of_lt_of_le hy hsup
            rw [hkeep2 y (Nat.lt_of_lt_of_le hy0 hg1.fresh), hkeep1 y hy0])
      · obtain ⟨-, -, la, lb, s1, -, -, hlas⟩ := coerceRaw_two hco ha hb hae hbe hside hba hbb
        cases hlas
  | false =>
    simp only [hraw, hterm, Bool.false_eq_true, ↓reduceIte] at lowering
    obtain ⟨_, stMid, hwca, hpure⟩ := run_bind lowering
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hpure
    obtain ⟨-, rfl⟩ := hpure
    have htag := rawCompare_false_var hraw
    have hlits := taggedLits hraw
    have hstr : ∀ {arg : Fir.Arg} {u : Own.RVal} {n : Nat}, Own.evalArg source.env arg = some u →
        u.natIn H = some n → ∀ s, arg ≠ .lit (.str s) := by
      rintro arg u n hu hn s rfl
      simp only [Own.evalArg, Option.some.injEq] at hu
      subst hu
      simp [Own.RVal.natIn] at hn
    have hsomeA : ∀ {s s' oa}, (Rt.NatCells.toTagged source.fn R a).run s = .ok (oa, s') →
        ∃ la, oa = some la := fun h => toTaggedCells_some h (fun y hy => htag y (.inl hy))
          (fun k hk => hlits k (by simp [hk])) hae (hstr hva hna)
    have hsomeB : ∀ {s s' ob}, (Rt.NatCells.toTagged source.fn R a').run s = .ok (ob, s') →
        ∃ lb, ob = some lb := fun h => toTaggedCells_some h (fun y hy => htag y (.inr hy))
          (fun k hk => hlits k (by simp [hk])) hbe (hstr hvb hnb)
    rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
    · obtain ⟨la, lb, rfl⟩ := coerceArgs_two_shape hco
      have hts0 : Rt.NatCells.untested (Rt.NatCells.compareOp c) [.v 0, .v 0]
          [R.known source.fn a, R.known source.fn a'] = [] := by
        simpa [Rt.NatCells.fusedTested, hraw] using hnt
      have hts := untested_two_nil la lb hts0
      simp only [hts, Bool.not_false, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells source.fn R _ _ hco labeled opened
      have hC1 : Ext chunk st₁ := (mono_fusedSwitchCells hk hl1 ho1).ext extension
      obtain ⟨ρl', hstar, hkeep, hrel, -⟩ := coerceTagged_star (ctx := context)
        (rest := callers) targetLookup held (by simp) hco hC1 labeled opened hsup env.words
        env.raws hlive hevs hns hlits (by
          intro y u hy hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h
          · rw [htag y (.inl h.symm)] at hw; cases hw
          · rw [htag y (.inr h.symm)] at hw; cases hw)
      have hrep := slowArg_natRep inv hrel hns
      rcases hrep with _ | ⟨⟨wa, hla, hra⟩, _ | ⟨⟨wb, hlb, hrb⟩, _⟩⟩
      have hknown := untested_two_known hts0
      rw [compareOp_of hcmp] at hknown
      have hsa := fun hk => known_small hk ha (fun y hy => htag y (.inl hy))
      have hsb := fun hk => known_small hk hb (fun y hy => htag y (.inr hy))
      have hsem := taggedCompare_sem hcmp hra hrb (by
        rcases hknown with ⟨k1, k2⟩ | ⟨hop, k1 | k2⟩
        · exact .inl ⟨hsa k1, hsb k2⟩
        · exact .inr ⟨hop, .inl (hsa k1)⟩
        · exact .inr ⟨hop, .inr (hsb k2)⟩)
      rw [fusedSwitchCells_nil_eq haltsOk hdOk] at hk
      obtain ⟨pe, le, hok, -, hres, hreach⟩ := fused_sim (mem := mem) (ctx := context)
        (rest := callers) targetLookup held hk hl1 ho1 (Grows.refl _) extension hla hlb
        (hkeyOf _ hsem) hsel
      exact finish pe le ρl' hok hres
        (ReachesEdge.pre hstar (Nat.le_add_right _ _) hreach)
        (fun y hy => hkeep y (Nat.lt_of_lt_of_le hy hsup))
    · obtain ⟨las, hlas⟩ := coerceTagged_two_some hco hsomeA hsomeB
      cases hlas

end IxCC.Cfg.Rc.Proof.Array.Cells
