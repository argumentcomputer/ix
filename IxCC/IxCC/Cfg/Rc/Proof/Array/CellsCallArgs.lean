import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.CellsCallFit
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsConsumed

/-! # The operands of a call under the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

* `cells_call_argsFit`: `ArgsFit` of a call's operands, position by position, from the callee's
  parameter shapes kept raw (`keepsRaw`), word-defined parameters receiving words, and the
  word-boxing check for raw `.w64` operands at tagged positions;
* `cells_paramWord`: a word-defined parameter receives a word (`CallArgsOk` and the caller's
  `FrameWL`);
* `consumed_params`: the consumed function's parameters are the source function's. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW

/-! ## Lookups -/

theorem ownEvalArgs_get {ρ : Own.Env} :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal}, Own.evalArgs ρ as = some vs →
      ∀ {i : Nat} {a : Fir.Arg} {v : Own.RVal}, as[i]? = some a → vs[i]? = some v →
        Own.evalArg ρ a = some v
  | [], _, _, i, _, _, ha, _ => by simp at ha
  | a :: as, vs, hev, i, a', v, ha, hv => by
    cases ha0 : Own.evalArg ρ a with
    | none => simp [Own.evalArgs, ha0] at hev
    | some v0 =>
      cases has : Own.evalArgs ρ as with
      | none => simp [Own.evalArgs, ha0, has] at hev
      | some vs' =>
        have e : v0 :: vs' = vs := by simpa [Own.evalArgs, ha0, has] using hev
        subst e
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv
          subst ha hv; exact ha0
        | succ i => exact ownEvalArgs_get has (by simpa using ha) (by simpa using hv)

theorem firEvalArgs_get {ρ : Fir.Env} :
    ∀ {as : List Fir.Arg} {ws : List Fir.Val}, Fir.evalArgs ρ as = some ws →
      ∀ {i : Nat} {a : Fir.Arg} {w : Fir.Val}, as[i]? = some a → ws[i]? = some w →
        a.eval ρ = some w
  | [], _, _, i, _, _, ha, _ => by simp at ha
  | a :: as, ws, hev, i, a', w, ha, hw => by
    cases ha0 : Fir.Arg.eval ρ a with
    | none => simp [Fir.evalArgs, ha0] at hev
    | some w0 =>
      cases has : Fir.evalArgs ρ as with
      | none => simp [Fir.evalArgs, ha0, has] at hev
      | some ws' =>
        have e : w0 :: ws' = ws := by simpa [Fir.evalArgs, ha0, has] using hev
        subst e
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hw
          subst ha hw; exact ha0
        | succ i => exact firEvalArgs_get has (by simpa using ha) (by simpa using hw)

theorem valsOk_get {cert : Fir.Shape.ShapeCert} {enc : Fir.Shape.ArrEnc} :
    ∀ {σs : List Shape.Shape} {ws : List Fir.Val}, Fir.Shape.ValsOk cert enc σs ws →
      ∀ {i : Nat} {σ : Shape.Shape} {w : Fir.Val}, σs[i]? = some σ → ws[i]? = some w →
        Fir.Shape.ValOk cert enc σ w
  | _, _, .nil, i, _, _, hσ, _ => by simp at hσ
  | _, _, .cons h t, i, σ, w, hσ, hw => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hw
      subst hσ hw; exact h
    | succ i => exact valsOk_get t (by simpa using hσ) (by simpa using hw)

/-! ## Tables and parameters -/

/-- Consuming a function keeps its parameters. -/
theorem consumeFunction_params {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {fd act : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeFunction P l L f fd uniqSets allowReuse natCells = .ok act) :
    act.params = fd.params := by
  unfold ArrayNative.consumeFunction at h
  cases hbs : fd.blocks.mapM (fun b => do
      let body ← b.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells)
      pure { b with body }) with
  | error e => rw [hbs] at h; cases h
  | ok blocks =>
    rw [hbs] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst act
    obtain ⟨hlen, each⟩ := Rt.Proof.except_mapM hbs
    unfold Cfg.Fun.params
    simp only [List.head?_eq_getElem?]
    cases h0 : fd.blocks[0]? with
    | none =>
      have hn : blocks[0]? = none := by
        rw [List.getElem?_eq_none_iff] at h0 ⊢
        omega
      rw [hn]
    | some b0 =>
      obtain ⟨y, hy, hy0⟩ := each h0
      rw [hy0]
      cases hm : b0.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells) with
      | error e => rw [hm] at hy; cases hy
      | ok body =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hy
        subst hy
        rfl

/-- **The consumed function's parameters are the source function's.** -/
theorem consumed_params {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {g : Nat} {gsrc : Fir.Fun} {gd : Cfg.Fun} (hg : F.fun? g = some gsrc)
    (hgd : (consumed P pairs).fun? g = some gd) :
    gd.params = gsrc.params.map Prod.fst := by
  obtain ⟨orig, horig, hcf⟩ := consumeAll_fun adm.consuming hgd
  obtain ⟨body, hrange, hbody, -⟩ := checked_body_shape adm.scopedProgram hg
  obtain ⟨fd, block, hfd, hblk, hps, -⟩ := checked_entry_blockN adm.scopedProgram hrange hg hbody
  rw [horig] at hfd
  cases hfd
  rw [consumeFunction_params hcf]
  unfold Cfg.Fun.params
  rw [List.head?_eq_getElem?, hblk]
  exact hps

/-! ## Operands -/

/-- **A word-defined parameter receives a word**: `CallArgsOk` makes its operand a word source of
the caller, whose word-defined registers hold words (`hwl`). -/
theorem cells_paramWord {P' : Cfg.Program} {W : WordDefs.WordDefs} {src g : Nat}
    {gd : Cfg.Fun} {args : List Fir.Arg} {vs : List Own.RVal} {ρ : Own.Env}
    (hcall : NatCells.WordLits.CallArgsOk P' W src g args) (hgd : P'.fun? g = some gd)
    (hvs : Own.evalArgs ρ args = some vs)
    (hwl : ∀ y v, W.mem src y = true → ρ.get? y = some v → NatCells.WordLits.IsWord v) :
    ∀ (i : Nat) p v, gd.params[i]? = some p → vs[i]? = some v → W.mem g p = true →
      NatCells.WordLits.IsWord v := by
  intro i p v hp hv hm
  have hlen := Own.evalArgs_length ρ hvs
  have hi : i < args.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
  have hev := ownEvalArgs_get hvs ha hv
  have hw := hcall gd hgd p a (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, ha⟩)) hm
  cases a with
  | var y => exact hwl y v hw hev
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at hev
      subst hev
      simp only [WordDefs.wordArg, decide_eq_true_eq] at hw
      exact ⟨n, hw, rfl⟩
    | str _ => simp [WordDefs.wordArg] at hw
  | erased => simp [WordDefs.wordArg] at hw

/-- **`ArgsFit` of a call's operands**, from: the callee's parameter widths (`hpw`, over its
parameters `ps`), each parameter's certified shape `σg p` holding its logical argument, `keepsRaw`
at the raw parameters, words at the word-defined ones; and for an operand register `y` of the
caller kept raw at `.w64`, `keepsRaw` at its shape `σf y` and the word-boxing check. -/
theorem cells_call_argsFit {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {src g : Nat} {ps : List Nat}
    {vw : Nat → Option Src.Width} {σf σg : Nat → Shape.Shape} {args : List Fir.Arg}
    {vs : List Own.RVal} {logical : List Fir.Val} {ρ : Own.Env}
    (hpw : R.paramWidths g 0 = ps.map vw) (hlen : args.length = ps.length)
    (hvs : Own.evalArgs ρ args = some vs) (hden : Sem.Forall2 (Own.Proof.Den H) vs logical)
    (hparam : ∀ (i : Nat) p w, ps[i]? = some p → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σg p) w)
    (hkeepG : ∀ p sw, vw p = some sw → NatCells.keepsRaw sw (σg p) (W.mem g p) = true)
    (hword : ∀ (i : Nat) p v, ps[i]? = some p → vs[i]? = some v → W.mem g p = true →
      NatCells.WordLits.IsWord v)
    (hkeepF : ∀ y, R.varWidth src y = some .w64 →
      NatCells.keepsRaw .w64 (σf y) (W.mem src y) = true)
    (hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σf y) w)
    (hbox : NatCells.TaggedArgsOk W src (R.paramWidths g 0) args) :
    ArgsFit R src (R.paramWidths g 0) args vs := by
  have hlv : args.length = vs.length := (Own.evalArgs_length ρ hvs).symm
  refine argsFit_of_get hlv fun i a v ha hv => ?_
  obtain ⟨w, hw, hd⟩ := hden.get hv
  have hi : i < ps.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨p, hp⟩ : ∃ p, ps[i]? = some p := ⟨_, List.getElem?_eq_getElem hi⟩
  have hpos : (R.paramWidths g 0)[i]? = some (vw p) := by
    rw [hpw, List.getElem?_map, hp]; rfl
  have hget : (R.paramWidths g 0).getD i none = vw p := by
    rw [List.getD_eq_getElem?_getD, hpos]; rfl
  rw [hget]
  cases hvw : vw p with
  | some sw =>
    obtain ⟨n, hn, hlt, -⟩ := rawFit (hkeepG p sw hvw) hd (hparam i p w hp hw) (hword i p v hp hv)
    exact ⟨n, hn, hlt⟩
  | none =>
    intro y hy hy64 n hn
    subst hy hn
    have hmem : ((none : Option Src.Width), Fir.Arg.var y) ∈ (R.paramWidths g 0).zip args :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨by rw [hpos, hvw], ha⟩)
    have hwf : W.mem src y = false := by
      cases h : W.mem src y with
      | false => rfl
      | true => exact absurd (⟨y, rfl, h⟩ : NatCells.WordOperand W src (.var y)) (hbox _ _ hmem rfl)
    have hk := hkeepF y hy64
    rw [hwf] at hk
    obtain ⟨m, hm, -, h63⟩ := rawFit hk hd (hvar i y w ha hw) (fun h => by cases h)
    simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
    subst hm
    exact h63 rfl

end IxCC.Cfg.Rc.Proof.Array.Cells
