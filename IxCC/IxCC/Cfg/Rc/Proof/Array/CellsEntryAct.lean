import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.CellsConsumed
import IxCC.Cfg.Rc.Proof.Physical.EntryActivation

/-! # The activation at a user function's entry (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The pieces of `EntryActivationSpec` that are not read off the program gate:

* `CellsCursor.enter`: entering a function laid out by the cell lowering reaches the head of
  block 0 with its parameters bound (through the entry jump when block 0 has predecessors);
* `paramWord_of_cellSlots`: argument words at the callee's parameter widths (`CellSlots`) are
  the `ParamWord`s `CellsEnvRel.bindParams` binds;
* `immVarsOf_param`: when every register of a function is defined once (block parameters
  included), no parameter is an immediate-known register;
* `cellsShape_entry`: the shape state of a body entered with arguments of its parameter shapes;
* `library_false_of_user`: a function of the program's side is not a library function. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower
open IxCC.Rt.Rc.Procs (AddressMap)
open IxCC.Lir (Word)
open IxCC.Src (NatMap)
open IxCC.Own.Plain (Ctx)

/-! ## Entering the lowered function -/

/-- **`CellsCursor.enter`**: entering a function the cell lowering laid out binds block 0's
parameters (directly when block 0 is the function's first block, else through the forward
entry jump) and reaches block 0's head at no cost. -/
theorem CellsCursor.enter {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {f : Nat} {fd : Cfg.Fun} {block : Cfg.Block} {function : Lir.Func}
    {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredCells R f fd function starts) (blockLookup : fd.blocks[0]? = some block)
    (sourceEnv : Own.Env) (words : List Word) (arity : words.length = block.params.length)
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame)
    (hguard : ∀ pa pb env,
      starts.get? 0 ≠ some 0 →
      function.blocks[0]? = some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ } →
      Lir.bindParams {} function.params words = some env →
      ∃ wa wb, env[pa]? = some wa ∧ env[pb]? = some wb ∧ wa ≠ wb)
    (hloopGuard : LoopGuardAt fd function block starts →
      ∀ prefixLen, words.length = prefixLen + 2 →
        ∃ wa wb, words[prefixLen]? = some wa ∧ words[prefixLen + 1]? = some wb ∧ wa ≠ wb) :
    ∃ callee prior targetEnv offset,
      Lir.enter lp f words = some callee ∧
      Lir.bindParams prior (block.params.map Prod.fst) words = some targetEnv ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := callee :: callers } 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      CellsCursor R P lp { fn := f, blk := 0, rest := block.body, env := sourceEnv }
        { fn := f, label := offset, pos := 0, env := targetEnv } := by
  by_cases hlg : LoopGuardAt fd function block starts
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
      PtrEq.bindParams_getElem?_of_nodup hgpNd binding1 hga hwa
    have hgbEnv : guardEnv[gb]? = some wb :=
      PtrEq.bindParams_getElem?_of_nodup hgpNd binding1 hgb hwb
    have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
      simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
    rcases layout.head blockLookup hstart0 with ⟨tb1, htb1, htp1⟩ | ⟨_, _, _, tb3, htb3, htp3⟩
    · exact absurd hlg (not_loopGuardAt_of_head1 blockLookup htb1 htp1)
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
        CellsCursor.head_loop sourceLookup targetLookup layout blockLookup hlg sourceEnv targetEnv⟩
  · obtain ⟨offset, start, entry⟩ := layout.entry blockLookup
    rcases entry with ⟨merged, rfl, params⟩ |
      ⟨merged, firstBlock, positive, distinct, _, paramsLength⟩ |
      ⟨pa, pb, brBlock, ⟨merged, rfl, params⟩ | ⟨merged, jmpBlock, gt2, distinct, _, paramsLength⟩⟩ |
      hloop
    · obtain ⟨targetEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [params]; simpa using arity.symm)
      have entered : Lir.enter lp f words =
          some { fn := f, label := 0, pos := 0, env := targetEnv } := by
        simp [Lir.enter, targetLookup, binding]
      refine ⟨_, {}, targetEnv, 0, entered, ?_, .refl _, ?_⟩
      · rw [params] at binding; exact binding
      · exact CellsCursor.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
          sourceEnv targetEnv
    · obtain ⟨initialEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [paramsLength, arity])
      have entered : Lir.enter lp f words =
          some { fn := f, label := 0, pos := 0, env := initialEnv } := by
        simp [Lir.enter, targetLookup, binding]
      rcases layout.head blockLookup start with ⟨targetBlock, targetBlockLookup, targetParams⟩ | hloop
      · have parameters : targetBlock.params = block.params.map Prod.fst := by
          rw [targetParams]; simp [headParams, merged]
        obtain ⟨targetEnv, targetBinding⟩ := bindParams_some initialEnv
          (ps := block.params.map Prod.fst) (ws := words) (by simpa using arity.symm)
        have step := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := initialEnv) (e := { target := offset, args := function.params.map .v })
          (vals := words) (ρ' := targetEnv) targetLookup firstBlock rfl rfl
          (evalArgs_bindParams distinct binding) targetBlockLookup
          (by rw [parameters]; exact targetBinding)
        have forward : decide (offset ≤ 0) = false := by simp; omega
        rw [forward] at step
        exact ⟨_, initialEnv, targetEnv, offset, entered, targetBinding, Lir.star_of_step step,
          CellsCursor.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
            sourceEnv targetEnv⟩
      · exact absurd hloop.2.2.1 hlg
    · -- Guarded entry, merged = true: Block 0 branches `wa ≠ wb` to Block 2 at cost 0
      obtain ⟨targetEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [params]; simpa using arity.symm)
      have entered : Lir.enter lp f words =
          some { fn := f, label := 0, pos := 0, env := targetEnv } := by
        simp [Lir.enter, targetLookup, binding]
      obtain ⟨wa, wb, hwa, hwb, hne⟩ := hguard pa pb targetEnv (by rw [start]; decide) brBlock binding
      rcases layout.head blockLookup start with ⟨targetBlock, targetBlockLookup, targetParams⟩ | hloop
      · have hparamsNil : targetBlock.params = [] := by
          rw [targetParams]; simp [headParams, merged]
        have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
          simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
        have step := Lir.br_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (fn := f) (L := 0) (pos := 0) (ρ := targetEnv) (c := .eq) (w := .w64)
          (a := .v pa) (b := .v pb) (t := ⟨1, []⟩) (f := ⟨2, []⟩) (e := ⟨2, []⟩)
          (va := wa) (vb := wb) (vals := []) (ρ' := targetEnv)
          targetLookup brBlock rfl rfl (by simp [Lir.Arg.eval, hwa]) (by simp [Lir.Arg.eval, hwb])
          (by simp [hcond]) (by simp [Lir.evalArgs]) targetBlockLookup
          (by simp [hparamsNil, Lir.bindParams])
        have fwd : decide (2 ≤ 0) = false := rfl
        rw [fwd] at step
        refine ⟨_, {}, targetEnv, 2, entered, ?_, Lir.star_of_step (by simpa [Lir.atState] using step), ?_⟩
        · rw [params] at binding; exact binding
        · exact CellsCursor.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
            sourceEnv targetEnv
      · exact absurd hloop.2.2.1 hlg
    · -- Guarded entry, merged = false: Block 0 branches `wa ≠ wb` to Block 2, then forward jump to offset
      obtain ⟨initialEnv, binding⟩ := bindParams_some ({} : Lir.Env)
        (ps := function.params) (ws := words) (by rw [paramsLength, arity])
      have entered : Lir.enter lp f words =
          some { fn := f, label := 0, pos := 0, env := initialEnv } := by
        simp [Lir.enter, targetLookup, binding]
      obtain ⟨wa, wb, hwa, hwb, hne⟩ :=
        hguard pa pb initialEnv (by rw [start]; intro h; cases h; omega) brBlock binding
      have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
        simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
      have step1 := Lir.br_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
        (fn := f) (L := 0) (pos := 0) (ρ := initialEnv) (c := .eq) (w := .w64)
        (a := .v pa) (b := .v pb) (t := ⟨1, []⟩) (f := ⟨2, []⟩) (e := ⟨2, []⟩)
        (va := wa) (vb := wb) (vals := []) (ρ' := initialEnv)
        targetLookup brBlock rfl rfl (by simp [Lir.Arg.eval, hwa]) (by simp [Lir.Arg.eval, hwb])
        (by simp [hcond]) (by simp [Lir.evalArgs]) jmpBlock (by simp [Lir.bindParams])
      have fwd1 : decide (2 ≤ 0) = false := rfl
      rw [fwd1] at step1
      have hstep1 : Sem.Star (Lir.semStep lp)
          { mem, ctx := context, stack := { fn := f, label := 0, pos := 0, env := initialEnv } :: callers }
          0 (Lir.atState mem context f 2 0 initialEnv callers) :=
        Lir.star_of_step (by simpa [Lir.atState] using step1)
      rcases layout.head blockLookup start with ⟨targetBlock, targetBlockLookup, targetParams⟩ | hloop
      · have parameters : targetBlock.params = block.params.map Prod.fst := by
          rw [targetParams]; simp [headParams, merged]
        obtain ⟨targetEnv, targetBinding⟩ := bindParams_some initialEnv
          (ps := block.params.map Prod.fst) (ws := words) (by simpa using arity.symm)
        have step2 := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (L := 2) (pos := 0) (ρ := initialEnv) (e := { target := offset, args := function.params.map .v })
          (vals := words) (ρ' := targetEnv) targetLookup jmpBlock rfl rfl
          (evalArgs_bindParams distinct binding) targetBlockLookup
          (by rw [parameters]; exact targetBinding)
        have forward : decide (offset ≤ 2) = false := by simp; omega
        rw [forward] at step2
        have hstep2 : Sem.Star (Lir.semStep lp)
            (Lir.atState mem context f 2 0 initialEnv callers) 0
            (Lir.atState mem context f offset 0 targetEnv callers) := by
          simpa using Lir.star_of_step step2
        exact ⟨_, initialEnv, targetEnv, offset, entered, targetBinding, hstep1.trans hstep2,
          CellsCursor.head sourceLookup targetLookup layout blockLookup start (fun _ => hlg)
            sourceEnv targetEnv⟩
      · exact absurd hloop.2.2.1 hlg
    · exact absurd hloop hlg

/-! ## The parameters' words -/

/-- `CellSlots` by position: the `i`-th value and word are related at the `i`-th width. -/
theorem CellSlots.get {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {wds : List Word},
      CellSlots addresses ws vs wds →
      ∀ {i : Nat} {v : Own.RVal} {u : Word}, vs[i]? = some v → wds[i]? = some u →
        CellSlot addresses (ws.getD i none) v u := by
  intro ws vs wds h
  induction h with
  | nil => intro i v u hv _; simp at hv
  | @cons ws v0 vs w0 wds h0 _ ih =>
    intro i v u hv hu
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hu
      subst hv hu
      cases ws <;> simpa using h0
    | succ i =>
      have := ih (i := i) (by simpa using hv) (by simpa using hu)
      cases ws <;> simpa using this

/-- **Argument words at the parameter widths are parameter words**: a word at a tagged position
is the cell word of its value, a word at a raw position of width `sw` its raw word. -/
theorem paramWord_of_cellSlots {R : Rt.NatCells.CellTables} {addresses : AddressMap}
    {fd : Cfg.Fun} {f : Nat} {ps : List Nat} {values : List Own.RVal}
    {words : List Word} (hslots : CellSlots addresses (R.paramWidths f 0) values words)
    (hpw : R.paramWidths f 0 = ps.map (R.varWidth f)) :
    ∀ (i : Nat) x v u, ps[i]? = some x → values[i]? = some v → words[i]? = some u →
      ParamWord addresses (OmitW (R.varWidth f) (Rt.Proof.Fused R.base fd)) (R.varWidth f)
        x v u := by
  intro i x v u hx hv hu
  have hs := hslots.get hv hu
  rw [hpw] at hs
  have hget : (ps.map (R.varWidth f)).getD i none = R.varWidth f x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hx]; rfl
  rw [hget] at hs
  cases hw : R.varWidth f x with
  | none =>
    rw [hw] at hs
    exact ⟨fun _ => hs, fun _ h => by rw [hw] at h; cases h⟩
  | some sw =>
    rw [hw] at hs
    refine ⟨fun hD => absurd (omitW_of_raw hw) hD, fun w h => ?_⟩
    rw [hw] at h
    cases h
    exact hs

/-! ## Parameters are not immediate-known -/

/-- In a list of blocks whose definitions (parameters and instruction binders) are distinct, a
parameter of one block is bound by no instruction. -/
theorem param_not_instrDef {x : Nat} :
    ∀ {bs : List Cfg.Block}, (bs.flatMap Cfg.Check.blockDefs).Nodup →
      ∀ {i : Nat} {b : Cfg.Block}, bs[i]? = some b → x ∈ b.params.map Prod.fst →
      ∀ b' ∈ bs, x ∉ Cfg.Check.instrDefs b'
  | [], _, _, _, hb, _, _, _, _ => by simp at hb
  | c :: cs, h, i, b, hb, hx, b', hb', hi => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨hc, hrest, hdisj⟩ := h
    have inRest : ∀ {d : Cfg.Block} {y : Nat}, d ∈ cs → y ∈ Cfg.Check.blockDefs d →
        y ∈ cs.flatMap Cfg.Check.blockDefs := fun hd hy => List.mem_flatMap.mpr ⟨_, hd, hy⟩
    have instrIn : ∀ {d : Cfg.Block} {y : Nat}, y ∈ Cfg.Check.instrDefs d →
        y ∈ Cfg.Check.blockDefs d := fun hy => List.mem_append_right _ hy
    have paramIn : ∀ {d : Cfg.Block} {y : Nat}, y ∈ d.params.map Prod.fst →
        y ∈ Cfg.Check.blockDefs d := fun hy => List.mem_append_left _ hy
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      rcases List.mem_cons.mp hb' with rfl | hb'
      · have hn := hc
        simp only [Cfg.Check.blockDefs] at hn
        rw [List.nodup_append] at hn
        exact hn.2.2 _ hx _ hi rfl
      · exact hdisj _ (paramIn hx) _ (inRest hb' (instrIn hi)) rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb
      have hbm : b ∈ cs := List.mem_of_getElem? hb
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hdisj _ (instrIn hi) _ (inRest hbm (paramIn hx)) rfl
      · exact param_not_instrDef hrest hb hx b' hb' hi

/-- **No parameter is an immediate-known register** of a function whose registers are defined
once: `immVarsOf` knows only instruction binders. -/
theorem immVarsOf_param {raw : Lir.VReg → Option Src.Width} {wrapSizeId : Option Lir.FunId}
    {fd : Cfg.Fun} (hnd : (fd.blocks.flatMap Cfg.Check.blockDefs).Nodup) {i : Nat} {b : Cfg.Block}
    (hb : fd.blocks[i]? = some b) {x : Nat} (hx : x ∈ b.params.map Prod.fst) :
    (Rt.NatCells.immVarsOf raw fd wrapSizeId).contains x = false := by
  cases hc : (Rt.NatCells.immVarsOf raw fd wrapSizeId).contains x with
  | false => rfl
  | true =>
    obtain ⟨b', hb', r, hr, -⟩ := immVarsOf_mem hc
    exact absurd (List.mem_map.mpr ⟨_, hr, rfl⟩) (param_not_instrDef hnd hb hx b' hb')

/-- A block whose compare is fused has a non-empty body. -/
theorem fusable_body_ne_nil {T : Tables} {uses : NatMap Nat} {b : Cfg.Block}
    {init : List Cfg.Instr} {c : Lir.Cond} {a a' : Fir.Arg}
    (h : fusable T uses b = some (init, c, a, a')) : b.body ≠ [] := by
  obtain ⟨x, op, alts, d, hbody, -⟩ := fusable_some h
  rw [hbody]
  simp

/-! ## The program's side -/

/-- A function of the program's side is not a function of the `Nat` library. -/
theorem library_false_of_user {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow}
    (hlib : NatCells.LibraryOk F (cellsArrL F) (cellsW F P) slow) {f : Nat}
    (huser : (NatCells.userSet F slow).contains f = true) :
    (cellsTablesOf F P pairs slow).slow.library f = false := by
  rw [cellsTablesOf_slow]
  exact hlib.sharing f huser

/-! ## The shape state at entry -/

theorem cellsShape_bindAll_repOk {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {vs : List Own.RVal} {env : Own.Env},
      Fir.Shape.ParamsOk fs ps σs →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs vs →
      ∀ y v, y ∈ ps → (Own.bindAll env ps vs).get? y = some v →
        RawW.ValRepOk cert rep (fs.var y) v
  | [], [], [], _, .nil, .nil, _, _, hm, _ => nomatch hm
  | p :: ps, _ :: σs, v0 :: vs, env, .cons hps, .cons hv0 hvs, y, v, hm, hget => by
    by_cases hmem : y ∈ ps
    · exact cellsShape_bindAll_repOk hps hvs y v hmem hget
    · rcases List.mem_cons.mp hm with rfl | hmem'
      · simp only [Own.bindAll] at hget
        rw [Own.Plain.get_bindAll_untouched _ _ _ _ hmem, Src.NatMap.get?_insert_self] at hget
        cases hget; exact hv0
      · exact absurd hmem' hmem

theorem cellsShape_bindAll_immRepOk {cert : Fir.Shape.ShapeCert}
    {rep : RawW.RepModel Own.RVal} {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {vs : List Own.RVal} {env : Own.Env},
      Fir.Shape.ParamsOk fs ps σs →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs vs →
      (∀ y v, env.get? y = some v → Own.Plain.ImmVal v → RawW.ValRepOk cert rep (fs.var y) v) →
      ∀ y v, (Own.bindAll env ps vs).get? y = some v → Own.Plain.ImmVal v →
        RawW.ValRepOk cert rep (fs.var y) v
  | [], [], [], _, .nil, .nil, himm, y, v, hget, hv => himm y v hget hv
  | p :: ps, _ :: σs, v0 :: vs, env, .cons hps, .cons hv0 hvs, himm, y, v, hget, hv => by
    apply cellsShape_bindAll_immRepOk hps hvs (env := env.insert p v0) ?_ y v hget hv
    intro z u hz hu
    rw [Src.NatMap.get?_insert] at hz
    split at hz
    · rename_i heq; subst heq; cases hz; exact hv0
    · exact himm z u hz hu

/-- **The shape state at entry**, at any layout `L`: the body of `f` entered with logical
arguments of its parameter shapes, under `L`'s checked certificate, the body's flow and array
checks, and no raw register of `f` on a non-`Nat` switch. -/
theorem shape_entry_of {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    {bs us ds : List Bool} {values : List Own.RVal} {logical : List Fir.Val}
    (hchecked : Fir.Shape.Checked F L.cert)
    (hflows : Fir.ShapeInfer.codeFlowsData F L.cert (Fir.ShapeInfer.allBoxedTable L.cert)
      (L.cert.fn f) fd.body = true)
    (harr : Raw.arrCodeConsistent F L.cert (L.cert.fn f) fd.body = true)
    (hnoSwitch : ∀ x w, L.varWidth f x = some w →
      (!(Raw.nonNatSwitchVars F.known fd.body .leaf).contains x) = true)
    (hfd : F.fun? f = some fd) (herased : Own.Plain.eraseCode body = fd.body)
    (hvalsOk : Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc (L.cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk L.cert (arrRepModel H addresses mem))
      (L.cert.fn f).params values) :
    CellsShapeState F L H addresses mem f
      (Ctx.entryWith (fd.params.map Prod.fst) bs us ds)
      (Fir.bindAll .leaf (fd.params.map Prod.fst) logical)
      (Own.bindAll .leaf (fd.params.map Prod.fst) values) [] [] body := by
  obtain ⟨hpsOk, hbodyOk⟩ := hchecked.funs f fd hfd
  have henv0 : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f)
      (Fir.bindAll .leaf (fd.params.map Prod.fst) logical) :=
    Fir.Proof.Shape.envOk_bindAll (fd.params.map Prod.fst) _ logical .leaf
      (fun _ _ h => by simp [Src.NatMap.get?] at h) hpsOk hvalsOk
  exact {
    codeOk := ⟨L.cert.fn f, FsRefines.refl _, .inl (herased ▸ hbodyOk), henv0⟩
    codeFlows := herased ▸ hflows
    arrCode := herased ▸ harr
    noSwitchRaw := fun x hx => by
      cases hvw : L.varWidth f x with
      | none => rfl
      | some w =>
        have hno := hnoSwitch x w hvw
        rw [herased] at hx
        simp [hx] at hno
    envOk := henv0
    envRepOk := fun x v _ hx => by
      have hm : x ∈ fd.params.map Prod.fst :=
        Classical.byContradiction fun hnot => by
          rw [Own.Plain.get_bindAll_untouched .leaf _ values x hnot] at hx
          simp [Src.NatMap.get?] at hx
      exact cellsShape_bindAll_repOk hpsOk hrepsOk x v hm hx
    immEnvRepOk := fun x v hx himm =>
      cellsShape_bindAll_immRepOk hpsOk hrepsOk
        (fun _ _ h _ => by simp [Src.NatMap.get?] at h) x v hx himm
    joinsOk := fun _ h => nomatch h
    joinsImmRepOk := fun _ h => nomatch h }

/-- **The shape state at entry** at the cells layout `cellsL F P`, whose certificate is
`cellsArrL F`'s (checked by `hparts`) and whose raw registers are among those of `cellsArrL F`
(`hsub`). -/
theorem cellsShape_entry {F : Fir.Program} {P : Program} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    {bs us ds : List Bool} {values : List Own.RVal} {logical : List Fir.Val}
    (hparts : ArrLayoutOkParts F (cellsArrL F))
    (hsub : ∀ x w, (cellsL F P).varWidth f x = some w → (cellsArrL F).varWidth f x = some w)
    (hfd : F.fun? f = some fd) (herased : Own.Plain.eraseCode body = fd.body)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem))
      ((cellsL F P).cert.fn f).params values) :
    CellsShapeState F (cellsL F P) H addresses mem f
      (Ctx.entryWith (fd.params.map Prod.fst) bs us ds)
      (Fir.bindAll .leaf (fd.params.map Prod.fst) logical)
      (Own.bindAll .leaf (fd.params.map Prod.fst) values) [] [] body :=
  shape_entry_of (by rw [cellsL_cert]; exact hparts.checked)
    (by rw [cellsL_cert]; exact hparts.flowsOk hfd)
    (by rw [cellsL_cert]; exact hparts.arrCodeOk hfd)
    (fun x w hw => (hparts.varsOk hfd (hsub x w hw)).1) hfd herased hvalsOk hrepsOk

end IxCC.Cfg.Rc.Proof.Array.Cells
