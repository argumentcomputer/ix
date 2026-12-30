import IxCC.Cfg.Rc.Proof.Array.CellsStepCall
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt

/-! # An array primitive under the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`ArrayNative.consume … natCells := true` turns `x := arr op args` into a call
`x := callee args` of a runtime procedure (the static-kind wrapper of the operation, the
count-free `set`/`push`, or `ofLimbs`). `CellsCursor.step_arrPrim_ok` / `step_arrPrim_okSat` run a
non-trapping call (`ProcOutcomeOk`: returns a word of the result or stops with heap exhaustion) and
deliver the result to the next instruction's cursor; `CellsCursor.step_arrPrim_trap` /
`step_arrPrim_trapSat` run a trapping call (`ArrTrapOutcome`: out-of-bounds `get`/`set`);
`CellsCursor.step_arrPrim` covers the combined three-way `ProcOutcome`. The tables, the program and
the procedure's own facts (`Post`) are generic. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower

/-- A run that reaches `.trap` reaches a state whose step traps. -/
theorem star_trap_of_reaches {lp : Lir.Program} {s : Lir.State} {fuel : Nat}
    {out : Sem.Result (List Lir.Word × X86.Memory)} (hr : Sem.Reaches (Lir.semStep lp) s fuel out)
    (ho : out = .trap) :
    ∃ cost final, Sem.Star (Lir.semStep lp) s cost final ∧ Lir.step lp final = .trap := by
  induction hr with
  | final h =>
    subst ho
    refine ⟨0, _, .refl _, ?_⟩
    cases hs : Lir.step lp _ <;> simp [Lir.semStep, hs] at h ⊢ <;> cases h
  | timeout _ => cases ho
  | free hs _ ih =>
    obtain ⟨cost, final, hstar, htrap⟩ := ih ho
    exact ⟨0 + cost, final, (Sem.Star.single hs).trans hstar, htrap⟩
  | charge hs _ ih =>
    obtain ⟨cost, final, hstar, htrap⟩ := ih ho
    exact ⟨1 + cost, final, (Sem.Star.single hs).trans hstar, htrap⟩

/-- A run that reaches the resource stop `.heap` fails with heap exhaustion. -/
theorem failsHeap_of_reachesHeap {lp : Lir.Program} {s : Lir.State} {clock : Nat}
    (h : Sem.Reaches (Lir.semStep lp) s clock (.resource .heap)) : FailsHeap lp s := by
  obtain ⟨cost, terminal, trace, _, final⟩ :=
    (Sem.Reaches.iff_final (by simp : (Sem.Result.resource Sem.Resource.heap :
      Sem.Result (List Lir.Word × X86.Memory)) ≠ .timeout)).mp h
  refine ⟨cost, terminal, trace, ?_⟩
  generalize outcome : Lir.semStep lp terminal = result at final
  cases final
  rfl

/-- **What a non-trapping runtime procedure called with `entryEnv` from `mem` does**: it returns
a word `resW` in a memory `mem'` (with `Post`), or stops with heap exhaustion. -/
def ProcOutcomeOk (lp : Lir.Program) (callee : Lir.FunId) (entryEnv : Lir.Env) (mem : Memory)
    (context : Word) (Post : Word → Memory → Prop) : Prop :=
  (∃ c resW mem', Rt.Rc.Array.Returns1 lp callee entryEnv mem context c resW mem' ∧
      Post resW mem') ∨
  (∀ rest : List Lir.Frame, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
        rest } (clock + c) (.resource .heap))

/-- **What a runtime procedure called with `entryEnv` from `mem` does**: it returns a word
`resW` in a memory `mem'` (with the facts `Post` of the procedure), reaches a trap, or stops with
heap exhaustion. -/
def ProcOutcome (lp : Lir.Program) (callee : Lir.FunId) (entryEnv : Lir.Env) (mem : Memory)
    (context : Word) (Post : Word → Memory → Prop) : Prop :=
  (∃ c resW mem', Rt.Rc.Array.Returns1 lp callee entryEnv mem context c resW mem' ∧
      Post resW mem') ∨
  (∀ rest : List Lir.Frame, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
        rest } (clock + c) .trap) ∨
  (∀ rest : List Lir.Frame, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
        rest } (clock + c) (.resource .heap))

/-- **`CellsCursor.step_arrPrim_ok`**: a non-trapping consumed array primitive under the cell
lowering either reaches the next instruction's cursor with `x` bound to `res` (`Post` holding of
the return), or stops with heap exhaustion. -/
theorem CellsCursor.step_arrPrim_ok {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    (coerce : CoerceCallSpec lp ok R)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x callee : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call callee args)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    (fits : ArgsFit R source.fn (R.paramWidths callee 0) args vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    {res : Own.RVal}
    (retFit : RetFit (R.varWidth source.fn x) (R.retWidth callee) res)
    (wordRes : W.mem source.fn x = true → NatCells.WordLits.IsWord res)
    (immRes : ∀ {addresses' resW}, CellSlot addresses' (R.retWidth callee) res resW →
      R.wrapSizeId = some callee → ImmVal res)
    (Post : Memory → Word → List Slot → (Nat → List Word) → Word → Memory → AddressMap → Prop)
    (call : ∀ {mem₁ : Memory} {bump₁ : Word} {slots₁ : List Slot} {lists₁ : Nat → List Word}
        {words : List Word},
      CellSlots addresses (R.paramWidths callee 0) vs words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ProcOutcomeOk lp callee entryEnv mem₁ context fun resW mem' =>
          ∃ addresses' : AddressMap,
            Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
            CellSlot addresses' (R.retWidth callee) res resW ∧
            (∀ y l, source.env.get? y = some (.loc l) → addresses' l = addresses l))
    (callers : List Lir.Frame) :
    (∃ (mem₁ : Memory) (bump₁ : Word) (slots₁ : List Slot) (lists₁ : Nat → List Word)
        (resW : Word) (mem' : Memory) (addresses' : AddressMap) (after : Lir.Frame) (c : Nat),
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ ∧
      Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' context after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x res } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert x res } after.env) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  rcases CellsCursor.step_call coerce lookup cursor rel supply hdefs himmT head hnoElide real hvs
      fits inv callers with
    ⟨mem₁, bump₁, slots₁, lists₁, c, lbl, pos, dst, las, words, ρl₁, function, blk, hpos,
      hstar, hstep, hfn', hblk, hstmt, hlas, hslots, hkeep, hk⟩ | hfail
  · obtain ⟨wObj, entryEnv, hfn, hbind, hout⟩ := call hslots hstep
    have henter : Lir.enter lp callee words =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, hfn, hbind]
    have hcall := Lir.step_call (mem := mem₁) (ctx := context) (rest := callers)
      (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ }) hfn' hblk hpos hstmt hlas
      henter
    have hpre := hstar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall))
    let caller : Lir.Frame :=
      { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] }
    rcases hout with ⟨c', resW, mem', hret, addresses', hpost, hslot, haddr⟩ | hheap
    · have rel1 : CellsEnvRel R W fd addresses' bound source ρl₁ :=
        (rel.of_keep hkeep).mono haddr
      obtain ⟨after, hdsts, hpost0, hcur, hrel'⟩ :=
        hk (callers' := callers) hslot retFit rel1 wordRes (immRes hslot)
      exact .inl ⟨mem₁, bump₁, slots₁, lists₁, resW, mem', addresses', after, _, hstep,
        hpost, hdsts, (hpre.trans (hret caller callers dst rfl)).trans hpost0, hcur, hrel'⟩
    · obtain ⟨_, hreach⟩ := hheap (caller :: callers)
      exact .inr (FailsHeap.prefix hpre (failsHeap_of_reachesHeap (hreach 0)))
  · exact .inr hfail

/-- **`CellsCursor.step_arrPrim`**: `x := callee args` (a consumed array primitive) under the
cell lowering. Given what the procedure `callee` does on the operands' words (`call`, from the
heap state after the coercion), the run from the cursor either reaches the next instruction's
cursor with `x` bound to the result `res` (`Post` holding of the procedure's return), or reaches
a trap, or stops with heap exhaustion. -/
theorem CellsCursor.step_arrPrim {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    (coerce : CoerceCallSpec lp ok R)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x callee : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call callee args)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    (fits : ArgsFit R source.fn (R.paramWidths callee 0) args vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    {res : Own.RVal}
    (retFit : RetFit (R.varWidth source.fn x) (R.retWidth callee) res)
    (wordRes : W.mem source.fn x = true → NatCells.WordLits.IsWord res)
    (immRes : ∀ {addresses' resW}, CellSlot addresses' (R.retWidth callee) res resW →
      R.wrapSizeId = some callee → ImmVal res)
    (Post : Memory → Word → List Slot → (Nat → List Word) → Word → Memory → AddressMap → Prop)
    (call : ∀ {mem₁ : Memory} {bump₁ : Word} {slots₁ : List Slot} {lists₁ : Nat → List Word}
        {words : List Word},
      CellSlots addresses (R.paramWidths callee 0) vs words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ProcOutcome lp callee entryEnv mem₁ context fun resW mem' =>
          ∃ addresses' : AddressMap,
            Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
            CellSlot addresses' (R.retWidth callee) res resW ∧
            (∀ y l, source.env.get? y = some (.loc l) → addresses' l = addresses l))
    (callers : List Lir.Frame) :
    (∃ (mem₁ : Memory) (bump₁ : Word) (slots₁ : List Slot) (lists₁ : Nat → List Word)
        (resW : Word) (mem' : Memory) (addresses' : AddressMap) (after : Lir.Frame) (c : Nat),
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ ∧
      Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' context after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x res } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert x res } after.env) ∨
    (∃ c final, Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c final ∧
      Lir.step lp final = .trap) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  rcases CellsCursor.step_call coerce lookup cursor rel supply hdefs himmT head hnoElide real hvs
      fits inv callers with
    ⟨mem₁, bump₁, slots₁, lists₁, c, lbl, pos, dst, las, words, ρl₁, function, blk, hpos,
      hstar, hstep, hfn', hblk, hstmt, hlas, hslots, hkeep, hk⟩ | hfail
  · obtain ⟨wObj, entryEnv, hfn, hbind, hout⟩ := call hslots hstep
    have henter : Lir.enter lp callee words =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, hfn, hbind]
    have hcall := Lir.step_call (mem := mem₁) (ctx := context) (rest := callers)
      (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ }) hfn' hblk hpos hstmt hlas
      henter
    have hpre := hstar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall))
    let caller : Lir.Frame :=
      { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] }
    rcases hout with ⟨c', resW, mem', hret, addresses', hpost, hslot, haddr⟩ | htrap | hheap
    · have rel1 : CellsEnvRel R W fd addresses' bound source ρl₁ :=
        (rel.of_keep hkeep).mono haddr
      obtain ⟨after, hdsts, hpost0, hcur, hrel'⟩ :=
        hk (callers' := callers) hslot retFit rel1 wordRes (immRes hslot)
      exact .inl ⟨mem₁, bump₁, slots₁, lists₁, resW, mem', addresses', after, _, hstep,
        hpost, hdsts, (hpre.trans (hret caller callers dst rfl)).trans hpost0, hcur, hrel'⟩
    · obtain ⟨_, hreach⟩ := htrap (caller :: callers)
      obtain ⟨_, final, hst, htr⟩ := star_trap_of_reaches (hreach 0) rfl
      exact .inr (.inl ⟨_, final, hpre.trans hst, htr⟩)
    · obtain ⟨_, hreach⟩ := hheap (caller :: callers)
      exact .inr (.inr (FailsHeap.prefix hpre (failsHeap_of_reachesHeap (hreach 0))))
  · exact .inr (.inr hfail)

/-- **`CellsCursor.step_arrPrim_trap`**: a trapping consumed array primitive (`get`/`set` out of
bounds) either reaches a trap or stops with heap exhaustion. -/
theorem CellsCursor.step_arrPrim_trap {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    (coerce : CoerceCallSpec lp ok R)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x callee : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call callee args)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    (fits : ArgsFit R source.fn (R.paramWidths callee 0) args vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (call : ∀ {mem₁ : Memory} {bump₁ : Word} {slots₁ : List Slot} {lists₁ : Nat → List Word}
        {words : List Word},
      CellSlots addresses (R.paramWidths callee 0) vs words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        Rt.Rc.Array.ArrTrapOutcome lp callee entryEnv mem₁ context)
    (callers : List Lir.Frame) :
    (∃ c final, Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c final ∧
      Lir.step lp final = .trap) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  rcases CellsCursor.step_call coerce lookup cursor rel supply hdefs himmT head hnoElide real hvs
      fits inv callers with
    ⟨mem₁, bump₁, slots₁, lists₁, c, lbl, pos, dst, las, words, ρl₁, function, blk, hpos,
      hstar, hstep, hfn', hblk, hstmt, hlas, hslots, -, -⟩ | hfail
  · obtain ⟨wObj, entryEnv, hfn, hbind, htrap⟩ := call hslots hstep
    have henter : Lir.enter lp callee words =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, hfn, hbind]
    have hcall := Lir.step_call (mem := mem₁) (ctx := context) (rest := callers)
      (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ }) hfn' hblk hpos hstmt hlas
      henter
    have hpre := hstar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall))
    let caller : Lir.Frame :=
      { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] }
    obtain ⟨_, hreach⟩ := htrap (caller :: callers)
    obtain ⟨_, final, hst, htr⟩ := star_trap_of_reaches (hreach 0) rfl
    exact .inl ⟨_, final, hpre.trans hst, htr⟩
  · exact .inr hfail

/-- **`CellsCursor.step_arrPrim_okSat`**: a non-trapping consumed array primitive under the cell
lowering with saturating raw-64 parameters (`R.satParams callee`), passing `satVals` words to the
procedure. -/
theorem CellsCursor.step_arrPrim_okSat {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x callee : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call callee args)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (fits : ArgsFitSat H R source.fn (R.paramWidths callee 0) (R.satParams callee) args vs)
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    {res : Own.RVal}
    (retFit : RetFit (R.varWidth source.fn x) (R.retWidth callee) res)
    (wordRes : W.mem source.fn x = true → NatCells.WordLits.IsWord res)
    (immRes : ∀ {addresses' resW}, CellSlot addresses' (R.retWidth callee) res resW →
      R.wrapSizeId = some callee → ImmVal res)
    (Post : Memory → Word → List Slot → (Nat → List Word) → Word → Memory → AddressMap → Prop)
    (call : ∀ {mem₁ : Memory} {bump₁ : Word} {slots₁ : List Slot} {lists₁ : Nat → List Word}
        {words : List Word},
      CellSlots addresses (R.paramWidths callee 0)
        (satVals H (R.paramWidths callee 0) (R.satParams callee) vs) words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ProcOutcomeOk lp callee entryEnv mem₁ context fun resW mem' =>
          ∃ addresses' : AddressMap,
            Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
            CellSlot addresses' (R.retWidth callee) res resW ∧
            (∀ y l, source.env.get? y = some (.loc l) → addresses' l = addresses l))
    (callers : List Lir.Frame) :
    (∃ (mem₁ : Memory) (bump₁ : Word) (slots₁ : List Slot) (lists₁ : Nat → List Word)
        (resW : Word) (mem' : Memory) (addresses' : AddressMap) (after : Lir.Frame) (c : Nat),
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ ∧
      Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' context after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x res } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert x res } after.env) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  rcases CellsCursor.step_callSat lookup cursor rel supply hdefs himmT head hnoElide real hvs fits
      inv callers with
    ⟨mem₁, bump₁, slots₁, lists₁, c, lbl, pos, dst, las, words, ρl₁, function, blk, hpos,
      hstar, hstep, hfn', hblk, hstmt, hlas, hslots, hkeep, hk⟩ | hfail
  · obtain ⟨wObj, entryEnv, hfn, hbind, hout⟩ := call hslots hstep
    have henter : Lir.enter lp callee words =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, hfn, hbind]
    have hcall := Lir.step_call (mem := mem₁) (ctx := context) (rest := callers)
      (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ }) hfn' hblk hpos hstmt hlas
      henter
    have hpre := hstar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall))
    let caller : Lir.Frame :=
      { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] }
    rcases hout with ⟨c', resW, mem', hret, addresses', hpost, hslot, haddr⟩ | hheap
    · have rel1 : CellsEnvRel R W fd addresses' bound source ρl₁ :=
        (rel.of_keep hkeep).mono haddr
      obtain ⟨after, hdsts, hpost0, hcur, hrel'⟩ :=
        hk (callers' := callers) hslot retFit rel1 wordRes (immRes hslot)
      exact .inl ⟨mem₁, bump₁, slots₁, lists₁, resW, mem', addresses', after, _, hstep,
        hpost, hdsts, (hpre.trans (hret caller callers dst rfl)).trans hpost0, hcur, hrel'⟩
    · obtain ⟨_, hreach⟩ := hheap (caller :: callers)
      exact .inr (FailsHeap.prefix hpre (failsHeap_of_reachesHeap (hreach 0)))
  · exact .inr hfail

/-- **`CellsCursor.step_arrPrim_trapSat`**: a trapping consumed array primitive (`get`/`set` out of
bounds) under saturating raw-64 parameters (`R.satParams callee`), passing `satVals` words to the
procedure. -/
theorem CellsCursor.step_arrPrim_trapSat {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x callee : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call callee args)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (fits : ArgsFitSat H R source.fn (R.paramWidths callee 0) (R.satParams callee) args vs)
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (call : ∀ {mem₁ : Memory} {bump₁ : Word} {slots₁ : List Slot} {lists₁ : Nat → List Word}
        {words : List Word},
      CellSlots addresses (R.paramWidths callee 0)
        (satVals H (R.paramWidths callee 0) (R.satParams callee) vs) words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        Rt.Rc.Array.ArrTrapOutcome lp callee entryEnv mem₁ context)
    (callers : List Lir.Frame) :
    (∃ c final, Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c final ∧
      Lir.step lp final = .trap) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  rcases CellsCursor.step_callSat lookup cursor rel supply hdefs himmT head hnoElide real hvs fits
      inv callers with
    ⟨mem₁, bump₁, slots₁, lists₁, c, lbl, pos, dst, las, words, ρl₁, function, blk, hpos,
      hstar, hstep, hfn', hblk, hstmt, hlas, hslots, -, -⟩ | hfail
  · obtain ⟨wObj, entryEnv, hfn, hbind, htrap⟩ := call hslots hstep
    have henter : Lir.enter lp callee words =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, hfn, hbind]
    have hcall := Lir.step_call (mem := mem₁) (ctx := context) (rest := callers)
      (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ }) hfn' hblk hpos hstmt hlas
      henter
    have hpre := hstar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall))
    let caller : Lir.Frame :=
      { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] }
    obtain ⟨_, hreach⟩ := htrap (caller :: callers)
    obtain ⟨_, final, hst, htr⟩ := star_trap_of_reaches (hreach 0) rfl
    exact .inl ⟨_, final, hpre.trans hst, htr⟩
  · exact .inr hfail

end IxCC.Cfg.Rc.Proof.Array.Cells
