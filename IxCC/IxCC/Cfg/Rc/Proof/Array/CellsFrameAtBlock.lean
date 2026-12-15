import IxCC.Cfg.Rc.Proof.Array.CellsActivation

/-! # The frame of a cells activation entering a block (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A control step of the cell lowering (a switch, a fused comparison, a jump) ends at the head of a
block `t` of the consumed function with a `CellsCursor` and a `CellsEnvRel` over the consumed
body of `t`. `CellsFrameState.at_block` packs them into the `CellsFrameState` of the source frame
at `t`, whose rest is the source block's body: the cursor through the block's consumption, and
`FusedDoneCells`/`TestedWord` at the head of the block (they speak only past its last
instruction, and a block without instructions is not `fusable`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs

/-- **`FusedDoneCells` at the head of a block** whose body is the consumption of `sourceBody`. -/
theorem FusedDoneCells.at_head {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {H : Own.Heap true} {fn t : Nat} {env : Own.Env} {sourceBody : List Cfg.Instr}
    (empty : sourceBody = [] → block.body = []) :
    FusedDoneCells R fd block H { fn, blk := t, rest := sourceBody, env } := by
  cases sourceBody with
  | cons _ _ => exact FusedDoneCells.of_rest (by simp)
  | nil =>
    intro init c a a' hf _
    obtain ⟨_, _, _, _, hbody, -⟩ := fusable_some hf
    simp [empty rfl] at hbody

/-- **`TestedWord` at the head of a block** whose body is the consumption of `sourceBody`. -/
theorem TestedWord.at_head {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {addresses : AddressMap} {fn t : Nat} {env : Own.Env}
    {sourceBody : List Cfg.Instr} {target : Lir.Env}
    (empty : sourceBody = [] → block.body = []) :
    TestedWord R fd block addresses { fn, blk := t, rest := sourceBody, env } target := by
  cases sourceBody with
  | cons _ _ => exact TestedWord.of_rest (by simp)
  | nil =>
    intro init c a a' hf
    obtain ⟨_, _, _, _, hbody, -⟩ := fusable_some hf
    simp [empty rfl] at hbody

/-- **The frame of a cells activation at the head of block `t`**: the consumed function has at
`t` the source block `tb` with its body consumed to `body`; a step reached the head of that body
with the `CellsCursor` `cursor` and the register relation `envRel` over the environment `env`,
which is bounded and constructor-compatible. Then the source frame at `t`, whose rest is the
source body, has its `CellsFrameState`. -/
theorem CellsFrameState.at_block {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp : Lir.Program} {addresses : AddressMap}
    {H : Own.Heap true} {bound : Nat} {function : Cfg.Fun} {fn t : Nat} {env : Own.Env}
    {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets} {tb : Cfg.Block}
    {body : List Cfg.Instr}
    (lookup : (consumed P pairs).fun? fn = some function)
    (consumedLookup : function.blocks[t]? = some { tb with body })
    (mapping : tb.body.mapM (fun instr =>
        ArrayNative.consume P (layoutOf P) (cellsL F P) fn instr uniqSets true true) = .ok body)
    (cursor : CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
      { fn, blk := t, rest := body, env } target)
    (envRel : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses bound
      { fn, blk := t, rest := body, env } target.env)
    (below63 : Below63Env (cellsTablesOf F P pairs slow) fn env)
    (bounded : Own.Plain.EnvBounded H.size env)
    (compatible : ArrFusedCtorOk (arrTablesOf P pairs)
      (Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function) env) :
    CellsFrameState F P pairs slow lp addresses H bound function
      { fn, blk := t, rest := tb.body, env } target uniqSets := by
  have empty : ∀ block, function.blocks[t]? = some block → tb.body = [] → block.body = [] := by
    intro block found hnil
    rw [consumedLookup] at found
    cases found
    rw [hnil] at mapping
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at mapping
    exact mapping.symm
  exact {
    lookup := lookup
    cursor := ⟨body, mapping, cursor⟩
    env := ⟨envRel.words, envRel.raws, envRel.imm, envRel.wl⟩
    below63 := below63
    bounded := bounded
    compatible := compatible
    fused := fun block found => FusedDoneCells.at_head (empty block found)
    tested := fun block found => TestedWord.at_head (empty block found) }

end IxCC.Cfg.Rc.Proof.Array.Cells
