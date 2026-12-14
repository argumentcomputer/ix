import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec
import IxCC.Cfg.Rc.Proof.Array.CellsUniq
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert

/-! # `ensureUnique` at `Heap true` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

On the cells route a counted `ensureUnique dst x` is, in the consumed program, the call
`.bind dst (.fir (.call g [.var x]))` of the packed `w64` `ensureUnique` wrapper `g`
(`ArrayUniq.ensureUniqId l (.packed .w64)`), which serves both a natural's cell and a packed
`w64` array. Its operand is a tagged register, so the cell lowering emits the one statement
`.call [dst] g [.v x]` (`CellsCursor.step_tagCall`).

* `cells_uniqCall_step`: the step over the wrapper's outcome on the operand's word, given as a
  hypothesis: the run returns a word `u` of a value `r` under an address map that is the old one
  or the old one with the fresh location `H.size` placed at `u`. The register relation moves to
  the new address map, `dst` bound to `r`.
* `cells_ensureUniq_nat_step`: the outcome on a natural (`ensureUniq_spec`): the model's
  `evalEnsureUnique`, or for a static leaf cell a fresh copy at `H.size`.
* `cells_ensureUniq_arr_step`: the outcome on an array, over the named premise
  `EnsureUniqArrTrue` (the wrapper on an array value at `Heap true`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady ArrKindsPreserved ArrWrapperOk ArrStaticFns
  ListLayout ElemKind Returns1 placeAddr)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower

/-! ## The model -/

/-- `evalEnsureUnique` keeps every old live cell: it returns the heap, or allocates a copy and
releases one reference to the source. -/
theorem liveBack_evalEnsureUnique {nc : Bool} {H H' : Own.Heap nc} {ρ : Own.Env} {src : Nat}
    {res : Own.RVal} (h : Own.Plain.evalEnsureUnique ρ H src = .ok (res, H')) :
    LiveBack H H' := by
  unfold Own.Plain.evalEnsureUnique at h
  cases hg : ρ.get? src with
  | none => simp [hg] at h
  | some u =>
    simp only [hg] at h
    cases u with
    | lit _ | ctor0 _ | erased =>
      simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact LiveBack.refl H
    | loc l =>
      cases hc : H.cell? l with
      | none => simp [hc] at h
      | some cell =>
        cases cell with
        | dead => simp [hc] at h
        | live rc m b =>
          by_cases hu : rc = 1 ∧ m = .dyn
          · obtain ⟨rfl, rfl⟩ := hu
            simp only [hc, Sem.Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact LiveBack.refl H
          · have hcl : Own.Plain.evalClone H l b = .ok (res, H') := by
              simp only [hc] at h
              cases rc with
              | zero => exact h
              | succ r' => cases r' with
                | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact h
                | succ _ => exact h
            rw [Own.Plain.evalClone_eq] at hcl
            cases hi : Own.Plain.incList H b.fields with
            | none => simp [hi] at hcl
            | some H₁ =>
              simp only [hi] at hcl
              cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
              | none => simp [hd, Sem.Result.ofOption] at hcl
              | some H₃ =>
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                  Prod.mk.injEq] at hcl
                obtain ⟨_, rfl⟩ := hcl
                exact ((LiveBack.of_incList hi).trans (LiveBack.of_alloc H₁ .rc b)).trans
                  (LiveBack.of_dropAll (H₁.alloc .rc b).2 [.loc l] hd)

/-! ## The cursor and the ABI -/

/-- The instruction at the cursor is one of the function's. -/
theorem CellsCursor.instr_mem {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {i : Cfg.Instr} {tail : List Cfg.Instr} (head : source.rest = i :: tail) :
    ∃ b ∈ fd.blocks, i ∈ b.body := by
  obtain ⟨otherFd, block, _, _, _, _, _, _, sourceLookup, blockLookup, -, -, -, -, -, -, -, -, -,
    ⟨pre, body⟩, -⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  refine ⟨block, List.mem_of_getElem? blockLookup, ?_⟩
  rw [← body, head]
  simp

/-- The `ensureUnique` wrapper's call takes and returns tagged words. -/
theorem cellsTablesOf_ensureUniq_abi (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) (k : ElemKind) :
    (∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths (ArrayUniq.ensureUniqId (layoutOf P) k) 0,
      w = none) ∧
    (cellsTablesOf F P pairs slow).retWidth (ArrayUniq.ensureUniqId (layoutOf P) k) = none := by
  have hge : P.base.size ≤ ArrayUniq.ensureUniqId (layoutOf P) k := by
    cases k with
    | boxed =>
      simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        Layout.init, Layout.incProc, layoutOf, Lir.FunId]
      omega
    | packed pw =>
      cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase,
        ArrayUniq.elemKindIndex, Layout.init, Layout.incProc, layoutOf, Lir.FunId] <;> omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hge, cellsTablesOf_retWidth_ge F P pairs slow hge,
    (arrEnsureUniq_abi_match F P pairs k).1, (arrEnsureUniq_abi_match F P pairs k).2]
  exact ⟨(fun _ h => nomatch h), rfl⟩

/-! ## The step over the wrapper's outcome -/

/-- **A call of a one-argument wrapper that returns a fresh or kept value.** The call
`.bind dst (.fir (.call g [.var x]))` on a tagged `x` with a tagged result, where `g` takes its
one argument in register `0` and, from the word `w` of `x`'s value, either returns the word `u` of
a value `r` whose heap state `Q` describes, under the old address map or the old one with
`H.size` placed at `u` (`hout`), or stops with `.heap`. After the call the cursor is past the
instruction, `dst` holds `r`, and the register relation holds under the new address map: the
frame's locations are below `H.size` (`bounded`), so they keep their addresses. -/
theorem cells_uniqCall_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {dst x g : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind dst (.fir (.call g [.var x])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dstTagged : R.varWidth source.fn dst = none)
    {gF : Lir.Func} (hg : lp.funcs[g]? = some gF) (hgp : gF.params = [0])
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (notWord : W.mem source.fn dst = false)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base limit : Word}
    {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env) (hdst : dst < bound)
    (running : target.dsts = []) (callers : List Lir.Frame)
    (Q : Own.RVal → Own.Heap true → AddressMap → Memory → Prop)
    (hout : ∀ w, CellWord addresses S value w →
      (∃ (u : Word) (mem' : Memory) (H' : Own.Heap true) (addresses' : AddressMap) (r : Own.RVal)
          (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (c : Nat),
        Returns1 lp g (({} : Lir.Env).insert 0 w) mem ctx c u mem' ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
          bump' limit slots' lists' ∧
        valueWord addresses' r = some u ∧ Q r H' addresses' mem' ∧
        StaticNatCells mem' S ∧ StaticHome slots' S ∧
        (∀ l, l < H.size → addresses' l = addresses l) ∧
        ArrKindsPreserved H H' addresses addresses' mem mem') ∨
      ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
        (Lir.State.mk mem ctx
          ({ fn := g, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 w } :: rest))
        (clock + c) (.resource .heap)) :
    (∃ (H' : Own.Heap true) (addresses' : AddressMap) (r : Own.RVal) (mem' : Memory)
        (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (cost : Nat)
        (after : Lir.Frame),
      after.dsts = [] ∧ Q r H' addresses' mem' ∧
      UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
        bump' limit slots' lists' ∧
      StaticNatCells mem' S ∧ StaticHome slots' S ∧
      (∀ l, l < H.size → addresses' l = addresses l) ∧
      ArrKindsPreserved H H' addresses addresses' mem mem' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert dst r } after ∧
      CellsEnvRel R W fd addresses' S bound
        { source with rest := tail, env := source.env.insert dst r } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  have has : ∀ a ∈ [Fir.Arg.var x], TagArg R source.fn a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact tagged
  obtain ⟨function, blk, hpos, hF, hb, hst, hlive, hcur⟩ :=
    CellsCursor.step_tagCall lookup cursor head hparams has dstTagged hret
  obtain ⟨b, hbm, hi⟩ := CellsCursor.instr_mem lookup cursor head
  have hst' : blk.body[target.pos] = .call [dst] g [.v x] := by rw [hst]; rfl
  have hnotOm : ¬ RawW.OmitW (R.varWidth source.fn) (Fused R.base fd) x := by
    rintro (hf | hr)
    · exact hlive (.var x) List.mem_cons_self x rfl hf
    · simp [tagged] at hr
  obtain ⟨w, hcw, hx⟩ := env.words.word frameLookup hnotOm
  obtain ⟨tfn, tlabel, tpos, tenv, tdsts⟩ := target
  simp only at running
  subst running
  simp only at hF hb hpos hst' hcur hx env
  have ha1 : Lir.evalArgs tenv [.v x] = some [w] := by
    simp [Lir.evalArgs, Lir.Arg.eval, hx]
  have hb1 : Lir.bindParams {} gF.params [w] = some (({} : Lir.Env).insert 0 w) := by
    rw [hgp]; simp [Lir.bindParams]
  rcases hout w hcw with
    ⟨u, mem', H', addresses', r, bump', slots', lists', c, hret1, ready', hru, hQ, statics',
      home', hkeep, kinds⟩ | hfail
  · refine .inl ⟨H', addresses', r, mem', bump', slots', lists', c + 0 + 1,
      { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv.insert dst u }, rfl, hQ, ready',
      statics', home', hkeep, kinds, ?_,
      (hcur (tenv.insert dst u) []).withEnvs (source.env.insert dst r) (tenv.insert dst u) [], ?_⟩
    · exact Rt.Rc.Array.star_call1 (c := c) (c' := 0) hF hb hpos hst' ha1 hg hb1 hret1 (.refl _)
    · exact env.bind_of (T := default) (H := H) hdefs hbm hi trivial hdst
        (fun _ => ⟨u, .inl hru, Lir.env_insert_self _ _ _⟩)
        (fun w' hw' => by rw [dstTagged] at hw'; cases hw')
        (fun y _ hy => Lir.env_insert_ne _ _ (Ne.symm hy))
        (fun y l hy => hkeep l (bounded y _ hy)) (fun _ _ h => h)
        (fun hm => by rw [notWord] at hm; cases hm) tail
  · obtain ⟨c, hc⟩ :=
      hfail ({ fn := tfn, label := tlabel, pos := tpos + 1, env := tenv, dsts := [dst] } :: callers)
    exact .inr (failsHeap_of_reaches
      (Rt.Rc.Array.reaches_call hF hb hpos hst' ha1 hg hb1 (hc 0)))

/-! ## `ensureUnique` on a natural -/

/-- **`ensureUnique` on a natural at `Heap true`.** The call `.bind dst (.fir (.call g [.var x]))`
of the packed `w64` `ensureUnique` wrapper on a register holding the natural `n` binds `dst` to a
value `r` of `n` that is an immediate or a counted leaf cell of one reference: the heap is the
model's `evalEnsureUnique` of `x`'s value, or, for a static leaf cell, the model's placement of
`n` at `H.size`. Every static cell is kept in its reserved slot, the old locations keep their
addresses, and the cursor and the register relation move past the call. Otherwise the run stops
with `.heap` (the copy's allocation refused). -/
theorem cells_ensureUniq_nat_step {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {dst x g : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind dst (.fir (.call g [.var x])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dstTagged : R.varWidth source.fn dst = none)
    {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (hwrap : lp.funcs[g]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (notWord : W.mem source.fn dst = false)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    {n : Nat} (hn : value.natIn H = some n)
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [value]) ctx
      base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (statics : StaticNatCells mem S) (home : StaticHome slots S)
    {bound : Nat} (env : CellsEnvRel R W fd addresses S bound source target.env)
    (hdst : dst < bound) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (H' : Own.Heap true) (addresses' : AddressMap) (r : Own.RVal) (mem' : Memory)
        (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (cost : Nat)
        (after : Lir.Frame),
      after.dsts = [] ∧
      (Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 value) H 0 = .ok (r, H') ∨
        (Own.natCellMin ≤ n ∧ value = .lit (.nat n) ∧ r = .loc H.size ∧
          H' = (H.alloc .rc (Own.natBody n)).2)) ∧
      LiveBack H H' ∧
      UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
        bump' limit slots' lists' ∧
      StaticNatCells mem' S ∧ StaticHome slots' S ∧
      (∀ l, l < H.size → addresses' l = addresses l) ∧
      ArrKindsPreserved H H' addresses addresses' mem mem' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert dst r } after ∧
      CellsEnvRel R W fd addresses' S bound
        { source with rest := tail, env := source.env.insert dst r } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  rcases cells_uniqCall_step lookup cursor head hparams hret tagged dstTagged hwrap rfl hdefs
      notWord frameLookup bounded env hdst running callers
      (fun r H' _ _ =>
        Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 value) H 0 = .ok (r, H') ∨
        (Own.natCellMin ≤ n ∧ value = .lit (.nat n) ∧ r = .loc H.size ∧
          H' = (H.alloc .rc (Own.natBody n)).2))
      (fun w hcw => by
        rcases ensureUniq_spec hok hwrap ready hHok statics home hcw hn with
          ⟨u, mem', H', addresses', r, bump', slots', lists', c, hret1, ready', hru, hQ, -, -,
            statics', home', haddr, kinds⟩ | hfail
        · have hkeep : ∀ l, l < H.size → addresses' l = addresses l := by
            rcases haddr with rfl | rfl
            · intro l _; rfl
            · intro l hl; simp [placeAddr, Nat.ne_of_lt hl]
          exact .inl ⟨u, mem', H', addresses', r, bump', slots', lists', c, hret1, ready', hru, hQ,
            statics', home', hkeep, kinds⟩
        · exact .inr hfail) with
    ⟨H', addresses', r, mem', bump', slots', lists', cost, after, hd, hQ, ready', statics', home',
      hkeep, kinds, star, cur, rel⟩ | hfail
  · have hlb : LiveBack H H' := by
      rcases hQ with he | ⟨-, -, -, rfl⟩
      · exact liveBack_evalEnsureUnique he
      · exact LiveBack.of_alloc H .rc _
    exact .inl ⟨H', addresses', r, mem', bump', slots', lists', cost, after, hd, hQ, hlb, ready',
      statics', home', hkeep, kinds, star, cur, rel⟩
  · exact .inr hfail


/-! ## `ensureUnique` on an array -/

/-- **The `ensureUnique` wrapper on an array keeps every static leaf cell.** From an idle allocator
state holding the array's reference outside the heap, with the static cells of `S` each in a
reserved slot, the memory the packed `w64` wrapper returns with on the word of an array value
still holds every static cell of `S` (the shared case allocates the copy and releases one
reference, `StaticNatCells.of_alloc` and `DecArrKeepsStatics`). -/
def EnsureUniqArrTrue : Prop :=
  ∀ (lp : Lir.Program) (t : ArrStaticFns) (wrapId : ElemKind → Src.ArrOp → Option Lir.FunId)
    (ll : ListLayout), ArrWrapperOk lp t wrapId ll →
  ∀ (fn : Nat), lp.funcs[fn]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)) →
  ∀ (H : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
    (ctx base bump limit : Word) (slots : List Slot) (lists : Nat → List Word) (S : StaticSet)
    (v : Own.RVal) (fs : List Own.RVal) (w : Word) (c : Nat) (u : Word) (mem' : Memory),
    UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [v]) ctx base bump
      limit slots lists →
    StaticNatCells mem S → StaticHome slots S → v.asArr H = some fs →
    valueWord addresses v = some w →
    Returns1 lp fn (({} : Lir.Env).insert 0 w) mem ctx c u mem' → StaticNatCells mem' S

/-- **`ensureUnique` on a packed `w64` array at `Heap true`.** The call
`.bind dst (.fir (.call g [.var x]))` of the packed `w64` `ensureUnique` wrapper on a register
holding an array binds `dst` to the model's result `res` of `evalEnsureUnique` (`heval`): the
array itself when it is empty or unique, else a fresh copy. The result keeps the array's kind,
every static cell is kept in its reserved slot (`EnsureUniqArrTrue`), and the cursor and the
register relation move past the call. Otherwise the run stops with `.heap`. The operand's
facts are those of `arr_wrapEnsureUniq_spec`: an array (`has`), the empty array's constructor
(`hc0`) and its packed `w64` kind (`hkA`). -/
theorem cells_ensureUniq_arr_step (keeps : EnsureUniqArrTrue) {R : Rt.NatCells.CellTables}
    {P : Cfg.Program} {lp : Lir.Program} {W : WordDefs.WordDefs} {source : Cfg.Frame}
    {target : Lir.Frame} {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target) {dst x g : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind dst (.fir (.call g [.var x])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dstTagged : R.varWidth source.fn dst = none)
    {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (hwrap : lp.funcs[g]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (notWord : W.mem source.fn dst = false)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    {fs : List Own.RVal} (has : value.asArr H = some fs)
    (hc0 : ∀ c, value = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (hkA : ∀ l, value = .loc l → Rt.Rc.Array.LiveArrKind addresses mem l (.packed .w64))
    {res : Own.RVal} {H' : Own.Heap true}
    (heval : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 value) H 0 = .ok (res, H'))
    (bounded : Own.Plain.EnvBounded H.size source.env)
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [value]) ctx
      base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (statics : StaticNatCells mem S) (home : StaticHome slots S)
    {bound : Nat} (env : CellsEnvRel R W fd addresses S bound source target.env)
    (hdst : dst < bound) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (addresses' : AddressMap) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (cost : Nat) (after : Lir.Frame),
      after.dsts = [] ∧ LiveBack H H' ∧
      UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [res]) ctx base
        bump' limit slots' lists' ∧
      StaticNatCells mem' S ∧ StaticHome slots' S ∧
      (∀ l, l < H.size → addresses' l = addresses l) ∧
      ArrKindsPreserved H H' addresses addresses' mem mem' ∧
      (∀ l, res = .loc l → Rt.Rc.Array.LiveArrKind addresses' mem' l (.packed .w64)) ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert dst res } after ∧
      CellsEnvRel R W fd addresses' S bound
        { source with rest := tail, env := source.env.insert dst res } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  rcases cells_uniqCall_step lookup cursor head hparams hret tagged dstTagged hwrap rfl hdefs
      notWord frameLookup bounded env hdst running callers
      (fun r H'' a' m' => r = res ∧ H'' = H' ∧
        ∀ l, r = .loc l → Rt.Rc.Array.LiveArrKind a' m' l (.packed .w64))
      (fun w hcw => by
        have hvw : valueWord addresses value = some w := by
          rcases hcw with h | ⟨n, rfl, _, _⟩
          · exact h
          · simp [Own.RVal.asArr] at has
        obtain ⟨wObj, entryEnv, hfnW, hbind, hout⟩ :=
          arr_wrapEnsureUniq_spec hok hwrap ready hHok hc0 (fun _ => Nat.le_add_left _ _) hvw
            has hkA heval
        rw [hwrap] at hfnW
        cases hfnW
        have henv : entryEnv = ({} : Lir.Env).insert 0 w := by
          have h2 : Lir.bindParams {}
              (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)).params [w] =
              some (({} : Lir.Env).insert 0 w) := by
            simp [Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc, Cfg.Rc.ArrayUniq.wrapEnsureUniq,
              Lir.bindParams]
          exact Option.some.inj (hbind.symm.trans h2)
        subst henv
        rcases hout with
          ⟨resW, mem', bump', addresses', slots', lists', charges, hret1, ready', hkept, hres,
            hkeep, kinds, hresK, -, -⟩ | hfail
        · have hext : (fun l' => (ext l' + Own.Rc.refsIn l' [value]) - Own.Rc.refsIn l' [value] +
                Own.Rc.refsIn l' [res]) = (fun k => ext k + Own.Rc.refsIn k [res]) :=
            funext fun l' => by omega
          exact .inl ⟨resW, mem', H', addresses', res, bump', slots', lists', charges, hret1,
            ready'.congr_external hext, hres, ⟨rfl, rfl, hresK⟩,
            keeps lp t wrapId ll hok g hwrap H addresses mem ext ctx base bump limit slots lists S
              value fs w charges resW mem' ready statics home has hvw hret1,
            home.mono hkept, hkeep, kinds⟩
        · exact .inr hfail) with
    ⟨H'', addresses', r, mem', bump', slots', lists', cost, after, hd, ⟨rfl, rfl, hresK⟩, ready',
      statics', home', hkeep, kinds, star, cur, rel⟩ | hfail
  · exact .inl ⟨addresses', mem', bump', slots', lists', cost, after, hd,
      liveBack_evalEnsureUnique heval, ready', statics', home', hkeep, kinds, hresK, star, cur, rel⟩
  · exact .inr hfail

/-! ## `dropSlot` -/

/-- **A slot release at `Heap true`.** In the consumed program `dropSlot s` is the release marker
on the slot's register `slotBase + s`: `cells_dec_step` at that register. -/
theorem cells_dropSlot_step (keeps : DecArrKeepsStatics) {R : Rt.NatCells.CellTables}
    {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d slotBase s g p : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind d (.fir (.call g [.var (slotBase + s)])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn (slotBase + s) = none)
    (dummy : R.varWidth source.fn d = none)
    (hwrap : lp.funcs[g]? = some (Cfg.Rc.Native.decrementWrapper p))
    (hproc : lp.funcs[p]? = some Rt.Rc.Gen.decArr)
    {H : Own.Heap true} {sv : Own.RVal} (slotLookup : source.env.get? (slotBase + s) = some sv)
    (absent : source.env.get? d = none)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [sv]) ctx
      base bump limit slots lists)
    (statics : StaticNatCells mem S) (home : StaticHome slots S) {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ H' mem' slots' lists' cost after, after.dsts = [] ∧ Own.Rc.dropAll H [sv] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' ext ctx base bump limit slots' lists' ∧
      StaticNatCells mem' S ∧ StaticHome slots' S ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧ LiveBack H H' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail } after ∧
      CellsEnvRel R W fd addresses S bound { source with rest := tail } after.env :=
  cells_dec_step keeps lookup cursor head hparams hret tagged dummy hwrap hproc slotLookup absent
    ready statics home env running callers

end IxCC.Cfg.Rc.Proof.Array.Cells
