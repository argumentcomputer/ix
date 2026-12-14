import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel
import IxCC.Cfg.Rc.Proof.Array.CellsValue
import IxCC.Cfg.Rc.Proof.NatCells.WordLits

/-! # Updating the register relation of the cells route (`CellsEnvInsert`)

How `CellsEnvRel` survives the changes a step makes to one activation:

* machine registers that change only outside the source registers below `bound`
  (`CellsEnvRel.of_keep`, `CellsEnvRel.temp`);
* the owned heap and the static set moving on while every location of the frame keeps its address
  (`CellsEnvRel.mono`);
* the frame's remaining code changing (`CellsEnvRel.congr_frame`, `CellsEnvRel.withRest`);
* binding a register (`CellsEnvRel.insert_of`): it needs the cell word of the value when the
  register is in the tagged relation, its raw word when it is a raw register, `ImmEnv` and the
  word clause of the new environment. The forms the steps use are a raw register
  (`insert_raw`), a tagged register outside the tagged relation (`insert_omitted`), an
  immediate-known register (`insert_imm`), and any of them with `ImmEnv` from the binding itself
  (`bind_of`, over `immVarsOf_bind`).

The word clause of a binding comes from the word-definition check (`FunOk.bind`): a member's
right-hand side is a word source (`FunOk.isWord_of_bind`), and no `Nat` primitive binds a member
(`FunOk.not_mem_natPrim`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord)

/-! ## Values -/

/-- A cell word survives a change of address map that keeps the value's location, and a larger
static set. -/
theorem CellWord.readdr {addresses addresses' : AddressMap} {S S' : StaticSet}
    (hS : ∀ a n, S a n → S' a n) {v : Own.RVal} {w : Lir.Word}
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

/-- An immediate's word does not depend on the address map. -/
theorem valueWord_immVal {v : Own.RVal} (h : ImmVal v) (addresses addresses' : AddressMap) :
    valueWord addresses v = valueWord addresses' v := by
  rcases h with ⟨n, -, rfl⟩ | ⟨c, rfl⟩ <;> rfl

/-- The word of an immediate is its cell word under every address map and static set. -/
theorem CellWord.of_immVal {addresses addresses' : AddressMap} {S : StaticSet} {v : Own.RVal}
    {w : Lir.Word} (h : ImmVal v) (hw : valueWord addresses v = some w) :
    CellWord addresses' S v w :=
  .inl ((valueWord_immVal h addresses' addresses).trans hw)

/-- A register `ImmEnv` knows holds an immediate. -/
theorem ImmEnv.immVal_insert {imm : Src.NatSet} {ρ : Own.Env} {x : Nat} {v : Own.RVal}
    (h : ImmEnv imm (ρ.insert x v)) (hx : imm.contains x = true) : ImmVal v :=
  h x v hx (Src.NatMap.get?_insert_self _ _ _)

/-! ## The word clause of a binding -/

/-- A member's right-hand side evaluates to a word (`FunOk.bind` and `ownEvalRhs_word`). -/
theorem FunOk.isWord_of_bind {P : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {fd : Cfg.Fun} {fr : Cfg.Frame}
    (hfun : NatCells.WordLits.FunOk P l L W fr.fn fd) (hfr : NatCells.WordLits.FrameWL W fr)
    {b : Cfg.Block} (hb : b ∈ fd.blocks) {x : Nat} {r : Own.Rhs}
    (hi : Cfg.Instr.bind x r ∈ b.body) {pol : Own.AllocPol} {T : Own.Tables}
    {H H' : Own.Heap true} {v : Own.RVal} (he : Own.evalRhs pol T fr.env H r = .ok (v, H')) :
    W.mem fr.fn x = true → NatCells.WordLits.IsWord v := fun hm =>
  NatCells.WordLits.ownEvalRhs_word hfr (hfun.bind b hb x r hi hm) he

/-- No `Nat` primitive binds a member register. -/
theorem FunOk.not_mem_natPrim {P : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {f : Fir.FunId} {fd : Cfg.Fun}
    (hfun : NatCells.WordLits.FunOk P l L W f fd) {b : Cfg.Block} (hb : b ∈ fd.blocks)
    {x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ b.body)
    (hop : Rt.NatCells.isNatPrim op = true) : W.mem f x = false := by
  cases hm : W.mem f x with
  | false => rfl
  | true =>
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind b hb x _ hi hm) with
      ⟨w, wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop

/-! ## Changes that keep the frame's values -/

section
variable {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
  {addresses : AddressMap} {S : StaticSet} {bound : Nat} {fr : Cfg.Frame} {ρl : Lir.Env}

/-- **Registers that agree below `bound`** keep the relation. -/
theorem CellsEnvRel.of_keep (h : CellsEnvRel R W fd addresses S bound fr ρl) {ρl' : Lir.Env}
    (hkeep : ∀ y, y < bound → ρl'[y]? = ρl[y]?) :
    CellsEnvRel R W fd addresses S bound fr ρl' where
  words := {
    dom := h.words.dom
    word := fun hy hD =>
      let ⟨w, hw, hρ⟩ := h.words.word hy hD
      ⟨w, hw, (hkeep _ (h.words.dom hy)).trans hρ⟩ }
  raws := h.raws.agree fun hy _ => hkeep _ (h.words.dom hy)
  imm := h.imm
  wl := h.wl

/-- A write to a register from `bound` on keeps the relation. -/
theorem CellsEnvRel.temp (h : CellsEnvRel R W fd addresses S bound fr ρl) {t : Nat}
    (ht : bound ≤ t) (u : Lir.Word) :
    CellsEnvRel R W fd addresses S bound fr (ρl.insert t u) :=
  h.of_keep fun _ hy => Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy ht))

/-- **The heap moving on**: a new address map that keeps every location of the frame, and a
larger static set, keep the relation. -/
theorem CellsEnvRel.mono (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {addresses' : AddressMap} {S' : StaticSet}
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n) :
    CellsEnvRel R W fd addresses' S' bound fr ρl where
  words := {
    dom := h.words.dom
    word := fun {y _} hy hD =>
      let ⟨w, hw, hρ⟩ := h.words.word hy hD
      ⟨w, hw.readdr hS (fun l hl => haddr y l (hl ▸ hy)), hρ⟩ }
  raws := h.raws
  imm := h.imm
  wl := h.wl

/-- The relation reads only the frame's function and environment. -/
theorem CellsEnvRel.congr_frame (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {fr' : Cfg.Frame} (hfn : fr'.fn = fr.fn) (henv : fr'.env = fr.env) :
    CellsEnvRel R W fd addresses S bound fr' ρl where
  words := by rw [hfn, henv]; exact h.words
  raws := by rw [hfn, henv]; exact h.raws
  imm := by rw [hfn, henv]; exact h.imm
  wl := fun y v hm hv => h.wl y v (hfn ▸ hm) (henv ▸ hv)

/-- The frame's remaining code may change. -/
theorem CellsEnvRel.withRest (h : CellsEnvRel R W fd addresses S bound fr ρl)
    (rest : List Cfg.Instr) : CellsEnvRel R W fd addresses S bound { fr with rest } ρl :=
  h.congr_frame rfl rfl

end

/-! ## Binding a register -/

section
variable {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
  {addresses addresses' : AddressMap} {S S' : StaticSet} {bound : Nat} {fr : Cfg.Frame}
  {ρl ρl' : Lir.Env}

/-- **Binding `x` to `v`** keeps the relation, given: the cell word of `v` in `x` when `x` is in
the tagged relation, its raw word when `x` is a raw register, the other registers below `bound`
kept, the frame's locations at their addresses, the static set growing, and `ImmEnv` and the word
clause of the new environment. -/
theorem CellsEnvRel.insert_of (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {x : Nat} {v : Own.RVal} (hx : x < bound)
    (hword : ¬ OmitW (R.varWidth fr.fn) (Rt.Proof.Fused R.base fd) x →
      ∃ u, CellWord addresses' S' v u ∧ ρl'[x]? = some u)
    (hraw : ∀ w, R.varWidth fr.fn x = some w → ∃ word, ρl'[x]? = some word ∧ RawValW w v word)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' where
  words := {
    dom := fun {y _} hy => by
      rw [Src.NatMap.get?_insert] at hy
      split at hy
      · rename_i e
        subst e
        exact hx
      · exact h.words.dom hy
    word := fun {y _} hy hD => by
      rw [Src.NatMap.get?_insert] at hy
      split at hy
      · rename_i e
        subst e
        cases hy
        exact hword hD
      · rename_i ne
        obtain ⟨w, hw, hρ⟩ := h.words.word hy hD
        exact ⟨w, hw.readdr hS (fun l hl => haddr y l (hl ▸ hy)),
          (hkeep y (h.words.dom hy) ne).trans hρ⟩ }
  raws := ⟨fun {y _ w} hy hw => by
    rw [Src.NatMap.get?_insert] at hy
    split at hy
    · rename_i e
      subst e
      cases hy
      exact hraw w hw
    · rename_i ne
      obtain ⟨word, hword', hv⟩ := h.raws.word hy hw
      exact ⟨word, (hkeep y (h.words.dom hy) ne).trans hword', hv⟩⟩
  imm := himm
  wl := NatCells.WordLits.frameWL_insert h.wl hwl rest

/-- **Binding a raw register** `x` of width `w` to `v`, whose raw word lands in `x`. -/
theorem CellsEnvRel.insert_raw (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {x : Nat} {v : Own.RVal} (hx : x < bound) {w : Src.Width}
    (hxw : R.varWidth fr.fn x = some w) {word : Lir.Word} (hxv : ρl'[x]? = some word)
    (hrv : RawValW w v word)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' :=
  h.insert_of hx (fun hD => (hD (omitW_of_raw hxw)).elim)
    (fun w' hw' => by rw [hxw] at hw'; cases hw'; exact ⟨word, hxv, hrv⟩)
    hkeep haddr hS himm hwl rest

/-- **Binding a tagged register outside the tagged relation** (a fused comparison's result): no
word of `x` is needed. -/
theorem CellsEnvRel.insert_omitted (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {x : Nat} {v : Own.RVal} (hx : x < bound) (hxF : Rt.Proof.Fused R.base fd x)
    (hxw : R.varWidth fr.fn x = none)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' :=
  h.insert_of hx (fun hD => (hD (omitW_of_fused hxF)).elim)
    (fun w' hw' => by rw [hxw] at hw'; cases hw')
    hkeep haddr hS himm hwl rest

/-- **Binding an immediate-known tagged register**: `x` is in `immVarsOf`, so the new `ImmEnv`
makes `v` an immediate, whose word does not depend on the address map or the static set. -/
theorem CellsEnvRel.insert_imm (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {x : Nat} {v : Own.RVal} (hx : x < bound) (hxw : R.varWidth fr.fn x = none)
    (hknown : (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd).contains x = true)
    {u : Lir.Word} (hxv : ρl'[x]? = some u) (hvw : valueWord addresses v = some u)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' :=
  h.insert_of hx (fun _ => ⟨u, .of_immVal (himm.immVal_insert hknown) hvw, hxv⟩)
    (fun w' hw' => by rw [hxw] at hw'; cases hw')
    hkeep haddr hS himm hwl rest

/-- **Binding the value of an instruction of `fd`**: `insert_of` with `ImmEnv` of the new
environment from `immVarsOf_bind` (the function's bound registers distinct, `x := rhs` in one of
its blocks, `v` what the binding puts in `x`). -/
theorem CellsEnvRel.bind_of (h : CellsEnvRel R W fd addresses S bound fr ρl)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup) {b : Cfg.Block}
    (hb : b ∈ fd.blocks) {x : Nat} {rhs : Own.Rhs} (hi : Cfg.Instr.bind x rhs ∈ b.body)
    {T : Own.Tables} {H : Own.Heap true} {v : Own.RVal} (hval : BindsVal T fr.env H rhs v)
    (hx : x < bound)
    (hword : ¬ OmitW (R.varWidth fr.fn) (Rt.Proof.Fused R.base fd) x →
      ∃ u, CellWord addresses' S' v u ∧ ρl'[x]? = some u)
    (hraw : ∀ w, R.varWidth fr.fn x = some w → ∃ word, ρl'[x]? = some word ∧ RawValW w v word)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' :=
  h.insert_of hx hword hraw hkeep haddr hS (immVarsOf_bind hdefs h.raws h.imm hb hi hval) hwl rest

end

end IxCC.Cfg.Rc.Proof.Array.Cells
