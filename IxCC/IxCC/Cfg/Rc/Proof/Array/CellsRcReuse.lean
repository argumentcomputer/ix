import IxCC.Cfg.Rc.Proof.Array.CellsRcUnique
import IxCC.Cfg.Rc.Proof.Array.ReuseWrappers
import IxCC.Cfg.Rc.Proof.Array.CellsStepCall

/-! # Constructor `reset` and `reuse` at `Heap true` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

On the cells route a constructor `reset` of `x` with live-field mask `mask` is, in the consumed
program, the call `.bind slot (.fir (.call g [.var x, .lit (.nat mask)]))` of the reset wrapper
`g` (`mkResetWrapper`, or `mkResetUWrapper` when the reset is known unique). Both operands reach
the call as they are, so the cell lowering emits the one statement
`.call [slot] g [.v x, .imm (2 * mask + 1)]` (`CellsCursor.step_tagCall`).

`cells_reset_step` follows the model's `evalResetMask`: a unique cell becomes the reset shell at
the fresh location `H.size` and its dead fields are released; a shared cell keeps its live
fields, gives up one reference and the slot is `.erased`; an immediate is left alone. The live
fields' references move to the frame (`resetKept`).

A `reuse` of the slot `slotReg` is the call `.bind dst (.fir (.call g (.var slotReg :: args)))` of
the reuse wrapper (`mkReuseWrapper`, or `mkReuseUWrapper`). `cells_reuse_step` follows the
model's `evalReuseVal` via `CellsCursor.step_call`: operands are coerced to tagged words under
`ArgsFit`, then the slot's unique reset shell is rewritten in place, or, on an `.erased` slot, a
fresh cell is allocated.

The wrapper specifications (`arr_reset_wrapper_unique_exec`, `_shared_exec`, `_imm_exec`) are
stated for either heap mode. The shared path stops only with `.heap`
(`arr_reset_wrapper_shared_exec_heap`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady ArrKindsPreserved placeAddr)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower

/-! ## The model -/

/-- The fields of `v`'s cell that a reset with mask `mask` keeps live: their references move to
the frame. -/
def resetKept {nc : Bool} (H : Own.Heap nc) (v : Own.RVal) (mask : Nat) : List Own.RVal :=
  match v with
  | .loc l =>
    match H.cell? l with
    | some (.live _ _ b) =>
      b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none
    | _ => []
  | _ => []

theorem evalResetMask_fieldless {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc} {x : Nat}
    {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal} {H' : Own.Heap nc}
    (h : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    ctor.fieldless = false := by
  cases hfl : ctor.fieldless with
  | false => rfl
  | true => simp [Own.Plain.evalResetMask, hfl] at h

theorem evalResetMask_imm {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc} {x : Nat}
    {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal} {H' : Own.Heap nc}
    {v : Own.RVal} (hx : ρ.get? x = some v) (himm : ∀ l, v ≠ .loc l)
    (h : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    uniq = false ∧ mask = 0 ∧ sv = .erased ∧ H' = H := by
  have hfl := evalResetMask_fieldless h
  cases v with
  | loc l => exact absurd rfl (himm l)
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Plain.evalResetMask, hfl, Bool.false_eq_true, ↓reduceIte, hx] at h
    change (if uniq || (mask != 0) then Sem.Result.stuck else Sem.Result.ok (.erased, H)) =
      Sem.Result.ok (sv, H') at h
    cases hu : uniq with
    | true => simp [hu] at h
    | false =>
      cases hm : (mask != 0) with
      | true => simp [hu, hm] at h
      | false =>
        simp only [hu, hm, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          Sem.Result.ok.injEq, Prod.mk.injEq] at h
        exact ⟨rfl, by simpa [bne] using hm, h.1.symm, h.2.symm⟩

theorem evalResetMask_unique {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc} {x : Nat}
    {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal} {H' : Own.Heap nc}
    {l : Nat} {b : Own.Body} (hx : ρ.get? x = some (.loc l))
    (hc : H.cell? l = some (.live 1 .dyn b)) {H₁ H₂ : Own.Heap nc}
    (hr : Own.Rc.reuseCell H l (Own.Plain.resetShell ctor) = some (.loc H.size, H₁))
    (hd : Own.Rc.dropAll H₁ (b.fields.zipIdx.filterMap fun (u, j) =>
      if !Nat.testBit mask j then some u else none) = some H₂)
    (h : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    sv = .loc H.size ∧ H' = H₂ := by
  have hfl := evalResetMask_fieldless h
  simp only [Own.Plain.evalResetMask, hfl, Bool.false_eq_true, ↓reduceIte, hx, hc, hr] at h
  simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem evalResetMask_shared {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc} {x : Nat}
    {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal} {H' : Own.Heap nc}
    {l rc : Nat} {b : Own.Body} (hx : ρ.get? x = some (.loc l))
    (hc : H.cell? l = some (.live rc .dyn b)) (hrc : rc ≠ 1)
    (h : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    uniq = false ∧ ∀ H₁ H₂ : Own.Heap nc,
      Own.Plain.incList H (b.fields.zipIdx.filterMap fun (u, j) =>
        if Nat.testBit mask j then some u else none) = some H₁ →
      Own.Rc.dropAll H₁ [.loc l] = some H₂ → sv = .erased ∧ H' = H₂ := by
  have hfl := evalResetMask_fieldless h
  have hu : uniq = false := by
    cases hu : uniq with
    | false => rfl
    | true =>
      cases rc with
      | zero => simp [Own.Plain.evalResetMask, hfl, hx, hc, hu] at h
      | succ m =>
        cases m with
        | zero => exact absurd rfl hrc
        | succ _ => simp [Own.Plain.evalResetMask, hfl, hx, hc, hu] at h
  refine ⟨hu, fun H₁ H₂ hi hd => ?_⟩
  subst hu
  cases rc with
  | zero =>
    simp only [Own.Plain.evalResetMask, hfl, Bool.false_eq_true, ↓reduceIte, hx, hc, hi, hd,
      Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | succ m =>
    cases m with
    | zero => exact absurd rfl hrc
    | succ _ =>
      simp only [Own.Plain.evalResetMask, hfl, Bool.false_eq_true, ↓reduceIte, hx, hc, hi, hd,
        Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩

/-! ## `reset` -/

/-- **A constructor `reset` at `Heap true`.** The call
`.bind slot (.fir (.call g [.var x, .lit (.nat mask)]))` of the reset wrapper of `ctor` binds
`slot` to the model's slot value `sv` of `evalResetMask` (`heval`): the heap moves to the model's
`H'` under the allocator invariant, the external counts trading `x`'s reference for those of
`sv` and of the kept live fields (`resetKept`), the old locations keep their addresses, and the
cursor and the register relation move past the call. The run stops otherwise only with `.heap`.

Outside premise: the cell of `x` holds a body of `ctor` (`hctor`). -/
theorem cells_reset_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {slot x g mask : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind slot (.fir (.call g [.var x, .lit (.nat mask)])) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g [.var x, .lit (.nat mask)] = false)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (slotTagged : R.varWidth source.fn slot = none)
    {isU incProc decProc : Nat} {uniq : Bool} {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : lp.funcs[g]? = some (if uniq
      then mkResetUWrapper decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkResetWrapper isU incProc decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hisU : lp.funcs[isU]? = some Rt.Rc.Gen.isUnique)
    (hinc : lp.funcs[incProc]? = some Rt.Rc.Procs.inc)
    (hdec : lp.funcs[decProc]? = some Rt.Rc.Gen.decArr)
    (hneArr : ctor.key ≠ .arr) (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (hmask : mask < 2 ^ 61)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (notWord : W.mem source.fn slot = false)
    (hnotSize : R.wrapSizeId ≠ some g)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (hctor : ∀ l rc m b, value = .loc l → H.cell? l = some (.live rc m b) → b.ctor = ctor)
    {sv : Own.RVal} {H' : Own.Heap true}
    (heval : Own.Plain.evalResetMask source.env H x ctor mask uniq = .ok (sv, H'))
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [value]) ctx
      base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (hdst : slot < bound) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (addresses' : AddressMap) (mem' : Memory) (slots' : List Slot) (lists' : Nat → List Word)
        (cost : Nat) (after : Lir.Frame),
      after.dsts = [] ∧ LiveBack H H' ∧
      UnifiedAllocatorReady H' addresses' mem'
        (fun k => ext k + Own.Rc.refsIn k (sv :: resetKept H value mask)) ctx base bump limit
        slots' lists' ∧
      (∀ l, l < H.size → addresses' l = addresses l) ∧
      ArrKindsPreserved H H' addresses addresses' mem mem' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert slot sv } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert slot sv } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  have has : ∀ a ∈ [Fir.Arg.var x, .lit (.nat mask)], TagArg R source.fn a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact tagged
    · show mask < 2 ^ 63
      omega
  obtain ⟨function, blk, hpos, hF, hb, hst, hlive, hcur⟩ :=
    CellsCursor.step_tagCall lookup cursor head hnoElide hparams has slotTagged hret
  obtain ⟨bk, hbm, hi⟩ := CellsCursor.instr_mem lookup cursor head
  have hst' : blk.body[target.pos] =
      .call [slot] g [.v x, .imm (UInt64.ofNat (2 * mask + 1))] := by rw [hst]; rfl
  have hnotOm : ¬ RawW.OmitW (R.varWidth source.fn) (Fused R.base fd) x := by
    rintro (hf | hr)
    · exact hlive (.var x) List.mem_cons_self x rfl hf
    · simp [tagged] at hr
  obtain ⟨w, hcw, hx⟩ := env.words.word frameLookup hnotOm
  have hvw : valueWord addresses value = some w := hcw
  obtain ⟨tfn, tlabel, tpos, tenv, tdsts⟩ := target
  simp only at running
  subst running
  simp only at hF hb hpos hst' hcur hx env
  have ha1 : Lir.evalArgs tenv [.v x, .imm (UInt64.ofNat (2 * mask + 1))] =
      some [w, UInt64.ofNat (2 * mask + 1)] := by
    simp [Lir.evalArgs, Lir.Arg.eval, hx]
  have hparamsG : (if uniq
      then mkResetUWrapper decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkResetWrapper isU incProc decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)
        cls).params = [0, 1] := by
    cases uniq <;> rfl
  have hb1 : Lir.bindParams {} (if uniq
      then mkResetUWrapper decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkResetWrapper isU incProc decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)
        cls).params [w, UInt64.ofNat (2 * mask + 1)] =
      some ((({} : Lir.Env).insert 0 w).insert 1 (UInt64.ofNat (2 * mask + 1))) := by
    rw [hparamsG]; simp [Lir.bindParams]
  have h0 : ((({} : Lir.Env).insert 0 w).insert 1 (UInt64.ofNat (2 * mask + 1)))[0]? = some w := by
    rw [Lir.env_insert_ne _ _ (by decide)]; exact Lir.env_insert_self _ _ _
  have h1 : ((({} : Lir.Env).insert 0 w).insert 1 (UInt64.ofNat (2 * mask + 1)))[1]? =
      some (UInt64.ofNat (2 * mask + 1)) := Lir.env_insert_self _ _ _
  obtain ⟨eG, heG⟩ : ∃ e : Lir.Env,
      e = (({} : Lir.Env).insert 0 w).insert 1 (UInt64.ofNat (2 * mask + 1)) := ⟨_, rfl⟩
  rw [← heG] at h0 h1 hb1
  have finish : ∀ (addresses' : AddressMap) (u : Word) (mem' : Memory) (slots' : List Slot)
      (lists' : Nat → List Word) (c : Nat),
      valueWord addresses' sv = some u → (∀ l, l < H.size → addresses' l = addresses l) →
      LiveBack H H' →
      UnifiedAllocatorReady H' addresses' mem'
        (fun k => ext k + Own.Rc.refsIn k (sv :: resetKept H value mask)) ctx base bump limit
        slots' lists' →
      ArrKindsPreserved H H' addresses addresses' mem mem' →
      Sem.Star (Lir.semStep lp)
        { mem, ctx, stack := { fn := g, label := 0, pos := 0, env := eG } ::
          { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv, dsts := [slot] } :: callers }
        c
        (Lir.State.mk mem' ctx
          ({ fn := tfn, label := tlabel, pos := tpos + 1, env := tenv.insert slot u } :: callers)) →
      ∃ (addresses' : AddressMap) (mem' : Memory) (slots' : List Slot) (lists' : Nat → List Word)
          (cost : Nat) (after : Lir.Frame),
        after.dsts = [] ∧ LiveBack H H' ∧
        UnifiedAllocatorReady H' addresses' mem'
          (fun k => ext k + Own.Rc.refsIn k (sv :: resetKept H value mask)) ctx base bump limit
          slots' lists' ∧
        (∀ l, l < H.size → addresses' l = addresses l) ∧
        ArrKindsPreserved H H' addresses addresses' mem mem' ∧
        Sem.Star (Lir.semStep lp)
          { mem, ctx, stack := { fn := tfn, label := tlabel, pos := tpos, env := tenv } :: callers }
          cost { mem := mem', ctx, stack := after :: callers } ∧
        CellsCursor R P lp { source with rest := tail, env := source.env.insert slot sv } after ∧
        CellsEnvRel R W fd addresses' bound
          { source with rest := tail, env := source.env.insert slot sv } after.env := by
    intro addresses' u mem' slots' lists' c hu hkeep hlb ready' kinds star
    refine ⟨addresses', mem', slots', lists', c + 1,
      { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv.insert slot u }, rfl, hlb, ready',
      hkeep, kinds, Rt.Rc.Array.star_call hF hb hpos hst' ha1 hfn hb1 star,
      (hcur (tenv.insert slot u) []).withEnvs (source.env.insert slot sv) (tenv.insert slot u) [],
      ?_⟩
    exact env.bind_of (T := default) (H := H) hdefs hbm hi (fun h => absurd h hnotSize) hdst
      (fun _ => ⟨u, hu, Lir.env_insert_self _ _ _⟩)
      (fun w' hw' => by rw [slotTagged] at hw'; cases hw')
      (fun y _ hy => Lir.env_insert_ne _ _ (Ne.symm hy))
      (fun y l hy => hkeep l (bounded y _ hy))
      (fun hm => by rw [notWord] at hm; cases hm) tail
  by_cases hloc : ∃ l, value = .loc l
  · obtain ⟨l, rfl⟩ := hloc
    have ha : addresses l = some w := hvw
    cases hc : H.cell? l with
    | none =>
      simp [Own.Plain.evalResetMask, evalResetMask_fieldless heval, frameLookup, hc] at heval
    | some cell =>
      cases cell with
      | dead =>
        simp [Own.Plain.evalResetMask, evalResetMask_fieldless heval, frameLookup, hc] at heval
      | live rc m b =>
        obtain ⟨rfl, -⟩ := ready.idle.live_slot hc
        have hbctor := hctor l rc .dyn b rfl hc
        have hkept : resetKept H (.loc l) mask = b.fields.zipIdx.filterMap fun (u, j) =>
            if Nat.testBit mask j then some u else none := by
          simp [resetKept, hc]
        have hlLt : l < H.size := Own.Proof.cell?_some hc
        by_cases hrc : rc = 1
        · subst hrc
          obtain ⟨H₁, H₂, mem', slots', lists', cost, hr, hd, ready', kinds, star⟩ :=
            arr_reset_wrapper_unique_exec (rest := []) (external := ext) hfn hisU hdec hneArr hvc
              hmask
              (ready.congr_external (funext fun k => by simp [Own.Rc.holdRoots]))
              hc ha hbctor h0 h1
              { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv, dsts := [slot] } callers
              rfl
          obtain ⟨rfl, rfl⟩ := evalResetMask_unique frameLookup hc hr hd heval
          refine .inl (finish (placeAddr addresses H.size w) w mem' slots' lists' cost
            (Rt.Rc.Array.placeAddr_new _ _ _)
            (fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'])
            ((LiveBack.of_reuseCell hr).trans (LiveBack.of_dropAll H₁ _ hd))
            (ready'.congr_external (funext fun k => by simp [Own.Rc.holdRoots, hkept])) kinds star)
        · obtain ⟨huF, hmodel⟩ := evalResetMask_shared frameLookup hc hrc heval
          subst huF
          simp only [Bool.false_eq_true, ↓reduceIte] at hfn hb1
          rcases arr_reset_wrapper_shared_exec_heap (rest := []) (external := ext) hfn hisU hinc
              hdec hneArr hvc hmask hHok
              (ready.congr_external (funext fun k => by simp [Own.Rc.holdRoots]))
              hc hrc ha hbctor h0 h1
              { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv, dsts := [slot] } callers
              rfl with
            ⟨H₁, H₂, mem', slots', lists', cost, hinc1, hd, ready', kinds, star⟩ | hfail
          · obtain ⟨rfl, rfl⟩ := hmodel H₁ H₂ hinc1 hd
            refine .inl (finish addresses 1 mem' slots' lists' cost rfl (fun _ _ => rfl)
              ((LiveBack.of_incList hinc1).trans (LiveBack.of_dropAll H₁ _ hd))
              (ready'.congr_external
                (funext fun k => by simp [Own.Rc.holdRoots, hkept, Own.Rc.refsIn]))
              kinds star)
          · obtain ⟨c, s', star, hfail'⟩ := hfail
            exact .inr ⟨c + 1, s', Rt.Rc.Array.star_call hF hb hpos hst' ha1 hfn hb1 star, hfail'⟩
  · have himm : ∀ l, value ≠ .loc l := fun l h => hloc ⟨l, h⟩
    obtain ⟨rfl, rfl, rfl, hHH⟩ := evalResetMask_imm frameLookup himm heval
    subst H'
    simp only [Bool.false_eq_true, ↓reduceIte] at hfn hb1
    have h1' : eG[1]? = some 1 := h1
    obtain ⟨mem', slots', lists', cost, ready', kinds, star⟩ :=
      arr_reset_wrapper_imm_exec (rest := []) (external := ext) hfn hisU hdec hvc
        (ready.congr_external (funext fun k => by simp [Own.Rc.holdRoots])) himm hvw h0 h1'
        { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv, dsts := [slot] } callers rfl
    have hkept : resetKept H value 0 = [] := by
      cases value with
      | loc l => exact absurd rfl (himm l)
      | lit _ | ctor0 _ | erased => rfl
    exact .inl (finish addresses 1 mem' slots' lists' cost rfl (fun _ _ => rfl) (LiveBack.refl H)
      (ready'.congr_external (funext fun k => by simp [Own.Rc.holdRoots, hkept, Own.Rc.refsIn]))
      kinds star)


/-! ## Operands of a call -/

/-- Every `TagArg` operand fits a tagged parameter position (`ArgFit`). -/
theorem argsFit_of_tagArgs {R : Rt.NatCells.CellTables} {f : Nat} {ρ : Own.Env} :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg) (vs : List Own.RVal),
      (∀ w ∈ ws, w = none) → (∀ a ∈ as, TagArg R f a) → Own.evalArgs ρ as = some vs →
      ArgsFit R f ws as vs
  | ws, [], vs, _, _, h => by
    simp only [Own.evalArgs, Option.some.injEq] at h
    subst h; exact .nil ws
  | ws, a :: as, vs, hws, ht, h => by
    simp only [Own.evalArgs] at h
    cases hv : Own.evalArg ρ a with
    | none => simp [hv] at h
    | some v =>
      cases hvs : Own.evalArgs ρ as with
      | none => simp [hv, hvs] at h
      | some vs' =>
        simp only [hv, hvs, Option.some.injEq] at h
        subst h
        have hhd : ws.headD none = none := by
          cases ws with | nil => rfl | cons w _ => exact hws w List.mem_cons_self
        have htl : ∀ w ∈ ws.tail, w = none := by
          cases ws with
          | nil => intro _ hw; cases hw
          | cons _ ws' => exact fun w hw => hws w (List.mem_cons_of_mem _ hw)
        refine .cons ?_ (argsFit_of_tagArgs ws.tail as vs' htl
          (fun b hb => ht b (List.mem_cons_of_mem _ hb)) hvs)
        rw [hhd]
        intro y hy hwy _ _
        subst hy
        have hta : R.varWidth f y = none := ht (.var y) List.mem_cons_self
        rw [hta] at hwy; cases hwy

/-- At tagged parameter positions, `CellSlots` relates each value to its word. -/
private theorem cellSlots_tagged {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {wds : List Word},
      CellSlots addresses ws vs wds → (∀ w ∈ ws, w = none) →
      ∀ j u, vs[j]? = some u → valueWord addresses u = some (wds.getD j 0)
  | _, _, _, .nil _, _, j, _, hj => by simp at hj
  | ws, _ :: _, w0 :: wds, .cons hhd htl, hws, j, u, hj => by
    have hhead : ws.headD none = none := by
      cases ws with | nil => rfl | cons w _ => exact hws w List.mem_cons_self
    have hws' : ∀ w ∈ ws.tail, w = none := by
      cases ws with
      | nil => intro _ hw; cases hw
      | cons _ ws' => exact fun w hw => hws w (List.mem_cons_of_mem _ hw)
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; rw [hhead] at hhd; exact hhd
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      simpa using cellSlots_tagged htl hws' j u hj

private theorem bindParams_range_aux : ∀ (n off : Nat) (env : Lir.Env) (ws : List Lir.Word)
    (_hlen : ws.length = n),
    ∃ env', Lir.bindParams env ((List.range n).map (off + ·)) ws = some env' ∧
      (∀ r < off, env'[r]? = env[r]?) ∧
      (∀ j (hj : j < n), env'[off + j]? = some (ws[j]'(by omega)))
  | 0, _, env, [], _ => ⟨env, rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, off, env, w :: ws, hlen => by
    have hmap : (List.range (n + 1)).map (off + ·) = off :: (List.range n).map ((off + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
    obtain ⟨env', hbp, hlo, hhi⟩ :=
      bindParams_range_aux n (off + 1) (env.insert off w) ws (by simpa using hlen)
    refine ⟨env', by rw [hmap]; simpa [Lir.bindParams] using hbp, fun r hr => ?_, fun j hj => ?_⟩
    · rw [hlo r (by omega), Lir.env_insert_ne _ _ (by omega)]
    · cases j with
      | zero => simpa using (hlo off (by omega)).trans (by simp)
      | succ j' =>
        have := hhi j' (by omega)
        simpa [show off + (j' + 1) = off + 1 + j' by omega] using this

/-- Binding words to the parameters `0, …, n - 1`. -/
theorem bindParams_range (n : Nat) (ws : List Lir.Word) (hlen : ws.length = n) :
    ∃ env', Lir.bindParams {} (List.range n) ws = some env' ∧
      ∀ j (hj : j < n), env'[j]? = some (ws[j]'(by omega)) := by
  obtain ⟨env', hbp, _, hset⟩ := bindParams_range_aux n 0 {} ws hlen
  refine ⟨env', ?_, fun j hj => by simpa using hset j hj⟩
  simpa using hbp

/-! ## `reuse` -/

theorem evalReuseVal_loc {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc} {l : Nat}
    {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool} {r : Own.RVal} {H' : Own.Heap nc}
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ args = some vs)
    (h : Own.Plain.evalReuseVal ρ H (.loc l) ctor args uniq = .ok (r, H')) :
    vs.length = ctor.arity ∧ Own.Rc.reuseCell H l { ctor, fields := vs } = some (r, H') := by
  simp only [Own.Plain.evalReuseVal, hvs] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hcond
    refine ⟨hcond.2, ?_⟩
    cases hr : Own.Rc.reuseCell H l { ctor, fields := vs } with
    | none => simp [hr, Sem.Result.ofOption] at h
    | some p => simp only [hr, Sem.Result.ofOption, Sem.Result.ok.injEq] at h; rw [h]
  · cases h

theorem evalReuseVal_erased {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc}
    {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool} {r : Own.RVal} {H' : Own.Heap nc}
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ args = some vs)
    (h : Own.Plain.evalReuseVal ρ H .erased ctor args uniq = .ok (r, H')) :
    uniq = false ∧ vs.length = ctor.arity ∧ H.alloc .rc { ctor, fields := vs } = (r, H') := by
  simp only [Own.Plain.evalReuseVal, hvs] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hcond
    cases hu : uniq with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte, Sem.Result.ok.injEq] at h
      exact ⟨rfl, hcond.2, h⟩
  · cases h

theorem evalReuseVal_slot {nc : Bool} {ρ : Own.Env} {H : Own.Heap nc} {sv : Own.RVal}
    {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool} {r : Own.RVal} {H' : Own.Heap nc}
    (h : Own.Plain.evalReuseVal ρ H sv ctor args uniq = .ok (r, H')) :
    (∃ l, sv = .loc l) ∨ sv = .erased := by
  cases sv with
  | loc l => exact .inl ⟨l, rfl⟩
  | erased => exact .inr rfl
  | lit _ | ctor0 _ =>
    exfalso
    simp only [Own.Plain.evalReuseVal] at h
    split at h
    · cases h
    · split at h <;> cases h

/-- **A constructor `reuse` at `Heap true`.** The call
`.bind dst (.fir (.call g (.var slotReg :: args)))` of the reuse wrapper of `ctor` coerces its
operands to tagged words under `ArgsFit` (`CellsCursor.step_call`), then binds `dst` to the
model's result `r` of `evalReuseVal` (`heval`): the slot's cell rewritten in place at the fresh
location `H.size`, or, on an `.erased` slot, a fresh cell. The heap moves to the model's `H'` as
a `SlowStep`, the external counts trading the slot's and the fields' references for `r`'s, and the
cursor and the register relation move past the call. Otherwise a coercion or allocation refuses
and the run stops with `.heap`.

Outside premises: the slot's cell is a unique reset shell of `ctor`'s size class (`hslot`). -/
theorem cells_reuse_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {ok : Own.Body → Prop} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {dst slotReg g : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind dst (.fir (.call g (.var slotReg :: args))) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g (.var slotReg :: args) = false)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (dstTagged : R.varWidth source.fn dst = none)
    {allocProc : Nat} {uniq : Bool} {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : lp.funcs[g]? = some (if uniq
      then mkReuseUWrapper (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper allocProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls))
    (halloc : lp.funcs[allocProc]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)))
    (hneArr : ctor.key ≠ .arr) (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (notWord : W.mem source.fn dst = false)
    (hnotSize : R.wrapSizeId ≠ some g)
    {H : Own.Heap true} {sv : Own.RVal} (slotLookup : source.env.get? slotReg = some sv)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    (fits : ArgsFit R source.fn (R.paramWidths g 0) (.var slotReg :: args) (sv :: vs))
    (okNew : ok { ctor, fields := vs })
    (hslot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ b.ctor.key ≠ .arr ∧
      (∀ k, Own.Rc.refsIn k b.fields = 0) ∧ Rt.Rc.Gen.classOf b.ctor = cls)
    {r : Own.RVal} {H' : Own.Heap true}
    (heval : Own.Plain.evalReuseVal source.env H sv ctor args uniq = .ok (r, H'))
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem (fun k => ext k + Own.Rc.refsIn k (sv :: vs))
      ctx base bump limit regionBytes slots lists)
    {bound : Nat} (supply : bound ≤ supOf fd)
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (hdst : dst < bound) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (addresses' : AddressMap) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (cost : Nat) (after : Lir.Frame),
      after.dsts = [] ∧ LiveBack H H' ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump' limit regionBytes slots' lists' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert dst r } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert dst r } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  obtain ⟨tfn, tlabel, tpos, tenv, tdsts⟩ := target
  simp only at running
  subst running
  have hvsAll : Own.evalArgs source.env (.var slotReg :: args) = some (sv :: vs) := by
    simp [Own.evalArgs, Own.evalArg, slotLookup, hvs]
  rcases CellsCursor.step_call coerceCallSpec_of lookup cursor env supply hdefs himmT head
      hnoElide hdst hvsAll fits inv callers with
    ⟨mem₁, bump₁, slots₁, lists₁, c1, lbl, pos, dst', las, wsAll, ρl₁, function, blk, hpos,
      hstar1, hss1, hF, hb, hst, hevA, hslots, hkeep1, hretCont⟩ | hfail
  rotate_left
  · exact .inr hfail
  have harity : vs.length = ctor.arity := by
    rcases evalReuseVal_slot heval with ⟨l, rfl⟩ | rfl
    · exact (evalReuseVal_loc hvs heval).1
    · exact (evalReuseVal_erased hvs heval).2.1
  have hlenA : wsAll.length = (sv :: vs).length := hslots.length_eq.symm
  have hlenP : wsAll.length = ctor.arity + 1 := by rw [hlenA]; simp [harity]
  have hws0 : wsAll[0]? = some (wsAll.getD 0 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have htaggedAll := cellSlots_tagged hslots hparams
  have hsvw : valueWord addresses sv = some (wsAll.getD 0 0) := htaggedAll 0 sv rfl
  have hvals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (wsAll.getD (j + 1) 0) := by
    intro j u hj
    exact htaggedAll (j + 1) u (by simpa using hj)
  let ws0 := wsAll.getD 0 0
  obtain ⟨eG, hbind, hset⟩ := bindParams_range (ctor.arity + 1) wsAll hlenP
  have hparamsG : (if uniq
      then mkReuseUWrapper (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper allocProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls).params =
      List.range (ctor.arity + 1) := by
    cases uniq <;> rfl
  rw [← hparamsG] at hbind
  have hptr : eG[0]? = some ws0 := by
    rw [hset 0 (by omega)]; rw [List.getElem?_eq_getElem (by omega)] at hws0; exact hws0
  have hregs : ∀ j < ctor.arity, eG[j + 1]? = some (wsAll.getD (j + 1) 0) := by
    intro j hj
    rw [hset (j + 1) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hposCtor : 0 < ctor.arity := (validReuseCtor_full hvc).1
  have hfieldsLt : ∀ k, Own.RVal.loc k ∈ vs → k < H.size := by
    intro k hk
    have hposR := Own.Rc.refsIn_pos hk
    have hb0 := inv.balance k
    have hdy : 0 < Own.Rc.dynCount H k := by
      simp only [Own.Rc.refsIn] at hb0; omega
    unfold Own.Rc.dynCount at hdy
    split at hdy
    · rename_i hc; exact Own.Proof.cell?_some hc
    · omega
  have hbodyOk : Own.Rc.BodyOk H.size { ctor, fields := vs } := ⟨harity, hposCtor, hfieldsLt⟩
  have hnotArr : ({ ctor, fields := vs } : Own.Body).ctor ≠
      Fir.arrInfo ({ ctor, fields := vs } : Own.Body).fields.length := fun h =>
    hneArr (by rw [show ctor = _ from h]; rfl)
  have finish : ∀ (addresses' : AddressMap) (u : Word) (mem' : Memory) (bump' : Word)
      (slots' : List Slot) (lists' : Nat → List Word) (c : Nat),
      valueWord addresses' r = some u → (∀ l, l < H.size → addresses' l = addresses l) →
      LiveBack H H' →
      SlowStep ok H addresses mem₁ H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump' limit regionBytes slots' lists' →
      Sem.Star (Lir.semStep lp)
        { mem := mem₁, ctx, stack := { fn := g, label := 0, pos := 0, env := eG } ::
          { fn := tfn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst'] } :: callers }
        c
        (Lir.State.mk mem' ctx
          ({ fn := tfn, label := lbl, pos := pos + 1, env := ρl₁.insert dst' u } :: callers)) →
      ∃ (addresses' : AddressMap) (mem' : Memory) (bump' : Word) (slots' : List Slot)
          (lists' : Nat → List Word) (cost : Nat) (after : Lir.Frame),
        after.dsts = [] ∧ LiveBack H H' ∧
        SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r])
          ctx base bump' limit regionBytes slots' lists' ∧
        Sem.Star (Lir.semStep lp)
          { mem, ctx, stack := { fn := tfn, label := tlabel, pos := tpos, env := tenv } :: callers }
          cost { mem := mem', ctx, stack := after :: callers } ∧
        CellsCursor R P lp { source with rest := tail, env := source.env.insert dst r } after ∧
        CellsEnvRel R W fd addresses' bound
          { source with rest := tail, env := source.env.insert dst r } after.env := by
    intro addresses' u mem' bump' slots' lists' c hu hkeep hlb hstep2 star2
    have hcellRet : CellSlot addresses' (R.retWidth g) r u := by rw [hret]; exact hu
    have hretFit : RetFit (R.varWidth source.fn dst) (R.retWidth g) r := by
      rw [dstTagged, hret]; trivial
    have henv1 : CellsEnvRel R W fd addresses' bound source ρl₁ :=
      (env.of_keep hkeep1).mono (fun y l hy => hkeep l (bounded y _ hy))
    obtain ⟨after, haDsts, hstarRet, hcur', henv'⟩ :=
      hretCont hcellRet hretFit henv1 (fun hm => by rw [notWord] at hm; cases hm)
        (fun h => absurd h hnotSize)
    have hstepAll := hss1.trans_same hstep2
      (fun l rc m b hl hc => let ⟨r0, h0⟩ := hlb.2 l rc m b hl hc; ⟨r0, m, b, h0⟩)
    have hstarAll : Sem.Star (Lir.semStep lp)
        { mem, ctx, stack := { fn := tfn, label := tlabel, pos := tpos, env := tenv } :: callers }
        (c1 + (c + 1) + 0) { mem := mem', ctx, stack := after :: callers } := by
      have h12 := hstar1.trans (Rt.Rc.Array.star_call hF hb hpos hst hevA hfn hbind star2)
      have h123 := h12.trans hstarRet
      obtain ⟨afn, albl, apos, aenv, adsts⟩ := after
      simp only at haDsts; subst haDsts
      exact h123
    exact ⟨addresses', mem', bump', slots', lists', c1 + (c + 1) + 0, after, haDsts, hlb,
      hstepAll, hstarAll, hcur', henv'⟩
  rcases evalReuseVal_slot heval with ⟨l, rfl⟩ | rfl
  · obtain ⟨b, hc, hneB, hbf, hcls⟩ := hslot l rfl
    have ha : addresses l = some ws0 := hsvw
    have hlLt : l < H.size := Own.Proof.cell?_some hc
    obtain ⟨H₂, slots', hr, ready', kinds, star2⟩ :=
      arr_reuse_wrapper_inplace_exec (rest := []) (external := ext) hfn
        (hss1.inv.ready.congr_external (funext fun k => by simp))
        hc ha hneB hneArr hbf hvc hcls harity hptr hregs hvals
        { fn := tfn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst'] } callers rfl
    have hm := (evalReuseVal_loc hvs heval).2
    rw [hr] at hm
    obtain ⟨rfl, rfl⟩ : Own.RVal.loc H.size = r ∧ H₂ = H' := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using hm
    have hreused : H₂ = Own.Rc.reusedHeap H l { ctor, fields := vs } := by
      have h1 := Own.Rc.reuseCell_some hc (b' := { ctor, fields := vs })
      rw [hr, Option.some.injEq, Prod.mk.injEq] at h1
      exact h1.2
    have hnew : NatCells.PackedLits.NewBodies H H₂ (({ ctor, fields := vs } : Own.Body) = ·) :=
      .reuseCell rfl hr
    have hstep2 : SlowStep ok H addresses mem₁ H₂ (placeAddr addresses H.size ws0) _
        (fun k => ext k + Own.Rc.refsIn k [.loc H.size]) ctx base bump₁ limit regionBytes
        slots' lists₁ :=
      { inv :=
          { ready := ready'
            ordered := hreused ▸ heapOk_reuseCell inv.ordered hlLt hbodyOk
            balance := balance_of_ready ready'
            bodies := fun l' rc m b' hc' => by
              rcases hnew l' rc m b' hc' with ⟨rc0, m0, h0⟩ | rfl
              · exact inv.bodies l' rc0 m0 b' h0
              · exact okNew
            extent := inv.extent
            packed := PackedLitsAt.transfer hss1.inv.packed hss1.inv.ready kinds
              fun ℓ rc m b' hc' harr => by
                rcases hnew ℓ rc m b' hc' with ⟨rc0, m0, h0⟩ | rfl
                · exact ⟨rc0, m0, h0⟩
                · exact absurd harr hnotArr }
        addrs := fun l' _ _ _ hc' => by simp [placeAddr, Nat.ne_of_lt (Own.Proof.cell?_some hc')]
        retained := fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl']
        kinds := kinds }
    exact .inl (finish (placeAddr addresses H.size ws0) ws0 _ bump₁ slots' lists₁ 0
      (Rt.Rc.Array.placeAddr_new _ _ _)
      (fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'])
      (LiveBack.of_reuseCell hr) hstep2 star2)
  · obtain ⟨huF, -, halloc'⟩ := evalReuseVal_erased hvs heval
    subst huF
    simp only [Bool.false_eq_true, ↓reduceIte] at hfn hbind
    have hptr1 : eG[0]? = some 1 := by rw [hptr]; exact congrArg some (Option.some.inj hsvw).symm
    obtain ⟨rfl, rfl⟩ : r = (H.alloc .rc { ctor, fields := vs }).1 ∧
        H' = (H.alloc .rc { ctor, fields := vs }).2 :=
      ⟨(congrArg Prod.fst halloc').symm, (congrArg Prod.snd halloc').symm⟩
    rcases arr_reuse_wrapper_fallback_exec (external := ext) hfn halloc inv.ordered
        (hss1.inv.ready.congr_external (funext fun k => by simp [Own.Rc.refsIn]))
        hneArr hvc harity hptr1 hregs hvals
        { fn := tfn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst'] } callers rfl with
      ⟨address, next, finalMem, finalSlots, finalLists, ready', kinds, star2⟩ | reach
    · have hnew : NatCells.PackedLits.NewBodies H (H.alloc .rc { ctor, fields := vs }).2
          (({ ctor, fields := vs } : Own.Body) = ·) := .alloc _ rfl .rc
      have hstep2 : SlowStep ok H addresses mem₁ (H.alloc .rc { ctor, fields := vs }).2
          (placeAddr addresses H.size address) finalMem
          (fun k => ext k + Own.Rc.refsIn k [(H.alloc .rc { ctor, fields := vs }).1]) ctx base next
          limit regionBytes finalSlots finalLists :=
        { inv :=
            { ready := ready'
              ordered := Own.Rc.heapOk_alloc inv.ordered hbodyOk
              balance := balance_of_ready ready'
              bodies := fun l' rc m b' hc' => by
                rcases hnew l' rc m b' hc' with ⟨rc0, m0, h0⟩ | rfl
                · exact inv.bodies l' rc0 m0 b' h0
                · exact okNew
              extent := inv.extent
              packed := PackedLitsAt.transfer hss1.inv.packed hss1.inv.ready kinds
                fun ℓ rc m b' hc' harr => by
                  rcases hnew ℓ rc m b' hc' with ⟨rc0, m0, h0⟩ | rfl
                  · exact ⟨rc0, m0, h0⟩
                  · exact absurd harr hnotArr }
          addrs := fun l' _ _ _ hc' => by simp [placeAddr, Nat.ne_of_lt (Own.Proof.cell?_some hc')]
          retained := fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl']
          kinds := kinds }
      exact .inl (finish (placeAddr addresses H.size address) address finalMem next finalSlots
        finalLists 1 (Rt.Rc.Array.placeAddr_new _ _ _)
        (fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'])
        (LiveBack.of_alloc H .rc _) hstep2 star2)
    · exact .inr (failsHeap_of_reaches
        (Sem.Reaches.star hstar1 (Rt.Rc.Array.reaches_call hF hb hpos hst hevA hfn hbind reach)))

end IxCC.Cfg.Rc.Proof.Array.Cells
